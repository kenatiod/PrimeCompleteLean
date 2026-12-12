#!/usr/bin/env python3
"""Generate independent Lean modules from LC Solver v7 certificate shards."""
import argparse
import gzip
import hashlib
import json
import math
from pathlib import Path
import shutil
import sys
import tempfile

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
SCHEMA = "lc-pell-cap-v1"
BOUND = 633555
NS = "PrimeComplete.PellCertificate.Compact.Generated"


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def sha256(path):
    with path.open("rb") as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1024*1024), b""):
            h.update(block)
        return h.hexdigest()


def number(s):
    require(isinstance(s,str) and s.isascii() and s.isdecimal(),
            "expected unsigned decimal string")
    return int(s)


def read_shard(archive,r,lo,hi):
    path = archive/f"order_{r:02d}"/f"masks_{lo:06d}_{hi-1:06d}.jsonl.gz"
    meta = json.loads(path.with_name(path.name+".meta.json").read_text())
    require(all(meta.get(k)==v for k,v in
                {"schema":SCHEMA,"r":r,"lo":lo,"hi":hi,"rows":hi-lo}.items()),
            f"wrong shard metadata: {path}")
    require(meta["sha256"]==sha256(path),f"bad shard SHA-256: {path}")
    rows=[]
    with gzip.open(path,"rt",encoding="utf-8") as f:
        for mask,line in enumerate(f,lo):
            require(mask<hi,f"extra row: {path}")
            row=json.loads(line)
            require(row["r"]==r and row["mask"]==mask,f"wrong mask/order: {path}")
            D,Q,d,x,y,k,B,c=map(lambda n:number(row[n]),
                                ("D","Q","d","x","y","k","B","c"))
            s=PRIMES[:r]
            expected=math.prod(p for i,p in enumerate(s) if mask&(1<<i))
            require(D==expected and D*Q==math.prod(s) and d==D*Q*Q,
                    f"wrong discriminant: {path}, mask {mask}")
            require(k>0,"positive witness exponent required")
            es=row["exponents"]
            require(isinstance(es,list) and len(es)==r and
                    all(type(e) is int and e>=0 for e in es),"invalid cap exponents")
            bits=", ".join("true" if b=="1" else "false" for b in bin(k)[3:])
            factors=", ".join(f"({p}, {e})" for p,e in zip(s,es))
            # Lean independently checks the arithmetic and complete parameter coverage.
            rows.append((d,f"  ⟨{D}, {Q}, {x}, {y}, [{bits}], {B}, {c}, [{factors}]⟩"))
    require(len(rows)==hi-lo,f"missing rows: {path}")
    return rows


def write(path,s):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(s.encode("utf-8"))


def balanced(items, combine):
    require(bool(items),"empty assembly")
    if len(items)==1:
        return items[0]
    mid=len(items)//2
    return combine(balanced(items[:mid],combine),balanced(items[mid:],combine))


def generate(archive,repo,maximum,group,*,kernel_only=False):
    require(1<=maximum<=18 and group>=1,"invalid order or chunk grouping")
    archive=Path(archive)
    repo=Path(repo)
    config=json.loads((archive/"format.json").read_text())
    require(config["schema"]==SCHEMA and config["primes"]==PRIMES and
            config["bound"]==BOUND,"unexpected archive format")
    size=config["shard_size"]
    require(type(size) is int and size>0,"invalid shard size")
    tag=f"Through{maximum:02d}"
    tactic = "decide +kernel" if kernel_only else "native_decide"
    module=f"PrimeComplete.Certificates.Generated.{tag}"
    ns=f"{NS}.{tag}"
    dest=repo/"PrimeComplete"/"Certificates"/"Generated"/tag
    require(not dest.exists(),f"refusing to overwrite {dest}; use a clean directory")
    dest.parent.mkdir(parents=True,exist_ok=True)
    audits={}
    orders=[]
    allowners=[]
    total=0
    chunks=0
    stage=Path(tempfile.mkdtemp(prefix=".stage-",dir=dest.parent))
    try:
        for r in range(1,maximum+1):
            name=f"Order{r:02d}"
            prefix=f"{ns}.{name}"
            imports=[]
            params=[]
            proofs=[]
            rangeproofs=[]
            owners=[]
            starts=list(range(1,1<<r,size))
            for i in range(0,len(starts),group):
                records=[]
                for lo in starts[i:i+group]:
                    records+=read_shard(archive,r,lo,min(lo+size,1<<r))
                chunk=f"Chunk{i//group+1:04d}"
                cn=f"{prefix}.{chunk}"
                imports.append(f"import {module}.{name}.{chunk}")
                params.append(f"{chunk}.parameters")
                proofs.append(f"{chunk}.bounds")
                owner=f"{cn}.check"
                owners.append(owner)
                audits[owner]=[owner]
                body=("import PrimeComplete.MaskCoverage\n\n" if kernel_only else "import PrimeComplete.PerOrderCertificate\n\n")
                body+=f"namespace {cn}\n\n"
                body+="def rows : List CompactRow := [\n"+",\n".join(s for _,s in records)+"\n]\n\n"
                body+="def parameters : List ℕ := ["+", ".join(str(d) for d,_ in records)+"]\n\n"
                body+="set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\n"
                body+="theorem check : CompactRowsValid 633555 rows ∧ rows.map CompactRow.d = parameters := by\n  "+tactic+"\n\n"
                body+="theorem bounds : ParameterBounds 633555 parameters := by\n  rw [← check.2]\n  exact parameterBounds_of_rows rows check.1\n\n"
                if kernel_only:
                    lo = starts[i]
                    hi = min(starts[min(i+group,len(starts))-1]+size,1<<r)
                    body+="set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\n"
                    body+=f"theorem maskCheck : (List.range ({hi}-{lo} : ℕ)).map (fun j => maskParameter (maskPrimes {r}) ({lo}+j)) = parameters := by\n  decide +kernel\n\n"
                    body+=f"theorem rangeBounds : MaskRangeBounds 633555 (maskPrimes {r}) {lo} {hi} :=\n  maskRangeBounds_of_parameters maskCheck bounds\n\n"
                    rangeproofs.append(f"{chunk}.rangeBounds")
                    audits[f"{cn}.maskCheck"]=[]
                    audits[f"{cn}.rangeBounds"]=[]
                body+=f"end {cn}\n"
                write(stage/name/(chunk+".lean"),body)
                total+=len(records)
                chunks+=1
            plist=balanced(params,lambda a,b:f"({a} ++ {b})")
            pproof=balanced(proofs,lambda a,b:f"(parameterBounds_append {a} {b})")
            cover=f"{prefix}.coverage"
            audits[cover]=[cover]
            audits[f"{prefix}.orderBoundAt"]=[*owners,cover]
            allowners.extend([*owners,cover])
            body="\n".join(imports)+f"\n\nnamespace {prefix}\n\n"
            if kernel_only:
                rproof=balanced(rangeproofs,lambda a,b:f"(maskRangeBounds_append {a} {b})")
                body+=f"theorem coverage : MaskRangeBounds 633555 (maskPrimes {r}) 1 {1<<r} :=\n  {rproof}\n\n"
                body+=f"theorem orderBoundAt : OrderBoundAt {r} 633555 :=\n  orderBoundAt_of_maskRangeBounds (by decide) coverage\n\nend {prefix}\n"
            else:
                body+=f"def parameters : List ℕ := {plist}\n\n"
                body+=f"theorem bounds : ParameterBounds 633555 parameters :=\n  {pproof}\n\n"
                body+="set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\n"
                body+=f"theorem coverage : parameterSpace (smallSupport {r}) ⊆ parameters.toFinset := by\n  "+tactic+"\n\n"
                body+=f"theorem orderBoundAt : OrderBoundAt {r} 633555 :=\n  orderBoundAt_of_parameterBounds (by decide) parameters coverage bounds\n\nend {prefix}\n"
            write(stage/(name+".lean"),body)
            orders.append(name)
            print(f"order {r:2d}: {(1<<r)-1:7d} rows; {len(imports)} chunks",flush=True)
        allname=f"{ns}.all_orders"
        audits[allname]=allowners.copy()
        body="\n".join(f"import {module}.{n}" for n in orders)
        if kernel_only and maximum==13:
            body+="\nimport PrimeComplete.OEIS.A141399Basic"
        body+=f"\n\nnamespace {ns}\n\n"
        body+=f"theorem all_orders : OrderBound {maximum} 633555 := by\n"
        body+="  apply orderBound_of_at\n  intro r hr hR\n  interval_cases r\n"
        body+="\n".join(f"  · exact {n}.orderBoundAt" for n in orders)+"\n"
        if maximum==13:
            body+="\ntheorem smallOrderCertificate_proved : SmallOrderCertificate := all_orders\n"
            audits[f"{ns}.smallOrderCertificate_proved"]=allowners.copy()
            if kernel_only:
                body+="\n/-- Under the Wall, the kernel-certified finite orders exclude every larger start. -/\n"
                body+="theorem terminalPairBound_of_wall_certified (wall : wallConjecture) :\n    Brocard.TerminalPairBound :=\n  PrimeComplete.terminalPairBound_of_wall wall smallOrderCertificate_proved\n"
                audits[f"{ns}.terminalPairBound_of_wall_certified"]=[]
                body+="\n/-- The conditional terminal bound written directly in OEIS notation. -/\n"
                body+="theorem A141399_no_term_above_of_wall\n    (wall : ∀ r : ℕ, 13 < r → A002072 r < A118478 r) :\n    ∀ m ∈ PrimeComplete.OEIS.A141399, m ≤ 633555 := by\n  intro m hm\n  by_contra hn\n  exact terminalPairBound_of_wall_certified wall m (by omega) hm.2\n"
                audits[f"{ns}.A141399_no_term_above_of_wall"]=[]
        body+=f"\nend {ns}\n"
        write(stage/"All.lean",body)
        if kernel_only:
            audits = {name: [] for name in audits}
        write(stage/"Audit.lean",f"import {module}.All\n\nset_option pp.fullNames true\n\n"+
              "\n".join("#print axioms "+name for name in audits)+"\n")
        write(stage/"axiom_policy.json",json.dumps(
            {"standard_axioms":["propext","Classical.choice","Quot.sound"],
             "packages":{"root":audits}},indent=2)+"\n")
        require(total==(1<<(maximum+1))-maximum-2,"incomplete archive")
        stage.rename(dest)
    finally:
        if stage.exists():
            shutil.rmtree(stage)
    print(f"Generated {total:,} rows in {chunks} chunks at {dest}")
    print(f"lake build +{module}.All")
    print(f"lake env lean {dest.relative_to(repo)}/Audit.lean")
    return dest


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--repo",type=Path,default=Path("."))
    p.add_argument("--max-order",type=int,default=13)
    p.add_argument("--group-shards",type=int,default=1,
                   help="number of v7 shards per Lean chunk (default 1)")
    p.add_argument("--kernel-only", action="store_true",
                   help="generate decide +kernel checks and forbid native computation in audit")
    a=p.parse_args()
    generate(a.archive,a.repo,a.max_order,a.group_shards,kernel_only=a.kernel_only)


if __name__=="__main__":
    main()
