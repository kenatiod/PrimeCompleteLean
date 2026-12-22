"""Run under lake env python3. One Lean process at a time per worker."""
import sys, os, time, hashlib, json, subprocess, re
from pathlib import Path
sys.path.insert(0, str(Path('scripts').resolve()))
from check_certificate_layers import imports

os.environ['LEAN_NUM_THREADS']='1'
role = sys.argv[1]
out = Path('results')/role
out.mkdir(parents=True,exist_ok=True)
lib = Path('.lake/build/lib/lean')
revision = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
pell = Path('PrimeComplete/Certificates/Generated/Through13')
sieve = Path('PrimeComplete/Track0/SieveGenerated')
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def check(test,msg):
    if not test:
        raise SystemExit(msg)
def run(name,*args):
    start=time.monotonic()
    log=out/(name+'.log')
    with log.open('wb') as stream:
        rc=subprocess.call(args,stdout=stream,stderr=subprocess.STDOUT)
    elapsed=round(time.monotonic()-start,3)
    print(role,name,elapsed,rc,flush=True)
    with (out/'times.csv').open('a') as stream:
        print(name,elapsed,rc,sep=',',file=stream)
    if rc:
        print(log.read_text(errors='replace')[-4500:])
        raise SystemExit(rc)

def module(p):
    return '.'.join(p.with_suffix('').parts)
def artifact(p):
    return lib/p.with_suffix('.olean')
def prove(p):
    m=module(p)
    o=artifact(p)
    o.parent.mkdir(parents=True,exist_ok=True)
    run(m+'-build','lean','-o',o,p)
    run(m+'-replay','leanchecker','-v',m)
def audit(label,source,policy):
    run(label,'lean',source)
    dest=out/(label+'.json')
    run(label+'-policy','python3','scripts/check_axioms.py','root',out/(label+'.log'),
        '--policy',policy,'--report',dest)
    report=json.loads(dest.read_text())
    check(not report['errors'] and all(not t['native_axioms'] for t in report['theorems'].values()),label)
    print(label,len(report['theorems']),'standard only',flush=True)

active=set()
def visit(p):
    if p in done: return
    check('A118478Certificate/Block' not in str(p) and p.stem not in ('ThresholdCut','R13Closure','R13ClosureCore'),str(p))
    check(p not in active,'import cycle: '+str(p))
    active.add(p)
    for dep in imports(p):
        visit(dep)
    active.remove(p)
    prove(p)
    done.add(p)

def chunks():
    a=sorted(pell.glob('Order*/Chunk*.lean'))
    b=sorted(sieve.glob('Chunk*.lean'))
    check((len(a),len(b))==(260,64),'unexpected chunk counts')
    return a+b
def members(i):
    return chunks()[i::16]
def seal(files):
    data={'revision':revision,'oleans':{str(p):digest(artifact(p)) for p in sorted(files)}}
    (out/'receipt.json').write_text(json.dumps(data,indent=2)+'\n')
def generate():
    run('generate-pell','python3','scripts/import_pell_certificates.py','--archive',
        'lc-production/Certificates_v7','--max-order','13','--kernel-only')
    run('generate-sieve','python3','scripts/generate_kernel_sieve.py')
    run('validate','python3','scripts/validate_generated_sources.py',pell,sieve)
    run('manifest','python3','scripts/source_manifest.py','write',out/'sources.sha256',pell,sieve)
    chunks()

done=set()
if role=='core':
    modules=Path('.lake/light-evidence/imports.txt').read_text().splitlines()
    check(len(set(modules))==61,'core count')
    done={Path(n.replace('.','/')+'.lean') for n in modules}
    visit(Path('PrimeComplete/MaskCoverage.lean'))
    visit(Path('PrimeComplete/Track0/R13FactorialConsequences.lean'))
    run('factorial-rows','python3','benchmarks/track0_r13_factorial_certificate_audit.py')
    audit('factorial','benchmarks/Track0R13FactorialAudit.lean','benchmarks/track0_r13_factorial_policy.json')
    seal(done)
elif role.startswith('part'):
    generate()
    batch=members(int(role[4:]))
    for p in batch: prove(p)
    seal(batch)
elif role in ('join','local'):
    generate()
    if role=='join':
        for key in ['core']+['part'+str(i) for i in range(16)]:
            folder=Path('results')/key
            data=json.loads((folder/'receipt.json').read_text())
            check(data['revision']==revision,key+' revision')
            paths=set(map(Path,data['oleans']))
            if key!='core':
                check(paths==set(members(int(key[4:]))),key+' coverage')
                check(digest(folder/'sources.sha256')==digest(out/'sources.sha256'),key+' source mismatch')
            check(not paths.intersection(done),key+' duplicate')
            for p in paths:
                check(digest(artifact(p))==data['oleans'][str(p)],str(p))
            done.update(paths)
        print('Verified 16 partitions, 260 Pell and 64 sieve chunks, plus core',flush=True)
    else:
        data=json.loads(Path('results/core/receipt.json').read_text())
        check(data['revision']==revision,'core revision')
        for path,h in data['oleans'].items():
            p=Path(path)
            check(digest(artifact(p))==h,path)
            done.add(p)
    visit(Path('PrimeComplete/OEIS/LightR13Closure.lean'))
    check(set(chunks())<=done,'missing catalogue rows')
    for label,folder in [('pell',pell),('sieve',sieve)]:
        audit(label,folder/'Audit.lean',folder/'axiom_policy.json')
    audit('classification','PrimeComplete/OEIS/A141399KernelAudit.lean','scripts/a141399_kernel_policy.json')
    audit('complete','research/mitm/CompleteAudit.lean','research/mitm/complete.json')
    print((out/'complete.log').read_text())
    run('source-check','python3','scripts/source_manifest.py','check',out/'sources.sha256',pell,sieve)
    seal(done)
    print('Complete R13 assembly:',len(done),'project modules')
else:
    sys.exit('unknown job')
