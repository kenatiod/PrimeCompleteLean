"""Independent small archive fixture for testing the v7 importer."""
import gzip
import json
from pathlib import Path
import sys
from import_pell_certificates import PRIMES, SCHEMA, sha256


def make_fixture(archive):
    archive.mkdir(parents=True,exist_ok=True)
    (archive/"format.json").write_text(json.dumps(
        {"schema":SCHEMA,"primes":PRIMES,"shard_size":2,"bound":633555}))
    # Values agree with the verified compact pilot.
    by_order={1:[(2,1,3,2,1,2,1,[1])],
              2:[(2,3,3,2,2,4,1,[2,0]),
                 (3,2,2,1,2,2,1,[1,0]),
                 (6,1,5,2,1,2,1,[1,0])]}
    for r,rows in by_order.items():
        folder=archive/f"order_{r:02d}"
        folder.mkdir(exist_ok=True)
        for lo in range(1,1<<r,2):
            hi=min(lo+2,1<<r)
            path=folder/f"masks_{lo:06d}_{hi-1:06d}.jsonl.gz"
            with gzip.open(path,"wt",encoding="utf-8") as f:
                for mask in range(lo,hi):
                    D,Q,x,y,k,B,c,es=rows[mask-1]
                    data={key:str(v) for key,v in
                          zip(("D","Q","d","x","y","k","B","c"),
                              (D,Q,D*Q*Q,x,y,k,B,c))}
                    data.update(r=r,mask=mask,exponents=es)
                    f.write(json.dumps(data)+"\n")
            path.with_name(path.name+".meta.json").write_text(json.dumps(
                {"schema":SCHEMA,"r":r,"lo":lo,"hi":hi,"rows":hi-lo,
                 "sha256":sha256(path)}))


if __name__=="__main__":
    make_fixture(Path(sys.argv[1]))
