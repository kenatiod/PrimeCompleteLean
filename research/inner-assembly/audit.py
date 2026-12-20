"""Run with Python 3.10+ and assertions enabled. Optional argument is the Actions ZIP."""
from pathlib import Path
import hashlib,sys,zipfile,re
assert __debug__
root=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
manifest=(root.parent/'census-replay'/'manifest').read_bytes()
assert sha(manifest)=='7167e9b5eed85327d576302c0165863a101281dd44030b964396b95dee44241f'
entries=manifest.decode().splitlines()
assert len(entries)==725
axioms=' depends on axioms: [propext, Classical.choice, Quot.sound]\n'
expected={}
batches=rows=trials=0
for i,line in enumerate(entries):
    name,_,_,n,num,*_=line.split()
    assert name=='Inner%05d'%i
    rows+=int(n)
    trials+=int(num)
    batches+=(int(n)+7)//8
    expected[name]=''.join(f"'{name}.batch{name}{j}'"+axioms for j in range(0,int(n),8))
    expected['Wrap'+name]=f"'Wrap{name}.ok'"+axioms
assert (rows,batches,trials)==(609739,76435,54927251)
profile=(root/'profile.csv').read_text().splitlines()[1:]
assert len(profile)==725
for i,row in enumerate(profile):
    k,a,b,c,d=row.split(',')
    assert int(k)==i
    for pre,t,r in [('Inner',a,b),('WrapInner',c,d)]:
        name=pre+'%05d'%i
        expected[name]+=f'{name} seconds={t} RSS_KiB={r}\n'
digest=sha(''.join(expected[k] for k in sorted(expected)).encode())
assert digest==(root/'audit.sha256').read_text().split()[0]
print(rows,'parameters,',batches,'batches,',trials,'divisor trials. Reconstructed 1450 logs:',digest)
if len(sys.argv)>1:
    z=Path(sys.argv[1])
    assert sha(z.read_bytes())=='e4989d486793d7447bd9e23287886def7aabd448880d556e3084135f59c69001'
    with zipfile.ZipFile(z) as f:
        for name,s in expected.items():assert f.read(name+'.log')==s.encode()
        for name in ['Certificates.lean','SixCertified.lean']:
            assert f.read(name)==(root/name).read_bytes()
        assert sha(f.read('CensusTree.lean'))==(root/'generated.sha256').read_text().split()[0]
        hits=set()
        for i in range(32):
            for row in f.read(f'shard{i}.sha256').decode().splitlines():
                h,n=row.split()
                if n.endswith('.log'):
                    assert n not in hits and sha(f.read(n))==h
                    hits.add(n)
        assert len(hits)==1480
        for name in ['Small','All','Certificates','SixCertified']:
            assert f.read(name+'.log')==(root/(name+'.log')).read_bytes()
        print('Matched the downloaded evidence, all 1480 shard log digests and four assembly logs.')
