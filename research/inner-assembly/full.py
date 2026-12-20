"""Full assembler. All parts for one runner are compiled serially."""
from join import generate, join, check, sha, Path, sys, audit
import subprocess
base=Path('../research/inner-assembly')
def shard(i):
    generate(range(i,725,32))
    if i<10:
        for tag in [f'M{i}', f'L{24+i}', f'L{43-i}']:
            check(tag)
    out=Path('export')
    out.mkdir()
    files=[]
    for tag in ['Inner*','Wrap*','M[0-9]','L[234][0-9]']:
        for ext in ['.olean','.log']:
            for p in sorted(Path('.').glob(tag+ext)):
                files.append(f'{sha(p)}  {p.name}\n')
                p.rename(out/p.name)
    (out/f'shard{i}.sha256').write_text(''.join(files))
    print('files',len(files))
def assemble():
    for i in range(32):
        subprocess.run(['sha256sum','--quiet','-c',f'shard{i}.sha256'],check=True)
    total=0
    for line in Path('manifest').read_text().splitlines():
        name,_,_,n,*_=line.split()
        total+=audit(name,int(n),Path(name+'.log').read_text())
    assert total==76435
    print('All batch audits present:',total)
    for name in ['Small','All']:
        assert sha(name+'.lean')==sha(base/(name+'.lean'))
        check(name)
    join(range(725),'Certificates')
    Path('SixCertified.lean').write_bytes((base/'SixCertified.lean').read_bytes())
    check('SixCertified','PrimeComplete.Track2.InnerCert.sixCertified')
if __name__=='__main__':
    if sys.argv[1]=='assemble':assemble()
    else:shard(int(sys.argv[1]))
