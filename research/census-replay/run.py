"""Replay a residue class of inner modules. Manifest and input are pinned."""
import hashlib,re,subprocess,sys,time
from pathlib import Path
from bench import emit,row

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def read():
    assert sha('manifest')=='7167e9b5eed85327d576302c0165863a101281dd44030b964396b95dee44241f'
    assert sha('newrows')=='fd6730e61cd5fa105607770c0be406df0e2bd45ef844970ea5356a162b586505'
    raw=iter(open('newrows'))
    for i,line in enumerate(open('manifest')):
        name,lo,hi,count,leaves,size,digest=line.split()
        assert name=='Inner%05d'%i
        data=[next(raw) for _ in range(int(count))]
        assert data[0].split()[0]==lo and data[-1].split()[0]==hi
        yield i,name,data,int(leaves),digest
    assert i==724 and next(raw,None)==None

def audit(name,count,log):
    allowed={'propext','Classical.choice','Quot.sound'}
    expected={name+'.batch'+name+str(j) for j in range(0,count,8)}
    seen=set()
    for line in log.splitlines():
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[(.+)\]",line)
        if m:
            assert set(m[2].split(', '))<=allowed and m[1] not in seen
            seen.add(m[1])
    assert seen==expected,(seen^expected)
    return len(seen)

def run(shard,total,test=False):
    selected=[b for b in read() if b[0]%total==shard]
    assert selected
    with open('input','w') as f:
        for _,_,data,_,_ in selected:f.writelines(data)
    with open('input') as f,open('witnesses','w') as out:
        subprocess.run(['./generate'],stdin=f,stdout=out,check=True)
    wit=iter(open('witnesses'))
    for i,name,data,leaves,digest in selected:
        rows=[]
        for line in data:
            a=list(map(int,next(wit).split()))
            assert a[0]==int(line.split()[0])
            rows.append(row(*a))
        assert sum(r[1] for r in rows)==leaves
        emit(name,rows)
        path=Path(name+'.lean')
        code=path.read_text().replace('open PrimeComplete.Track2.InnerCert',
            'namespace '+name+'\nopen PrimeComplete.Track2.InnerCert',1)
        path.write_text(code+'end '+name+'\n')
        assert sha(path)==digest
        if test:continue
        start=time.monotonic()
        result=subprocess.run(['lean','-j1',str(path)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode or 'warning:' in result.stdout:
            print(result.stdout[-3500:])
            raise RuntimeError(name)
        batches=audit(name,len(rows),result.stdout)
        print('CHECKED',i,len(rows),leaves,batches,digest,round(time.monotonic()-start,2),flush=True)
        with open('verified-%02d'%shard,'a') as f:
            print(i,len(rows),leaves,batches,digest,file=f)
        path.unlink()
    assert next(wit,None)==None

def collect(total):
    seen={}
    for j in range(total):
        for line in open('verified-%02d'%j):
            i,n,l,b,h=line.split()
            assert int(i)%total==j and int(i) not in seen
            seen[int(i)]=(int(n),int(l),int(b),h)
    for i,name,data,leaves,digest in read():
        assert seen.pop(i)==(len(data),leaves,(len(data)+7)//8,digest)
    assert not seen
    print('725 modules, 609739 rows, 76435 audited batches')

if __name__=='__main__':
    if sys.argv[1]=='collect':collect(int(sys.argv[2]))
    else:run(int(sys.argv[1]),int(sys.argv[2]),'--sources' in sys.argv)
