"""Serial Lean builds and kernel replays for the lightweight conditional R13 theorem."""
from pathlib import Path
import os, re, subprocess, sys, time, csv, json, hashlib, platform

root = Path(__file__).resolve().parents[2]
os.chdir(root)
out = Path('.lake/light-evidence')
out.mkdir(parents=True, exist_ok=True)
out = out.resolve()
revision = subprocess.check_output(['git','rev-parse','HEAD'], text=True).strip()
print(revision, flush=True)
(out/'revision.txt').write_text(revision+'\n')
(out/'platform.txt').write_text(platform.platform()+'\n')
subprocess.run(['git','status','--short'],stdout=(out/'status.txt').open('w'),check=True)
os.environ['LEAN_NUM_THREADS'] = '1'
target = 'PrimeComplete.Mitm.LightAbove13'
seen = set()
order = []
def visit(name):
    if name in seen:
        return
    seen.add(name)
    if re.match(r'PrimeComplete\.(?:A118478Certificate\.(?:Block|ThresholdCut$|ThresholdIndexed)|Track1\.R13Closure)',name):
        raise SystemExit('Legacy dependency: '+name)
    path = Path(name.replace('.','/')+'.lean')
    for dep in re.findall(r'(?m)^\s*(?:public\s+)?import\s+(PrimeComplete[\w.]*)',path.read_text()):
        visit(dep)
    order.append(name)

visit(target)
(out/'imports.txt').write_text('\n'.join(order)+'\n')
print('Serial project modules:',len(order),flush=True)
src = subprocess.check_output(['python3','research/mitm/small.py'])
if src != Path('PrimeComplete/Mitm/SmallBounds.lean').read_bytes():
    sys.exit('SmallBounds differs from the generated file')
subprocess.run(['python3','research/mitm/hybrid_check.py'],check=True)
started = time.monotonic()
stats = (out/'profile.csv').open('w')
writer = csv.writer(stats)
writer.writerow(['phase','module','seconds','peak_MiB','exit'])
def run(phase,name,args):
    path = out/(name+'-'+phase+'.log')
    print(phase,name,flush=True)
    start = time.monotonic()
    with path.open('wb') as log:
        p = subprocess.Popen(args,stdout=log,stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(p.pid,0)
        p.returncode = os.waitstatus_to_exitcode(status) if hasattr(os,'waitstatus_to_exitcode') else (os.WEXITSTATUS(status) if os.WIFEXITED(status) else 1)
    seconds = round(time.monotonic()-start,3)
    peak = round(usage.ru_maxrss/(1048576 if sys.platform=='darwin' else 1024),1)
    writer.writerow([phase,name,seconds,peak,p.returncode])
    stats.flush()
    print(seconds,'s',peak,'MiB',flush=True)
    log = path.read_text(errors='replace')
    if p.returncode or re.search(r'Built PrimeComplete\.A118478Certificate\.Block',log):
        print(log[-4500:])
        sys.exit('Failed or unexpected legacy build: '+name)
    if phase=='audit':
        print(log)
run('version','toolchain',['lake','env','lean','--version'])
for module in order:
    run('build',module,['lake','build','+'+module])
for module in order:
    if module.startswith('PrimeComplete.Mitm.') or module in (
      'PrimeComplete.Track1.R13Bounds','PrimeComplete.A118478Certificate.ThresholdCutCore',
      'PrimeComplete.A118478Certificate.ThresholdWitness'):
        run('replay',module,['lake','env','leanchecker','-v',module])
run('audit','Light',['lake','env','lean','research/mitm/LightAudit.lean'])
subprocess.run(['python3','scripts/check_axioms.py','root',str(out/'Light-audit.log'),
    '--policy','research/mitm/light.json','--report',str(out/'audit.json')],check=True)
stats.close()
print('Total timed wall seconds',round(time.monotonic()-started,2))
(out/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.name+'\n'
  for p in sorted(out.iterdir()) if p.is_file() and p.name!='SHA256SUMS'))
