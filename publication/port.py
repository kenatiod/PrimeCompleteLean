"""Convert a clean staged Pell project to the public Lean module interface."""
import sys, re
from pathlib import Path
from hashlib import sha256
root = Path(sys.argv[1])
doc = {
  61: '61 (D,Q) pairs excluded at every positive index under coverage and external smoothness.',
  139: '139 baseline (D,Q) pairs excluded at odd indices with odd x and coverage.',
  54: '54 (D,Q) pairs for which the fundamental x is even, independently of coverage.',
  53: '53 further (D,Q) pairs excluded at odd indices with odd x and coverage.',
  18: '18 (D,Q) pairs excluded at index one by support and fourth-power tests.',
  273: '273 (D,Q) pairs left unresolved by the listed tests. No existence claim is made.'
}
for p in sorted(root.rglob('*.lean')):
    src = p.read_text()
    header, body = [], src.splitlines()
    while body and body[0].startswith('import '):
        header.append('public '+body.pop(0))
    if not header:
        raise ValueError(p)
    content='module\n\n'+'\n'.join(header)+'\n'
    if body:
        content+='\n@[expose] public section\n\n'+'\n'.join(body).lstrip('\n')+'\n'
    if p.name=='Challenge.lean':
        for k,v in doc.items():
            content=content.replace('/-- '+str(k)+' parameters. -/', '/-- '+v+' -/')
    p.write_text(content)
(root/'frozen.sha256').rename(root/'pre-port.sha256')
(root/'publication.sha256').write_text(''.join(sha256((root/f).read_bytes()).hexdigest()+'  '+f+'\n' for f in ['Challenge.lean','comparator.json']))
