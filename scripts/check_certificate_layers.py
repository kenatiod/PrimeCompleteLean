#!/usr/bin/env python3
"""Source-only check of local Lean import closure and CI path coverage."""
import fnmatch
from pathlib import Path
import re
import sys

ROOT = Path("PrimeComplete/A118478Certificate")
# Strip nested Lean block comments and line comments before reading headers.
def imports(path):
    text = path.read_text()
    out = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError(f"unclosed comment: {path}")
    for line in "".join(out).splitlines():
        line = line.strip()
        if not line or line == "prelude":
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(.+)", line)
        if not match:
            break
        for name in match[1].split():
            if name == "PrimeComplete" or name.startswith("PrimeComplete."):
                yield Path(name.replace(".", "/")+".lean")

cache = {}
def closure(path, active=None):
    if path in cache:
        return cache[path]
    active = set() if active is None else active
    if path in active:
        raise ValueError(f"import cycle: {path}")
    result = {path}
    for dep in imports(path):
        result.update(closure(dep, active | {path}))
    cache[path] = result
    return result

def patterns(path, event):
    # Deliberately accept only our simple literal path-list workflow layout.
    text = path.read_text()
    match = re.search(r"(?m)^  "+event+r":\s*\n((?:^    .*\n|^\n)*)",text)
    if not match:
        raise ValueError(f"missing event {event}: {path}")
    return re.findall(r"(?m)^      - '([^']+)'\s*$",match[1])

def matches(path, pattern):
    # GitHub * does not cross /, ** does. Current patterns use no negation.
    if pattern.startswith("!"):
        raise ValueError("negative patterns unsupported")
    regex = re.escape(pattern).replace(r"\*\*", ".*").replace(r"\*", "[^/]*")
    return re.fullmatch(regex, path.as_posix()) is not None

def main():
    for path in sorted(ROOT.glob("*.lean")):
        bad = [p for p in closure(path) if p.as_posix().startswith("PrimeComplete/Track1/")]
        if bad:
            raise ValueError(f"conditional dependency: {path}: {bad}")
    for block, workflow in [(35,"threshold-distributed.yml"),(39,"threshold-distributed39.yml")]:
        deps = closure(ROOT/f"Block{block}Assembly.lean")
        for event in ["push","pull_request"]:
            pats = patterns(Path(".github/workflows")/workflow,event)
            missing = sorted(p for p in deps if not any(matches(p,pat) for pat in pats))
            if missing:
                raise ValueError(f"{workflow} {event} missing: {missing}")
        print(f"PASS block {block}: {len(deps)} local dependencies covered")
    print("PASS unconditional certificate layering")

if __name__ == "__main__":
    main()
