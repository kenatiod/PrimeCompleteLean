#!/usr/bin/env python3
"""Create or verify deterministic SHA-256 manifests of generated Lean sources.

Paths are repository-relative POSIX paths. Hashes cover exact bytes; generators
write UTF-8 with LF explicitly so independently generated sources agree across OSes.
"""
import argparse
import hashlib
from pathlib import Path


def snapshot(repo, roots):
    repo = Path(repo).resolve()
    files = {}
    for root in roots:
        path = repo / root
        if path.resolve() != path or not path.is_dir():
            raise ValueError(f"missing or symlinked source root: {root}")
        count = 0
        for f in path.rglob("*"):
            if f.is_symlink():
                raise ValueError(f"symlink in source tree: {f}")
            if f.is_file() and (f.suffix == ".lean" or f.name == "axiom_policy.json"):
                name = f.relative_to(repo).as_posix()
                if name in files:
                    raise ValueError(f"duplicate path: {name}")
                if "\n" in name or "\r" in name or "\\" in name:
                    raise ValueError(f"unsupported path: {name!r}")
                h = hashlib.sha256()
                with f.open("rb") as stream:
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        h.update(block)
                files[name] = h.hexdigest()
                count += 1
        if not count or not (path / "All.lean").is_file() or not (path / "Audit.lean").is_file() or not (path / "axiom_policy.json").is_file():
            raise ValueError(f"incomplete generated source root: {root}")
    return "".join(f"{files[name]}  {name}\n" for name in sorted(files)).encode("utf-8")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("write", "check"))
    p.add_argument("manifest", type=Path)
    p.add_argument("roots", nargs="+", type=Path)
    p.add_argument("--repo", type=Path, default=Path("."))
    a = p.parse_args()
    data = snapshot(a.repo, a.roots)
    if a.mode == "write":
        # Never silently overwrite the reference manifest.
        with a.manifest.open("xb") as f:
            f.write(data)
    elif a.manifest.read_bytes() != data:
        raise SystemExit("SHA-256 manifest mismatch: changed, missing, or extra source/policy file")
    print(f"{a.mode}: {len(data.splitlines())} files; manifest SHA-256 {hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
