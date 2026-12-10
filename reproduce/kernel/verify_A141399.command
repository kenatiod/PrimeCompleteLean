#!/bin/bash
# Downloads the pinned verification driver and checks its Git blob identity.
set -eu
if ! command -v python3 >/dev/null 2>&1 || ! python3 -c 'import sys; sys.exit(sys.version_info < (3,9))'; then
  echo 'Python 3.9 or newer is required: https://www.python.org/downloads/' >&2
  exit 1
fi
exec python3 -c "import hashlib,sys,urllib.request; u='https://raw.githubusercontent.com/kenatiod/PrimeCompleteLean/b525d1b66cb148c2a9c5c0d8b706b077c46a7264/reproduce/kernel/verify_A141399.py'; d=urllib.request.urlopen(u,timeout=60).read(); h=hashlib.sha1(b'blob '+str(len(d)).encode()+bytes([0])+d).hexdigest(); sys.exit('Driver integrity check failed') if h!='06fb80e851d11cf821a29e2c2eeff49e9d43e3a1' else None; sys.argv[0]='verify_A141399.py'; exec(compile(d,u,'exec'),{'__name__':'__main__','__file__':u})" "$@"
