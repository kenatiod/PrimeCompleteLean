@echo off
setlocal
rem Download the pinned verification driver and check its Git blob identity.
py -3 -c "import sys; sys.exit(sys.version_info < (3,9))" >nul 2>&1
if not errorlevel 1 goto use_py
python -c "import sys; sys.exit(sys.version_info < (3,9))" >nul 2>&1
if not errorlevel 1 goto use_python
echo Python 3.9 or newer is required: https://www.python.org/downloads/
set "RC=1"
goto done
:use_py
py -3 -c "import hashlib,sys,urllib.request; u='https://raw.githubusercontent.com/kenatiod/PrimeCompleteLean/5cfed6ead1f21897cf426619594f50d1312536ff/reproduce/verify_A141399.py'; d=urllib.request.urlopen(u,timeout=60).read(); h=hashlib.sha1(b'blob '+str(len(d)).encode()+bytes([0])+d).hexdigest(); sys.exit('Driver integrity check failed') if h!='32df04d879be722b2598bd288453a1592c8eab1a' else None; sys.argv[0]='verify_A141399.py'; exec(compile(d,u,'exec'),{'__name__':'__main__','__file__':u})" %*
set "RC=%ERRORLEVEL%"
goto done
:use_python
python -c "import hashlib,sys,urllib.request; u='https://raw.githubusercontent.com/kenatiod/PrimeCompleteLean/5cfed6ead1f21897cf426619594f50d1312536ff/reproduce/verify_A141399.py'; d=urllib.request.urlopen(u,timeout=60).read(); h=hashlib.sha1(b'blob '+str(len(d)).encode()+bytes([0])+d).hexdigest(); sys.exit('Driver integrity check failed') if h!='32df04d879be722b2598bd288453a1592c8eab1a' else None; sys.argv[0]='verify_A141399.py'; exec(compile(d,u,'exec'),{'__name__':'__main__','__file__':u})" %*
set "RC=%ERRORLEVEL%"
:done
if "%~1"=="" pause
exit /b %RC%
