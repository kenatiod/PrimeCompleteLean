# Pell Comparator pilot

These four trial statements test the proof interface. They are provisional
and do not define the full Palomar submission. Only Challenge uses proof
holes. Solution imports the complete generated development.

* The primitive prime is specified directly by divisibility and minimal index.
* The signature example uses D = 8254436190.
* The baseline example uses D = 5898837945 and requires no smoothness.
* The assignment example uses D = 596569144171, with 16 possible assignments
  and four fixed-support witnesses. The 164 assignments span 18 branches.

The pilot reuses the toolchain, Mathlib lockfile and Comparator wrapper
from Ken Clements' PrimeCompletePalomar Brocard project. Run on Linux with
elan, Git, Python 3.10 or later and bubblewrap from the repository root.

```sh
bash pilot/stage.sh standalone
cd standalone
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The staging script requires a new directory. A successful Lean build alone
does not establish a Comparator result. Inspect the final command and both
external kernel checks separately. None of these steps submits a package.
