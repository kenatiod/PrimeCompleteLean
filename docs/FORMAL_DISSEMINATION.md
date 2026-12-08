# Reusable prime-completeness and conditional Erdős #398

The core API and both exact conditional Brocard implications passed all
post-merge workflows at [9a1bcbf](https://github.com/kenatiod/PrimeCompleteLean/commit/9a1bcbf6c2060ffcc5032c125fad9747286cf1f3)
([CI](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48149333570)).

## Mathematical interface

The new `PrimeComplete.IsPrimeComplete` expresses a nonempty initial
segment of prime support. The cutoff is not required to be prime.
This agrees with the previously verified Track 0 and Track 1 predicates.
The number 1 is excluded, matching the project's OEIS convention
(A055932 includes 1 as an extra term); 0 is excluded as well.

The new Mathlib-only core is deliberately independent of the vendored
Størmer source, Pell certificate generators, Wall conjecture and catalogue
verification. Existing imports and declaration names remain available.

The main proposed external results are
`PrimeComplete.OEIS.erdos_398_of_A141399_greatest` and
`PrimeComplete.OEIS.erdos_398_of_A141399_exact`.
The former uses the weaker hypothesis that 633555 is the greatest
term; the latter assumes exact equality with the 28 known terms.
Neither proves closure of A141399 or unconditionally resolves Erdős #398.
The finite arithmetic proof uses ordinary Lean tactics, not native_decide.

## Finiteness implications

The additional proposed declarations (pending CI) separate finiteness from
exact classification. `brocard_finite_of_A141399_finite` uses only the
Mathlib-only core. An index below 4 is in a finite initial interval; every
other solution gives a positive prime-complete pair start k and satisfies
n <= n! = 4*k*(k+1). Thus a finite union of finite intervals covers all
solution indices. The three corollaries in A141399Finiteness apply this
result to an eventual Wall, x1z and xyz, respectively. No terminal value,
production certificates, or unconditional finiteness assertion is needed.

## Dissemination roadmap

1. Compile and audit the core, explicit implications, and compatibility bridges.
   Run the existing production certificate regression because the Brocard and
   OEIS imports have been reorganized.
2. Prepare an isolated, supported-toolchain Palomar package with separate
   Challenge and Solution modules, independently checked Comparator results,
   metadata and explicit AI provenance. The current project's old release
   candidate toolchain and non-module files do not meet current Palomar
   requirements as-is. Preserve the verified production pins.
3. Prepare a Formal Conjectures contribution for Erdős #398, keeping the
   problem open and referencing the conditional result with its explicit
   hypothesis. Verify the current attribute syntax and contribution rules.
4. Prepare a Tau Ceti roadmap for reusable prime-complete integers,
   primorial order, prime-support equivalences and applications; provide
   suggested interfaces and existing verified source references.
5. Seek LeanExplore indexing and, after feedback, discuss an upstream
   Mathlib-quality API.

No external submission or acceptance is claimed. See
[Palomar instructions](https://palomar-registry.org/how-to-submit),
[Formal Conjectures proof guidelines](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md),
and [Tau Ceti roadmap guidelines](https://taucetiproject.org/contribute/write-roadmap.html).
