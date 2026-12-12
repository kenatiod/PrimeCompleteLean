# A118478 certification sub-project

The original solver (Claude), independent fixed-point verifier (ChatGPT),
and execution through order 66 (Ken Clements) agree computationally.
This is not yet a kernel certificate of those values.

## Milestones

1. Mathematical foundations: admissibility, CRT subset completeness
   conditional on checked weights, exact/lower-bound exclusion interface,
   summed rounding error, and circular filter completeness over integers.
2. Connect checked CRT weights to the actual prime list, fixed-point
   floor calculations, and exact reconstruction; certify small pilots.
3. Verify split coverage, Gray enumeration or a simpler enumeration,
   sorting with multiplicities, and circular interval search. Prove
   no candidate can be silently dropped, including duplicate keys.
4. Design scalable certificates, partitioning and replay. Benchmark
   kernel resource requirements before committing to orders 54–66.
5. Integrate verified lower bounds with Track 1 and publish an auditable
   catalogue. Independent computational agreement is not kernel replay.

The arithmetic filter uses exact integers: for each selected weight e,
0 <= Q*e-P*a <= P. If E=k+P*t, 0<=k<=K and
Q*K<P*(U+1), then A-Q*t lies in [-r,U] when the summed error is at
most P*r. The proof allows Q=2^64 but does not rely on machine-word
overflow. This is a necessary condition only. All surviving
allocations need exact reconstruction and an exclusion proof.

The first module deliberately leaves actual weight generation, floor
checks, conversion from natural congruences to integer lifts,
and exhaustive executable coverage for subsequent milestones.
No claim of certification through order 66 is made.
Track 0 retains its composite-block meaning; this sub-project is
shared infrastructure for Track 1 and Track 2W.
