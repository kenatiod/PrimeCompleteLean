# Mac reproduction of the lightweight exclusion

Ken Clements reported a fresh checkout of [f959799](https://github.com/kenatiod/PrimeCompleteLean/tree/r13-light-benchmark-v1) on a MacBookPro18,1, 16 GiB, macOS 27.2.1 (26B131). The tag pins the exact benchmark code. The values below are transcribed from the posted profile. No raw Mac bundle or independently computed Mac digest is claimed.

| Phase | Seconds |
|---|---:|
| Toolchain | 1.513 |
| 61 project builds | 1264.441 |
| 11 selected Lean kernel replays | 248.672 |
| Audit log generation | 8.107 |
| Sum of recorded rows | 1522.733 |

All 74 exit values were zero. Hybrid45 recorded the highest peak RSS at 7560.9 MiB. Hybrid51 took 79.943 s to build and 84.470 s to replay. SmallBounds took 27.811 and 23.522 s. Ken observed no CPU or memory strain. The posted audit excerpt showed only the three standard axioms for Light.above13. The earlier [GitHub run](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/51019316717) audited all 40 declarations.

These figures exclude installation, cache retrieval and preliminary Python checks. They measure conditional exclusion above 13, with 11 replays. They do not measure the new 61 replays, catalogue or factorial assembly. The prior partially cached hybrid benchmark on this laptop recorded 8640.418 s across its timed phases.
