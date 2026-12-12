# Production replay scale pilot

Following the successful symbolic, fixture Pell and first sieve chunk pilot,
this workflow regenerates the exact production sources and matches the published
343-file manifest digest before selecting order-13 chunks. It checks the first,
last and largest-by-source-byte-count chunks (deduplicated), compiling them and
replaying each with leanchecker and nanoda under the unchanged three-axiom policy.
Source size is a heuristic, not a guarantee of worst-case computation.
This is not complete production replay or independent theorem statement comparison.
The same pinned tool revisions and resource logging are used as in PR #30.
