# Full independent certificate replay

This stage extends the successful order-13 and sieve pilots to every generated
certificate chunk: 260 Pell and 64 sieve chunks. Twelve deterministic disjoint
partitions of 27 chunks each regenerate the pinned production source trees and
match the previously published manifest digest. At most eight jobs run in
parallel. Each chunk is built, replayed with bundled leanchecker, and its
rangeBounds (Pell) or exactRange (sieve) theorem and transitive dependencies
are exported and independently checked by nanoda under the strict three-axiom
policy. Successful export bytes are hashed then discarded to limit artifact
storage; the pinned inputs and commands permit regeneration. Logs, configs,
hashes, declaration counts, and timing/memory records are retained. Failed
exports remain in evidence when artifact upload is possible.

A final job requires all partitions to succeed and checks exact coverage against
the pinned manifest, without overlap. This stage does not independently replay
the order assembly, full catalogue assembly, or headline theorem dependency
closures, nor does it independently compare theorem statements. Those are
subsequent milestones. No mathematical sources are changed.
