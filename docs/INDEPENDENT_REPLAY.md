# Independent kernel replay pilot

This experimental workflow retains Lean v4.33.0-rc1 and the existing Mathlib pin.
It uses the bundled leanchecker for module replay (same kernel, independent of
elaboration), lean4export at af5aa64bb914c3c2c781f378088dbd38acf4f804
(the matching v4.33.0-rc1 tag), and nanoda_lib at
7aa17cf6d5aca6a298db935f5a317076db2d1e25 (Rust external kernel).
Cargo dependencies are locked. The runner Rust version is recorded.

The three pilots target the actual OEIS equivalence, the four fixture rows
through order two, and the first production sieve chunk (10,000 starts).
The Pell fixture does not test large production operands; that is a later
scaling test. The bundled checker replays the named module against its
imports, not the complete dependency closure from a fresh environment.
Nanoda receives targeted transitive exports and permits only propext,
Classical.choice and Quot.sound, with strict rejection of other axioms.
The workflow records proof export hashes, selected declaration printouts,
configurations, timing and peak memory, and exit status.

Pilot success is not production replay or independent statement comparison.
Those remain separate milestones. No toolchain upgrade is required for
this initial compatibility experiment. Do not weaken the axiom policy
to make a failing export pass.
