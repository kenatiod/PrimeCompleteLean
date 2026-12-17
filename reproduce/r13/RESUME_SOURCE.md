# Continue the interrupted local R13 source verification

This is a separate recovery launcher for the December 17 Order09
leanchecker failure. It does not modify the release or its proof
sources. The single-worker retry of the unchanged Order09 certificate
succeeded. Leanchecker also matches submodules of its argument, so
the original assembled-order command had several replay tasks active.

From the original tagged checkout, preserve `.lake` and both the
original report and the standalone retry log. Do not change the
checkout to the recovery branch: copy only the new launcher.

```sh
cd ~/R13-local-verification/PrimeCompleteLean
git fetch origin research/r13-local-resume
git show origin/research/r13-local-resume:reproduce/r13/resume_source_r13.py > reproduce/r13/resume_source_r13.py
export LEAN_NUM_THREADS=1
python3 reproduce/r13/resume_source_r13.py \
  --lc-solver ../LC_Solver-R13 \
  --legacy-report ../R13-source-report \
  --report ../R13-source-resumed-report
```

Use the actual LC_Solver checkout path if it differs from the guide.
The old report must have the failed source-mode summary and end at the
Order09 parent replay. The recovery launcher checks source and LC_Solver
pins, Lean/Lake version logs, Mathlib pin, generated source-manifest
contents, and the precise legacy log prefix. It preserves the old
failure log in the new report. It runs the Order09 replay again (to
record an explicit successful checkpoint), then continues orders
10–13 and every remaining source-mode phase of the original driver.

If a subsequent interruption occurs, repeat the exact command with
`--resume` appended. This verifies and reuses successful checkpoints
and preserves incomplete outputs rather than overwriting them. Newly
executed replay steps default to one worker; `--replay-workers N`
changes only scheduling. The checkpointer records successful commands,
log hashes and associated module olean-part hashes and audit outputs.
The final verification again checks the generated-source manifest.
Keep the same local checkout and report paths. Do not discard .lake,
edit proof files, run lake update, or change the dependency versions
between continuation attempts.

## Provenance limits

The original v1 driver did not record per-command exit statuses or
per-command olean hashes. The old successful prefix is inferred from
its sequential check=True control flow, the observed failure boundary,
the exact report log prefix and source-manifest check. The hashes
recorded for imported legacy build artifacts are taken at adoption,
not retroactively at their original replay. This is explicitly
documented in the resumed summary and checkpoint origins. This is a
continuation of the same local verification, not an independently
fresh uninterrupted run. The older failed report remains intact.
New checkpoints are written only after actual zero-exit commands.

The recovery logic has a synthetic interruption/resumption and log
tampering test; it has not itself completed a real production R13 run.
It is scoped to this source-mode legacy interruption, not archival
CRT assembly, and leaves the original release driver available.
