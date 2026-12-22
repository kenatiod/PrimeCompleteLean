# Lightweight verification of the conditional R13 exclusion

The target is `PrimeComplete.Mitm.Light.above13` in [LightAbove13.lean](../../PrimeComplete/Mitm/LightAbove13.lean).

```lean
theorem above13 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    ∀ r : ℕ, 13 < r → OrderExcluded r
```

This verifies the exclusion above order 13 **conditional on the stated effective tail estimate**. It does not prove that estimate or rerun the separate order 1–13 catalogue, the factorial applications or the archived certificate builds.

## Mac and Linux

Use Git, Python 3.9 or later and Lean via elan. Run in a fresh directory. The pinned toolchain and Mathlib cache can require substantial disk space. The final command includes its own build targets. A bare `lake build` would select the much larger default library.

```bash
git clone --depth 2 --branch research/r13-lightweight https://github.com/kenatiod/PrimeCompleteLean.git PrimeCompleteLean-Light
cd PrimeCompleteLean-Light
git switch --detach f9597991a8bdbc7b36aa0edefb585c72bf488142
lake exe cache get
python3 research/mitm/replay-light.py
```

On macOS you can prefix the last command with `caffeinate -i`. Keep the laptop open and connected to power. If interrupted, rerun the final command. Lake checks its existing build cache. Kernel replays run again and the launcher rewrites logs, so save the first evidence directory before repeating a benchmark.

## What gets checked

* [R13Bounds](../../PrimeComplete/Track1/R13Bounds.lean) factors out the original argument with all nine block inequalities explicit. The ordinary R13 core supplies the original five earlier certificates and keeps its four-argument interface after the tail hypothesis. The light assembly supplies all nine. The exact order 14–19 witnesses and analytic argument from order 59 are retained.
* [SmallBounds](../../PrimeComplete/Mitm/SmallBounds.lean) uses [Scan](../../PrimeComplete/Mitm/Scan.lean) and kernel reduction. For each selected prime the two weights encode the residues for the alternatives dividing the start or its successor. The proof checks membership in the prime prefix, modular identities, coverage and absence of positive differences up to the threshold, including a wraparound bound.
* [small.py](small.py) regenerates the Lean input and checks the minima with a separate enumeration over two interleaved subproducts. The minima in the table are computational cross-checks. Lean proves only the required strict lower bounds. The selected sets consist of every prime between the listed endpoints.

| Order | Exponent k in 2^k | Selected primes | Left + right entries | Minimum for selected primes |
|---:|---:|---|---:|---:|
|20|65|5–71|512 + 512|134898439020151910740|
|22|73|13–79|256 + 512|28222179866968935621657|
|24|86|5–89|2048 + 2048|1102544991872508525185075230|
|27|91|19–103|1024 + 1024|52108548418725476336205573961|
|30|111|19–113|2048 + 4096|22065117373233672640248362922450373|

* The unchanged Hybrid modules cover orders 35, 39, 45 and 51. Their thresholds have exponents 125, 142, 162 and 183. Monotonicity extends the nine bounds across orders 20–58.
* The launcher checks project source imports for legacy block modules and builds project targets serially in dependency order. Lean's own `leanchecker` replays the MITM modules, shared R13 bounds and the cut and witness modules. Other prerequisites are built or cached. No third-party kernel replay is claimed.
* The final audit should read `Audited 40/40 declarations; 0 use approved native computation.` The policy allows only the standard axioms. The Python checks supply no proof axioms.

## Evidence

Find the saved revision, toolchain, logs, import order, timings and audit under `.lake/light-evidence`. After a successful exit, check the files on macOS with

```bash
(cd .lake/light-evidence && shasum -a 256 -c SHA256SUMS)
```

The profile records wall time and the OS-reported peak RSS for each timed invocation via wait4. This is not a measurement of total system memory, concurrent RSS or swap. Peak reporting for child processes varies by OS. Cache retrieval is outside the timer. A clean CI build starts without local project oleans.

## GitHub baseline

[Run 51019316717](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/51019316717) on Ubuntu 24.04 verified [f959799](https://github.com/kenatiod/PrimeCompleteLean/commit/f9597991a8bdbc7b36aa0edefb585c72bf488142). The timed portion took 911.67 s. All 61 project builds and 11 selected replays succeeded. The 40-declaration audit passed with zero native allowances. No legacy block modules were built. This is the lightweight path only. The old assembly wrapper has not been rebuilt in this run.

The five new bounds together took 32.756 s to build and 27.626 s to replay. The peak was 11,814 MiB on Hybrid51, above the 8 GiB goal. For a first Mac trial use an otherwise idle machine, preferably 24 or 32 GiB. Do not assume this Linux benchmark predicts a Mac runtime. The [workflow artifact](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/51019316717/artifacts/17531691640) is subject to GitHub retention. Its uploaded ZIP digest was `b4908e999190274d3d7d67091c37d88f0032dd6ab14ebc12275ad42bd472a62d`.

| Phase | Module | Seconds | Peak MiB | Exit |
|---|---|---:|---:|---:|
|version|toolchain|0.747|825.3|0|
|build|PrimeComplete.External.Stormer|4.6|1286.2|0|
|build|PrimeComplete.Definitions|2.838|2429.8|0|
|build|PrimeComplete.StormerBridge|2.839|2428.0|0|
|build|PrimeComplete.ExponentCodes|2.851|2427.4|0|
|build|PrimeComplete.WallConjecture|2.861|2426.8|0|
|build|PrimeComplete.Core.PrimeComplete|8.807|7023.4|0|
|build|PrimeComplete.Core.Brocard|9.417|7048.1|0|
|build|PrimeComplete.Brocard|8.317|7002.7|0|
|build|PrimeComplete.Track0.Support|9.268|7065.4|0|
|build|PrimeComplete.Spine|8.888|7042.4|0|
|build|PrimeComplete.A118478Certificate.Foundations|9.067|7047.3|0|
|build|PrimeComplete.A118478Certificate.ThresholdTree|9.066|7057.7|0|
|build|PrimeComplete.A118478Certificate.ThresholdCutCore|8.872|7050.0|0|
|build|PrimeComplete.A118478Certificate.ThresholdWitness|14.47|7631.2|0|
|build|PrimeComplete.A118478Certificate.ThresholdWitnessList|9.012|7029.9|0|
|build|PrimeComplete.A118478Certificate.R13Order14|9.316|7145.1|0|
|build|PrimeComplete.A118478Certificate.R13Order15|8.985|7110.2|0|
|build|PrimeComplete.A118478Certificate.R13Order16|12.828|7502.6|0|
|build|PrimeComplete.A118478Certificate.R13Order17|11.298|7347.4|0|
|build|PrimeComplete.Track1.X1Z|9.738|7081.6|0|
|build|PrimeComplete.Track1.EventualWall|9.583|7053.1|0|
|build|PrimeComplete.FullSupportCodes|8.713|7039.3|0|
|build|PrimeComplete.PellCertificate|9.614|7130.8|0|
|build|PrimeComplete.Track0.KernelSieve|9.674|7159.8|0|
|build|PrimeComplete.Track0.KernelSieveCatalogue|8.667|7041.7|0|
|build|PrimeComplete.OEIS.A141399Basic|8.675|7022.6|0|
|build|PrimeComplete.OEIS.A141399Assembly|8.95|7049.4|0|
|build|PrimeComplete.Track1.EffectiveX1Z|8.959|7052.4|0|
|build|PrimeComplete.Track1.MonotoneTail|9.58|7073.3|0|
|build|PrimeComplete.Track1.DirectExclusion|9.03|7054.8|0|
|build|PrimeComplete.Track1.BlockCover|8.641|7041.5|0|
|build|PrimeComplete.Track1.ExactThreshold|21.672|8136.6|0|
|build|PrimeComplete.Track1.R17Bridge|9.258|7120.5|0|
|build|PrimeComplete.Track1.R13Bridge|9.347|7085.2|0|
|build|PrimeComplete.Track1.ChebyshevPrimeTable|8.558|7036.2|0|
|build|PrimeComplete.Track1.ChebyshevPrimeTablePilot|8.831|7152.5|0|
|build|PrimeComplete.Track1.ChebyshevTable00|9.531|7305.9|0|
|build|PrimeComplete.Track1.ChebyshevTable01|8.977|7114.2|0|
|build|PrimeComplete.Track1.ChebyshevTable02|8.957|7121.9|0|
|build|PrimeComplete.Track1.ChebyshevTable03|9.198|7243.2|0|
|build|PrimeComplete.Track1.ChebyshevTable04|9.207|7264.4|0|
|build|PrimeComplete.Track1.ChebyshevTable05|9.907|7453.0|0|
|build|PrimeComplete.Track1.ChebyshevTable06|9.492|7337.4|0|
|build|PrimeComplete.Track1.ChebyshevTable07|10.512|7458.3|0|
|build|PrimeComplete.Track1.ChebyshevTable08|10.753|7485.8|0|
|build|PrimeComplete.Track1.ChebyshevTable09|10.113|7361.1|0|
|build|PrimeComplete.Track1.ChebyshevTable10|10.781|7492.3|0|
|build|PrimeComplete.Track1.ChebyshevTable11|9.49|7317.5|0|
|build|PrimeComplete.Track1.ChebyshevEndpoints|8.999|7152.8|0|
|build|PrimeComplete.Track1.ChebyshevIntervals|9.734|7053.8|0|
|build|PrimeComplete.Track1.R17Tail3907|8.95|7059.6|0|
|build|PrimeComplete.Track1.R17AnalyticRegion|8.547|7033.8|0|
|build|PrimeComplete.Track1.R13Bounds|8.833|7051.9|0|
|build|PrimeComplete.Mitm.Scan|9.026|7048.5|0|
|build|PrimeComplete.Mitm.SmallBounds|32.756|8536.3|0|
|build|PrimeComplete.Mitm.Hybrid|9.351|7052.6|0|
|build|PrimeComplete.Mitm.Hybrid35|16.19|7755.3|0|
|build|PrimeComplete.Mitm.Hybrid39|23.032|8606.2|0|
|build|PrimeComplete.Mitm.Hybrid45|36.307|10288.9|0|
|build|PrimeComplete.Mitm.Hybrid51|77.682|11814.0|0|
|build|PrimeComplete.Mitm.LightAbove13|8.291|7019.7|0|
|replay|PrimeComplete.A118478Certificate.ThresholdCutCore|8.091|6563.7|0|
|replay|PrimeComplete.A118478Certificate.ThresholdWitness|12.406|6984.7|0|
|replay|PrimeComplete.Track1.R13Bounds|7.999|6572.0|0|
|replay|PrimeComplete.Mitm.Scan|7.909|6563.4|0|
|replay|PrimeComplete.Mitm.SmallBounds|27.626|8045.2|0|
|replay|PrimeComplete.Mitm.Hybrid|7.884|6563.9|0|
|replay|PrimeComplete.Mitm.Hybrid35|13.124|7270.8|0|
|replay|PrimeComplete.Mitm.Hybrid39|18.654|8125.3|0|
|replay|PrimeComplete.Mitm.Hybrid45|28.872|9809.9|0|
|replay|PrimeComplete.Mitm.Hybrid51|70.35|11355.9|0|
|replay|PrimeComplete.Mitm.LightAbove13|7.995|6573.9|0|
|audit|Light|4.218|6999.9|0|
