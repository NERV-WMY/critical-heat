# Reproducing the Lean results

The project uses the Linux x86-64 release of **Lean 4.37.1** at `6be762c4573d467cf3159beda61a8e74cc269a36` and **Mathlib 4.37.1** at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Work in the directory containing this project's [lakefile](../lakefile.toml). It has its own toolchain and manifest.

## Coupling and spectral estimates

With the pinned toolchain and Mathlib cache available, run

```bash
sha256sum -c --quiet SHA256SUMS
lake exe cache get
lake build Gain Edge
```

The [two coupling series](../src/Gain/Onset.lean#L105) use [finite tests](../src/Gain/Scales.lean). For every fixed $K\geq0$, the [Lee–Yang edge theorem](../src/Edge/Result.lean#L336) gives convergence of the minimum of $(1-\mathrm{Re}(z))/2$ over the zeros of the periodic torus as its side length tends to infinity. The [finite error theorem](../src/Edge/Result.lean#L327) gives an enclosure under an explicit Chebyshev test.

A separate [moment endpoint theorem](../src/Edge/Result.lean#L615) requires a common $W\geq1$ satisfying `Control` for every row and strictly positive limits of all fixed positive moments. It gives a log-moment error bound of $(\log(64W)+3\log k)/k$. Applying it to a physical endpoint still requires these hypotheses.

## Heat and integrated results

Use Bash, GNU coreutils, xz and the Lean compiler tools on Linux. Allow several GiB of scratch space beyond Mathlib. Download `power.ndjson.xz`, `ratio.ndjson.xz`, `patch.ndjson.xz` and `spectrum.ndjson.xz` from the [beta-v1 release](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1) into one directory. This package contains the fifth input, [heat.ndjson.xz](../proof/heat.ndjson.xz).

```bash
bash proof/restore /absolute/path/to/beta-v1-assets
lake build IsingSuite
lake env leanchecker --fresh IsingSuite
```

[The receiver](../proof/restore) checks the compressed and expanded SHA-256 digests of each input. It compiles the reader and interfaces locally, reconstructs missing modules with the Lean kernel and checks the resulting files against the recorded digests. The [digest columns](../proof/inputs.sha256) give the input name, compressed text, expanded text and checked module. A clean checkout has no precompiled proof modules. The final command replays the [integrated imports](../src/IsingSuite.lean) from a fresh environment.

| Question | Lean entry point |
| --- | --- |
| How are the exponents related? | [`physical_rates`](../src/CubicThermal.lean#L131) and [`sharp_rates`](../src/CubicThermal.lean#L271) |
| Which series controls spatial summability? | [`term_gain`](../src/ReadBonds.lean#L21) and [`spatial_heat`](../src/SpatialHeat.lean#L107) |
| How does divergence reach pressure? | [`spatial_to_pressure`](../src/Bulk/BulkHeat.lean#L32) |
| What could decide the equality case? | [`decision`](../src/MarginalHeat.lean#L207), [`finite_window`](../src/HardyHeat.lean#L223) and [`frequent_windows`](../src/HardyHeat.lean#L227) |

The spatial comparisons use the fixed-tuple [free-box limits](../src/Beta/Input.lean), a critical state and the real-number identification used to read the imported quantities. The physical series has positive terms. Its convergence remains open.

## Verification record

The [23 December package check](package.txt) matched every file in `src` to the original replayed tree. It used the pinned Mathlib cache and the four previously checked beta-v1 modules after verifying the proof data and object hashes. The receiver reconstructed all 95 heat declarations from the supplied text. The resulting module matched the earlier kernel output byte for byte. Both Lake builds passed, and Lean reported the permitted foundations for the twelve selected theorems. The fresh kernel replays are recorded separately below.

The [excerpts](excerpts.txt) are from the original 22 December 2026 checks. All six profiles passed before the addition of `HardyHeat`. Both native import roots passed fresh replay again after that addition. The native inventory allowed only `propext`, `Classical.choice` and `Quot.sound`. All fourteen reports from `HardyHeat` use those three foundations. The [appendix](../appendix/README.md) is outside `IsingSuite`.

The [index](../files.csv) lists the 78 project sources without a matching path, normalized file text or recorded original in the five main branches and [derivation archive](https://github.com/NERV-WMY/ising-cubic-critical-lean/releases/tag/beta-v1) compared on 23 December 2026. The [comparison references](references.csv) fix the versions. This is a file comparison. Some entries only collect imports. The main project also includes necessary earlier modules, compiler adaptations, the generated import root and proof-reading tools. See the [credits](../vendor/README.md).
