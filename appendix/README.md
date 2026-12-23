# Additional Lean sources

These 43 files were checked in separate Lean 4.37.1 environments. They are provided for reading and do not enter the main Lake build.

- The 42 files in [source](source/) extend the direct derivation. [EnergyInput](source/EnergyInput.lean) gives the spatial estimates that enter the main project through `HeatArchive`. The direct derivation also uses its own `IsingPort.Native` and `Plus.Base`, the common sources and the upstream proof libraries. Those separate dependencies are outside this appendix.
- [Beta.Lattice](lattice/Beta/Lattice.lean) uses the earlier `CubicArchive.Lattice` proof data. Its copied declarations overlap with the later Power proof, so the original verification used a separate import root. That earlier archive is outside this package.

The [file index](../files.csv) records the paths and SHA-256 hashes. The [verification excerpts](../verification/excerpts.txt) identify the original source and lattice replays. The direct-source results retain their own hypotheses. Their inclusion here makes no additional assertion about the physical model.
