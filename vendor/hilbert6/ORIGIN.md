# Hilbert6 source

This directory contains `Hilbert6.Spectral.Unbounded.Composition` and its 17 transitive Hilbert6 imports from [Hilbert6 commit `833d80ea0ab6792a5b1ee1b013310f45c1c27d1e`](https://github.com/hilbert6/hilbert6/tree/833d80ea0ab6792a5b1ee1b013310f45c1c27d1e). The slice supplies the spectral theorem for unbounded self-adjoint operators on complex Hilbert spaces and the measurable functional calculus used to identify insertion moments. The upstream copyright notices and [Apache 2.0 license](LICENSE) are included.

## Compatibility change

* The 18 files use Lean's module system. Each now declares `module`, publicly imports its dependencies, and uses an exposed public section for the upstream API.
* `Spectral/Spectrum.lean` supplies the explicit scalar field to `spectrum.isCompact` and `_root_.isOpen_resolventSet`.
* `Spectral/Unbounded/Normal.lean` imports the mathlib continuous functional calculus commutation lemmas directly and uses `spectralRadius_le_eNorm` with the explicit scalar field.
* `Spectral/Unbounded/Cayley.lean` supplies the explicit scalar field to `spectrum.isClosed`.
* `Spectral/Unbounded/Integral.lean` fills the two proof fields of `pmapIntegral` through tactic blocks so the supporting lemmas stay private.
