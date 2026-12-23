# Critical coupling and specific heat in the 3D Ising model

[Two-page note](CubicCriticalHeat.pdf) · [Lean file index](files.csv) · [Verification](verification/README.md) · [Credits](vendor/README.md)

For the uniform nearest-neighbor ferromagnet on the simple cubic lattice, [Lean proves](src/Gain/Onset.lean) two absolutely convergent series for the critical coupling $K_c$. One uses adjacent zero-field pressure sums. The other uses a positive field increment. Both start at $x_0=9/16$ and satisfy

```math
K_c=\frac9{16}+\sum_{j=0}^{\infty}(x_{j+1}-x_j),
\qquad |K_c-x_j|\leq\frac{7}{16\cdot 2^j}.
```

For every $K\geq0$, the [Lee–Yang edge theorem](src/Edge/Result.lean#L336) also proves that the minimum of $(1-\operatorname{Re}z)/2$ over the finite torus zeros converges as the side length tends to infinity.

## What Lean proves about critical heat

- [Thermal rates](src/CubicThermal.lean) give $\eta>0$, $1+\eta\leq Y\leq 2-\eta$ and $\beta=(1+\eta)/(2Y)$ for the logarithmic magnetization exponent.
- [Spatial energy fluctuations](src/SpatialHeat.lean) are summable exactly when $\sum_{n\geq0}8^n d_{2^n}^2$ converges. Here $d_r$ is the central bond gain under a plus shell, with $d_1=1$.
- [Divergence](src/Bulk/BulkHeat.lean) of the covariance sum forces the symmetric second difference quotient of the limiting pressure to tend to $+\infty$.

**The critical heat remains open.** The rate test gives convergence for $Y<3/2$ and divergence for $Y>3/2$. At equality, the [logarithmic comparisons](src/MarginalHeat.lean) and [finite-window test](src/HardyHeat.lean) require further estimates on the physical sequence.

## Check the coupling and edge proofs

From this directory on Linux with Lean and Mathlib 4.37.1, run

```bash
lake exe cache get
lake build Gain Edge
```

The [verification guide](verification/README.md) covers the full heat proof and its proof data. The [appendix](appendix/README.md) contains sources from separate verification environments.
