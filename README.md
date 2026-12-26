# Linear Lower Bound for Koldobsky's Discrete Slicing Problem (Lean 4)

A Lean 4 formalization by **Gemini Neon** of the Alexander–Henk–Zvavitch (2017) linear lower bound `KoldobskyDiscreteSlicing.koldobsky_discrete_slicing_lower_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean`).

## Main Result

With explicit constant $c = \frac{1}{2e} > 0$, for every dimension $n \ge 2$ the $n$-dimensional unit cross-polytope
$$B_1^n = \left\{x \in \mathbb{R}^n : \sum_{i=1}^n |x_i| \le 1\right\}$$
is compact, convex, and origin-symmetric, its integer lattice points $B_1^n \cap \mathbb{Z}^n$ span $\mathbb{R}^n$, and every central hyperplane $y^\perp$ ($y \neq 0$) satisfies
$$c n \operatorname{vol}_n(B_1^n)^{1/n} |B_1^n \cap y^\perp \cap \mathbb{Z}^n| \le |B_1^n \cap \mathbb{Z}^n|.$$

## Proof Overview

1. **Geometry of $B_1^n$**: Direct proofs of convexity (`crossPolytope_convex`), origin-symmetry (`crossPolytope_symm`), compactness via closedness inside the Euclidean unit closed ball (`crossPolytope_isCompact`), full-rank lattice span from the standard basis vectors (`crossPolytope_span_top`), and finiteness of $B_1^n \cap \mathbb{Z}^n \subseteq \{-1, 0, 1\}^n$ (`crossPolytope_inter_intLattice_finite`).
2. **Volume bound**: By induction on $n$ via `volume_preserving_piFinSuccAbove`, Tonelli's theorem (`Measure.prod_apply`), and `intervalIntegral`, we establish $\operatorname{vol}_n(B_1^n(r)) \le \frac{(2r)^n}{n!}$ and transfer to `EuclideanSpace ℝ (Fin n)` via `PiLp.volume_preserving_ofLp`.
3. **Exponential inequality**: Using $n^n / n! \le e^n$ (`Real.pow_div_factorial_le_exp`), we obtain $\frac{1}{2e} n \operatorname{vol}_n(B_1^n)^{1/n} \le 1$, which combines with $|B_1^n \cap y^\perp \cap \mathbb{Z}^n| \le |B_1^n \cap \mathbb{Z}^n|$ to close the theorem.

## Verification

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` completes in ~3.2s with 0 errors, 0 warnings in `Solution.lean`, and 0 `sorry`.
- **Axioms**: Strictly `[propext, Classical.choice, Quot.sound]`.
- **Definition & statement compatibility**: `set_option pp.all true` shows 0 diff between `Challenge` and `Solution` on `intLattice`, `centralHyperplane`, and `koldobsky_discrete_slicing_lower_bound`.

## Credits & License

- **Formalization**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`)
- **Problem Source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean`)
- **Mathematical References**:
  - M. Alexander, M. Henk, and A. Zvavitch, *A discrete version of Koldobsky's slicing inequality*, Israel J. Math. **222** (2017), no. 1, 261–278.
  - A. Koldobsky, *A $\sqrt{n}$ estimate for measures of hyperplane sections of convex bodies*, Adv. Math. **254** (2014), 33–40.
- **License**: Apache-2.0
