# M21 — `Coordinates.lean`, `Manifold/Bridge.lean`, `Final.lean`
Depends on: M15 (Setup), M19 (Main). Added after the reviews.

**Purpose.** The volume of Tau Ceti is chosen from an existence theorem and its definition contains proofs and private definitions, so it cannot be copied into a self-contained challenge file. `Coordinates.lean` has the definitions of the introduction of the paper
(p. 2102) with Mathlib only: `Δf = |g|^{-1/2}∑∂_i(|g|^{1/2}g^{ij}∂_jf)`, `dV = |g|^{1/2}dx`, and `E_L`. The final theorems are stated with them, for any measure `μ` with `IsVolume I μ`; such a measure exists and is unique. The proofs use Tau Ceti through this bridge.

1. `metricMatrix_eq`. For `x = φ_α^{-1}(y)`, `y` in the target, the coordinate vector `mfderiv φ_α^{-1} y (b_i)` is the vector `chartLocalFrame α i x` (the frame of the trivialization of `TM` at `α`): `chartLocalFrame_apply_of_mem_chart_source`, `chartLocalFrame_eq_symmL`, and the Mathlib lemma
that the derivative of the inverse chart is the inverse of the trivialization (`TangentBundle.symmL_trivializationAt`, `mfderivWithin … (extChartAt I α).symm (range I)`; `range I = univ` because `I.Boundaryless`). Then `chartGramMatrix_apply`.
2. `density_eq`: `chartVolumeDensity_def` and 1.
3. `laplacian_eq`. `laplaceBeltrami = divergence ∘ mgradient`. By `sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence` (`VolumeDensity/Divergence`) with `α = x`, `z = φ_x(x)`, `X = mgradient I f`: `∑_k ∂_k(ρX^k) = ρ·div X`. Near `z` (the target is open), `X^k = ∑_j g^{kj}∂_jF`, `F = f∘φ_x^{-1}`
(the same step as in `exists_laplaceBeltrami_chart`, M15.5 and M15.9; `mvfderiv_localFrame_trivializationAt_eq_fderivWithin` gives `∂_jF`), so the functions in `fderiv` agree in a neighbourhood of `z` (`Filter.EventuallyEq.fderiv_eq`). The derivative of the sum over `j` is the sum of the derivatives:
each term is differentiable at `z` (`g^{kj}`, `ρ`, `F` are smooth on the target). `ρ > 0` (`chartVolumeDensity_pos`), so one can divide.
4. `eigenspaces_eq`: `funext L`, congruence of the sets with 3.
5. `isVolume_iff`. (⇐) `riemannianVolume_apply_eq_setLIntegral_of_subset` (`VolumeDensity/Volume`) and 2 on the image of the chart (`setLIntegral_congr_fun`); the local instances `extChartAtMeasurableSpaceE`, `extChartAtBorelSpaceE` of Tau Ceti are `borel E`. (⇒) `eq_riemannianVolume_iff`: the two measures agree on the measurable
subsets of the source of each chart; `Measure.ext` for the restrictions, with `chartRiemannianVolume_apply`.
6. `Final.lean`: `IsVolume.eq_riemannianVolume` is 5; `M` is second countable because it is a compact metric space. `existsUnique_isVolume` follows. The theorems are those of `Main.lean` after rewriting.

## Implementation notes

`laplacian_eq` is deduced from the divergence form of the Laplacian in a chart of `Chart.lean`
(shared with `exists_laplaceBeltrami_chart`). `isVolume_iff` does not assume `T2Space M`.
