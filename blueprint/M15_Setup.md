# M15 — `Manifold/Setup.lean`, `Manifold/Chart.lean`
Depends on: M02, M14 (definition of `IsComplete`). Geometry of Tau Ceti, directory `TauCeti/Geometry/Manifold/Riemannian`.

1. `exists_isLaplace`: `TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul` (`Sobolev/Eigenbasis`) gives the Hilbert basis `b`, smooth `u x`, `μ x ≥ 0`. `ι=s`, `φ=u`, `lam=√μ`. `lam ≤ L ⟺ μ ≤ L²` (`L≥0`; empty for `L<0`). `integral_mul`: orthonormality, `L2.inner_def`, `toLp (ofSmooth u) =ᵐ u`. `complete`: `b.hasSum_repr`/`HilbertBasis.hasSum_inner_mul_inner`.
2. `E_eq`. `⊆`: generators. `⊇`: let `Δu=-l²u`, `0≤l≤L`. `(λ_i²-l²)∫uφ_i=0` (Green: `integral_mul_laplaceBeltrami_right_eq_left`), so `coef u i=0` unless `λ_i=l`. By completeness `u-∑_{λ_i=l}c_iφ_i` has norm `0` in `L²`, is continuous, and the volume is positive on open sets: it is `0`.
3. `diag_pos`: the constant `1` satisfies `Δ1=0`, so `1∈bandlimited 0 = S.E 0`; `1 = ∑_{λ_i=0}c_iφ_i(z)`, Cauchy–Schwarz: `1 ≤ ∑c_i²·K_0(z,z) = vol(M)K_0(z,z) ≤ vol(M)K_L(z,z)`.
4. `integral_norm_mgradient_sq`: `∫|∇f|² = -∫fΔf` (`integral_mul_laplaceBeltrami`), `Δf=-∑λ_i²c_iφ_i`.
5. `exists_laplaceBeltrami_chart`: `laplaceBeltrami = divergence ∘ mgradient`; `chartVolumeDensity_mul_divergence` (`VolumeDensity/Divergence`) with `X=mgradient f`; the coefficient `X^k = ∑_jg^{kj}∂_jf` (`Gradient/Coordinates`, `ChartGram`). `ρΔf = ∑_k∂_k(ρg^{kj}∂_jF)`. So `b_j = ρ^{-1}∑_k∂_k(ρg^{kj})` in the chart, continuous because `ρ`, `g^{kj}` are smooth on the target (`contMDiffOn_chartVolumeDensity`, `…chartInvGramMatrix`).
Other way: `laplaceBeltrami_eq_sum_chartInvGramMatrix_hessian` and `hessian_apply_eq_mvfderiv_sub` with `V,W` the chart frame: `Hess f(∂_i,∂_j)=∂_i∂_jF-∑Γ_{ij}^k∂_kF`.
6. `exists_dist_chart`: `Distance/LocalComparison`, `Distance/LocalCoverage`, `MetricBridge`; the chart is a local diffeomorphism with bounded derivative and inverse near `p`. Possibly there is a statement of "locally bi-Lipschitz charts"; search `exists_…lipschitzOnWith…extChartAt`.
7. `exists_norm_mgradient_le_chart`: `|∇f|² = ∑g^{ij}∂_iF∂_jF ≤ C|dF|²`; compare `ChartCutoff.exists_ball_norm_fderiv_le_…` (the other direction, same file). Or: `‖∇f(x)‖=‖mvfderiv f x‖ ≤ ‖fderiv F‖·‖mfderiv φ‖`, and `‖mfderiv φ‖` is bounded near `p` (`DerivativeBound.exists_eventually_norm_mfderiv_le`).
8. `abs_sub_le_of_norm_mgradient_le`: `IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le` (`Distance.lean`).
9. `laplaceBeltrami_sq`: `Laplacian/ChainRule`. `exists_bochner`: `laplaceBeltrami_norm_sq_mgradient`; the Hessian term is `≥0`; `|Ric(v,v)| ≤ K|v|²` on the compact `M` (`exists_bound_abs_ricciTensor_unit_of_isCompact`, by homogeneity).

## Added after the review (follow this where it differs from the text above)
**`exists_isLaplace` (M15.1): the universe of the index type is free.**
`SpectralSystem.{u_1, u_2} M μ` has its index type `ι : Type u_2`. In `∃ S : SpectralSystem M (riemannianVolume I M), …` Lean makes `u_2` a universe parameter of the theorem (`#check` gives `exists_isLaplace.{u_1,u_2,u_3,u_4}`). The proof takes `ι = s` with `s : Set (Lp ℝ 2 _)`, which lives in the universe of `M`. The statement is true, but the written proof does not typecheck.
Fix (compiled, with `sorry` as proof):
```lean
universe u
-- in the variable line: {M : Type u} instead of {M : Type*}
variable (I M) in
theorem exists_isLaplace :
    ∃ S : SpectralSystem.{u, u} M (riemannianVolume I M), S.IsLaplace I := by
  sorry
```
`Main.lean` and `Admissible.lean` only use the existence of some `S`, so nothing else changes.

**M15.6, `exists_dist_chart`: two library lemmas give it at once.** They are `TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt` (`Riemannian/MetricBridge`) and `TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_extChartAt_symm_of_isCompact` (`Riemannian/Distance`). A complete proof with standard axioms is in `scratch/rv2_dist_chart.lean`; adapt it to the exact form of the statement.

**M15.5, chart formula for the Laplacian.** Best source: `sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence` (`VolumeDensity/Divergence`), already in terms of `fderiv`. Also `contMDiffOn_chartGramMatrix_entry`, `contMDiffOn_chartInvGramMatrix_entry`, `chartInvGramMatrix_def`, `posDef_chartGramMatrix`.

**M15.7, gradient in a chart.** Use `exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm` (`Gradient/Basic`; one constant for all `f`; compiled). `exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo` is the opposite inequality.

**M15.8, `abs_sub_le_of_norm_mgradient_le`.** `IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le` asks for a constant `C ≠ 0`. Apply it with `B+ε` and let `ε → 0`. `B ≥ 0` because `M` has the point `x`. Convert norms with `norm_mgradient_eq_norm_mvfderiv`.

**M15.9, `exists_bochner`.** The instance for the Ricci bound is found: `(leviCivitaConnection I M).exists_bound_abs_ricciTensor_unit_of_isCompact isCompact_univ` compiled. The Bochner formula has the term `mvfderiv I (Δf) x (∇f x)`; convert it with `inner_mgradient`. Green's identities ask for `HasCompactSupport`: use `HasCompactSupport.of_compactSpace`.

## Implementation notes

`Chart.lean` comes before `Setup.lean` in the import order. It holds the lemmas used by several
files: differentiation under the integral on a compact space, the gradient and the Laplacian of
finite sums, and the divergence form of the Laplacian in a chart
(`sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix`), from which both the chart formula and
`laplacian_eq` of M21 follow. `contMDiff_of_mem_bandlimited` is in `Setup.lean`.
