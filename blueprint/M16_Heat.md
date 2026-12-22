# M16 — `Manifold/Gaussian.lean`, `Manifold/HeatTest.lean`
Depends on: M15. `n=m=dim`. This is the first step of the Minakshisundaram–Pleijel/Levi parametrix; only the zeroth approximation is needed.

## `Gaussian.lean`
`Q_A(v)=∑A_{ij}v^iv^j`, `Γ=gaussian e A s v`.
1. `integral_gaussian`: `A=BᵀB` with `B` invertible (`B = CFC.sqrt A`, `Matrix.PosSemidef.det_sqrt`), linear change of variables, and `∫exp(-|v|²/4s)=(4πs)^{n/2}` (`GaussianFourier.integral_rexp_neg_mul_sq_norm` in `EuclideanSpace`, or `integral_gaussian` and Fubini on `Fin n → ℝ`). `e.addHaar` is the image of the Lebesgue measure under `e.equivFun.symm`.
2. `gaussian_sq`: `(4πs)^{-n} = (8πs)^{-n/2}(2πs)^{-n/2}` and `(4π(s/2))=2πs`. 3. `hasDerivAt_gaussian`: calculus.
4. `exists_gaussian_le`: `Q_{G(y)}(v) ≥ c₀‖v‖²` for `y∈K` by compactness of `K×`sphere.
5. `exists_heat_error_le`. Put `v=x-y`, `A=G(y)`, `a(x)=G(x)^{-1}`. `∂_jΓ=-(Av)_jΓ/2s`, `∂_i∂_jΓ=((Av)_i(Av)_j/4s²-A_{ij}/2s)Γ`. `∑a_{ij}(y)∂_i∂_jΓ = (Q_A(v)/4s²-n/2s)Γ = gaussianDeriv`.
`∂_i∂_j(χΓ)=χ∂_i∂_jΓ+∂_iχ∂_jΓ+∂_jχ∂_iΓ+Γ∂_i∂_jχ`. So the difference is
`-χ∑(a_{ij}(x)-a_{ij}(y))∂_i∂_jΓ - χ∑b_j∂_jΓ - (terms with derivatives of χ)`.
First: `|a(x)-a(y)| ≤ C|v|` (`C¹` on the compact convex `U`), `|∂∂Γ| ≤ C(|v|²/s²+1/s)Γ`: `≤ C s^{-1/2}(|v|³/s^{3/2}+|v|/s^{1/2})Γ`. Second: `≤ C(|v|/s)Γ`. Third: supported in `|v|≥r`, `≤ C(1+|v|/s)Γ` with `|v|` bounded; `1 ≤ |v|/r ≤ C s^{-1/2}(|v|/s^{1/2})` as `s≤1`.
Finally `τ^ke^{-c₀τ²/4} ≤ C_k e^{-c₀τ²/8}`, `τ=|v|/√s`, and `Γ ≤ Cs^{-n/2}e^{-c₀|v|²/4s}`.

## `HeatTest.lean`
For each `p∈M` take a closed ball `B̄(φ_p(p),4r_p)` in the target of the chart; cover `M` by finitely many sets `φ_p^{-1}(B(φ_p(p),r_p))`. For `y` choose one such `p=p(y)`, `ŷ=φ_p(y)`, `G(x)`=the Gram matrix at `φ_p^{-1}(x)`, `χ`=bump equal to `1` for `|v|≤r_p` with support in `|v|≤2r_p`; `K=B̄(r_p)`, `U=B̄(4r_p)`.
`g y s (z) = χ(φ_p(z)-ŷ)Γ_s^{G(ŷ)}(φ_p(z)-ŷ)` for `z` in the chart domain and `0` elsewhere. It is smooth: the support is compact in the chart domain. `g'` with `gaussianDeriv`.
* `Δg` in the chart: `exists_laplaceBeltrami_chart`; outside the support it is `0`. So `|g'-Δg|(z) ≤ Cs^{-1/2-n/2}e^{-c|φ_p(z)-ŷ|²/s}` on `U`, `0` elsewhere.
* Integrals: `∫_Mh = ∫_{target}h∘φ^{-1}·ρ` (`integral_riemannianVolume_eq_setIntegral_of_support_subset`), `ρ≤C` on `U`; `∫e^{-c|v|²/s}dv = C s^{n/2}`. This gives `integral_le`, `integral_error`; `integral_error_sq`: `(s^{-1/2-n/2})²s^{n/2}=s^{-1-n/2}`. All the constants are maxima over the finitely many charts.
* `integral_sq`: `(8πs)^{n/2}∫g² = ∫χ²Γ_{s/2}(x-ŷ)ρ(x)dx`. `∫Γ_{s/2}ρ(ŷ)=1` (`ρ=√det G`), `|χ²ρ(x)-ρ(ŷ)| ≤ C|x-ŷ|` on `U` (also where `χ≠1`, as there `|v|≥r_p`), `∫|v|Γ_{s/2} ≤ C√s`, and the part of the integral of `Γ_{s/2}` outside `U` is `≤ C√s`. So the difference is `≤ C√s`, uniformly.
* `tendsto`: the same with `∫fg = ∫f∘φ^{-1}χΓ_sρ`, continuity at `ŷ`, and `∫_{|v|>δ}Γ_s→0`.
Take `s₀=1`.

## Added after the review (follow this where it differs from the text above)
**M16.1, `integral_gaussian`: wrong name.** I did not find `posDef_iff_eq_conjTranspose_mul_self` in Mathlib. Take `B = CFC.sqrt A`, with `Matrix.PosSemidef.det_sqrt` (`Mathlib/Analysis/Matrix/Order`) for `det B = √det A`.

**M16/M17: measurable structure on `E`.** `HeatTest` and `Weyl` have no `MeasurableSpace E`, but the integrals in charts need it. Say: `attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE`. Say also that `M` empty is trivial (the maximum over the finite cover needs a nonempty index set).

## Added after the implementation
In `exists_heat_error_le` it is not used that `χ=1` near `0`: the terms with derivatives of `χ` are at most `C(1+|v|/s)Γ_s`, and `1≤s^{-1/2}`.

## Implementation notes

The code is in three files: `Gaussian.lean` (computations with a basis), `HeatModel.lean`
(Gaussian integrals, extension by zero of a function read in a chart, the metric and the density in a
chart, cut-off functions) and `HeatTest.lean` (`IsHeatTest` and the estimates in one chart).
The determinant of a matrix of `C¹` functions is Tau Ceti's `ContDiffOn.matrix_det`.
