# M17 — `Manifold/MeanValue.lean`, `Manifold/Weyl.lean`
Depends on: M16, M13.

## Mean value inequality
Let `F(t)=∫w(t,x)g(y,T-t,x)dx`, `T/2≤t<T`, `T≤T₀<s₀`. Differentiate under the integral (everything is continuous on the compact `M` and on compact time intervals): `F' = ∫w'g-∫wg' ≤ ∫(Δw+Kw)g-∫wg' = ∫w(Δg-g')+K∫wg` (Green), so `F'(t) ≤ BC(T-t)^{-1/2}+|K|BC ≤ C'B(T-t)^{-1/2}`.
Thus `F(t)+2C'B√(T-t)` is nonincreasing on `[T/2,T)`: `F(t) ≤ F(T/2)+2C'B√(T/2)`. `F(T/2) ≤ C(T/2)^{-m/2}∫w(T/2)`. As `t→T`: `F(t)→w(T,y)`: `|F(t)-∫w(T)g(T-t)| ≤ sup|w(t)-w(T)|·C→0` (uniform continuity on a compact set) and `tendsto`.
`B≥0` because `w≥0` and `M∋y`.

## Bounds for `f∈E_L`
`hasSupBound`. `N_L = max{sup|f|² : f∈E_L, ∫f²≤1} < ∞` (finite dimension; `f(x)² ≤ K_L(x,x)∫f²`, `K_L` continuous). Let `f=∑c_iφ_i`, `∑c_i²=1`, `T=1/L²`, `u(t)=∑c_ie^{(T-t)λ_i²}φ_i`: `u(T)=f`, `∂_tu=Δu`, for `t∈[0,T]` the coefficients are at most `e|c_i|`. `w=u²`: `∂_tw-Δw = -2|∇u|² ≤ 0` (`laplaceBeltrami_sq`), `K=0`. `B=e²N_L`, `∫w(T/2)≤e²`.
So `f(y)² ≤ Ce²L^m+Ce²L^{-1}N_L`; take the supremum: `N_L ≤ CL^m+CL^{-1}N_L`, and `N_L ≤ 2CL^m` for `L≥L₀=max(2C,T₀^{-1/2})`. For `1≤L≤L₀`: `N_L≤N_{L₀}≤2CL₀^mL^m`.
`exists_gradient_le`. The same with `w=|∇u|²`, `N'_L=max{sup|∇f|²}`, finite: `|∇f|² ≤ ∑_{λ_i≤L}|∇φ_i|²·∑c_i²`. `∂_tw = 2⟨∇u,∇∂_tu⟩ = 2⟨∇u,∇Δu⟩`, so `∂_tw-Δw ≤ 2Kw` by `exists_bochner`. `∫w(T/2) = ∑λ_i²c_i²e^{Tλ_i²} ≤ eL²` (`integral_norm_mgradient_sq`). So `N'_L ≤ CL^{m+2}+CL^{-1}N'_L`.
Smoothness and joint continuity of `w`: finite sums; `|∇u|² = ∑_{ij}α_iα_j⟨∇φ_i,∇φ_j⟩` (`contMDiff` of `x↦⟨∇φ_i,∇φ_j⟩`). `hasLipschitzBound`: `abs_sub_le_of_norm_mgradient_le`.

## Heat kernel on the diagonal
`K_Λ(y,y) ≤ CΛ^m`, `Λ≥1`. `summable_heat` and `∑e^{-tλ_i²}φ_i(y)² ≤ Ct^{-m/2}`, `0<t≤1`: `exists_sum_weight_le` with `L=t^{-1/2}`, `W(x)=e^{-x²}`.
**Duhamel.** Let `0<T<s₀`, `F` finite, `c∈ℝ^F`, `∑c_i²=1`, `u(t)=∑_Fc_ie^{-tλ_i²}φ_i`, `J(t)=∫u(t)g(y,T-t)`. `J'=∫u(Δg-g')`. `J(T^-)=u(T,y)`, `J(0)=∑_Fc_i⟨φ_i,g(y,T)⟩`.
For `t≥T/2`: `|J'| ≤ sup|u(t)|·C(T-t)^{-1/2} ≤ Ct^{-m/4}(T-t)^{-1/2}`, as `|u(t,x)|² ≤ ∑e^{-2tλ_i²}φ_i(x)²`. For `t≤T/2`: `|J'| ≤ ‖u(t)‖₂·C(T-t)^{-1/2-m/4}`. So `|J'(t)| ≤ CT^{-m/4}(T-t)^{-1/2}` and `|J(T^-)-J(0)| ≤ CT^{1/2-m/4}` (monotone functions, as above).
Choose `c` proportional to `e^{-Tλ_i²}φ_i(y)-⟨φ_i,g⟩`: `(∑_F(e^{-Tλ_i²}φ_i(y)-⟨φ_i,g(y,T)⟩)²)^{1/2} ≤ CT^{1/2-m/4}`, for all `F`. By the triangle inequality in `ℓ²` and completeness (`∑⟨φ_i,g⟩²=∫g²`): `|(∑e^{-2Tλ_i²}φ_i(y)²)^{1/2}-(∫g²)^{1/2}| ≤ CT^{1/2-m/4}`. Multiply by `(8πT)^{m/4}`: `(8πT)^{m/2}∑e^{-2Tλ_i²}φ_i(y)²→1` uniformly. `t=2T`: `heat_diagonal`.
**Weyl.** `karamata_uniform` with `a y i=φ_i(y)²`, `x_i=λ_i²`, `γ=m/2>0`, `κ=(4π)^{-m/2}`, `X=L²`; `S.K L z z=∑_{λ_i²≤L²}φ_i(z)²`.

## Added after the review (follow this where it differs from the text above)
**M16/M17: measurable structure on `E`.** `HeatTest` and `Weyl` have no `MeasurableSpace E`, but the integrals in charts need it. Say: `attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE`. Say also that `M` empty is trivial (the maximum over the finite cover needs a nonempty index set).

**M17, `hasSupBound`, `exists_gradient_le`: phrase the absorption without `sSup`.** In Lean `sSup` of an unbounded set is `0`, so finiteness must come first. Proposed text:
> Let `𝓑 = {B ≥ 0 : |∇f(x)|² ≤ B∫f² for all f∈E_L, x∈M}`. It is closed, and not empty by the finite-dimensional bound. The mean value inequality gives: `B∈𝓑 ⇒ CL^{m+2}+CL^{-1}B ∈ 𝓑`. For `B₀ = inf 𝓑 ∈ 𝓑`: `B₀ ≤ CL^{m+2}+CL^{-1}B₀`, so `B₀ ≤ 2CL^{m+2}` for `L ≥ 2C`.

The same with `L^m` for `f²`. The bound with `B` is applied to `u(t)∈E_L` for each `t∈[T/2,T]`, and `∫u(t)² ≤ e²`: this is correct. For the gradient write that `exists_mean_value` is applied with `2K`. Take `L₀ ≥ 1`.

**M17, `heat_diagonal`: range of `t`.** `∑e^{-2tλ_i²}φ_i(x)² ≤ Ct^{-m/2}` was proved for an argument `≤ 1`, and here the argument is `2t`. Assume `T ≤ min(s₀,1)/2`; it is enough, since `T → 0`.

## Implementation notes

The bound of the derivative of `F` for a subsolution is `IsHeatTest.integral_subsolution_le`; the
regularity of `|∇u|²` is `heatFlow_normSq_mgradient`; the choice `T = L⁻²` is `heat_time`. In
`Weyl.lean` the heat flow is `heatSum`, the bound of `J'` is `abs_integral_heatSum_error_le`, and
the Cauchy–Schwarz inequality is Tau Ceti's.
