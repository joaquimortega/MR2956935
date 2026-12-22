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
