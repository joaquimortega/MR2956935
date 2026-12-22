# M07 — `Concentration.lean` (Sections 4.1, 4.2, 4.4)
Depends on: M01, M03. `B̃` is the kernel with multiplier `α = β²`, `D = S.concMatrix β L A`, `d_ij = ∫_A φ_iφ_j`. The operator of Definition 6 acts on `f = ∑c_iφ_i ∈ E_L` as the matrix `D` on `c`.

1. `modConcentration_sum`: `Bf = ∑β_ic_iφ_i`; `χ_A·Bf` is bounded and measurable; its transform (`transform_eq_sum`) is `∑_iβ_i⟨χ_ABf,φ_i⟩φ_i = ∑_iβ_i∑_jβ_jc_jd_ijφ_i`. `concentration_sum`: the same with `β=1`. `dotProduct_concMatrix_mulVec`: expand the square and integrate over `A`.
2. Eigenvalues: `λ_i = u_i⬝Du_i = ∫_A|∑β_ju_{ij}φ_j|² ≥ 0`, and `≤ ∫_M = ∑β_j²u_{ij}² ≤ 1`. (The paper writes `1 > λ > 0`; both can be equalities: `β_ε(λ_i/L) = 0` if `λ_i = L`.)
3. `trace_concMatrix`: `∑β_i²∫_Aφ_i²`. `trace_concMatrix_mul`: `∑_{ij}β_i²β_j²d_ij²`, and `∫_A∫_AB̃² = ∑_{ij}β_i²β_j²∫_Aφ_i(z)φ_j(z)dz∫_Aφ_i(w)φ_j(w)dw`.
4. `trace_concMatrix_bounds`: `K_{L(1-ε)}(z,z) ≤ B̃(z,z) ≤ K_L(z,z)` (`K_le_kernel`, `kernel_le_K` with `hβ.sq`).
   No measurability of `A` is needed in 1–4, except in `modConcentration_sum`. `0 < ε` is `IsCutoff.pos`.
5. `trace_sub_trace_sq_le`: `∫_A∫_AB̃² = ∫_A∫_MB̃² - ∫_A∫_{A^c}B̃²`, `∫_MB̃(z,w)²dw = ∑α_i²φ_i(z)²`. So `tr T - tr T² = I₁+I₂`, `I₁ = ∫_A∑(α_i-α_i²)φ_i²`, with `α_i-α_i² = 0` if `λ_i ≤ L(1-ε)` and `≤1` otherwise: `I₁ ≤ ∫_A(K_L-K_{L(1-ε)})`.
6. `lemma5`. For `z ∈ B(ξ,R/L)`, `w ∉ B(ξ,R/L)`: `d(z,w) ≥ R/L - d(z,ξ) =: ρ(z)/L`, `ρ(z) = R - Ld(z,ξ) > 0`. `kernel_decay` with `N`, `2N = m+2` or simply `N = m+2`: `|K_H|² ≤ C L^{2m}(1+Ld)^{-2N} ≤ C L^m·[L^m(1+Ld)^{-(m+2)}]`. By M03.5: `∫_{w∉B}|K_H(z,w)|²dw ≤ C L^m(1+ρ(z))^{-2}`.
Let `n = ⌈R⌉`; for `0 ≤ k < n`, `Σ_k = {z : k < ρ(z) ≤ k+1} = B(ξ,(R-k)/L) ∖ B(ξ,(R-k-1)/L)` (the second ball is empty if `R-k-1 ≤ 0`). By `volume_ball` with `η = 1/R`, for `L ≥ L₀(R)`, for all `k`: `μ(Σ_k) ≤ L^{-m}[ω((R-k)^m-(R-k-1)_+^m) + (2/R)R^m] ≤ C L^{-m}R^{m-1}`. So `I ≤ C∑_k(1+k)^{-2}R^{m-1} ≤ C'R^{m-1}`.
`C'` depends on `H` and the system only.
7. `lemma5_of_annulus`: the same for all `L ≥ 1`, `R > 0`, with `μ(Σ_k) ≤ C L^{-1}((R-k)/L)^{m-1} ≤ CL^{-m}R^{m-1}` from `hann` (`r = max(R-k-1,0)/L`, `t = (R-k)/L - r ≤ 1/L`; for `t = 1/L` or, if `R-k<1`, `t=(R-k)/L`).
8. `trace_classical` (8): `|∫_AK_L(z,z) - κL^mμ(A)| ≤ ηL^mμ(A)` and `|k_L - κμ(M)L^m| ≤ ημ(M)L^m`, and `L^mμ(A) ≤ C R^m` (`exists_volume_le`). So the difference is `≤ 2ηCR^m`, and `η` is arbitrary for fixed `R`.
9. `exists_normalization_bounds` (12): `exists_finrank_bounds`, `exists_volume_le`, and `exists_le_volume` for `R/L ≤ 1`.
10. `trace_lower` (9): `tr T ≥ ∫_AK_{L(1-ε)}(z,z) ≥ (κ-η')(1-ε)^mL^mμ(A)`, `k_L ≤ (κ+η')μ(M)L^m`; `(κ-η')/(κ+η') → 1`. `trace_upper` (10), (11): `tr T_{L(1+ρ)} ≤ ∫_AK_{L(1+ρ)} ≤ (κ+η')(1+ρ)^mL^mμ(A)`, `k_L ≥ (κ-η')μ(M)L^m`.
11. `proposition3`. First `ρ=0`: 5; `K_L-K_{L(1-ε)} ≤ κL^m(1-(1-ε)^m) + 2η'L^m`, integrated over `A`: `≤ C(1-(1-ε)^m)R^m + Cη'R^m`; take `η' = 1/R`. With 6 for `H = β²`: `C₁ = Cκ`, `C₂` depends on `ε`. For `ρ>0`: `B(ξ,R/L) = B(ξ,R'/L')` with `L' = L(1+ρ)`, `R' = R(1+ρ)`; apply the first case; `R'^m = (1+ρ)^mR^m`, and `(1+ρ)^{m-1}`
goes into `C₂` (that depends on `ρ` too).

## Implementation notes

Both versions of Lemma 5 come from `lemma5_core`, which uses
`exists_setIntegral_kernel_sq_le` for the inner integral and `sum_Ico_one_div_succ_sq_le` for the sum
over the annuli.
