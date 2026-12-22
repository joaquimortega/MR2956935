# M08 — `Technical.lean` (Section 4.5)
Depends on: M05 (Lemma 2), M06, M07, M04.
`g(z,w) = L^m(1+Ld(z,w))^{-N}`, `N = m+1`; for `f ∈ E_L`, `f(z)² ≤ C∫g(z,w)f(w)²dw` (`exists_sq_le_integral_decay`). `A = B(ξ,R/L)`.

1. `lemma6`. `(1/k_L)∑_{z_j∉A⁺}f(z_j)² ≤ ∫f(w)²G(w)dw`, `G(w) = (C/k_L)∑_{z_j∉A⁺}g(z_j,w)`. For all `w`, `G(w) ≤ C_s` (`exists_sum_decay_le`, `ρ=0`; `L^m ≤ Ck_L`). If `w ∈ A` and `z_j ∉ A⁺`: `d(z_j,w) ≥ (R+t)/L-R/L = t/L`, so `G(w) ≤ C_s(1+t)^{-(N-m)} = C_s/(1+t) ≤ C_sη` for `t ≥ t₀ = 1/η`. Split the integral.
**Change with respect to the paper.** The paper proves the inequality for the norms `L¹` (15) and `L^∞` (16) *for functions of `E_L`* and interpolates. The Riesz–Thorin theorem needs the bounds for a linear operator on the whole spaces, and (16) was only checked on `E_L`. The Cauchy–Schwarz inequality above uses the same estimates of `∑h_j(w)` and gives `L²` directly.
2. `lemma7`: the same; `z_j ∈ A⁻`, `w ∉ A` gives `d(z_j,w) ≥ R/L-(R-t)/L = t/L`.
3. `lemma3`. Let `s` be the separation, `C_Z` the M–Z constant, `C` that of Lemma 6. If `F ∈ E_L` vanishes at the points of `A⁺`: `∫F² ≤ C_ZC∫_{A^c}F² + C_ZCη∫F²`. With `η = 1/(2C_ZC)`: `∫F² ≤ C₃∫_{A^c}F²`, `C₃ = 2C_ZC`, increased so that `C₃ > 1` (17). So `∫_AF² ≤ (1-1/C₃)∫F²`. `γ = 1-1/C₃ ∈ (0,1)`.
Let `J` be the indices of the points of `A⁺`; apply `card_eigenvalues_gt_le` with the functionals `ℓ_j(c) = F_c(z_j)`, `F_c = ∑β_ic_iφ_i = Bf`, `f = ∑c_iφ_i`. If they vanish: `c⬝Dc = ∫_AF_c² ≤ γ∫F_c² = γ∑β_i²c_i² ≤ γ c⬝c`. This is the argument of the paper without the choice of `N_L+1 ≤ k_L` eigenvectors, so the condition `N_L < k_L` ("`L` big enough") is not needed.
4. `lemma4`. (Shorter: `W = P({c : c_j = 0 for j ∉ J})` with `P` from `exists_linear_interpolation`, which is injective, so `dim W = #J`; then no orthogonal complement is needed.) `L' = L(1+ρ)`, `s` from Proposition 1, `C₂` from Lemma 2, `C` from Lemma 7. Let `J` be the indices of the points in `A⁻`, and let `W ⊂ E_L` be the space of the functions `g` such that `g(z_j)=0` for `j ∉ J` and `g` has the least norm among the functions of `E_L` with the same values: `W` = the orthogonal complement in `E_L` of the functions
vanishing on `𝒵(L)`, intersected with `{g(z_j)=0, j∉J}`. Then `dim W = #J` (interpolation is possible for all data), and `∫g² ≤ (C₂/k_L)∑g(z_j)²` for `g∈W` (the least-norm interpolant is not larger than the one of Lemma 2). This is the space spanned by the functions `f_j` of the paper (they must be the *minimal* interpolants; the paper says so).
For `g ∈ W`: `∫g² ≤ (C₂/k_L)∑_{j∈J}g(z_j)² ≤ C₂C∫_Ag²+C₂Cη∫g²`; `η = 1/(2C₂C)`: `∫g² ≤ C₃∫_Ag²` (18), `C₃` independent of `ε`, `ρ`.
`b = β(1/(1+ρ)) > 0`; for `λ_i ≤ L`: `λ_i/L' ≤ 1/(1+ρ)`, so `β(λ_i/L') ≥ b` **because `β` decreases** (not stated in the paper). So `B_{L'} : E_L → E_L`, `∑c_iφ_i ↦ ∑β(λ_i/L')c_iφ_i`, is bijective. Let `F = B_{L'}^{-1}W ⊂ E_L ⊂ E_{L'}`, as a subspace of the coefficient vectors `idx L' → ℝ` supported in `idx L`; `dim F = #J`. For `f∈F` with coefficients `c`, `g = B_{L'}f`:
`c⬝Dc = ∫_Ag² ≥ C₃^{-1}∫g² = C₃^{-1}∑β(λ_i/L')²c_i² ≥ C₃^{-1}b² c⬝c`. `finrank_le_card_eigenvalues_ge` gives `n_L ≤ #{λ ≥ C₃^{-1}b²}`.

## Implementation notes

Lemmas 6 and 7 come from `sum_sq_le_of_far`. In Lemma 4 the functions are the linear interpolants
of the data on the points of the smaller ball, and the eigenvalue count is
`finrank_le_card_eigenvalues_of_localized`.
