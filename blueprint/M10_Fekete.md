# M10 — `Fekete.lean` (Section 5.1)
Depends on: M05, M06 (and M04).

1. `exists_isFekete`: `x ↦ |det(b_i(x_j))|` is continuous on the compact space `Fin n → M` (nonempty).
2. `IsFekete.exists_lagrange`. `Δ(z) ≠ 0`: the basis functions are linearly independent, so there are points with `det(b_i(x_j)) ≠ 0` (induction on `n`, or: the evaluations span the dual space; if the rows `x ↦ (b_i(x))_i` spanned a proper subspace of `ℝ^n`, a nonzero functional would vanish on it, i.e. `∑a_ib_i = 0`); the maximum is at least this value.
`l_i(x) = Δ(z with z_i replaced by x)/Δ(z)` (`Matrix.updateCol`, `Matrix.cramer`). Expanding by the column `i`, `l_i ∈ V`; `l_i(z_j) = δ_ij` (two equal columns); `|l_i| ≤ 1` by maximality. If `f∈V`, `f-∑f(z_j)l_j ∈ V` vanishes at all `z_j`; `V → ℝ^n` is injective since `Δ(z)≠0`; so `f = ∑f(z_j)l_j`.
3. `uniformlySeparated_of_isFeketeFamily`: `exists_bernstein` for `l_i`, `B=1`: `1 = |l_i(z_i)-l_i(z_j)| ≤ CLd(z_i,z_j)`.
4. The weight. `β` a cut-off with `ε=1/2`, `ℓ ≥ 1`, `b(z,w) = S.kernel β ℓ z w`, `b(z,z) ≥ cℓ^m`. `p(z,w) = b(z,w)/b(z,z)`: `p(z,·) ∈ E_ℓ`, `p(z,z)=1`, `|p(z,w)|,|p(w,z)| ≤ C(1+ℓd(z,w))^{-N}`, so `∫|p(z,w)|dz`, `∫|p(z,w)|dw ≤ Cℓ^{-m}`.
5. `theorem9`. `C` the constant of (20), which we may increase to be `≥1`. `ε' = min(ε/C,1/2) ∈ (0,1)`, `L_ε = (1+ε)L`, `ℓ = ε'L`; `E_L·E_ℓ ⊂ E_{L(1+Cε')} ⊂ E_{L_ε}`. Points `z_j ∈ 𝒵(L_ε)`, Lagrange functions `l_j` of `E_{L_ε}`, `n = k_{L_ε} ≤ C(1+ε)^mL^m`.
Upper inequality: the points are separated by `s/L_ε ≥ (s/(1+ε))/L`; `exists_sum_sq_le`.
Lower inequality for `ℓ ≥ 1`. For `f∈E_L`, `z∈M`: `w ↦ f(w)p(z,w) ∈ E_{L_ε}`, so `f(w)p(z,w) = ∑_jf(z_j)p(z,z_j)l_j(w)`; at `w=z`: `f(z) = ∑_jf(z_j)p(z,z_j)l_j(z)`. `a(z,j) = p(z,z_j)l_j(z)`: `∑_j|a(z,j)| ≤ C∑_j(1+ℓd(z,z_j))^{-N} ≤ C_{ε,s}` (the points are separated by `s'/ℓ`), `∫|a(z,j)|dz ≤ C_εL^{-m}`. `integral_sq_sum_le` (21).
Lower inequality for `ℓ<1`, i.e. `1 ≤ L < 1/ε'`: `f ∈ E_L ⊂ E_{L_ε}`, `f = ∑f(z_j)l_j`, `f² ≤ n∑f(z_j)²`, and `n ≤ k_{(1+ε)/ε'}`, `k_L ≤ k_{1/ε'}`: constants.
6. `theorem10`. `L_{-ε} = (1-ε)L`. `ε' = min(ε/C,1/2)`. For `(1-ε)L ≥ 1` and `ℓ = ε'(1-ε)L ≥ 1`: `E_{(1-ε)L}·E_ℓ ⊂ E_{(1-ε)L(1+Cε')} ⊂ E_L` as `(1-ε)(1+ε) ≤ 1`. `R[v](z) = ∑_jv_jp(z_j,z)l_j(z)`: **with `p(z_j,z)`, normalized at `z_j`**; the paper writes `p(z,z_j)`, whose denominator depends on `z`, and then `R[v]` need not be in `E_L`.
`R[v](z_k) = v_kp(z_k,z_k) = v_k`. Norm as in 5. The remaining `L` are in the bounded interval `[1,1/(ε'(1-ε))]`: `f = ∑v_jl_j ∈ E_{(1-ε)L} ⊂ E_L`, `∫f² ≤ μ(M)n∑v_j²`. `m_L = k_{(1-ε)L} ≤ k_L`. The points are separated: apply 3's argument for `L ≥ 1-ε`; `exists_bernstein` is for `L ≥ 1`, but the separation is only used when `(1-ε)L ≥ 1`.

## Implementation notes

`IsFekete.finrank_eq` gives `n = k_L`. The small degrees of Theorems 9 and 10 share
`integral_sq_sum_mul_le`, and the choice of `ε'` is `exists_small_degree`. The separation of Fekete
points does not need `[Nonempty M]`.
