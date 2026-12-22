# M04 — `PlancherelPolya.lean` (Remark 1, Theorem 3)
Depends on: M03. Fix `β` a cut-off function with `ε = 1/2` and `B(z,w) = S.kernel β (2L) z w`; for `f ∈ E_L`, `f(z) = ∫B(z,w)f(w)dw` (`transform_two_mul`). `N = m+1`. By `kernel_decay` and `kernel_lipschitz` at the level `2L`,
`|B(z,w)| ≤ C g(z,w)`, `|B(z,w)-B(z',w)| ≤ C (L d(z,z')) g(z,w)` if `d(z,z') ≤ 1/(2L)`, where `g(z,w) = L^m(1+Ld(z,w))^{-N}` (`1+2Ld ≥ 1+Ld`).
For `1/(2L) < d(z,z') ≤ 1/L`: `|B(z,w)-B(z',w)| ≤ C(g(z,w)+g(z',w)) ≤ C'(Ld(z,z')) g(z,w)`, because `1+Ld(z,w) ≤ 2(1+Ld(z',w))`. So the Lipschitz bound holds for `d(z,z') ≤ 1/L`. `∫g(z,w)dw ≤ C`, `∫g(z,w)dz ≤ C` (M03.5 with `ρ=0`).

1. `exists_sq_le`: `f(x) = ∫K_L(x,w)f(w)dw`, Cauchy–Schwarz, `integral_K_sq`, `exists_diag_bounds`.
2. `exists_bernstein`: `d(x,y) ≤ 1/L`: `|f(x)-f(y)| ≤ ∫|B(x,w)-B(y,w)||f(w)| ≤ C L d B`. `d(x,y) > 1/L`: `|f(x)-f(y)| ≤ 2B ≤ 2Ld B`.
3. `exists_bernstein_L2`: Cauchy–Schwarz: `∫|B(x,w)-B(y,w)|² dw ≤ C(Ld)²∫g² ≤ C(Ld)² L^m∫g ≤ C(Ld)²L^m` for `d ≤ 1/L` (`g ≤ L^m`); otherwise from 1. Then `L^m ≤ C k_L`.
   `exists_sq_le_integral_decay`: `f(z) = ∫B(z,w)f(w)dw`, `|B| ≤ Cg`, so `f(z)² ≤ C²∫g(z,w)dw ∫g(z,w)f(w)²dw`, and `∫g(z,w)dw ≤ C` (M03.5 with `ρ=0`, `dist_comm`).
4. `exists_sum_osc_le`: `(f(x_j)-f(x'_j))² ≤ (∫Cδ g(x_j,w)|f(w)|dw)² ≤ C²δ² ∫g(x_j,w)dw ∫g(x_j,w)f(w)²dw ≤ C'δ²∫g(x_j,w)f(w)²dw`. Sum over `j`: `∑_j g(x_j,w) ≤ C_s L^m` (`exists_sum_decay_le`, `ρ=0`), and `L^m ≤ Ck_L`.
5. `exists_integral_osc_le`: the same with `x`, `p(x)` and the integral over `x`: `∫g(x,w)dx ≤ C`. The constant does not depend on any family.
6. `exists_sum_sq_le`: `f(x_j)² ≤ C∫g(x_j,w)f(w)²dw` (`exists_sq_le_integral_decay`), sum over `j`.
7. `exists_card_ball_le_of_plancherelPolya`. Test function `f_w = S.kernel β L w · ∈ E_L`. `f_w(w) ≥ c₁L^m` (`exists_le_kernel_diag`). By `kernel_lipschitz` (second variable by symmetry),
`|f_w(z)-f_w(w)| ≤ C L^m·Ld(z,w)` for `d ≤ 1/L`; so `f_w(z) ≥ (c₁/2)L^m` if `d(z,w) < δ/L`, `δ = min(1,c₁/2C)`. `∫f_w² = kernel(β²)(w,w) ≤ K_L(w,w) ≤ CL^m`.
From (5): `(1/k_L)·#{z_j∈B(w,δ/L)}·(c₁/2)²L^{2m} ≤ C_Z·C L^m`, and `k_L ≤ CL^m`: the number is bounded.
8. `theorem3`. (⇒) `FiniteUnionSeparated`: apply 6 to each colour class (reindex `{j // col j = c}` by `Fin`), add `N` inequalities. (⇐) By 7, balls of radius `δ/L` contain at most `N` points. Colour `Fin (card L)` greedily (strong induction on the index `j`): the indices `i<j` with `d(z_i,z_j)<δ/L` are at most `N-1`
(`j` itself is in the ball), so one of the `N` colours is free. (`N ≥ 1` if there is a point; take `N+1` colours to avoid the case.) Then equal colours are at distance `≥ δ/L`.

## Implementation notes

The colour classes in `theorem3` and `exists_sum_osc_le_colour` are handled by one lemma,
`mul_sum_le_of_colouring`. The greedy colouring is `exists_colouring` (induction on `Fin n`).
