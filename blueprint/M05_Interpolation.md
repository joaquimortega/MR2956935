# M05 — `Interpolation.lean` (Section 3.1)
Depends on: M04.

1. `lemma2`. The paper: closed graph theorem. Elementary version of the same argument. For `L ≥ 1`, interpolation is possible for every `c ∈ ℝ^{m_L}` (apply the definition to the family equal to `c` at `L` and `0` elsewhere). So the evaluation `E_L → ℝ^{m_L}` is linear and onto, it has a linear right inverse, and by finite dimension
there is `C(L)` with `∫f² ≤ C(L)/k_L ∑c_j²`. Suppose there is no uniform constant. For each `n` there are `L_n ≥ 1` and `c^n` such that every interpolant `f ∈ E_L` of `c^n` has `∫f² > n/k ∑(c^n_j)²`; `c^n ≠ 0`, so we normalize `(1/k)∑(c^n_j)² = 1`. For a fixed `L`, only finitely many `n` have `L_n = L` (`n < C(L)`).
Let `c(L) = c^{n}` with `n` the largest index with `L_n = L`, and `0` if there is none. `sup_L (1/k_L)∑c(L)² ≤ 1`, so there are `f_L` with `∫f_L² ≤ B`. For `n ≥ B` and `L = L_n`: `c(L) = c^{n'}`, `n' ≥ n`, so `∫f_L² > n' ≥ B`. Contradiction. (`k_L = 0` forces `m_L = 0`; take `f = 0`.)
2. `proposition1`: Lemma 2 with `c = δ_{j₀}`: `∫f² ≤ C/k_L`, `f(z_{j₀}) = 1`, `f(z_j) = 0`. By `exists_bernstein_L2`: `1 ≤ Ck_L(Ld)²·C/k_L`, so `d ≥ c/L`.
   `exists_linear_interpolation`: `P c` = the interpolant of `c` orthogonal to `E⁰ = {f ∈ E_L : f(z_j)=0}`. It is linear in `c`, and has the least norm, so the bound of Lemma 2 holds for it.
3. `theorem4`: `s` the separation of `Z` (2), `C₁` the constant of Lemma 2, `C₂` that of `exists_sum_osc_le`; `δ₀ = min(1,(4C₁C₂)^{-1/2})`. Fix `L`; let `P : ℝ^{m_L} → E_L` be a linear right inverse of the evaluation at `Z` with `∫(Pc)² ≤ (C₁/k_L)∑c²`: `exists_linear_interpolation`. Let `R'` be the evaluation at `z'`. `‖R'Pc - c‖² = ∑(Pc(z'_j)-Pc(z_j))² ≤ C₂δ²k_L∫(Pc)² ≤ (1/4)∑c²`. So `R'P` is invertible with inverse of norm `≤ 2`, and `f = P(R'P)^{-1}c` interpolates `c` at `z'` with `∫f² ≤ 4(C₁/k_L)∑c²`.
Alternative without linearity of `P`: iterate: `c⁰=c`, `f^n` interpolates `c^n` on `Z`, `c^{n+1}_j = c^n_j - f^n(z'_j)`; `‖c^{n+1}‖ ≤ ‖c^n‖/2`; or: the bound shows that the map `R'` is onto, because its image is at distance `≤ ‖c‖/2` from every `c`; the norm then needs the least-norm interpolant anyway. The card condition is the same as for `Z`.
4. `proposition2` (proof of the paper with one change). The paper uses the Bochner–Riesz kernel `S_L^N` with `N+1 > m` and the estimate (1), which is false for `N > m` (NOTEBOOK A.1). We use the kernel `S(z,w) = S.kernel β L z w`, `β` a cut-off with `ε=1/2`; the only properties used are the decay (Lemma 1), `S(z,z) ≥ cL^m` (`exists_le_kernel_diag`) and `|β| ≤ 1`.
For `v ∈ ℝ^{m_L}` let `Tv(z) = ∑_j v_j S(z_j,z)/S(z_j,z_j) ∈ E_L`, and `w_k = Tv(z_k) - v_k = ∑_{j≠k} v_j S(z_j,z_k)/S(z_j,z_j)`. With `N=m+1`, `exists_sum_offDiag_le` gives `∑_{j≠k}|S(z_j,z_k)/S(z_j,z_j)| ≤ C/R`, and the same for the sum over `k` for fixed `j`. By interpolation (`integral_sq_sum_le` with the counting measure)
`∑w_k² ≤ (C/R)²∑v_j² ≤ (1/4)∑v_j²` for `R ≥ R₀ = max(2,2C)`. So `v ↦ (Tv(z_k))_k` is invertible, with inverse of norm `≤ 2`. Norm of `Tv`: for `g ∈ E_L`, `∫Tv·g = ∑_j v_j (Bg)(z_j)/S(z_j,z_j)`, `|.| ≤ (C/L^m)(∑v²)^{1/2}(∑|Bg(z_j)|²)^{1/2} ≤ C(k_L^{-1}∑v²)^{1/2}‖g‖`, by `exists_sum_sq_le` with `s = 1 ≤ R` and
`integral_transform_sq_le`. Take `g = Tv`. The constants do not depend on `L`; so the family is interpolating with uniform bounds.

## Implementation notes

`lemma2` does not need `E L` to be finite dimensional. Its bound at a fixed `L` is
`exists_bound_at`. `theorem4` inverts the evaluation by injectivity. `proposition2` is split into the
Schur test `sum_sq_le_of_schur` and the norm bound `integral_sq_sum_kernel_le`.
