# M06 — `Sampling.lean` (Section 3.2)
Depends on: M04. The paper refers to [11, Theorem 4.7] for the proofs; these are the standard arguments.

1. `finrank_le_card_of_le`: the evaluation `E_L → ℝ^n` is injective: if `f(x_j)=0` for all `j`, `∫f² ≤ 0`, so all the coefficients vanish (`integral_sq_eq_sum`) and `f=0`.
2. Maximal separated subsets. For a finite set of indices and `r>0` there is `J ⊂ Fin n` with `d(x_i,x_j) ≥ r` for `i≠j` in `J` and for every `i` some `p(i) ∈ J` with `d(x_i,x_{p(i)}) < r` (a maximal subset; `Finset.exists_maximal`). Reindex `J` by `Fin J.card` (`J.orderEmbOfFin`).
3. `theorem5`. `Z` satisfies (5) (its lower inequality), so (`theorem3`) it is a finite union of `K` families separated with constant `s`, and balls of radius `δ₀/L` have at most `N` points. Let `ε ≤ min(δ₀,1)`, `Z'` a maximal `ε/L`-separated subfamily, `p` as in 2. For `f ∈ E_L`:
`∑_j f(z_j)² ≤ 2∑_j f(z_{p(j)})² + 2∑_j(f(z_j)-f(z_{p(j)}))² ≤ 2N∑_{i∈J}f(z_i)² + 2KC_sε²k_L∫f²`, by `exists_sum_osc_le` on each colour. The M–Z inequality of `Z`: `∫f² ≤ (C/k_L)∑_jf(z_j)²`. If `2CKC_sε² ≤ 1/2`: `∫f² ≤ (4CN/k_L)∑_{i∈J}f(z_i)²`. The other inequality: `Z' ⊂ Z`. Cardinal: 1.
4. `theorem6`. As in 3, with `K`, `s` of `Z`: `∑f(z_j)² ≤ 2∑f(z'_j)² + 2KC_sε²k_L∫f²`. This gives `∫f² ≤ (4C/k_L)∑f(z'_j)²` for `ε ≤ ε₀`. The upper inequality: `exists_sum_sq_le` for `Z'`. Same cardinal.
5. `exists_isMZ_of_isDense`. Let `p : M → M`, `p(x)` = the point `z_j` with the least index `j` such that `d(x,z_j) < ε/L`; the cells `V_j = {x : p(x) = z_j \text{ through } j}` are Borel (finite Boolean combinations of open balls) and partition `M`. `μ(V_j) ≤ C(ε/L)^m ≤ C/L^m ≤ C'/k_L` for `ε ≤ 1`. By `exists_integral_osc_le`,
`∫f² ≤ 2∫(f-f∘p)² + 2∫(f∘p)² ≤ 2Cε²∫f² + 2∑_jμ(V_j)f(z_j)²`. If `2Cε₀² ≤ 1/2`: `∫f² ≤ (C''/k_L)∑_jf(z_j)²`. `ε₀` depends only on `S`. The upper inequality is the hypothesis; the cardinal: 1.
6. `theorem7`. `ε₀` of 5 (and `≤1`). `Z'` = maximal `ε/L`-separated subfamily. It is `2ε`-dense: if `d(ξ,z_j) ≤ r < ε/L` and `d(z_j,z_{p(j)}) ≤ r' < ε/L` with `r'` the maximum over the finite set of `j`, then `d ≤ r+r' < 2ε/L`. It is separated, so it satisfies (5), and 5 applies if `2ε ≤ ε₀`.

## Implementation notes

The maximal separated subfamilies of `theorem5` and `theorem7` come from
`exists_maximal_separated_family`; the measurable choice of a near point in `exists_isMZ_of_isDense`
is `exists_measurable_choice`. `ε ≤ ε₀` is not needed for the subfamily in `theorem7`.
