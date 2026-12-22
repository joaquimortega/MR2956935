# M12 — `Remarks.lean` (Remarks 2, 3; complex functions)
Depends on: M05, M06.

1. `complexSpace`: closed under the operations: real and imaginary parts. `isMZComplex_iff`: (⇒) apply to real `f` (`(f:ℂ)`); (⇐) add the inequalities for the real and the imaginary part. `isInterpolatingComplex_iff`: the same; (⇐) interpolate the real and imaginary parts of the data.
2. `remark2`. `∫f(w)K_L(z,w)dw = f(z)`, so the middle term is `∑f(z_j)²/K_L(z_j,z_j)`, and `K_L(z,z) ≃ L^m ≃ k_L` (`exists_diag_bounds`, `exists_finrank_bounds`). In (⇐) the cardinal condition follows from `finrank_le_card_of_le`.
3. `remark3`. Fix `L`, `V : ℝ^{m_L} → E_L`, `Vc = ∑c_jK̃_j`, `K̃_j = K_L(z_j,·)/√K_L(z_j,z_j)`. For `f∈E_L`: `∫f·Vc = ∑c_jf(z_j)/√K_L(z_j,z_j)`. The Gram matrix is symmetric.
(⇒) Upper bound: `Z` is separated (`proposition1`), so (5) holds: `∫(Vc)² = ∑c_jVc(z_j)/√K ≤ C(∑c²)^{1/2}(k_L^{-1}∑Vc(z_j)²)^{1/2} ≤ C(∑c²)^{1/2}‖Vc‖`. Lower bound: Lemma 2 with data `c_j√K_L(z_j,z_j)`: `f∈E_L`, `∫f² ≤ C∑c²` and `∑c² = ∫f·Vc ≤ ‖f‖‖Vc‖`.
(⇐) The lower bound gives linear independence of the `K̃_j`, so `m_L ≤ k_L`. Given data `v`, look for `f = Vc`: `f(z_k)/√K_k = (Gc)_k`, `G` the Gram matrix, `c⬝Gc = ‖Vc‖² ≥ C^{-1}c⬝c`; so `G` is invertible with `‖G^{-1}‖ ≤ C`; `c = G^{-1}(v_k/√K_k)`, `‖f‖² ≤ C∑c² ≤ C³∑v_k²/K_k ≤ C'/k_L∑v²`.
In the paper the left side of Remark 3 has the factor `1/k_L`; it must be deleted: for `m_L=1` the right side is `|c|²` and the left side `|c|²/k_L`.

## Implementation notes

The complex span is `complexSpace`. Remark 3 is proved through `kernelComb`, with one lemma for
each direction.
