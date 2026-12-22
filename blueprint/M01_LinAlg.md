# M01 — `LinAlg.lean`
Depends on: Mathlib only.
`hA.eigenvalues` are the eigenvalues, `hA.eigenvectorBasis` an orthonormal basis `u_i` with `A u_i = λ_i u_i`. For `v = ∑ c_i u_i`: `v ⬝ A v = ∑ λ_i c_i²`, `v ⬝ v = ∑ c_i²`.

1. `finrank_le_card_eigenvalues_ge`. Let `W` = span of the `u_i` with `λ_i < δ`, `dim W = n - #{λ_i ≥ δ}`. If `v ∈ V ∩ W`, `v ≠ 0`, then `v⬝Av = ∑_{λ_i<δ} λ_i c_i² < δ ∑ c_i²`, against the hypothesis. So `V ∩ W = 0` and
`dim V + dim W ≤ n` (`Submodule.finrank_add_finrank_le_of_disjoint`). This is the Weyl–Courant lemma quoted from Dunford–Schwartz; the index `n_L - 1` of the paper can be `n_L`.
2. `card_eigenvalues_gt_le`. Let `W` = span of the `u_i` with `λ_i > γ`. The map `v ↦ (ℓ_i v)_i`, `W → ℝ^N`, is injective: if all `ℓ_i v = 0`, `v ∈ W`, `v ≠ 0`, then `v⬝Av > γ v⬝v`. So `#{λ_i>γ} = dim W ≤ N`.
3. The trace is `∑ λ_i` (`Matrix.IsHermitian.trace_eq_sum_eigenvalues`), `tr A² = ∑ λ_i²` (spectral theorem, or `trace` of the conjugated diagonal matrix).
`trace_sub_le_card_eigenvalues_gt`: for each `λ ∈ [0,1]`: `λ - λ(1-λ)/(1-γ) ≤ 1_{λ>γ}`. If `λ ≤ γ`, then `(1-λ)/(1-γ) ≥ 1`, so the left side is `≤ 0`. If `λ > γ`, it is `≤ λ ≤ 1`. Sum over `i`.
4. `card_eigenvalues_ge_le_trace_add`: `1_{λ≥δ} ≤ λ + λ(1-λ)/δ`: the right side is `≥ 0`, and if `λ ≥ δ` it is `≥ λ + (1-λ) = 1`.

## Implementation notes

The results are computed in the coordinates of `hA.eigenvectorBasis`
(`dotProduct_sum_eigenvectors`). Tau Ceti has related inertia lemmas
(`TauCeti.Analysis.Matrix.Eigenvalues.Inertia`), but that module is not compiled in this project.
