# M02 — `Basics.lean` (Section 1)
Depends on: `Defs`, `System`.
`M` is compact and `μ` finite, so every continuous function, and every product of them, is integrable (`Continuous.integrable_of_hasCompactSupport` or `ContinuousOn.integrableOn_compact`).

1. `exists_isCutoff`: `β(x) = Real.smoothTransition ((1 - x²)/(1 - (1-ε)²))`. Even and smooth; `0 ≤ β ≤ 1`; for `|x| ≥ 1` the argument is `≤ 0`, so `β = 0`; for `|x| ≤ 1-ε` it is `≥ 1`, so `β = 1`; on `[0,∞)` the argument decreases and
`smoothTransition` is monotone. (`Real.smoothTransition.zero_of_nonpos`, `one_of_one_le`, `Real.smoothTransition.monotone` or prove it.)
   `IsCutoff.pos`: if `ε ≤ 0`, then `|1| ≤ 1-ε`, so `β(1) = 1`, but `β(1) = 0`.
2. `finiteDimensional_E`: span of a finite set. `finrank_E`: the `φ_i`, `λ_i ≤ L`, are linearly independent, because orthonormal: if `∑ c_i φ_i = 0`, multiply by `φ_j` and integrate. (`finrank_span_set_eq_card` / `finrank_span_eq_card`.)
3. `eq_sum_coef`, `coef_sum`: `f ∈ span` gives `f = ∑ c_i φ_i` (`Submodule.mem_span_image_iff…`, `mem_span_finset`), and `coef f j = c_j`.
4. `integral_sq_eq_sum`: expand and integrate. `reproducing`: `∫ K_L(z,w) f(w) dw = ∑ φ_i(z) coef f i`.
5. `integral_K_diag`: `∑_i ∫ φ_i² = #idx`. `integral_K_sq`, `integral_kernel_sq`: `∫ (∑ a_i φ_i(z) φ_i(w))² dw = ∑ a_i² φ_i(z)²`.
6. `transform_eq_sum`: exchange of a finite sum and the integral (`f` integrable, `φ_i` bounded).
7. `transform_two_mul`: `λ_i ≤ L` gives `λ_i/(2L) ≤ 1/2 = 1 - 1/2`, so `β = 1` there; the terms with `L < λ_i ≤ 2L` have `coef f i = 0`.
8. `K_le_kernel`, `kernel_le_K`, `K_mono`: compare the sums term by term, all terms are `≥ 0`; `β(λ_i/L) = 1` if `λ_i ≤ L(1-ε)`; `idx (L(1-ε)) ⊆ idx L` because `0 < ε` (`IsCutoff.pos`).

## Implementation notes

The cut-off is the one of item 1. `Basics` also holds the facts about `E_L` used by several later
files: integrability of continuous functions on `M`, membership and continuity of the kernels,
integrability of products, and `eq_zero_of_integral_sq_nonpos`.
