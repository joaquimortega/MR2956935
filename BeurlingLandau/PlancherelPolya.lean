/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Estimates

/-!
# Oscillation of band-limited functions and the Plancherel–Pólya theorem

The functions of `E_L` oscillate little on balls of radius `1/L` (Bernstein's inequality (4), in
Lipschitz form), and
Theorem 3: the inequality (5) characterizes the finite unions of uniformly separated families.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- Pointwise bound: `|f(x)| ≤ C L^{m/2} ‖f‖₂` for `f ∈ E_L`. -/
theorem exists_sq_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x, f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ := by
  sorry

/-- **Bernstein's inequality** (4) in Lipschitz form: `|f(x) - f(y)| ≤ C L d(x, y) ‖f‖_∞` for `f ∈
E_L`. -/
theorem exists_bernstein (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x y, |f x - f y| ≤ C * L * dist x y * B := by
  sorry

/-- The estimate of [14, Proposition 3.4] in Lipschitz form: `|f(x) - f(y)|² ≤ C k_L (L d(x, y))²
‖f‖₂²`. -/
theorem exists_bernstein_L2 (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x y,
      (f x - f y) ^ 2 ≤ C * finrank ℝ (S.E L) * (L * dist x y) ^ 2 * ∫ z, f z ^ 2 ∂μ := by
  sorry

/-- `|f(z)|² ≤ C ∫ L^m (1 + L d(z, w))^{-N} |f(w)|² dμ(w)` for `f ∈ E_L` and `N > m`. -/
theorem exists_sq_le_integral_decay (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ z : M,
      f z ^ 2 ≤ C * ∫ w, L ^ m / (1 + L * dist z w) ^ N * f w ^ 2 ∂μ := by
  sorry

/-- Sums of the oscillation over separated points: if `d(z_j, z'_j) ≤ δ/L`, `δ ≤ 1`, and the `z_j`
are separated by
`s/L`, then `(1/k_L) ∑ |f(z_j) - f(z'_j)|² ≤ C δ² ‖f‖₂²`, with `C` depending on `s`. -/
theorem exists_sum_osc_le (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x x' : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (∀ j, dist (x j) (x' j) ≤ δ / L) →
        ∀ f ∈ S.E L, (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j,
          (f (x j) - f (x' j)) ^ 2 ≤ C * δ ^ 2 * ∫ y, f y ^ 2 ∂μ := by
  sorry

/-- The integral version, with a constant that depends only on `S`: if `p` moves the points less
than `δ/L`, then
`∫ |f - f ∘ p|² ≤ C δ² ‖f‖₂²`. -/
theorem exists_integral_osc_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ p : M → M, Measurable p → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (∀ x, dist x (p x) ≤ δ / L) → ∀ f ∈ S.E L,
        ∫ x, (f x - f (p x)) ^ 2 ∂μ ≤ C * δ ^ 2 * ∫ y, f y ^ 2 ∂μ := by
  sorry

/-- The upper inequality for separated points, with a constant that depends only on the separation.
-/
theorem exists_sum_sq_le (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j →
      s / L ≤ dist (x i) (x j)) →
      ∀ f ∈ S.E L, (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j, f (x j) ^ 2 ≤ C * ∫ y, f y ^ 2 ∂μ := by
  sorry

/-- If (5) holds, the balls of a certain radius `δ/L` contain at most `N` points. -/
theorem exists_card_ball_le_of_plancherelPolya (h : S.IsLocalized m) {Z : TriangularFamily M}
    (hZ : PlancherelPolya μ S.E Z) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ w : M, Nat.card {j // Z.pt L j ∈ Metric.ball w (δ / L)} ≤ N := by
  sorry

/-- **Theorem 3** (Plancherel–Pólya). -/
theorem theorem3 (h : S.IsLocalized m) (Z : TriangularFamily M) :
    Z.FiniteUnionSeparated ↔ PlancherelPolya μ S.E Z := by
  sorry

end SpectralSystem.IsLocalized

end BL
