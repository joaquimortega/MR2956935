/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.PlancherelPolya

/-!
# Marcinkiewicz–Zygmund families

Section 3.2: a Marcinkiewicz–Zygmund family contains a uniformly separated one (Theorem 5),
stability under small
perturbations (Theorem 6), and very dense families (Theorem 7).
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- The condition `m_L ≥ k_L` of Definition 2 follows from the lower inequality. -/
theorem finrank_le_card_of_le {L : ℝ} {n : ℕ} {x : Fin n → M} {C : ℝ}
    (hC : ∀ f ∈ S.E L, ∫ y, f y ^ 2 ∂μ ≤ C * ∑ j, f (x j) ^ 2) : finrank ℝ (S.E L) ≤ n := by
  sorry

/-- **Theorem 5.** -/
theorem theorem5 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsMZ μ S.E Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ IsMZ μ S.E Z' := by
  sorry

/-- **Theorem 6.** -/
theorem theorem6 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsMZ μ S.E Z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (⟨Z.card, z'⟩ : TriangularFamily M).UniformlySeparated →
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (Z.pt L j) (z' L j) < ε / L) → IsMZ μ S.E ⟨Z.card, z'⟩ := by
  sorry

/-- A dense family with the upper inequality is a Marcinkiewicz–Zygmund family. -/
theorem exists_isMZ_of_isDense (h : S.IsLocalized m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Z : TriangularFamily M, Z.IsDense ε →
      PlancherelPolya μ S.E Z → IsMZ μ S.E Z := by
  sorry

/-- **Theorem 7.** An `ε`-dense family with `ε ≤ ε₀` has a uniformly separated subfamily that is
`2ε`-dense, and this
subfamily is a Marcinkiewicz–Zygmund family if `2ε ≤ ε₀`. (`ε̃ = 2ε` in the paper.) -/
theorem theorem7 (h : S.IsLocalized m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Z : TriangularFamily M, Z.IsDense ε →
      ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ Z'.IsDense (2 * ε) ∧
        (2 * ε ≤ ε₀ → IsMZ μ S.E Z') := by
  sorry

end SpectralSystem.IsLocalized

end BL
