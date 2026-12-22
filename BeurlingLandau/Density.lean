/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Technical

/-!
# The density theorem

Theorem 8 (Theorem 1 of the introduction) for a localized spectral system.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- The estimate behind the first part of Theorem 8: for a uniformly separated
Marcinkiewicz–Zygmund family, for each
`η > 0`, if `R` is large and then `L` is large, all the balls `B(ξ, R/L)` contain at least `(1 - η)
k_L vol(B) / vol(M)`
points. -/
theorem exists_count_lower (h : S.IsLocalized m) (hm : 1 ≤
    m) {Z : TriangularFamily M} (hsep : Z.UniformlySeparated)
    (hZ : IsMZ μ S.E Z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (1 - η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) ≤
        (Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) := by
  sorry

/-- The estimate behind the second part of Theorem 8. -/
theorem exists_count_upper (h : S.IsLocalized m) (hm : 1 ≤ m) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ S.E Z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) ≤
        (1 + η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) := by
  sorry

theorem one_le_lowerDensity (h : S.IsLocalized m) (hm : 1 ≤
    m) {Z : TriangularFamily M} (hsep : Z.UniformlySeparated)
    (hZ : IsMZ μ S.E Z) : 1 ≤ lowerDensity μ S.E Z := by
  sorry

/-- **Theorem 8**, first part. -/
theorem theorem8_sampling (h : S.IsLocalized m) (hm : 1 ≤
    m) {Z : TriangularFamily M} (hZ : IsMZ μ S.E Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ IsMZ μ S.E Z' ∧
      1 ≤ lowerDensity μ S.E Z' := by
  sorry

/-- **Theorem 8**, second part. -/
theorem theorem8_interpolation (h : S.IsLocalized m) (hm : 1 ≤ m) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ S.E Z) : Z.UniformlySeparated ∧ upperDensity μ S.E Z ≤ 1 := by
  sorry

end SpectralSystem.IsLocalized

end BL
