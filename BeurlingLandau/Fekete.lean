/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Interpolation
public import BeurlingLandau.Sampling

/-!
# Fekete points

Section 5.1: existence of Fekete points, Lagrange functions, and the relation of Fekete families
with
Marcinkiewicz–Zygmund families (Theorem 9) and interpolating families (Theorem 10).
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]

/-- Fekete points exist. -/
theorem exists_isFekete (V : Submodule ℝ (M →
    ℝ)) [FiniteDimensional ℝ V] (hV : ∀ f ∈ V, Continuous f) :
    ∃ z : Fin (finrank ℝ V) → M, IsFekete V z := by
  sorry

omit [TopologicalSpace M] [CompactSpace M] [Nonempty M] in
/-- The Lagrange functions of a set of Fekete points: they are in `V`, `l_i(z_j) = δ_ij` and `|l_i|
≤ 1`. -/
theorem IsFekete.exists_lagrange {V : Submodule ℝ (M → ℝ)} {n : ℕ} {z : Fin n →
    M} (hz : IsFekete V z) :
    ∃ l : Fin n → M → ℝ, (∀ i, l i ∈ V) ∧ (∀ i j, l i (z j) = if i = j then 1 else 0) ∧
      (∀ i x, |l i x| ≤ 1) ∧
      ∀ f ∈ V, ∀ x, f x = ∑ j, f (z j) * l j x := by
  sorry

end

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- Fekete families are uniformly separated (first part of the proof of Theorem 9). -/
theorem uniformlySeparated_of_isFeketeFamily (h : S.IsLocalized m) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily S.E Z) : Z.UniformlySeparated := by
  sorry

/-- **Theorem 9.** If the system is admissible and `Z` is a Fekete family, then `𝒵_ε(L) = 𝒵((1 + ε)
L)` is a
Marcinkiewicz–Zygmund family. (Without the integer part of the paper.) -/
theorem theorem9 (h : S.IsLocalized m) (hS : IsAdmissible S.E) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily S.E Z)
    {ε : ℝ} (hε : 0 < ε) :
    IsMZ μ S.E ⟨fun L ↦ Z.card ((1 + ε) * L), fun L ↦ Z.pt ((1 + ε) * L)⟩ := by
  sorry

/-- **Theorem 10.** If the system is admissible and `𝒵(L)` are Fekete points of degree `L` for `L ≥
1 - ε`, then
`𝒵_{-ε}(L) = 𝒵((1 - ε) L)` is an interpolating family. -/
theorem theorem10 (h : S.IsLocalized m) (hS : IsAdmissible S.E) {Z : TriangularFamily M} {ε : ℝ}
    (hε : 0 < ε)
    (hε1 : ε < 1) (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (S.E L) (Z.pt L)) :
    IsInterpolating μ S.E ⟨fun L ↦ Z.card ((1 - ε) * L), fun L ↦ Z.pt ((1 - ε) * L)⟩ := by
  sorry

end SpectralSystem.IsLocalized

end BL
