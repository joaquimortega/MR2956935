/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.PlancherelPolya

/-!
# Interpolating families

Section 3.1: stable interpolation (Lemma 2), interpolating families are uniformly separated
(Proposition 1), stability
under small perturbations (Theorem 4) and very sparse families are interpolating (Proposition 2).
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {E : ℝ → Submodule ℝ (M → ℝ)}

/-- **Lemma 2.** Interpolation can be done with control of the norm, uniformly in `L`. -/
theorem IsInterpolating.lemma2 [∀ L, FiniteDimensional ℝ (E L)]
    (hint : ∀ L, ∀ f ∈ E L, ∀ g ∈ E L, Integrable (fun x ↦ f x * g x) μ)
    {Z : TriangularFamily M} (hZ : IsInterpolating μ E Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) →
      ℝ, ∃ f ∈ E L, (∀ j, f (Z.pt L j) = c j) ∧
      ∫ x, f x ^ 2 ∂μ ≤ C / (finrank ℝ (E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2 := by
  sorry

end

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- **Proposition 1.** Interpolating families are uniformly separated. -/
theorem proposition1 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    Z.UniformlySeparated := by
  sorry

/-- Interpolation with a linear operator of bounded norm (the interpolants of least norm). -/
theorem exists_linear_interpolation {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∃ P : (Fin (Z.card L) → ℝ) →ₗ[ℝ] S.E L,
      ∀ c, (∀ j, (P c : M → ℝ) (Z.pt L j) = c j) ∧
        ∫ x, (P c : M → ℝ) x ^ 2 ∂μ ≤ C / (finrank ℝ (S.E L) : ℝ) * ∑ j, c j ^ 2 := by
  sorry

/-- **Theorem 4.** A small perturbation of an interpolating family is interpolating. -/
theorem theorem4 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (z' L j) (Z.pt L j) < δ / L) →
        IsInterpolating μ S.E ⟨Z.card, z'⟩ := by
  sorry

/-- **Proposition 2.** If the points are separated by `R / L` with `R` large, the family is
interpolating. -/
theorem proposition2 (h : S.IsLocalized m) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ Z : TriangularFamily M,
      (∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (S.E L)) → Z.IsSeparated R →
        IsInterpolating μ S.E Z := by
  sorry

end SpectralSystem.IsLocalized

end BL
