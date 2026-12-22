/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Density

/-!
# Remarks 2 and 3, and complex functions

The definitions in terms of the normalized reproducing kernels (frames and Riesz sequences), and
the equivalence of
the real definitions with those for complex-valued functions.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section Complex

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) (E : ℝ → Submodule ℝ (M → ℝ))

/-- The complex-valued functions with real and imaginary parts in `V`: the complex span of `V`. -/
def complexSpace (V : Submodule ℝ (M → ℝ)) : Submodule ℂ (M → ℂ) where
  carrier := {f | (fun x ↦ (f x).re) ∈ V ∧ (fun x ↦ (f x).im) ∈ V}
  add_mem' := by sorry
  zero_mem' := by sorry
  smul_mem' := by sorry

/-- Definition 2 for complex-valued functions. -/
def IsMZComplex (Z : TriangularFamily M) : Prop :=
  (∀ L : ℝ, 1 ≤ L → finrank ℝ (E L) ≤ Z.card L) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ complexSpace (E L),
    C⁻¹ / (finrank ℝ (E L) : ℝ) * ∑ j, ‖f (Z.pt L j)‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ ∧
    ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C / (finrank ℝ (E L) : ℝ) * ∑ j, ‖f (Z.pt L j)‖ ^ 2

/-- Definition 3 for complex-valued functions. -/
def IsInterpolatingComplex (Z : TriangularFamily M) : Prop :=
  (∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (E L)) ∧
  ∀ c : (L : ℝ) → Fin (Z.card L) → ℂ,
    (∃ B : ℝ, ∀ L : ℝ, 1 ≤ L → (1 / (finrank ℝ (E L) : ℝ)) * ∑ j, ‖c L j‖ ^ 2 ≤ B) →
    ∃ f : ℝ → M → ℂ, (∀ L : ℝ, 1 ≤ L → f L ∈ complexSpace (E L)) ∧
      (∃ B : ℝ, ∀ L : ℝ, 1 ≤ L → ∫ x, ‖f L x‖ ^ 2 ∂μ ≤ B) ∧
      ∀ L : ℝ, 1 ≤ L → ∀ j, f L (Z.pt L j) = c L j

variable {μ E}

theorem isMZComplex_iff (hint : ∀ L, ∀ f ∈ E L,
    Integrable (fun x ↦ f x ^ 2) μ) (Z : TriangularFamily M) :
    IsMZComplex μ E Z ↔ IsMZ μ E Z := by
  sorry

theorem isInterpolatingComplex_iff (hint : ∀ L, ∀ f ∈ E L, Integrable (fun x ↦ f x ^ 2) μ)
    (Z : TriangularFamily M) : IsInterpolatingComplex μ E Z ↔ IsInterpolating μ E Z := by
  sorry

end Complex

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- **Remark 2.** Marcinkiewicz–Zygmund families are those whose normalized reproducing kernels
`K̃_L(z_j, ·) = K_L(z_j, ·) / ‖K_L(z_j, ·)‖₂` are frames of `E_L`, uniformly in `L`. -/
theorem remark2 (h : S.IsLocalized m) (Z : TriangularFamily M) :
    IsMZ μ S.E Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L,
      C⁻¹ * ∫ x, f x ^ 2 ∂μ ≤ ∑ j, (∫ w,
        f w * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j))) ∂μ) ^ 2 ∧
      ∑ j, (∫ w, f w * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j))) ∂μ) ^ 2 ≤ C * ∫ x,
        f x ^ 2 ∂μ := by
  sorry

/-- **Remark 3**, corrected: interpolating families are those whose normalized reproducing kernels
are Riesz sequences,
uniformly in `L`: `∑ |c_j|² ≃ ‖∑ c_j K̃_L(z_j, ·)‖₂²`. (The factor `1/k_L` of the paper is
superfluous.) -/
theorem remark3 (h : S.IsLocalized m) (Z : TriangularFamily M) :
    IsInterpolating μ S.E Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ,
      C⁻¹ * ∑ j, c j ^ 2 ≤ ∫ w, (∑ j,
        c j * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j)))) ^ 2 ∂μ ∧
      ∫ w, (∑ j, c j * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j)))) ^ 2 ∂μ ≤ C * ∑ j,
        c j ^ 2 := by
  sorry

end SpectralSystem.IsLocalized

end BL
