/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Defs

/-!
# Gaussian functions with frozen coefficients

Computations in a finite-dimensional space `E` with a basis `e`. The function
`(4πs)^{-n/2} exp (-⟨G(y)(x - y), x - y⟩ / 4s)` is an approximate solution of the heat equation of
an operator
`∑ (G⁻¹)_{ij} ∂_i ∂_j + ∑ b_j ∂_j`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (e : Basis (Fin n) ℝ E)

/-- The quadratic form with matrix `A` in the basis `e`. -/
noncomputable def quadForm (A : Matrix (Fin n) (Fin n) ℝ) (v : E) : ℝ := ∑ i, ∑ j,
    A i j * e.repr v i * e.repr v j

/-- The Gaussian function `(4πs)^{-n/2} exp (-⟨A v, v⟩ / 4s)`. -/
noncomputable def gaussian (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (v : E) : ℝ :=
  (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-quadForm e A v / (4 * s))

variable {e}

theorem integral_gaussian [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : Matrix
    (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {s : ℝ} (hs : 0 < s) :
    Integrable (gaussian e A s) e.addHaar ∧ ∫ v, gaussian e A s v ∂e.addHaar = (√A.det)⁻¹ := by
  sorry

/-- The square of a Gaussian function is a Gaussian function at the time `s / 2`. -/
theorem gaussian_sq (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    gaussian e A s v ^ 2 = (8 * Real.pi * s) ^ (-(n : ℝ) / 2) * gaussian e A (s / 2) v := by
  sorry

/-- The time derivative of the Gaussian function. -/
noncomputable def gaussianDeriv (e : Basis (Fin n) ℝ E) (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (v : E) : ℝ :=
  (quadForm e A v / (4 * s ^ 2) - n / (2 * s)) * gaussian e A s v

theorem hasDerivAt_gaussian (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 < s) (v : E) :
    HasDerivAt (fun s ↦ gaussian e A s v) (gaussianDeriv e A s v) s := by
  sorry

theorem contDiff_gaussian [FiniteDimensional ℝ E] (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    ContDiff ℝ ∞ (gaussian e A s) := by
  sorry

/-- Uniform Gaussian bounds for `y` in a compact set. -/
theorem exists_gaussian_le [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {G : E →
    Matrix (Fin n) (Fin n) ℝ}
    (hG : ContinuousOn G K) (hpos : ∀ y ∈ K, (G y).PosDef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 < s → ∀ v : E,
      gaussian e (G y) s v ≤ C * s ^ (-(n : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s) := by
  sorry

/-- The main estimate: `(∂_s - 𝓛) (χ(x - y) Γ_s(x - y))` is at most `C s^{-1/2} s^{-n/2} exp (-c |x
- y|² / s)`. -/
theorem exists_heat_error_le [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (hU : IsCompact U)
    (hconv : Convex ℝ U) {G : E → Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ y ∈ U, (G y).PosDef)
    (hG : ∀ i j, ∃ V, IsOpen V ∧ U ⊆ V ∧ ContDiffOn ℝ 1 (fun y ↦ G y i j) V) {b : E → Fin n →
      ℝ} (hb : ContinuousOn b U)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {r : ℝ} (hr : 0 < r)
      (hχ1 : ∀ v, ‖v‖ ≤ r → χ v = 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x ∈ U,
      |χ (x - y) * gaussianDeriv e (G y) s (x - y) -
        (∑ i, ∑ j, (G x)⁻¹ i j *
            fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ χ (u - y) * gaussian e (G y) s (u - y)) z
              (e j)) x (e i) +
          ∑ j, b x j * fderiv ℝ (fun u ↦ χ (u - y) * gaussian e (G y) s (u - y)) x (e j))| ≤
        C * s ^ (-(1 : ℝ) / 2) * s ^ (-(n : ℝ) / 2) * Real.exp (-c * ‖x - y‖ ^ 2 / s) := by
  sorry

end BL
