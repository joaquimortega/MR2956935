/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Defs

/-!
# The Tauberian theorem of Karamata, uniformly in a parameter

If `t^γ ∑ a_i(y) e^{-t x_i} → κ` as `t → 0`, uniformly in `y`, then `X^{-γ} ∑_{x_i ≤ X} a_i(y) → κ
/ Γ(γ + 1)` as `X → ∞`,
uniformly in `y`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

theorem karamata_uniform {Y ι : Type*} {a : Y → ι → ℝ} (ha : ∀ y i, 0 ≤ a y i) {x : ι →
    ℝ} (hx : ∀ i, 0 ≤ x i)
    (hfin : ∀ X : ℝ, {i | x i ≤ X}.Finite) {κ γ : ℝ} (hγ : 0 < γ)
    (hsum : ∀ y, ∀ t : ℝ, 0 < t → Summable fun i ↦ a y i * Real.exp (-t * x i))
    (h : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y,
      |t ^ γ * ∑' i, a y i * Real.exp (-t * x i) - κ| ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ y,
      |∑ i ∈ (hfin X).toFinset, a y i - κ / Real.Gamma (γ + 1) * X ^ γ| ≤ η * X ^ γ := by
  sorry

end BL
