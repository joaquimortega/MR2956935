/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Defs

/-!
# Sums with decaying weights

If the sums of `a i ≥ 0` over `x i ≤ Λ` are at most `B Λ^p`, the sums with a weight `W (x i / L)`
that decays are at most
a constant times `B L^p`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

theorem exists_sum_weight_le (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (x a : ι → ℝ) (A B : ℝ) (W : ℝ → ℝ), (∀ i, 0 ≤ x i) →
      (∀ i, 0 ≤ a i) → 0 ≤ A →
      0 ≤ B → (∀ Λ : ℝ, 1 ≤ Λ → ∀ F : Finset ι, (∀ i ∈ F, x i ≤ Λ) → ∑ i ∈ F, a i ≤ B * Λ ^ p) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ W t ∧ W t ≤ A / (1 + t) ^ (p + 2)) →
      ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 ≤ R → ∀ F : Finset ι, (∀ i ∈ F, R * L ≤ x i) →
        ∑ i ∈ F, W (x i / L) * a i ≤ C * A * B * L ^ p / (1 + R) := by
  sorry

end BL
