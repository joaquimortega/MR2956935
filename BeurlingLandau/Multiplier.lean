/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.System

/-!
# Fourier representation of the multipliers

A multiplier `H` is written as `Φ₀(x)² ∫ g(t) cos (t x) dt`, where `Φ₀` is the Fourier transform of
an even smooth function
supported in `[-1, 1]` (so that `Φ₀(√Δ / L)` has propagation of order `1/L`) and `g` decays fast.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

/-- The auxiliary function `Φ₀(x) = ∫_{-1}^{1} η(t) cos (t x) dt`. -/
structure IsLocalizer (η Φ : ℝ → ℝ) : Prop where
  continuous : Continuous η
  eq_zero : ∀ t, 1 ≤ |t| → η t = 0
  eq_integral : ∀ x, Φ x = ∫ t, η t * Real.cos (t * x)
  pos : ∀ x, |x| ≤ 1 → 0 < Φ x
  even : ∀ x, Φ (-x) = Φ x
  contDiff : ContDiff ℝ ∞ Φ
  decay : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, |Φ x| ≤ C / (1 + |x|) ^ N

theorem exists_isLocalizer : ∃ η Φ, IsLocalizer η Φ := by
  sorry

/-- The representation of a multiplier. -/
theorem IsMultiplier.exists_fourier {H : ℝ → ℝ} (hH : IsMultiplier H) {η Φ : ℝ →
    ℝ} (hΦ : IsLocalizer η Φ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t, |g t| ≤ C / (1 + |t|) ^ N) ∧
      ∀ x, H x = Φ x ^ 2 * ∫ t, g t * Real.cos (t * x) := by
  sorry

end BL
