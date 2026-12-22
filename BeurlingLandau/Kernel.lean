/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Basics
public import BeurlingLandau.Multiplier
public import BeurlingLandau.Summation

/-!
# The kernel estimates from finite propagation speed

**Lemma 1** and its Lipschitz version for a complete spectral system, from three facts: finite
propagation speed of
`cos (t √Δ)`, the bound `|f(x)|² ≤ C L^m ‖f‖²` and the bound `|f(x) - f(y)|² ≤ C L^{m+2} d(x, y)²
‖f‖²` for `f ∈ E_L`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (S : SpectralSystem M μ)

/-- The functions `φ_i` are a basis of `L²(μ)`: Parseval's identity holds. -/
def IsComplete : Prop := ∀ f : M → ℝ, MemLp f 2 μ →
    HasSum (fun i ↦ S.coef f i ^ 2) (∫ x, f x ^ 2 ∂μ)

/-- The operators `cos (t √Δ)` have propagation speed at most `c`: if the supports of `f` and `v`
are at distance at
least `r > c |t|`, then `⟨cos (t √Δ) f, v⟩ = 0`. -/
def HasPropagation (c : ℝ) : Prop :=
  ∀ f v : M → ℝ, MemLp f 2 μ → MemLp v 2 μ → ∀ t r : ℝ, c * |t| < r →
    (∀ x y, f x ≠ 0 → v y ≠ 0 → r ≤ dist x y) →
      ∑' i, Real.cos (t * S.lam i) * S.coef f i * S.coef v i = 0

/-- `|f(x)|² ≤ C L^m ‖f‖₂²` for `f ∈ E_L`. -/
def HasSupBound (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x, f x ^ 2 ≤ C * L ^ m * ∫ y, f y ^ 2 ∂μ

/-- `|f(x) - f(y)|² ≤ C L^{m+2} d(x, y)² ‖f‖₂²` for `f ∈ E_L`. -/
def HasLipschitzBound (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x y,
    (f x - f y) ^ 2 ≤ C * L ^ (m + 2) * dist x y ^ 2 * ∫ z, f z ^ 2 ∂μ

variable {S}

theorem IsComplete.hasSum_mul (h : S.IsComplete) {f v : M →
    ℝ} (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    HasSum (fun i ↦ S.coef f i * S.coef v i) (∫ x, f x * v x ∂μ) := by
  sorry

/-- Riesz–Fischer: a bounded multiplier acts on `L²(μ)`. -/
theorem IsComplete.exists_multiplier (h : S.IsComplete) {f : M → ℝ} (hf : MemLp f 2 μ) {a : S.ι →
    ℝ} {A : ℝ}
    (ha : ∀ i, |a i| ≤ A) : ∃ U : M → ℝ, MemLp U 2 μ ∧ ∀ i, S.coef U i = a i * S.coef f i := by
  sorry

theorem HasSupBound.diag_le {m : ℕ} (h : S.HasSupBound m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z, S.K L z z ≤ C * L ^ m := by
  sorry

variable [μ.IsOpenPosMeasure]

/-- **Lemma 1.** -/
theorem kernel_decay_of_propagation {c : ℝ} (hc : 0 < c) (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c) {m : ℕ}
    (hsup : S.HasSupBound m) {H : ℝ → ℝ} (hH : IsMultiplier H) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ z w : M, |S.kernel H L z w| ≤ C * L ^ m / (1 + L * dist z w) ^ N := by
  sorry

/-- The Lipschitz version of **Lemma 1**. -/
theorem kernel_lipschitz_of_propagation {c : ℝ} (hc : 0 < c) (hcomp : S.IsComplete)
    (hprop : S.HasPropagation c)
    {m : ℕ} (hsup : S.HasSupBound m) (hlip : S.HasLipschitzBound m) {H : ℝ →
      ℝ} (hH : IsMultiplier H) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ z z' w : M, dist z z' ≤ 1 / L →
      |S.kernel H L z w - S.kernel H L z' w| ≤
        C * L ^ m * (L * dist z z') / (1 + L * dist z w) ^ N := by
  sorry

end SpectralSystem

end BL
