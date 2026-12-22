/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Linear algebra: counting eigenvalues

Comparison of dimensions with the number of large eigenvalues of a symmetric matrix (the
Weyl–Courant lemma in the
form used in Lemmas 3 and 4), and the two inequalities between the number of large eigenvalues, the
trace and the
trace of the square in the proof of Theorem 8.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- If `⟪A v, v⟫ ≥ δ ‖v‖²` on a subspace `V`, at least `dim V` eigenvalues are `≥ δ`. -/
theorem finrank_le_card_eigenvalues_ge (hA : A.IsHermitian) (V : Submodule ℝ (n → ℝ)) {δ : ℝ}
    (h : ∀ v ∈ V, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ A.mulVec v) :
    finrank ℝ V ≤ Nat.card {i // δ ≤ hA.eigenvalues i} := by
  sorry

/-- If `⟪A v, v⟫ ≤ γ ‖v‖²` on the common zeros of `N` linear functionals, at most `N` eigenvalues
are `> γ`. -/
theorem card_eigenvalues_gt_le (hA : A.IsHermitian) {N : ℕ} (ℓ : Fin N → (n → ℝ) →ₗ[ℝ] ℝ) {γ : ℝ}
    (h : ∀ v, (∀ i, ℓ i v = 0) → v ⬝ᵥ A.mulVec v ≤ γ * (v ⬝ᵥ v)) :
    Nat.card {i // γ < hA.eigenvalues i} ≤ N := by
  sorry

/-- `#{λ_j > γ} ≥ tr A - (tr A - tr A²) / (1 - γ)` if `0 ≤ λ_j ≤ 1` and `0 ≤ γ < 1`. -/
theorem trace_sub_le_card_eigenvalues_gt (hA : A.IsHermitian) (h0 : ∀ i, 0 ≤ hA.eigenvalues i)
    (h1 : ∀ i, hA.eigenvalues i ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    A.trace - 1 / (1 - γ) * (A.trace - (A * A).trace) ≤
      (Nat.card {i // γ < hA.eigenvalues i} : ℝ) := by
  sorry

/-- `#{λ_j ≥ δ} ≤ tr A + (tr A - tr A²) / δ` if `0 ≤ λ_j ≤ 1` and `δ > 0`. -/
theorem card_eigenvalues_ge_le_trace_add (hA : A.IsHermitian) (h0 : ∀ i, 0 ≤ hA.eigenvalues i)
    (h1 : ∀ i, hA.eigenvalues i ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    (Nat.card {i // δ ≤ hA.eigenvalues i} : ℝ) ≤ A.trace + 1 / δ * (A.trace - (A * A).trace) := by
  sorry

end BL
