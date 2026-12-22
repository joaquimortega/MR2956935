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
Weyl–Courant lemma in the form used in Lemmas 3 and 4), and the two inequalities between the number
of large eigenvalues, the trace and the trace of the square in the proof of Theorem 8.

## Implementation notes

Everything is computed in the coordinates of `hA.eigenvectorBasis`. `finrank_le_card_eigenvalues_ge`
contains the proof of the Weyl–Courant lemma that the paper quotes.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- The quadratic forms of `1` and of `A` in coordinates with respect to eigenvectors. -/
private theorem dotProduct_sum_eigenvectors (hA : A.IsHermitian) {κ : Type*} [Fintype κ]
    {e : κ → n} (he : Function.Injective e) (c : κ → ℝ) :
    let v := ∑ k, c k • ⇑(hA.eigenvectorBasis (e k))
    v ⬝ᵥ v = ∑ k, c k ^ 2 ∧ v ⬝ᵥ A.mulVec v = ∑ k, hA.eigenvalues (e k) * c k ^ 2 := by
  classical
  intro v
  have horth : ∀ i j, ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis j) =
      if i = j then 1 else 0 := fun i j ↦ by
    have := hA.eigenvectorBasis.inner_eq_ite j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    simpa [eq_comm] using this
  have key : ∀ d : κ → ℝ, v ⬝ᵥ (∑ k, d k • ⇑(hA.eigenvectorBasis (e k))) = ∑ k, c k * d k := by
    intro d
    simp only [v, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, horth,
      he.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hAv : A.mulVec v = ∑ k, (hA.eigenvalues (e k) * c k) • ⇑(hA.eigenvectorBasis (e k)) := by
    simp only [v, Matrix.mulVec_sum, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul,
      mul_comm]
  refine ⟨(key c).trans (Finset.sum_congr rfl fun k _ ↦ (sq _).symm), ?_⟩
  rw [hAv, key]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Eigenvectors with different indices span a space of the expected dimension. -/
private theorem finrank_span_eigenvectors (hA : A.IsHermitian) (p : n → Prop) [DecidablePred p] :
    finrank ℝ (Submodule.span ℝ (Set.range fun i : {i // p i} ↦ ⇑(hA.eigenvectorBasis i.val))) =
      Fintype.card {i // p i} := by
  refine finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_)
  have h := (dotProduct_sum_eigenvectors hA (e := (Subtype.val : {i // p i} → n))
    Subtype.val_injective c).1
  rw [hc, zero_dotProduct] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (c k)).1 h.symm i
    (Finset.mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- A nonpositive sum `∑ w_k c_k²` with positive weights forces `c = 0`. -/
private theorem eq_zero_of_sum_mul_sq_nonpos {κ : Type*} [Fintype κ] {w c : κ → ℝ}
    (hw : ∀ k, 0 < w k) (h : ∑ k, w k * c k ^ 2 ≤ 0) : c = 0 := by
  have h0 : ∀ k ∈ Finset.univ, 0 ≤ w k * c k ^ 2 := fun k _ ↦
    mul_nonneg (hw k).le (sq_nonneg _)
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 (le_antisymm h (Finset.sum_nonneg h0)) k
    (Finset.mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (hw k).ne')

/-- The trace of a symmetric matrix is the sum of its eigenvalues. -/
private theorem trace_eq_sum (hA : A.IsHermitian) : A.trace = ∑ i, hA.eigenvalues i := by
  simpa using hA.trace_eq_sum_eigenvalues

/-- The trace of the square is the sum of the squared eigenvalues. -/
private theorem trace_mul_self_eq_sum (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [sq]

omit [DecidableEq n] in
/-- A cardinality written as a sum of indicators. -/
private theorem natCard_subtype_eq_sum (p : n → Prop) [DecidablePred p] :
    (Nat.card {i // p i} : ℝ) = ∑ i, if p i then (1 : ℝ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- If `⟪A v, v⟫ ≥ δ ‖v‖²` on a subspace `V`, at least `dim V` eigenvalues are `≥ δ`. -/
theorem finrank_le_card_eigenvalues_ge (hA : A.IsHermitian) (V : Submodule ℝ (n → ℝ)) {δ : ℝ}
    (h : ∀ v ∈ V, δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ A.mulVec v) :
    finrank ℝ V ≤ Nat.card {i // δ ≤ hA.eigenvalues i} := by
  set u : n → n → ℝ := fun i ↦ ⇑(hA.eigenvectorBasis i)
  have hW := finrank_span_eigenvectors hA (fun i ↦ ¬ δ ≤ hA.eigenvalues i)
  have hdis : Disjoint V (Submodule.span ℝ
      (Set.range fun i : {i // ¬ δ ≤ hA.eigenvalues i} ↦ u i)) := by
    rw [Submodule.disjoint_def]
    intro v hvV hvW
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvW
    have h1 := h v hvV
    obtain ⟨hself, hquad⟩ := dotProduct_sum_eigenvectors hA Subtype.val_injective c
    rw [hc] at hself hquad
    rw [hself, hquad, Finset.mul_sum] at h1
    have h0 : c = 0 := eq_zero_of_sum_mul_sq_nonpos
      (w := fun i ↦ δ - hA.eigenvalues i.val) (fun i ↦ sub_pos.2 (not_le.1 i.property)) (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        linarith)
    simp [← hc, h0]
  have h2 := Submodule.finrank_add_finrank_le_of_disjoint hdis
  rw [hW, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl] at h2
  have h3 := Fintype.card_subtype_le (fun i ↦ δ ≤ hA.eigenvalues i)
  rw [Nat.card_eq_fintype_card]
  omega

/-- If `⟪A v, v⟫ ≤ γ ‖v‖²` on the common zeros of `N` linear functionals, at most `N` eigenvalues
are `> γ`. -/
theorem card_eigenvalues_gt_le (hA : A.IsHermitian) {N : ℕ} (ℓ : Fin N → (n → ℝ) →ₗ[ℝ] ℝ) {γ : ℝ}
    (h : ∀ v, (∀ i, ℓ i v = 0) → v ⬝ᵥ A.mulVec v ≤ γ * (v ⬝ᵥ v)) :
    Nat.card {i // γ < hA.eigenvalues i} ≤ N := by
  set u : n → n → ℝ := fun i ↦ ⇑(hA.eigenvectorBasis i)
  set W := Submodule.span ℝ (Set.range fun i : {i // γ < hA.eigenvalues i} ↦ u i) with hWdef
  have hinj : Function.Injective ((LinearMap.pi ℓ).comp W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ hℓ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    have h1 := h v fun i ↦ congrFun hℓ i
    obtain ⟨hself, hquad⟩ := dotProduct_sum_eigenvectors hA Subtype.val_injective c
    rw [hc] at hself hquad
    rw [hself, hquad, Finset.mul_sum] at h1
    have h0 : c = 0 := eq_zero_of_sum_mul_sq_nonpos
      (w := fun i ↦ hA.eigenvalues i.val - γ) (fun i ↦ sub_pos.2 i.property) (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        linarith)
    ext1
    simp [← hc, h0]
  have h2 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hWdef, finrank_span_eigenvectors hA, Module.finrank_fin_fun] at h2
  rwa [Nat.card_eq_fintype_card]

/-- `#{λ_j > γ} ≥ tr A - (tr A - tr A²) / (1 - γ)` if `0 ≤ λ_j ≤ 1` and `γ < 1`. -/
theorem trace_sub_le_card_eigenvalues_gt (hA : A.IsHermitian) (h0 : ∀ i, 0 ≤ hA.eigenvalues i)
    (h1 : ∀ i, hA.eigenvalues i ≤ 1) {γ : ℝ} (hγ1 : γ < 1) :
    A.trace - 1 / (1 - γ) * (A.trace - (A * A).trace) ≤
      (Nat.card {i // γ < hA.eigenvalues i} : ℝ) := by
  have hγ : 0 < 1 - γ := by linarith
  rw [trace_eq_sum hA, trace_mul_self_eq_sum hA, natCard_subtype_eq_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hl0 := h0 i
  have hl1 := h1 i
  split_ifs with hi
  · have : 0 ≤ 1 / (1 - γ) * (hA.eigenvalues i - hA.eigenvalues i ^ 2) :=
      mul_nonneg (one_div_nonneg.2 hγ.le) (by nlinarith)
    linarith
  · have : hA.eigenvalues i ≤ 1 / (1 - γ) * (hA.eigenvalues i - hA.eigenvalues i ^ 2) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ]
      nlinarith [not_lt.1 hi]
    linarith

/-- `#{λ_j ≥ δ} ≤ tr A + (tr A - tr A²) / δ` if `0 ≤ λ_j ≤ 1` and `δ > 0`. -/
theorem card_eigenvalues_ge_le_trace_add (hA : A.IsHermitian) (h0 : ∀ i, 0 ≤ hA.eigenvalues i)
    (h1 : ∀ i, hA.eigenvalues i ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    (Nat.card {i // δ ≤ hA.eigenvalues i} : ℝ) ≤ A.trace + 1 / δ * (A.trace - (A * A).trace) := by
  rw [trace_eq_sum hA, trace_mul_self_eq_sum hA, natCard_subtype_eq_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hl0 := h0 i
  have hl1 := h1 i
  have hq : 0 ≤ hA.eigenvalues i - hA.eigenvalues i ^ 2 := by nlinarith
  split_ifs with hi
  · have : 1 - hA.eigenvalues i ≤ 1 / δ * (hA.eigenvalues i - hA.eigenvalues i ^ 2) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      nlinarith
    linarith
  · have : 0 ≤ 1 / δ * (hA.eigenvalues i - hA.eigenvalues i ^ 2) :=
      mul_nonneg (one_div_nonneg.2 hδ.le) hq
    linarith

end BL
