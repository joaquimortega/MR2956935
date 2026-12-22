/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Estimates
public import BeurlingLandau.LinAlg

/-!
# Concentration operators

Sections 4.1, 4.2 and 4.4: the classical and the modified concentration operators, their matrices
in the basis `φ_i`,
the traces, the estimates (8)–(11), Lemma 5 and Proposition 3.

## Implementation notes

* Lemma 5 is deduced from one inequality (`lemma5_core`): the double integral is bounded by the
  largest value of `L^m μ(Σ_k)` over the annuli `Σ_k` of width `1 / L` inside the ball. The two
  versions of the lemma only differ in the bound for the annuli.
* The hypothesis `0 < R` of `trace_lower` and `trace_upper` is not used (for `R ≤ 0` the ball is
  empty and both inequalities are trivial).
* NOTEBOOK: the eigenvalues of the modified concentration operator satisfy `0 ≤ λ ≤ 1`; the strict
  inequalities `0 < λ < 1` stated in the paper can both fail.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (S : SpectralSystem M μ)

/-- **Definition 5.** The classical concentration operator (7). -/
noncomputable def concentration (L : ℝ) (A : Set M) (f : M →
    ℝ) (z : M) : ℝ := ∫ w in A, S.K L z w * f w ∂μ

/-- **Definition 6.** The modified concentration operator `T f = B(χ_A · B f)`, where `B` has the
multiplier `β`. -/
noncomputable def modConcentration (β : ℝ → ℝ) (L : ℝ) (A : Set M) (f : M → ℝ) : M → ℝ :=
  S.transform β L (A.indicator (S.transform β L f))

/-- The matrix of the modified concentration operator in the basis `φ_i`, `λ_i ≤ L`. For `β = 1` it
is the matrix
`D_L = (∫_A φ_i φ_j)` of the classical operator. -/
noncomputable def concMatrix (β : ℝ → ℝ) (L : ℝ) (A : Set M) : Matrix (S.idx L) (S.idx L) ℝ :=
  Matrix.of fun i j ↦ β (S.lam i / L) * β (S.lam j / L) * ∫ x in A, S.φ i x * S.φ j x ∂μ

variable {A : Set M}

attribute [local fun_prop] SpectralSystem.continuous_φ

omit [MeasurableSpace M] [BorelSpace M] in
private theorem integrable_of_cont [MeasurableSpace M] [BorelSpace M] {ν : Measure M}
    [IsFiniteMeasure ν] {f : M → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsFiniteMeasure μ] in
private theorem integrable_φ_mul (ν : Measure M) [IsFiniteMeasure ν] (i j : S.ι) :
    Integrable (fun x ↦ S.φ i x * S.φ j x) ν :=
  integrable_of_cont ((S.continuous_φ i).mul (S.continuous_φ j))

/-- The integral of a linear combination of the `φ_i` against `φ_k`, over a set. -/
private theorem setIntegral_sum_mul_φ (L : ℝ) (A : Set M) (a : S.idx L → ℝ) (k : S.ι) :
    ∫ x in A, (∑ i : S.idx L, a i * S.φ i x) * S.φ k x ∂μ =
      ∑ i : S.idx L, a i * ∫ x in A, S.φ i x * S.φ k x ∂μ := by
  have e : ∀ x, (∑ i : S.idx L, a i * S.φ i x) * S.φ k x =
      ∑ i : S.idx L, a i * (S.φ i x * S.φ k x) := fun x ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun (i : S.idx L) _ ↦ (S.integrable_φ_mul _ i k).const_mul _]
  simp only [integral_const_mul]

/-- The square of the norm over `A` of a linear combination of the `φ_i`. -/
private theorem setIntegral_sq_sum (L : ℝ) (A : Set M) (a : S.idx L → ℝ) :
    ∫ x in A, (∑ i : S.idx L, a i * S.φ i x) ^ 2 ∂μ =
      ∑ i : S.idx L, ∑ j : S.idx L, a i * a j * ∫ x in A, S.φ i x * S.φ j x ∂μ := by
  have e : ∀ x, (∑ i : S.idx L, a i * S.φ i x) ^ 2 =
      ∑ i : S.idx L, ∑ j : S.idx L, a i * a j * (S.φ i x * S.φ j x) := fun x ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [e]
  rw [integral_finsetSum _ fun (i : S.idx L) _ ↦ integrable_finsetSum _ fun (j : S.idx L) _ ↦
    (S.integrable_φ_mul _ i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun (j : S.idx L) _ ↦ (S.integrable_φ_mul _ i j).const_mul _]
  simp only [integral_const_mul]

/-- Parseval's identity for a linear combination of the `φ_i`, `λ_i ≤ L`. -/
theorem integral_sq_sum_idx (L : ℝ) (a : S.idx L → ℝ) :
    ∫ x, (∑ i : S.idx L, a i * S.φ i x) ^ 2 ∂μ = ∑ i : S.idx L, a i ^ 2 := by
  have h := S.setIntegral_sq_sum L Set.univ a
  simp only [setIntegral_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [S.integral_mul, sq]

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
private theorem kernel_eq_sum (H : ℝ → ℝ) (L : ℝ) (z w : M) :
    S.kernel H L z w = ∑ i : S.idx L, H (S.lam i / L) * S.φ i z * S.φ i w :=
  (Finset.sum_coe_sort (S.idx L) fun i ↦ H (S.lam i / L) * S.φ i z * S.φ i w).symm

omit [IsFiniteMeasure μ] in
private theorem integrable_kernel_diag (ν : Measure M) [IsFiniteMeasure ν] (H : ℝ → ℝ) (L : ℝ) :
    Integrable (fun z ↦ S.kernel H L z z) ν :=
  integrable_of_cont ((S.continuous_kernel H L).comp (continuous_id.prodMk continuous_id))

omit [IsFiniteMeasure μ] in
private theorem integrable_K_diagonal (ν : Measure M) [IsFiniteMeasure ν] (L : ℝ) :
    Integrable (fun z ↦ S.K L z z) ν :=
  integrable_of_cont (continuous_finsetSum _ fun i _ ↦ (S.continuous_φ i).mul (S.continuous_φ i))

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
theorem isHermitian_concMatrix (β : ℝ →
    ℝ) (L : ℝ) (A : Set M) : (S.concMatrix β L A).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [concMatrix, Matrix.of_apply, star_trivial]
  simp only [mul_comm]

theorem modConcentration_sum (β : ℝ → ℝ) (L : ℝ) (hA : MeasurableSet A) (c : S.idx L → ℝ) (z : M) :
    S.modConcentration β L A (fun x ↦ ∑ i : S.idx L, c i * S.φ i x) z =
      ∑ i : S.idx L, (S.concMatrix β L A).mulVec c i * S.φ i z := by
  have hf : Integrable (fun x ↦ ∑ i : S.idx L, c i * S.φ i x) μ :=
    integrable_of_cont (by fun_prop)
  have h1 : S.transform β L (fun x ↦ ∑ i : S.idx L, c i * S.φ i x) =
      fun x ↦ ∑ i : S.idx L, (β (S.lam i / L) * c i) * S.φ i x := by
    funext x
    rw [S.transform_eq_sum β L hf, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := S.setIntegral_sum_mul_φ L Set.univ c i
    simp only [setIntegral_univ] at h2
    rw [coef, h2]
    simp [S.integral_mul]
  have hg : Integrable (fun x ↦ ∑ i : S.idx L, (β (S.lam i / L) * c i) * S.φ i x) μ :=
    integrable_of_cont (by fun_prop)
  rw [modConcentration, h1, S.transform_eq_sum β L (hg.indicator hA), ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h3 : S.coef (μ := μ) (A.indicator fun x ↦ ∑ i : S.idx L,
      (β (S.lam i / L) * c i) * S.φ i x) k =
        ∑ i : S.idx L, (β (S.lam i / L) * c i) * ∫ x in A, S.φ i x * S.φ k x ∂μ := by
    rw [coef, ← S.setIntegral_sum_mul_φ L A, ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (Set.indicator_mul_left A _ fun x ↦ S.φ k x).symm
  rw [h3, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [concMatrix, Matrix.of_apply]
  simp only [mul_comm (S.φ k _)]
  ring

theorem concentration_sum (L : ℝ) (A : Set M) (c : S.idx L → ℝ) (z : M) :
    S.concentration L A (fun x ↦ ∑ i : S.idx L, c i * S.φ i x) z =
      ∑ i : S.idx L, (S.concMatrix (fun _ ↦ 1) L A).mulVec c i * S.φ i z := by
  have e : ∀ w, S.K L z w * ∑ i : S.idx L, c i * S.φ i w =
      ∑ k : S.idx L, S.φ k z * ((∑ i : S.idx L, c i * S.φ i w) * S.φ k w) := fun w ↦ by
    rw [K, ← Finset.sum_coe_sort, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hi : ∀ k : S.idx L, Integrable
      (fun w ↦ (∑ i : S.idx L, c i * S.φ i w) * S.φ k w) (μ.restrict A) := fun k ↦
    integrable_of_cont (by fun_prop)
  simp only [concentration, e]
  rw [integral_finsetSum _ fun (k : S.idx L) _ ↦ (hi k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, S.setIntegral_sum_mul_φ, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [concMatrix, Matrix.of_apply, one_mul]
  simp only [mul_comm (S.φ k _), mul_comm (c i)]

/-- `⟨T f, f⟩ = ∫_A |B f|²`. -/
theorem dotProduct_concMatrix_mulVec (β : ℝ → ℝ) (L : ℝ) (A : Set M) (c : S.idx L → ℝ) :
    c ⬝ᵥ (S.concMatrix β L A).mulVec c = ∫ x in A, (∑ i : S.idx L,
      β (S.lam i / L) * c i * S.φ i x) ^ 2 ∂μ := by
  rw [S.setIntegral_sq_sum L A fun i ↦ β (S.lam i / L) * c i]
  simp only [dotProduct, Matrix.mulVec, concMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem eigenvalues_concMatrix_nonneg (β : ℝ → ℝ) (L : ℝ) (A : Set M) (i : S.idx L) :
    0 ≤ (S.isHermitian_concMatrix β L A).eigenvalues i := by
  rw [(S.isHermitian_concMatrix β L A).eigenvalues_eq]
  simp only [star_trivial, RCLike.re_to_real]
  rw [S.dotProduct_concMatrix_mulVec]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem eigenvalues_concMatrix_le_one {β : ℝ →
    ℝ} (hβ : ∀ x, |β x| ≤ 1) (L : ℝ) (A : Set M) (i : S.idx L) :
    (S.isHermitian_concMatrix β L A).eigenvalues i ≤ 1 := by
  set hA := S.isHermitian_concMatrix β L A
  set u := ⇑(hA.eigenvectorBasis i) with hu
  have hu1 : ∑ j, u j ^ 2 = 1 := by
    have h1 := hA.eigenvectorBasis.orthonormal.1 i
    have h2 := EuclideanSpace.real_norm_sq_eq (hA.eigenvectorBasis i)
    rw [h1, one_pow] at h2
    exact h2.symm
  rw [hA.eigenvalues_eq]
  simp only [star_trivial, RCLike.re_to_real]
  rw [← hu, S.dotProduct_concMatrix_mulVec]
  refine le_trans (setIntegral_le_integral (integrable_of_cont (by fun_prop))
    (.of_forall fun _ ↦ sq_nonneg _)) ?_
  rw [S.integral_sq_sum_idx L fun j ↦ β (S.lam j / L) * u j, ← hu1]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hβ _))

/-- `tr T = ∫_A B̃(z, z)`, where `B̃` has the multiplier `β²`. -/
theorem trace_concMatrix (β : ℝ → ℝ) (L : ℝ) (A : Set M) :
    (S.concMatrix β L A).trace = ∫ z in A, S.kernel (fun x ↦ β x ^ 2) L z z ∂μ := by
  simp only [S.kernel_eq_sum]
  have hi : ∀ i : S.idx L, Integrable
      (fun x ↦ β (S.lam i / L) ^ 2 * S.φ i x * S.φ i x) (μ.restrict A) := fun i ↦
    integrable_of_cont ((continuous_const.mul (S.continuous_φ i)).mul (S.continuous_φ i))
  rw [integral_finsetSum _ fun (i : S.idx L) _ ↦ hi i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, concMatrix, Matrix.of_apply, mul_assoc, integral_const_mul]
  ring

/-- `tr (T ∘ T) = ∫∫_{A × A} |B̃(z, w)|²`. -/
theorem trace_concMatrix_mul (β : ℝ → ℝ) (L : ℝ) (A : Set M) :
    (S.concMatrix β L A * S.concMatrix β L A).trace =
      ∫ z in A, ∫ w in A, S.kernel (fun x ↦ β x ^ 2) L z w ^ 2 ∂μ ∂μ := by
  have h1 : ∀ z, ∫ w in A, S.kernel (fun x ↦ β x ^ 2) L z w ^ 2 ∂μ =
      ∑ i : S.idx L, ∑ j : S.idx L, (β (S.lam i / L) ^ 2 * β (S.lam j / L) ^ 2 *
        ∫ x in A, S.φ i x * S.φ j x ∂μ) * (S.φ i z * S.φ j z) := fun z ↦ by
    simp only [S.kernel_eq_sum]
    rw [S.setIntegral_sq_sum L A fun i ↦ β (S.lam i / L) ^ 2 * S.φ i z]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [h1]
  rw [integral_finsetSum _ fun (i : S.idx L) _ ↦ integrable_finsetSum _ fun (j : S.idx L) _ ↦
    (S.integrable_φ_mul _ i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun (j : S.idx L) _ ↦ (S.integrable_φ_mul _ i j).const_mul _]
  simp only [Matrix.diag_apply, Matrix.mul_apply, integral_const_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [concMatrix, Matrix.of_apply]
  simp only [mul_comm (S.φ j _)]
  ring

/-- `tr K_A^{L(1-ε)} ≤ tr T ≤ tr K_A^L`. -/
theorem trace_concMatrix_bounds {ε L : ℝ} (hL : 0 < L) {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) (A : Set M) :
    ∫ z in A, S.K (L * (1 - ε)) z z ∂μ ≤ (S.concMatrix β L A).trace ∧
      (S.concMatrix β L A).trace ≤ ∫ z in A, S.K L z z ∂μ := by
  rw [S.trace_concMatrix]
  exact ⟨integral_mono (S.integrable_K_diagonal _ _) (S.integrable_kernel_diag _ _ _)
      fun z ↦ S.K_le_kernel hL hβ.sq z,
    integral_mono (S.integrable_kernel_diag _ _ _) (S.integrable_K_diagonal _ _)
      fun z ↦ S.kernel_le_K hβ.sq z⟩

/-- The decomposition `tr T - tr T² = I₁ + I₂` in the proof of Proposition 3, with the bound for
`I₁`. -/
theorem trace_sub_trace_sq_le {ε L : ℝ} (hL : 0 < L) {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) (hA : MeasurableSet A) :
    (S.concMatrix β L A).trace - (S.concMatrix β L A * S.concMatrix β L A).trace ≤
      ∫ z in A, (S.K L z z - S.K (L * (1 - ε)) z z) ∂μ +
        ∫ z in A, ∫ w in Aᶜ, S.kernel (fun x ↦ β x ^ 2) L z w ^ 2 ∂μ ∂μ := by
  set α : ℝ → ℝ := fun x ↦ β x ^ 2 with hα
  have hg : Integrable (fun z ↦ ∫ w in A, S.kernel α L z w ^ 2 ∂μ) (μ.restrict A) := by
    have h1 : ∀ z, ∫ w in A, S.kernel α L z w ^ 2 ∂μ = ∑ i : S.idx L, ∑ j : S.idx L,
        (α (S.lam i / L) * S.φ i z) * (α (S.lam j / L) * S.φ j z) *
          ∫ x in A, S.φ i x * S.φ j x ∂μ := fun z ↦ by
      simp only [S.kernel_eq_sum]
      exact S.setIntegral_sq_sum L A fun i ↦ α (S.lam i / L) * S.φ i z
    simp only [h1]
    exact integrable_of_cont (by fun_prop)
  have hsq : ∀ z, ∫ w in Aᶜ, S.kernel α L z w ^ 2 ∂μ =
      S.kernel (fun x ↦ α x ^ 2) L z z - ∫ w in A, S.kernel α L z w ^ 2 ∂μ := fun z ↦ by
    have hi : Integrable (fun w ↦ S.kernel α L z w ^ 2) μ :=
      integrable_of_cont ((S.continuous_of_mem_E (S.kernel_mem_E α L z)).pow 2)
    rw [← S.integral_kernel_sq, ← integral_add_compl hA hi]
    ring
  have h2 : Integrable (fun z ↦ ∫ w in Aᶜ, S.kernel α L z w ^ 2 ∂μ) (μ.restrict A) := by
    simp only [hsq]
    exact (S.integrable_kernel_diag _ _ _).sub hg
  have h3 : Integrable (fun z ↦ S.K L z z - S.K (L * (1 - ε)) z z) (μ.restrict A) :=
    (S.integrable_K_diagonal _ _).sub (S.integrable_K_diagonal _ _)
  rw [S.trace_concMatrix, S.trace_concMatrix_mul, ← hα,
    ← integral_sub (S.integrable_kernel_diag _ _ _) hg, ← integral_add h3 h2]
  refine integral_mono ((S.integrable_kernel_diag _ _ _).sub hg) (h3.add h2) fun z ↦ ?_
  have hε := hβ.pos
  have hsub : S.idx (L * (1 - ε)) ⊆ S.idx L := fun i h ↦
    S.mem_idx.2 (le_trans (S.mem_idx.1 h) (by nlinarith))
  have h4 : S.kernel α L z z - S.kernel (fun x ↦ α x ^ 2) L z z ≤
      S.K L z z - S.K (L * (1 - ε)) z z := by
    rw [K, K, ← Finset.sum_sdiff_eq_sub hsub, kernel, kernel, ← Finset.sum_sub_distrib,
      ← Finset.sum_sdiff hsub]
    have h5 : ∑ i ∈ S.idx (L * (1 - ε)), (α (S.lam i / L) * S.φ i z * S.φ i z -
        α (S.lam i / L) ^ 2 * S.φ i z * S.φ i z) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h6 : β (S.lam i / L) = 1 := by
        refine hβ.eq_one _ ?_
        rw [abs_of_nonneg (div_nonneg (S.lam_nonneg i) hL.le), div_le_iff₀ hL, mul_comm]
        exact S.mem_idx.1 hi
      simp [hα, h6]
    rw [h5, add_zero]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have : 0 ≤ α (S.lam i / L) := sq_nonneg _
    have h8 : α (S.lam i / L) ≤ 1 := pow_le_one₀ (hβ.nonneg _) (hβ.le_one _)
    nlinarith [mul_self_nonneg (S.φ i z), sq_nonneg (α (S.lam i / L)),
      mul_nonneg (sq_nonneg (α (S.lam i / L))) (mul_self_nonneg (S.φ i z))]
  simp only [hsq]
  linarith

namespace IsLocalized

variable [Nonempty M] {S} {m : ℕ}

omit [Nonempty M] in
/-- The bound of Lemma 5 in terms of the measures of the annuli of width `1 / L`. -/
private theorem lemma5_core (h : S.IsLocalized m) {H : ℝ → ℝ} (hH : IsMultiplier H) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M, ∀ D : ℝ, 0 ≤ D →
      (∀ k : ℕ, (k : ℝ) < R →
        L ^ m * μ.real (Metric.ball ξ ((R - k) / L) \ Metric.ball ξ ((R - k - 1) / L)) ≤ D) →
      ∫ z in Metric.ball ξ (R / L), ∫ w in (Metric.ball ξ (R / L))ᶜ,
        S.kernel H L z w ^ 2 ∂μ ∂μ ≤ C * D := by
  obtain ⟨C₁, hC₁, hdec⟩ := h.kernel_decay H hH (m + 2)
  obtain ⟨C₂, hC₂, hint⟩ := h.exists_integral_decay_le (N := m + 2) (by lia)
  refine ⟨2 * (C₁ ^ 2 * C₂), by positivity, fun L hL R hR ξ D hD hann ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  set B := Metric.ball ξ (R / L)
  set Sig : ℕ → Set M := fun k ↦
    Metric.ball ξ ((R - k) / L) \ Metric.ball ξ ((R - k - 1) / L)
  have hSm : ∀ k, MeasurableSet (Sig k) := fun k ↦ measurableSet_ball.diff measurableSet_ball
  set g : M → ℝ := fun z ↦ ∑ k ∈ Finset.range ⌈R⌉₊,
    (Sig k).indicator (fun _ ↦ C₁ ^ 2 * C₂ * L ^ m / (1 + (k : ℝ)) ^ 2) z with hg
  have hgi : Integrable g μ := integrable_finsetSum _ fun k _ ↦
    (integrable_const _).indicator (hSm k)
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ Finset.sum_nonneg fun k _ ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have hpt : ∀ z ∈ B, ∫ w in Bᶜ, S.kernel H L z w ^ 2 ∂μ ≤ g z := by
    intro z hz
    set ρ := R - L * dist z ξ with hρ
    have hρ0 : 0 < ρ := by
      have h1 := Metric.mem_ball.1 hz
      rw [lt_div_iff₀ hL0, mul_comm] at h1
      linarith
    have hρR : ρ ≤ R := by
      have : 0 ≤ L * dist z ξ := mul_nonneg hL0.le dist_nonneg
      linarith
    have hfar : Bᶜ ⊆ {w | ρ / L ≤ dist w z} := by
      intro w hw
      have h1 : R / L ≤ dist w ξ := not_lt.1 fun hc ↦ hw (Metric.mem_ball.2 hc)
      have h2 := dist_triangle w z ξ
      have h3 : ρ / L = R / L - dist z ξ := by
        rw [hρ]
        field_simp
      change ρ / L ≤ dist w z
      linarith
    set G : M → ℝ := fun w ↦ L ^ m / (1 + L * dist w z) ^ (m + 2) with hG
    have hGi : Integrable G μ := by
      refine integrable_of_cont (continuous_const.div
        ((continuous_const.add (continuous_const.mul
          (continuous_id.dist continuous_const))).pow _) fun w ↦ ?_)
      have : 0 ≤ L * dist w z := mul_nonneg hL0.le dist_nonneg
      exact (pow_pos (show (0 : ℝ) < 1 + L * dist w z by linarith) _).ne'
    have hGn : ∀ w, 0 ≤ G w := fun w ↦ by
      have : 0 ≤ L * dist w z := mul_nonneg hL0.le dist_nonneg
      positivity
    have hK : ∀ w, S.kernel H L z w ^ 2 ≤ C₁ ^ 2 * L ^ m * G w := by
      intro w
      have h0 : 0 ≤ L * dist z w := mul_nonneg hL0.le dist_nonneg
      have h1 := hdec L hL z w
      have h2 : (1 : ℝ) ≤ (1 + L * dist z w) ^ (m + 2) := one_le_pow₀ (by linarith)
      calc S.kernel H L z w ^ 2 = |S.kernel H L z w| ^ 2 := (sq_abs _).symm
        _ ≤ (C₁ * L ^ m / (1 + L * dist z w) ^ (m + 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = C₁ ^ 2 * L ^ m * G w / (1 + L * dist z w) ^ (m + 2) := by
          simp only [hG, dist_comm w z]
          ring
        _ ≤ C₁ ^ 2 * L ^ m * G w :=
          div_le_self (mul_nonneg (by positivity) (hGn w)) h2
    have h1 : ∫ w in Bᶜ, S.kernel H L z w ^ 2 ∂μ ≤
        C₁ ^ 2 * L ^ m * (C₂ / (1 + ρ) ^ 2) := by
      calc ∫ w in Bᶜ, S.kernel H L z w ^ 2 ∂μ ≤ ∫ w in Bᶜ, C₁ ^ 2 * L ^ m * G w ∂μ :=
            integral_mono (integrable_of_cont
              ((S.continuous_of_mem_E (S.kernel_mem_E H L z)).pow 2))
              (hGi.integrableOn.const_mul _) hK
        _ = C₁ ^ 2 * L ^ m * ∫ w in Bᶜ, G w ∂μ := integral_const_mul _ _
        _ ≤ C₁ ^ 2 * L ^ m * ∫ w in {w | ρ / L ≤ dist w z}, G w ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hGi.integrableOn (.of_forall hGn) (ae_of_all μ hfar)
        _ ≤ C₁ ^ 2 * L ^ m * (C₂ / (1 + ρ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 := hint L hL ρ hρ0.le z
          rwa [show m + 2 - m = 2 by lia] at h2
    set k := ⌈ρ⌉₊ - 1 with hk
    have hk1 : 0 < ⌈ρ⌉₊ := Nat.ceil_pos.2 hρ0
    have hkc : (k : ℝ) + 1 = (⌈ρ⌉₊ : ℝ) := by
      rw [hk]
      exact_mod_cast Nat.sub_add_cancel hk1
    have hkρ : (k : ℝ) < ρ := Nat.lt_ceil.1 (by lia)
    have hρk : ρ ≤ (k : ℝ) + 1 := hkc ▸ Nat.le_ceil ρ
    have hkn : k ∈ Finset.range ⌈R⌉₊ := by
      have := Nat.ceil_mono hρR
      exact Finset.mem_range.2 (by lia)
    have hzk : z ∈ Sig k := by
      refine ⟨Metric.mem_ball.2 ?_, fun hc ↦ ?_⟩
      · rw [lt_div_iff₀ hL0, mul_comm]
        linarith
      · have h2 := Metric.mem_ball.1 hc
        rw [lt_div_iff₀ hL0, mul_comm] at h2
        linarith
    have h2 : C₁ ^ 2 * L ^ m * (C₂ / (1 + ρ) ^ 2) ≤
        C₁ ^ 2 * C₂ * L ^ m / (1 + (k : ℝ)) ^ 2 := by
      rw [show C₁ ^ 2 * L ^ m * (C₂ / (1 + ρ) ^ 2) = C₁ ^ 2 * C₂ * L ^ m / (1 + ρ) ^ 2 by ring]
      gcongr
    refine le_trans h1 (le_trans h2 ?_)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦
      Set.indicator_nonneg (fun _ _ ↦ by positivity) _) hkn)
    rw [Set.indicator_of_mem hzk]
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 : ℝ) / (1 + (k : ℝ)) ^ 2) ≤
      (2 : ℝ) - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 / (n + 1) - 2 / (n + 1 + 1) := by
        have e : 2 / ((n : ℝ) + 1) - 2 / (n + 1 + 1) = 2 / ((n + 1) * (n + 2)) := by
          field_simp
          ring
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast
      linarith
  calc ∫ z in B, ∫ w in Bᶜ, S.kernel H L z w ^ 2 ∂μ ∂μ ≤ ∫ z in B, g z ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun z ↦
          integral_nonneg fun w ↦ sq_nonneg _) hgi.integrableOn ?_
        exact (ae_restrict_iff' measurableSet_ball).2 (.of_forall hpt)
    _ ≤ ∫ z, g z ∂μ := setIntegral_le_integral hgi (.of_forall hg0)
    _ = ∑ k ∈ Finset.range ⌈R⌉₊,
        μ.real (Sig k) * (C₁ ^ 2 * C₂ * L ^ m / (1 + (k : ℝ)) ^ 2) := by
      rw [hg, integral_finsetSum _ fun k _ ↦ (integrable_const _).indicator (hSm k)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_indicator_const _ (hSm k), smul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range ⌈R⌉₊, C₁ ^ 2 * C₂ * D * (1 / (1 + (k : ℝ)) ^ 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1 := hann k (Nat.lt_ceil.1 (Finset.mem_range.1 hk))
      calc μ.real (Sig k) * (C₁ ^ 2 * C₂ * L ^ m / (1 + (k : ℝ)) ^ 2)
          = C₁ ^ 2 * C₂ * (L ^ m * μ.real (Sig k)) * (1 / (1 + (k : ℝ)) ^ 2) := by ring
        _ ≤ C₁ ^ 2 * C₂ * D * (1 / (1 + (k : ℝ)) ^ 2) := by gcongr
    _ ≤ 2 * (C₁ ^ 2 * C₂) * D := by
      rw [← Finset.mul_sum]
      have h1 := hsum ⌈R⌉₊
      have h2 : (0 : ℝ) ≤ 2 / ((⌈R⌉₊ : ℝ) + 1) := by positivity
      calc C₁ ^ 2 * C₂ * D * ∑ k ∈ Finset.range ⌈R⌉₊, 1 / (1 + (k : ℝ)) ^ 2
          ≤ C₁ ^ 2 * C₂ * D * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (C₁ ^ 2 * C₂) * D := by ring

/-- The local Weyl law, integrated over arbitrary sets, together with the law for `k_L`. -/
private theorem exists_weyl_integral (h : S.IsLocalized m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop, ∀ A : Set M,
      (κ - η) * (L ^ m * μ.real A) ≤ ∫ z in A, S.K L z z ∂μ ∧
      ∫ z in A, S.K L z z ∂μ ≤ (κ + η) * (L ^ m * μ.real A) ∧
      (κ - η) * (L ^ m * μ.real A) ≤ finrank ℝ (S.E L) * μ.real A / μ.real Set.univ ∧
      finrank ℝ (S.E L) * μ.real A / μ.real Set.univ ≤ (κ + η) * (L ^ m * μ.real A) := by
  obtain ⟨κ, hκ, hw⟩ := h.weyl
  refine ⟨κ, hκ, fun η hη ↦ ?_⟩
  obtain ⟨L₀, _, hw'⟩ := hw η hη
  filter_upwards [eventually_ge_atTop L₀] with L hL A
  have hB : ∀ B : Set M, (κ - η) * (L ^ m * μ.real B) ≤ ∫ z in B, S.K L z z ∂μ ∧
      ∫ z in B, S.K L z z ∂μ ≤ (κ + η) * (L ^ m * μ.real B) := by
    intro B
    have hc : ∀ a : ℝ, ∫ _ in B, a * L ^ m ∂μ = a * (L ^ m * μ.real B) := fun a ↦ by
      rw [setIntegral_const, smul_eq_mul]
      ring
    rw [← hc, ← hc]
    constructor
    · refine integral_mono (integrable_const _) (S.integrable_K_diagonal _ _) fun z ↦ ?_
      change (κ - η) * L ^ m ≤ S.K L z z
      linarith [(abs_le.1 (hw' L hL z)).1]
    · refine integral_mono (S.integrable_K_diagonal _ _) (integrable_const _) fun z ↦ ?_
      change S.K L z z ≤ (κ + η) * L ^ m
      linarith [(abs_le.1 (hw' L hL z)).2]
  have hu := h.measure_univ_pos
  have hk := hB Set.univ
  rw [setIntegral_univ, S.integral_K_diag] at hk
  have e : ∀ a : ℝ, a * (L ^ m * μ.real A) =
      a * (L ^ m * μ.real Set.univ) * μ.real A / μ.real Set.univ := fun a ↦ by
    field_simp
  refine ⟨(hB A).1, (hB A).2, ?_, ?_⟩
  · rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk.1 measureReal_nonneg) hu.le
  · rw [e (κ + η)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 measureReal_nonneg) hu.le

omit [CompactSpace M] [BorelSpace M] [Nonempty M] in
/-- `L^m vol(B(ξ, R/L)) ≤ C R^m`. -/
private theorem exists_pow_mul_volume_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
      L ^ m * μ.real (Metric.ball ξ (R / L)) ≤ C * R ^ m := by
  obtain ⟨C, hC, hv⟩ := h.exists_volume_le
  refine ⟨C, hC, fun L hL R hR ξ ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (hv _ (div_pos hR hL) ξ) (by positivity)).trans_eq ?_
  rw [div_pow]
  field_simp

omit [Nonempty M] in
/-- **Lemma 5**, for `L` large: `∫_B ∫_{M ∖ B} |∑ H(λ_i / L) φ_i(z) φ_i(w)|² ≤ C R^{m-1}` for `B =
B(ξ, R/L)`, with `C`
independent of `L`, `R` and `ξ`. See `lemma5_of_annulus` for all `L ≥ 1`. -/
theorem lemma5 (h : S.IsLocalized m) (hm : 1 ≤ m) {H : ℝ → ℝ} (hH : IsMultiplier H) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      ∫ z in Metric.ball ξ (R / L), ∫ w in (Metric.ball ξ (R / L))ᶜ,
        S.kernel H L z w ^ 2 ∂μ ∂μ ≤ C * R ^ (m - 1) := by
  obtain ⟨C, hC, hcore⟩ := h.lemma5_core hH
  obtain ⟨c₀, hc₀, hvol⟩ := h.volume_ball
  obtain ⟨C_v, hC_v, hv⟩ := h.exists_volume_le
  refine ⟨C * (c₀ * m + 2 + C_v), by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨r₀, hr₀, hb⟩ := hvol (1 / R) (by positivity)
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (R / r₀)] with L hL hLr ξ
  have hL0 : 0 < L := by linarith
  have hRL : R / L < r₀ := by
    rw [div_lt_iff₀ hr₀] at hLr
    rw [div_lt_iff₀ hL0, mul_comm]
    exact hLr
  rw [mul_assoc]
  refine hcore L hL R hR0 ξ _ (by positivity) fun k hk ↦ ?_
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hRm : 1 ≤ R ^ (m - 1) := one_le_pow₀ hR
  have ha : 0 < R - k := by linarith
  have haL : (R - k) / L < r₀ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hL0.le) hRL
  have hsc : ∀ a : ℝ, L ^ m * (a / L) ^ m = a ^ m := fun a ↦ by
    rw [div_pow]
    field_simp
  have hLm : 0 ≤ L ^ m := by positivity
  rcases le_or_gt (R - k - 1) 0 with hb0 | hb0
  · have h1 : μ.real (Metric.ball ξ ((R - k) / L) \ Metric.ball ξ ((R - k - 1) / L)) ≤
        C_v * ((R - k) / L) ^ m :=
      (measureReal_mono Set.sdiff_subset).trans (hv _ (div_pos ha hL0) ξ)
    refine (mul_le_mul_of_nonneg_left h1 hLm).trans ?_
    rw [mul_left_comm, hsc]
    have h2 : (R - k) ^ m ≤ 1 := pow_le_one₀ ha.le (by linarith)
    calc C_v * (R - k) ^ m ≤ C_v * R ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (h2.trans hRm) hC_v.le
      _ ≤ (c₀ * m + 2 + C_v) * R ^ (m - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ c₀ * m := by positivity
          linarith
  · have hbL : (R - k - 1) / L < r₀ :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hL0.le) haL
    have hsub : Metric.ball ξ ((R - k - 1) / L) ⊆ Metric.ball ξ ((R - k) / L) :=
      Metric.ball_subset_ball (div_le_div_of_nonneg_right (by linarith) hL0.le)
    rw [measureReal_sdiff hsub measurableSet_ball]
    have h1 := (abs_le.1 (hb _ (div_pos ha hL0) haL ξ)).2
    have h2 := (abs_le.1 (hb _ (div_pos hb0 hL0) hbL ξ)).1
    have h3 : μ.real (Metric.ball ξ ((R - k) / L)) - μ.real (Metric.ball ξ ((R - k - 1) / L)) ≤
        c₀ * (((R - k) / L) ^ m - ((R - k - 1) / L) ^ m) +
          1 / R * (((R - k) / L) ^ m + ((R - k - 1) / L) ^ m) := by
      linarith
    refine (mul_le_mul_of_nonneg_left h3 hLm).trans ?_
    have e : L ^ m * (c₀ * (((R - k) / L) ^ m - ((R - k - 1) / L) ^ m) +
        1 / R * (((R - k) / L) ^ m + ((R - k - 1) / L) ^ m)) =
          c₀ * ((R - k) ^ m - (R - k - 1) ^ m) + 1 / R * ((R - k) ^ m + (R - k - 1) ^ m) := by
      rw [← hsc (R - k), ← hsc (R - k - 1)]
      ring
    rw [e]
    have h4 : (R - k) ^ m - (R - k - 1) ^ m ≤ m * R ^ (m - 1) := by
      have h5 := abs_pow_sub_pow_le (R - k) (R - k - 1) m
      rw [show R - k - (R - k - 1) = 1 by ring, abs_one, one_mul, abs_of_pos ha,
        abs_of_pos hb0, max_eq_left (by linarith)] at h5
      refine (le_abs_self _).trans (h5.trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (by linarith) _) (Nat.cast_nonneg m)
    have h6 : (R - k) ^ m ≤ R ^ m := pow_le_pow_left₀ ha.le (by linarith) _
    have h7 : (R - k - 1) ^ m ≤ R ^ m := pow_le_pow_left₀ hb0.le (by linarith) _
    have h8 : 1 / R * ((R - k) ^ m + (R - k - 1) ^ m) ≤ 2 * R ^ (m - 1) := by
      have h9 : R ^ m = R ^ (m - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hR0]
      linarith
    have h10 := mul_le_mul_of_nonneg_left h4 hc₀.le
    have h11 : 0 ≤ C_v * R ^ (m - 1) := by positivity
    linarith

omit [Nonempty M] in
/-- **Lemma 5** as in the paper, from the bound for the measure of all the annuli. -/
theorem lemma5_of_annulus (h : S.IsLocalized m) (hm : 1 ≤ m)
    (hann : ∃ C : ℝ, 0 < C ∧ ∀ (z : M) (r t : ℝ), 0 ≤ r → 0 < t →
      μ.real (Metric.ball z (r + t) \ Metric.ball z r) ≤ C * t * (r + t) ^ (m - 1))
    {H : ℝ → ℝ} (hH : IsMultiplier H) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
      ∫ z in Metric.ball ξ (R / L), ∫ w in (Metric.ball ξ (R / L))ᶜ,
        S.kernel H L z w ^ 2 ∂μ ∂μ ≤ C * R ^ (m - 1) := by
  obtain ⟨C, hC, hcore⟩ := h.lemma5_core hH
  obtain ⟨C_a, hC_a, ha⟩ := hann
  refine ⟨C * C_a, by positivity, fun L hL R hR ξ ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  rw [mul_assoc]
  refine hcore L hL R hR ξ _ (by positivity) fun k hk ↦ ?_
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hak : 0 < R - k := by linarith
  set r := max (R - k - 1) 0 / L with hr
  set t := (R - k) / L - r with ht
  have hr0 : 0 ≤ r := div_nonneg (le_max_right _ _) hL0.le
  have ht0 : 0 < t := by
    rw [ht, hr, ← sub_div]
    exact div_pos (sub_pos.2 (max_lt (by linarith) hak)) hL0
  have ht1 : t ≤ 1 / L := by
    rw [ht, hr, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    linarith [le_max_left (R - k - 1) 0]
  have hrt : r + t = (R - k) / L := by
    rw [ht]
    ring
  have hball : Metric.ball ξ ((R - k - 1) / L) = Metric.ball ξ r := by
    rcases le_total (R - k - 1) 0 with h0 | h0
    · rw [hr, max_eq_right h0, zero_div, Metric.ball_zero,
        Metric.ball_eq_empty.2 (div_nonpos_of_nonpos_of_nonneg h0 hL0.le)]
    · rw [hr, max_eq_left h0]
  rw [hball, ← hrt]
  have h1 := ha ξ r t hr0 ht0
  have h2 : (r + t) ^ (m - 1) ≤ (R / L) ^ (m - 1) := by
    rw [hrt]
    exact pow_le_pow_left₀ (div_nonneg hak.le hL0.le)
      (div_le_div_of_nonneg_right (by linarith) hL0.le) _
  have h3 : μ.real (Metric.ball ξ (r + t) \ Metric.ball ξ r) ≤
      C_a * (1 / L) * (R / L) ^ (m - 1) := by
    refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht1 hC_a.le) h2 ?_ (by positivity))
    rw [hrt]
    exact pow_nonneg (div_nonneg hak.le hL0.le) _
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  have h4 : L ^ m = L ^ (m - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [h4, div_pow]
  field_simp

/-- (8): `tr K_A^L = k_L vol(A) / vol(M) + o(1)` for `A = B(ξ, R/L)`, uniformly in `ξ`. -/
theorem trace_classical (h : S.IsLocalized m) {R : ℝ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      |∫ z in Metric.ball ξ (R / L), S.K L z z ∂μ -
        finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ| ≤ η := by
  obtain ⟨κ, _, hw⟩ := h.exists_weyl_integral
  obtain ⟨C, hC, hv⟩ := h.exists_pow_mul_volume_le
  have hη' : 0 < η / (2 * (C * R ^ m)) := by positivity
  filter_upwards [hw _ hη', eventually_gt_atTop 0] with L hwL hL ξ
  obtain ⟨h1, h2, h3, h4⟩ := hwL (Metric.ball ξ (R / L))
  have h5 : η / (2 * (C * R ^ m)) * (L ^ m * μ.real (Metric.ball ξ (R / L))) ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_left (hv L hL R hR ξ) hη'.le).trans_eq ?_
    field_simp
  rw [abs_le]
  constructor <;> linarith

/-- (12): `k_L vol(B(ξ, R/L)) / vol(M) ≃ R^m` for `L` large. -/
theorem exists_normalization_bounds (h : S.IsLocalized m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      c * R ^ m ≤ finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ ∧
      finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ ≤ C * R ^ m := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hk⟩ := h.exists_finrank_bounds
  obtain ⟨c₂, hc₂, hv⟩ := h.exists_le_volume
  obtain ⟨C₂, hC₂, hV⟩ := h.exists_pow_mul_volume_le
  have hu := h.measure_univ_pos
  refine ⟨c₁ * c₂ / μ.real Set.univ, C₁ * C₂ / μ.real Set.univ, by positivity, by positivity,
    fun R hR ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop R] with L hL hLR ξ
  have hL0 : 0 < L := by linarith
  have h1 := hv (R / L) (div_pos hR hL0) ((div_le_one hL0).2 hLR) ξ
  have h2 : c₂ * R ^ m ≤ L ^ m * μ.real (Metric.ball ξ (R / L)) := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [div_pow]
    field_simp
  obtain ⟨hk1, hk2⟩ := hk L hL
  constructor
  · rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hu.le
    calc c₁ * c₂ * R ^ m = c₁ * (c₂ * R ^ m) := by ring
      _ ≤ c₁ * (L ^ m * μ.real (Metric.ball ξ (R / L))) := mul_le_mul_of_nonneg_left h2 hc₁.le
      _ = c₁ * L ^ m * μ.real (Metric.ball ξ (R / L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk1 measureReal_nonneg
  · rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hu.le
    calc (finrank ℝ (S.E L) : ℝ) * μ.real (Metric.ball ξ (R / L))
        ≤ C₁ * L ^ m * μ.real (Metric.ball ξ (R / L)) :=
          mul_le_mul_of_nonneg_right hk2 measureReal_nonneg
      _ = C₁ * (L ^ m * μ.real (Metric.ball ξ (R / L))) := by ring
      _ ≤ C₁ * (C₂ * R ^ m) := mul_le_mul_of_nonneg_left (hV L hL0 R hR ξ) hC₁.le
      _ = C₁ * C₂ * R ^ m := by ring

/-- (9): the trace of `T` is at least `((1 - ε)^m - η) k_L vol(A) / vol(M)` for `L` large. -/
theorem trace_lower (h : S.IsLocalized m) {ε : ℝ} (h1 : ε < 1) {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) {R : ℝ}
    (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      ((1 - ε) ^ m - η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) ≤
        (S.concMatrix β L (Metric.ball ξ (R / L))).trace := by
  obtain ⟨κ, hκ, hw⟩ := h.exists_weyl_integral
  have hε := hβ.pos
  have h1ε : 0 < 1 - ε := by linarith
  set η' := min (η * κ / 2) (κ / 2)
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  have ht : Tendsto (fun L : ℝ ↦ L * (1 - ε)) atTop atTop := tendsto_id.atTop_mul_const h1ε
  filter_upwards [hw η' hη'0, ht.eventually (hw η' hη'0), eventually_gt_atTop 0]
    with L hwL hwL' hL ξ
  set B := Metric.ball ξ (R / L)
  obtain ⟨-, -, -, h4⟩ := hwL B
  obtain ⟨h1, -, -, -⟩ := hwL' B
  have h5 := (S.trace_concMatrix_bounds hL hβ B).1
  set X := L ^ m * μ.real B with hX
  have hX0 : 0 ≤ X := mul_nonneg (by positivity) measureReal_nonneg
  set a := (1 - ε) ^ m with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
  have e : (L * (1 - ε)) ^ m * μ.real B = a * X := by
    rw [mul_pow, hX]
    ring
  rw [e] at h1
  rcases le_or_gt (a - η) 0 with hc | hc
  · refine (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)).trans (le_trans ?_ h5)
    exact integral_nonneg fun z ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  · have h6 : η' ≤ η * κ / 2 := min_le_left _ _
    have h7 : (a - η) * (κ + η') ≤ (κ - η') * a := by
      have h8 : a * η' ≤ η' := mul_le_of_le_one_left hη'0.le ha1
      have h9 : 0 ≤ η * η' := by positivity
      nlinarith
    calc (a - η) * _ ≤ (a - η) * ((κ + η') * X) := mul_le_mul_of_nonneg_left h4 hc.le
      _ = (a - η) * (κ + η') * X := by ring
      _ ≤ (κ - η') * a * X := mul_le_mul_of_nonneg_right h7 hX0
      _ = (κ - η') * (a * X) := by ring
      _ ≤ _ := h1.trans h5

/-- (10) and (11): the trace of `T_{L(1+ρ), A_L}` is at most `((1 + ρ)^m + η) k_L vol(A_L) /
vol(M)` for `L` large. -/
theorem trace_upper (h : S.IsLocalized m) {ε : ℝ} {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) {ρ : ℝ} (hρ : 0 ≤ ρ) {R : ℝ}
    (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (S.concMatrix β (L * (1 + ρ)) (Metric.ball ξ (R / L))).trace ≤
        ((1 + ρ) ^ m + η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ
          (R / L)) / μ.real Set.univ) := by
  obtain ⟨κ, hκ, hw⟩ := h.exists_weyl_integral
  have h1ρ : 0 < 1 + ρ := by linarith
  set a := (1 + ρ) ^ m
  have ha0 : 0 < a := by positivity
  set η' := η * κ / (2 * a + η) with hη'
  have hη'0 : 0 < η' := by positivity
  have ht : Tendsto (fun L : ℝ ↦ L * (1 + ρ)) atTop atTop := tendsto_id.atTop_mul_const h1ρ
  filter_upwards [hw η' hη'0, ht.eventually (hw η' hη'0), eventually_gt_atTop 0]
    with L hwL hwL' hL ξ
  set B := Metric.ball ξ (R / L)
  obtain ⟨-, -, h3, -⟩ := hwL B
  obtain ⟨-, h2, -, -⟩ := hwL' B
  have h5 := (S.trace_concMatrix_bounds (mul_pos hL h1ρ) hβ B).2
  set X := L ^ m * μ.real B with hX
  have hX0 : 0 ≤ X := mul_nonneg (by positivity) measureReal_nonneg
  have e : (L * (1 + ρ)) ^ m * μ.real B = a * X := by
    rw [mul_pow, hX]
    ring
  rw [e] at h2
  have h6 : η' * (2 * a + η) = η * κ := by
    rw [hη']
    field_simp
  have h7 : (κ + η') * a ≤ (a + η) * (κ - η') := by nlinarith
  calc _ ≤ (κ + η') * (a * X) := h5.trans h2
    _ = (κ + η') * a * X := by ring
    _ ≤ (a + η) * (κ - η') * X := mul_le_mul_of_nonneg_right h7 hX0
    _ = (a + η) * ((κ - η') * X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Proposition 3**, both parts (`ρ = 0` is the first one). `C₁` depends only on the system, and
`C₂` does not depend
on `L`, `R` and `ξ`. The statement for `L` large is a form of the bound of the upper limit that is
uniform in `ξ`. -/
theorem proposition3 (h : S.IsLocalized m) (hm : 1 ≤ m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ β : ℝ → ℝ, IsCutoff ε β → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
        let T := S.concMatrix β (L * (1 + ρ)) (Metric.ball ξ (R / L))
        T.trace - (T * T).trace ≤
          C₁ * (1 + ρ) ^ m * (1 - (1 - ε) ^ m) * R ^ m + C₂ * R ^ (m - 1) := by
  obtain ⟨κ, hκ, hw⟩ := h.exists_weyl_integral
  obtain ⟨C_v, hC_v, hv⟩ := h.exists_pow_mul_volume_le
  refine ⟨κ * C_v, by positivity, fun ε hε0 hε1 β hβ ρ hρ ↦ ?_⟩
  have h1ρ : 0 < 1 + ρ := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨C₅, hC₅, h5⟩ := h.lemma5 hm hβ.sq.toIsMultiplier
  refine ⟨2 * C_v * (1 + ρ) ^ m + C₅ * (1 + ρ) ^ (m - 1), by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hR' : 1 ≤ R * (1 + ρ) := one_le_mul_of_one_le_of_one_le hR (by linarith)
  have ht : Tendsto (fun L : ℝ ↦ L * (1 + ρ)) atTop atTop := tendsto_id.atTop_mul_const h1ρ
  have ht' : Tendsto (fun L : ℝ ↦ L * (1 + ρ) * (1 - ε)) atTop atTop :=
    ht.atTop_mul_const h1ε
  have hη : 0 < 1 / R := by positivity
  filter_upwards [ht.eventually (hw _ hη), ht'.eventually (hw _ hη),
    ht.eventually (h5 _ hR'), eventually_gt_atTop 0] with L hwL hwL' h5L hL ξ
  intro T
  have hL' : 0 < L * (1 + ρ) := mul_pos hL h1ρ
  set B := Metric.ball ξ (R / L)
  have hBB : Metric.ball ξ (R * (1 + ρ) / (L * (1 + ρ))) = B := by
    rw [mul_div_mul_right _ _ h1ρ.ne']
  have h6 := h5L ξ
  rw [hBB] at h6
  have h7 := S.trace_sub_trace_sq_le hL' hβ (A := B) measurableSet_ball
  rw [integral_sub (S.integrable_K_diagonal _ _) (S.integrable_K_diagonal _ _)] at h7
  have h8 := (hwL B).2.1
  have h9 := (hwL' B).1
  have h10 := hv _ hL' _ (mul_pos hR0 h1ρ) ξ
  rw [hBB] at h10
  set X := (L * (1 + ρ)) ^ m * μ.real B with hX
  set a := (1 - ε) ^ m with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
  have e : (L * (1 + ρ) * (1 - ε)) ^ m * μ.real B = a * X := by
    rw [mul_pow, hX]
    ring
  rw [e] at h9
  have hX0 : 0 ≤ X := mul_nonneg (by positivity) measureReal_nonneg
  have h11 : X ≤ C_v * ((1 + ρ) ^ m * R ^ m) := by
    rw [← mul_pow, mul_comm (1 + ρ)]
    exact h10
  have h12 : κ * (1 - a) * X ≤ κ * (1 - a) * (C_v * ((1 + ρ) ^ m * R ^ m)) :=
    mul_le_mul_of_nonneg_left h11 (mul_nonneg hκ.le (by linarith))
  have h13 : 1 / R * (1 + a) * X ≤ 2 * C_v * (1 + ρ) ^ m * R ^ (m - 1) := by
    have h14 : R ^ m = R ^ (m - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hm]
    calc 1 / R * (1 + a) * X ≤ 1 / R * 2 * (C_v * ((1 + ρ) ^ m * R ^ m)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hη.le) h11 hX0 (by positivity)
      _ = 2 * C_v * (1 + ρ) ^ m * R ^ (m - 1) := by
          rw [h14]
          field_simp
  rw [mul_pow] at h6
  linarith

end IsLocalized

end SpectralSystem

end BL
