/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.System

/-!
# The spaces `E_L` and their kernels

Section 1 of the paper: `E_L` is finite dimensional with orthonormal basis `φ_i`, `λ_i ≤ L`; `K_L`
is its reproducing
kernel; the transforms with kernels `∑ H(λ_i / L) φ_i(z) φ_i(w)`; the cut-off functions `β_ε`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

/-- The properties of the function `β_ε` of Section 1. The paper does not say that `β_ε` is
decreasing, but the proof
of Lemma 4 uses it. We extend `β_ε` to an even function. -/
structure IsCutoff (ε : ℝ) (β : ℝ → ℝ) : Prop extends IsMultiplier β where
  nonneg : ∀ x, 0 ≤ β x
  le_one : ∀ x, β x ≤ 1
  eq_one : ∀ x, |x| ≤ 1 - ε → β x = 1
  antitone : AntitoneOn β (Set.Ici 0)

/-- Cut-off functions exist. -/
theorem exists_isCutoff {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ β, IsCutoff ε β := by
  sorry

theorem IsCutoff.pos {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) : 0 < ε := by
  sorry

theorem IsCutoff.sq {ε : ℝ} {β : ℝ → ℝ} (h : IsCutoff ε β) : IsCutoff ε (fun x ↦ β x ^ 2) := by
  sorry

theorem IsMultiplier.mul {H G : ℝ → ℝ} (h : IsMultiplier H) (h' : IsMultiplier G) :
    IsMultiplier (fun x ↦ H x * G x) := by
  sorry

namespace SpectralSystem

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (S : SpectralSystem M μ)

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
@[simp] theorem mem_idx {L : ℝ} {i : S.ι} : i ∈ S.idx L ↔ S.lam i ≤ L := by
  sorry

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
theorem E_mono {L L' : ℝ} (h : L ≤ L') : S.E L ≤ S.E L' := by
  sorry

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
theorem φ_mem_E {L : ℝ} {i : S.ι} (h : S.lam i ≤ L) : S.φ i ∈ S.E L := by
  sorry

omit [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
theorem continuous_of_mem_E {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) : Continuous f := by
  sorry

instance finiteDimensional_E (L : ℝ) : FiniteDimensional ℝ (S.E L) := by
  sorry

/-- `k_L = dim E_L = #{λ_i ≤ L}`. -/
theorem finrank_E (L : ℝ) : finrank ℝ (S.E L) = (S.idx L).card := by
  sorry

/-- The Fourier coefficient `⟨f, φ_i⟩`. -/
noncomputable def coef (f : M → ℝ) (i : S.ι) : ℝ := ∫ x, f x * S.φ i x ∂μ

theorem eq_sum_coef {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) (z : M) :
    f z = ∑ i ∈ S.idx L, S.coef f i * S.φ i z := by
  sorry

theorem coef_sum {L : ℝ} (c : S.ι → ℝ) (i : S.ι) :
    S.coef (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) i = if S.lam i ≤ L then c i else 0 := by
  sorry

theorem sum_mem_E {L : ℝ} (c : S.ι → ℝ) : (fun z ↦ ∑ j ∈ S.idx L, c j * S.φ j z) ∈ S.E L := by
  sorry

/-- Parseval's identity in `E_L`. -/
theorem integral_sq_eq_sum {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) :
    ∫ x, f x ^ 2 ∂μ = ∑ i ∈ S.idx L, S.coef f i ^ 2 := by
  sorry

/-- `K_L` is the reproducing kernel of `E_L`. -/
theorem reproducing {L : ℝ} {f : M →
    ℝ} (hf : f ∈ S.E L) (z : M) : f z = ∫ w, S.K L z w * f w ∂μ := by
  sorry

theorem integral_K_diag (L : ℝ) : ∫ z, S.K L z z ∂μ = finrank ℝ (S.E L) := by
  sorry

theorem integral_K_sq (L : ℝ) (z : M) : ∫ w, S.K L z w ^ 2 ∂μ = S.K L z z := by
  sorry

theorem continuous_kernel (H : ℝ →
    ℝ) (L : ℝ) : Continuous (fun p : M × M ↦ S.kernel H L p.1 p.2) := by
  sorry

theorem kernel_comm (H : ℝ → ℝ) (L : ℝ) (z w : M) : S.kernel H L z w = S.kernel H L w z := by
  sorry

theorem kernel_mem_E (H : ℝ → ℝ) (L : ℝ) (z : M) : S.kernel H L z ∈ S.E L := by
  sorry

theorem integral_kernel_sq (H : ℝ → ℝ) (L : ℝ) (z : M) :
    ∫ w, S.kernel H L z w ^ 2 ∂μ = S.kernel (fun x ↦ H x ^ 2) L z z := by
  sorry

/-- The transform with kernel `S.kernel H L`: the operator `B_L^ε` of (2) if `H = β_ε`. -/
noncomputable def transform (H : ℝ → ℝ) (L : ℝ) (f : M →
    ℝ) (z : M) : ℝ := ∫ w, S.kernel H L z w * f w ∂μ

theorem transform_eq_sum (H : ℝ → ℝ) (L : ℝ) {f : M → ℝ} (hf : Integrable f μ) (z : M) :
    S.transform H L f z = ∑ i ∈ S.idx L, H (S.lam i / L) * S.coef f i * S.φ i z := by
  sorry

theorem transform_mem_E (H : ℝ → ℝ) (L : ℝ) {f : M →
    ℝ} (hf : Integrable f μ) : S.transform H L f ∈ S.E L := by
  sorry

/-- (13): the transform with a cut-off function at the level `2L` is the identity on `E_L`. -/
theorem transform_two_mul {β : ℝ → ℝ} (hβ : IsCutoff (1 / 2) β) {L : ℝ} (hL : 0 < L) {f : M →
    ℝ} (hf : f ∈ S.E L) (z : M) :
    f z = ∫ w, S.kernel β (2 * L) z w * f w ∂μ := by
  sorry

theorem integral_transform_sq_le {H : ℝ → ℝ} (h : ∀ x, |H x| ≤ 1) (L : ℝ) {f : M →
    ℝ} (hf : f ∈ S.E L) :
    ∫ x, S.transform H L f x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
  sorry

theorem K_le_kernel {ε L : ℝ} (hL : 0 < L) {β : ℝ → ℝ} (hβ : IsCutoff ε β) (z : M) :
    S.K (L * (1 - ε)) z z ≤ S.kernel β L z z := by
  sorry

theorem kernel_le_K {ε L : ℝ} {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) (z : M) : S.kernel β L z z ≤ S.K L z z := by
  sorry

theorem K_mono {L L' : ℝ} (h : L ≤ L') (z : M) : S.K L z z ≤ S.K L' z z := by
  sorry

end SpectralSystem

end BL
