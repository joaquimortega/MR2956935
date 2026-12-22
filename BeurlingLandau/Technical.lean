/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Concentration
public import BeurlingLandau.Interpolation

/-!
# The technical lemmas of Section 4.5

Lemmas 6 and 7 (localization of the discrete norm) and Lemmas 3 and 4 (number of large eigenvalues
of the modified concentration operator).

## Implementation notes

* Lemmas 6 and 7 are both deduced from `sum_sq_le_of_far`, for points at distance at least `t / L`
  from a set `T`; one can take `t₀ = t₁ = 1 / η`.
* NOTEBOOK: the paper proves (15) for `L¹` and (16) for `L^∞`, only for functions of `E_L`, and
  interpolates; Riesz–Thorin needs a linear operator on the whole spaces. The Cauchy–Schwarz
  inequality `exists_sq_le_integral_decay` gives the `L²` bound directly.
* In Lemma 3 the condition `N_L < k_L` of the paper is not needed (`card_eigenvalues_gt_le`).
* NOTEBOOK: Lemma 4 uses that `β_ε` is decreasing, which the paper does not say, and needs that the
  functions `f_j` of the paper are the interpolants of least norm.
* The eigenvalue count of Lemma 4 is `finrank_le_card_eigenvalues_of_localized`, applied to the
  interpolants of the data on the points of the smaller ball; no orthogonal complement is formed
  beyond `exists_linear_interpolation`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- The common part of Lemmas 6 and 7: the sum over separated points that are at distance at least
`t / L` from a set `T`. -/
private theorem sum_sq_le_of_far (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ t : ℝ, 1 / η ≤ t → ∀ L : ℝ, 1 ≤ L →
      ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) →
      ∀ (J : Finset (Fin n)) (T : Set M), MeasurableSet T →
        (∀ w ∈ T, ∀ j ∈ J, t / L ≤ dist (x j) w) → ∀ f ∈ S.E L,
        (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j ∈ J, f (x j) ^ 2 ≤
          C * ∫ y in Tᶜ, f y ^ 2 ∂μ + C * η * ∫ y in T, f y ^ 2 ∂μ := by
  obtain ⟨C₀, hC₀, hpt⟩ := h.exists_sq_le_integral_decay (N := m + 1) (by lia)
  obtain ⟨C₁, hC₁, hsum⟩ := h.exists_sum_decay_le (N := m + 1) (by lia) hs
  obtain ⟨c, _, hc, _, hk⟩ := h.exists_finrank_bounds
  refine ⟨C₀ * C₁ / c, by positivity, fun η hη t ht L hL n x hsep J T hT hfar f hf ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hk1 := (hk L hL).1
  set k : ℝ := (finrank ℝ (S.E L) : ℝ) with hkdef
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk1
  set C : ℝ := C₀ * C₁ / c with hC
  have hC0 : 0 < C := by positivity
  have hfc : Continuous f := S.continuous_of_mem_E hf
  set g : Fin n → M → ℝ := fun j w ↦ L ^ m / (1 + L * dist (x j) w) ^ (m + 1) with hg
  have hden : ∀ j w, 0 < 1 + L * dist (x j) w := fun j w ↦ by
    have : 0 ≤ L * dist (x j) w := mul_nonneg hL0.le dist_nonneg
    linarith
  have hgc : ∀ j, Continuous (g j) := fun j ↦
    continuous_decay_dist hL0.le _ _ continuous_const continuous_id
  set G : M → ℝ := fun w ↦ C₀ / k * ∑ j ∈ J, g j w with hG
  have hGc : Continuous G := continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hgc j)
  have h1 : (1 / k) * ∑ j ∈ J, f (x j) ^ 2 ≤ ∫ w, G w * f w ^ 2 ∂μ := by
    have e : ∫ w, G w * f w ^ 2 ∂μ = (1 / k) * ∑ j ∈ J, C₀ * ∫ w, g j w * f w ^ 2 ∂μ := by
      have e1 : ∀ w, G w * f w ^ 2 = (1 / k) * ∑ j ∈ J, C₀ * (g j w * f w ^ 2) := fun w ↦ by
        simp only [hG, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [e1]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
        (show Integrable (fun w ↦ g j w * f w ^ 2) μ from
          integrable_of_continuous_compact ((hgc j).mul (hfc.pow 2))).const_mul _]
      simp only [integral_const_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt L hL f hf (x j))
      (by positivity)
  have hGle : ∀ ρ : ℝ, 0 ≤ ρ → ∀ w, (∀ j ∈ J, ρ / L ≤ dist (x j) w) → G w ≤ C / (1 + ρ) := by
    intro ρ hρ w hw
    have h2 : ∑ j ∈ J, 1 / (1 + L * dist (x j) w) ^ (m + 1) ≤ C₁ / (1 + ρ) := by
      have h3 := hsum L hL n x hsep ρ hρ w
      rw [show m + 1 - m = 1 by lia, pow_one] at h3
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
        fun j _ _ ↦ ?_) h3
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hw j hj⟩
      · exact one_div_nonneg.2 (pow_nonneg (hden j w).le _)
    have h4 : ∑ j ∈ J, g j w = L ^ m * ∑ j ∈ J, 1 / (1 + L * dist (x j) w) ^ (m + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hg, mul_one_div]
    have h5 : L ^ m / k ≤ 1 / c := by
      rw [div_le_div_iff₀ hk0 hc]
      linarith
    have h6 : 0 ≤ ∑ j ∈ J, 1 / (1 + L * dist (x j) w) ^ (m + 1) :=
      Finset.sum_nonneg fun j _ ↦ one_div_nonneg.2 (pow_nonneg (hden j w).le _)
    calc G w = C₀ * (L ^ m / k) * ∑ j ∈ J, 1 / (1 + L * dist (x j) w) ^ (m + 1) := by
          simp only [hG, h4]
          ring
      _ ≤ C₀ * (1 / c) * (C₁ / (1 + ρ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 hC₀.le) h2 h6 (by positivity)
      _ = C / (1 + ρ) := by
          rw [hC]
          ring
  have hGf : Integrable (fun w ↦ G w * f w ^ 2) μ :=
    integrable_of_continuous_compact (hGc.mul (hfc.pow 2))
  have hf2 : Integrable (fun w ↦ f w ^ 2) μ := integrable_of_continuous_compact (hfc.pow 2)
  have h7 : ∫ w in Tᶜ, G w * f w ^ 2 ∂μ ≤ C * ∫ y in Tᶜ, f y ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hGf.integrableOn (hf2.integrableOn.const_mul _) fun w ↦ ?_
    have h8 := hGle 0 le_rfl w fun j _ ↦ by rw [zero_div]; exact dist_nonneg
    rw [add_zero, div_one] at h8
    exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  have h9 : ∫ w in T, G w * f w ^ 2 ∂μ ≤ C * η * ∫ y in T, f y ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hGf.integrableOn (hf2.integrableOn.const_mul _) hT fun w hw ↦ ?_
    have h8 := hGle t ht0.le w (hfar w hw)
    refine mul_le_mul_of_nonneg_right (h8.trans ?_) (sq_nonneg _)
    rw [div_le_iff₀ (by linarith)]
    have h10 : 1 ≤ η * t := by
      rw [div_le_iff₀ hη] at ht
      linarith
    have h11 : C * 1 ≤ C * (η * (1 + t)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hC0.le
    linarith
  have h12 := integral_add_compl hT hGf
  linarith

open scoped Classical in
/-- **Lemma 6.** `C` depends only on the system and on the separation `s`, and `t₀` only on `s` and
`η`. -/
theorem lemma6 (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ L : ℝ, 1 ≤ L →
      ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ R : ℝ, 0 < R →
        ∀ ξ : M, ∀ f ∈ S.E L,
        (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j with x j ∉ Metric.ball ξ ((R + t) / L), f (x j) ^ 2 ≤
          C * ∫ y in (Metric.ball ξ (R / L))ᶜ, f y ^ 2 ∂μ + C * η * ∫ y in Metric.ball ξ (R / L),
            f y ^ 2 ∂μ := by
  obtain ⟨C, hC, hcore⟩ := h.sum_sq_le_of_far hs
  refine ⟨C, hC, fun η hη ↦ ⟨1 / η, by positivity, fun t ht L hL n x hsep R _ ξ f hf ↦ ?_⟩⟩
  have : 0 < L := by linarith
  refine hcore η hη t ht L hL n x hsep _ _ measurableSet_ball (fun w hw j hj ↦ ?_) f hf
  have h1 : (R + t) / L ≤ dist (x j) ξ :=
    not_lt.1 fun hc ↦ (Finset.mem_filter.1 hj).2 (Metric.mem_ball.2 hc)
  have h2 := Metric.mem_ball.1 hw
  have h3 := dist_triangle (x j) w ξ
  rw [add_div] at h1
  linarith

open scoped Classical in
/-- **Lemma 7.** -/
theorem lemma7 (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ L : ℝ, 1 ≤ L →
      ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ R : ℝ, 0 < R →
        ∀ ξ : M, ∀ f ∈ S.E L,
        (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j with x j ∈ Metric.ball ξ ((R - t) / L), f (x j) ^ 2 ≤
          C * ∫ y in Metric.ball ξ (R / L), f y ^ 2 ∂μ + C * η * ∫ y in (Metric.ball ξ (R / L))ᶜ,
            f y ^ 2 ∂μ := by
  obtain ⟨C, hC, hcore⟩ := h.sum_sq_le_of_far hs
  refine ⟨C, hC, fun η hη ↦ ⟨1 / η, by positivity, fun t ht L hL n x hsep R _ ξ f hf ↦ ?_⟩⟩
  have : 0 < L := by linarith
  have h0 := hcore η hη t ht L hL n x hsep
    (Finset.univ.filter fun j ↦ x j ∈ Metric.ball ξ ((R - t) / L)) (Metric.ball ξ (R / L))ᶜ
    measurableSet_ball.compl (fun w hw j hj ↦ ?_) f hf
  · rwa [compl_compl] at h0
  have h1 := Metric.mem_ball.1 (Finset.mem_filter.1 hj).2
  have h2 : R / L ≤ dist w ξ := not_lt.1 fun hc ↦ hw (Metric.mem_ball.2 hc)
  have h3 := dist_triangle w (x j) ξ
  rw [sub_div] at h1
  rw [dist_comm (x j) w]
  linarith

/-- **Lemma 3.** At most `N_L = #(𝒵(L) ∩ B(ξ, (R + t)/L))` eigenvalues of the modified concentration
operator are larger than `γ`; `t₀` and `γ < 1` do not depend on `ε`, `R`, `L`, `ξ`. -/
theorem lemma3 (h : S.IsLocalized m) {Z : TriangularFamily M} (hsep : Z.UniformlySeparated)
    (hZ : IsMZ μ S.E Z) :
    ∃ t₀ γ : ℝ, 0 < t₀ ∧ 0 < γ ∧ γ < 1 ∧ ∀ t : ℝ, t₀ ≤ t → ∀ ε : ℝ, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
        Nat.card {i // γ < (S.isHermitian_concMatrix β L (Metric.ball ξ (R / L))).eigenvalues i} ≤
          Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R + t) / L)} := by
  obtain ⟨s, hs, hZs⟩ := hsep
  obtain ⟨_, C_Z, hC_Z, hMZ⟩ := hZ
  obtain ⟨C, hC, h6⟩ := h.lemma6 hs
  set C₃ : ℝ := max (2 * C_Z * C) 2
  have hC₃2 : 2 ≤ C₃ := le_max_right _ _
  have hC₃0 : 0 < C₃ := by linarith
  have hinv : 1 / C₃ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hC₃2
  have hinv0 : 0 < 1 / C₃ := by positivity
  obtain ⟨t₀, ht₀, h6'⟩ := h6 (1 / (2 * C_Z * C)) (by positivity)
  refine ⟨t₀, 1 - 1 / C₃, ht₀, by linarith, by linarith, fun t ht ε β hβ L hL R hR ξ ↦ ?_⟩
  classical
  set B := Metric.ball ξ (R / L)
  set J := {j // Z.pt L j ∈ Metric.ball ξ ((R + t) / L)}
  set e : Fin (Nat.card J) ≃ J := (Finite.equivFin J).symm
  let ℓ : Fin (Nat.card J) → (S.idx L → ℝ) →ₗ[ℝ] ℝ := fun k ↦
    ∑ i : S.idx L, (β (S.lam i / L) * S.φ i (Z.pt L (e k).val)) • LinearMap.proj i
  refine card_eigenvalues_gt_le _ ℓ fun c hc ↦ ?_
  set a : S.idx L → ℝ := fun i ↦ β (S.lam i / L) * c i with ha
  set F : M → ℝ := fun x ↦ ∑ i : S.idx L, a i * S.φ i x with hF
  have hFE : F ∈ S.E L := by
    have e1 : F = ∑ i : S.idx L, a i • S.φ i := by
      funext x
      simp [hF]
    rw [e1]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (S.φ_mem_E (S.mem_idx.1 i.property))
  have hFz : ∀ j, Z.pt L j ∈ Metric.ball ξ ((R + t) / L) → F (Z.pt L j) = 0 := by
    intro j hj
    have h1 := hc (e.symm ⟨j, hj⟩)
    simp only [ℓ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      Equiv.apply_symm_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [ha]; ring
  rw [S.dotProduct_concMatrix_mulVec]
  change ∫ x in B, F x ^ 2 ∂μ ≤ (1 - 1 / C₃) * (c ⬝ᵥ c)
  have hF2 : Integrable (fun x ↦ F x ^ 2) μ :=
    integrable_of_continuous_compact ((S.continuous_of_mem_E hFE).pow 2)
  set I := ∫ x, F x ^ 2 ∂μ with hI
  have hsplit : ∫ x in B, F x ^ 2 ∂μ + ∫ x in Bᶜ, F x ^ 2 ∂μ = I :=
    integral_add_compl measurableSet_ball hF2
  have hBc : 0 ≤ ∫ x in Bᶜ, F x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : I ≤ C₃ * ∫ x in Bᶜ, F x ^ 2 ∂μ := by
    have h3 := (hMZ L hL F hFE).2
    have h4 : ∑ j, F (Z.pt L j) ^ 2 =
        ∑ j with Z.pt L j ∉ Metric.ball ξ ((R + t) / L), F (Z.pt L j) ^ 2 := by
      rw [Finset.sum_filter_of_ne]
      intro j _ hj hc'
      exact hj (by rw [hFz j hc', zero_pow two_ne_zero])
    have h5 := h6' t ht L hL (Z.card L) (Z.pt L) (hZs L hL) R hR ξ F hFE
    rw [← h4] at h5
    have h7 : I ≤ C_Z * (C * ∫ x in Bᶜ, F x ^ 2 ∂μ +
        C * (1 / (2 * C_Z * C)) * ∫ x in B, F x ^ 2 ∂μ) := by
      refine h3.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h5 hC_Z.le))
      ring
    have h8 : C_Z * (C * ∫ x in Bᶜ, F x ^ 2 ∂μ +
        C * (1 / (2 * C_Z * C)) * ∫ x in B, F x ^ 2 ∂μ) =
        C_Z * C * ∫ x in Bᶜ, F x ^ 2 ∂μ + (∫ x in B, F x ^ 2 ∂μ) / 2 := by
      field_simp
    have h9 : 2 * C_Z * C * ∫ x in Bᶜ, F x ^ 2 ∂μ ≤ C₃ * ∫ x in Bᶜ, F x ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hBc
    linarith
  have h10 : ∫ x in B, F x ^ 2 ∂μ ≤ (1 - 1 / C₃) * I := by
    have h11 : 1 / C₃ * I ≤ ∫ x in Bᶜ, F x ^ 2 ∂μ := by
      rw [one_div, inv_mul_le_iff₀ hC₃0]
      exact h2
    linarith
  refine h10.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [hI, hF, S.integral_sq_sum_idx]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ha, mul_pow, ← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hβ.nonneg _) (hβ.le_one _))

omit [Nonempty M] in
/-- The eigenvalue count behind Lemma 4: a space of functions of `E_L`, on which the norm over `M`
is controlled by the norm over `A`, has dimension at most the number of eigenvalues of
`T_{L(1+ρ), A}` that are at least `C⁻¹ β(1/(1+ρ))²`. -/
private theorem finrank_le_card_eigenvalues_of_localized {ε : ℝ} {β : ℝ → ℝ} (hβ : IsCutoff ε β)
    {ρ : ℝ} (hρ : 0 < ρ) (hb : 0 < β (1 / (1 + ρ))) {L : ℝ} (hL : 1 ≤ L) (A : Set M)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V →ₗ[ℝ] (M → ℝ))
    (hgE : ∀ d, g d ∈ S.E L) (hg0 : ∀ d, g d = 0 → d = 0) {C : ℝ} (hC : 0 < C)
    (hloc : ∀ d, ∫ x, g d x ^ 2 ∂μ ≤ C * ∫ x in A, g d x ^ 2 ∂μ) :
    finrank ℝ V ≤ Nat.card {i // C⁻¹ * β (1 / (1 + ρ)) ^ 2 ≤
      (S.isHermitian_concMatrix β (L * (1 + ρ)) A).eigenvalues i} := by
  have hL0 : 0 < L := by linarith
  set L' := L * (1 + ρ) with hL'
  have hLL' : L ≤ L' := le_mul_of_one_le_right hL0.le (by linarith)
  set b := β (1 / (1 + ρ))
  have hgc : ∀ d, Continuous (g d) := fun d ↦ S.continuous_of_mem_E (hgE d)
  have hcoef : ∀ (d : V) (i : S.ι), ¬ S.lam i ≤ L → S.coef (μ := μ) (g d) i = 0 := by
    intro d i hi'
    have e : g d = fun z ↦ ∑ j ∈ S.idx L, S.coef (μ := μ) (g d) j * S.φ j z :=
      funext fun z ↦ S.eq_sum_coef (hgE d) z
    rw [e, S.coef_sum, ite_eq_right hi']
  -- the coefficients of `B_{L'}⁻¹ g`
  let T : (V) →ₗ[ℝ] (S.idx L' → ℝ) :=
    { toFun := fun d i ↦ S.coef (μ := μ) (g d) i / β (S.lam i / L')
      map_add' := fun d d' ↦ by
        funext i
        have e : S.coef (μ := μ) (g (d + d')) i =
            S.coef (μ := μ) (g d) i + S.coef (μ := μ) (g d') i := by
          simp only [coef, map_add, Pi.add_apply, add_mul]
          exact integral_add (integrable_of_continuous_compact ((hgc d).mul (S.continuous_φ _)))
            (integrable_of_continuous_compact ((hgc d').mul (S.continuous_φ _)))
        simp only [Pi.add_apply, e, add_div]
      map_smul' := fun a d ↦ by
        funext i
        have e : S.coef (μ := μ) (g (a • d)) i = a * S.coef (μ := μ) (g d) i := by
          simp only [coef, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
        simp only [Pi.smul_apply, e, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  have hβb : ∀ i : S.ι, S.lam i ≤ L → b ≤ β (S.lam i / L') := by
    intro i hiL
    have h1 : S.lam i / L' ≤ 1 / (1 + ρ) := by
      rw [hL', ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_one hL0).2 hiL) (by linarith)
    have h2 : 0 ≤ S.lam i / L' := div_nonneg (S.lam_nonneg i) (hL0.le.trans hLL')
    exact hβ.antitone h2 (h2.trans h1) h1
  have hβT : ∀ d (i : S.idx L'), β (S.lam i / L') * T d i = S.coef (μ := μ) (g d) i := by
    intro d i
    by_cases hiL : S.lam i ≤ L
    · exact mul_div_cancel₀ _ (hb.trans_le (hβb i hiL)).ne'
    · change β (S.lam i / L') * (S.coef (μ := μ) (g d) i / β (S.lam i / L')) = _
      rw [hcoef d i hiL, zero_div, mul_zero]
  have hrec : ∀ d, (fun x ↦ ∑ i : S.idx L', β (S.lam i / L') * T d i * S.φ i x) = g d := by
    intro d
    funext x
    simp only [hβT]
    rw [S.eq_sum_coef (S.E_mono hLL' (hgE d)) x]
    exact Finset.sum_coe_sort (S.idx L') fun i ↦ S.coef (μ := μ) (g d) i * S.φ i x
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    refine hg0 d ?_
    rw [← hrec d]
    funext x
    simp [hd]
  have hV : finrank ℝ (LinearMap.range T) = finrank ℝ V := by
    exact LinearMap.finrank_range_of_inj hinj
  refine hV ▸ finrank_le_card_eigenvalues_ge _ _ ?_
  rintro _ ⟨d, rfl⟩
  have hquad : T d ⬝ᵥ (S.concMatrix β L' A).mulVec (T d) = ∫ x in A, g d x ^ 2 ∂μ := by
    rw [S.dotProduct_concMatrix_mulVec, ← hrec d]
  rw [hquad]
  have hbI : b ^ 2 * (T d ⬝ᵥ T d) ≤ ∫ x, g d x ^ 2 ∂μ := by
    rw [← hrec d, S.integral_sq_sum_idx]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hiL : S.lam i ≤ L
    · rw [mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hβb i hiL) 2) (sq_nonneg _)
    · have h0 : T d i = 0 := by
        change S.coef (μ := μ) (g d) i / β (S.lam i / L') = 0
        rw [hcoef d i hiL, zero_div]
      simp [h0]
  rw [mul_assoc, inv_mul_le_iff₀ hC]
  exact hbI.trans (hloc d)

/-- **Lemma 4.** At least `n_L = #(𝒵(L) ∩ B(ξ, (R - t)/L))` eigenvalues of `T_{L(1+ρ), A_L}` are at
least `δ = C β_ε(1/(1+ρ))²`; `t₁` and `C` do not depend on `ε`, `ρ`, `R`, `L`, `ξ`. -/
theorem lemma4 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    ∃ t₁ C : ℝ, 0 < t₁ ∧ 0 < C ∧ ∀ t : ℝ, t₁ ≤ t → ∀ ε : ℝ, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∀ ρ : ℝ, 0 < ρ →
      0 < β (1 / (1 + ρ)) → ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
        Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R - t) / L)} ≤
          Nat.card {i // C * β (1 / (1 + ρ)) ^ 2 ≤
            (S.isHermitian_concMatrix β (L * (1 + ρ)) (Metric.ball ξ (R / L))).eigenvalues i} := by
  obtain ⟨s, hs, hZs⟩ := h.proposition1 hZ
  obtain ⟨C₂, hC₂, hP⟩ := exists_linear_interpolation hZ
  obtain ⟨C, hC, h7⟩ := h.lemma7 hs
  obtain ⟨t₁, ht₁, h7'⟩ := h7 (1 / (2 * C₂ * C)) (by positivity)
  set C₃ : ℝ := 2 * C₂ * C with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨t₁, C₃⁻¹, ht₁, by positivity, fun t ht ε β hβ ρ hρ hb L hL R hR ξ ↦ ?_⟩
  classical
  have : 0 < L := by linarith
  set B := Metric.ball ξ (R / L)
  obtain ⟨P, hPd⟩ := hP L hL
  set p : Fin (Z.card L) → Prop := fun j ↦ Z.pt L j ∈ Metric.ball ξ ((R - t) / L)
  -- extension by zero of the data on the points of the smaller ball
  let ext : ({j // p j} → ℝ) →ₗ[ℝ] (Fin (Z.card L) → ℝ) :=
    { toFun := fun d j ↦ if hj : p j then d ⟨j, hj⟩ else 0
      map_add' := fun d d' ↦ by
        funext j
        by_cases hj : p j <;> simp [hj]
      map_smul' := fun a d ↦ by
        funext j
        by_cases hj : p j <;> simp [hj] }
  let g : ({j // p j} → ℝ) →ₗ[ℝ] (M → ℝ) := (S.E L).subtype ∘ₗ P ∘ₗ ext
  have hgE : ∀ d, g d ∈ S.E L := fun d ↦ (P (ext d)).property
  have hgc : ∀ d, Continuous (g d) := fun d ↦ S.continuous_of_mem_E (hgE d)
  have hgz : ∀ d j, g d (Z.pt L j) = ext d j := fun d j ↦ (hPd (ext d)).1 j
  have hg0 : ∀ d, g d = 0 → d = 0 := fun d h1 ↦ by
    funext j
    have h2 := hgz d j.val
    rw [h1] at h2
    simpa [ext, j.property] using h2.symm
  have hloc : ∀ d, ∫ x, g d x ^ 2 ∂μ ≤ C₃ * ∫ x in B, g d x ^ 2 ∂μ := by
    intro d
    have hg2 : Integrable (fun x ↦ g d x ^ 2) μ := integrable_of_continuous_compact ((hgc d).pow 2)
    set I := ∫ x, g d x ^ 2 ∂μ
    have hsplit : ∫ x in B, g d x ^ 2 ∂μ + ∫ x in Bᶜ, g d x ^ 2 ∂μ = I :=
      integral_add_compl measurableSet_ball hg2
    have : 0 ≤ ∫ x in Bᶜ, g d x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hB0 : 0 ≤ ∫ x in B, g d x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : I ≤ C₂ / (finrank ℝ (S.E L) : ℝ) * ∑ j, ext d j ^ 2 := (hPd (ext d)).2
    have h2 : ∑ j, ext d j ^ 2 = ∑ j with p j, g d (Z.pt L j) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [hgz]
      · simp [ext, hj]
    have h3 := h7' t ht L hL (Z.card L) (Z.pt L) (hZs L hL) R hR ξ (g d) (hgE d)
    have h4 : I ≤ C₂ * (C * ∫ x in B, g d x ^ 2 ∂μ +
        C * (1 / (2 * C₂ * C)) * ∫ x in Bᶜ, g d x ^ 2 ∂μ) := by
      refine h1.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h3 hC₂.le))
      rw [h2]
      ring
    have h5 : C₂ * (C * ∫ x in B, g d x ^ 2 ∂μ +
        C * (1 / (2 * C₂ * C)) * ∫ x in Bᶜ, g d x ^ 2 ∂μ) =
        C₂ * C * ∫ x in B, g d x ^ 2 ∂μ + (∫ x in Bᶜ, g d x ^ 2 ∂μ) / 2 := by
      field_simp
    have : C₃ * ∫ x in B, g d x ^ 2 ∂μ = 2 * (C₂ * C * ∫ x in B, g d x ^ 2 ∂μ) := by
      rw [hC₃]
      ring
    linarith
  have h1 := finrank_le_card_eigenvalues_of_localized (S := S) hβ hρ hb hL B g hgE hg0
    hC₃0 hloc
  rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h1

end SpectralSystem.IsLocalized

end BL
