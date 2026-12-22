/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Density

/-!
# Remarks 2 and 3, and complex functions

The definitions in terms of the normalized reproducing kernels (frames and Riesz sequences), and the
equivalence of the real definitions with those for complex-valued functions.

## Implementation notes

* NOTEBOOK: the left side of Remark 3 carries a factor `1 / k_L` in the paper, which has to be
  deleted: for `m_L = 1` the middle term is `|c|²`.
* In Remark 3 the combinations `∑_j c_j K̃_L(z_j, ·)` are `kernelComb`; the two directions are
  `riesz_of_isInterpolating` and `isInterpolating_of_riesz`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section Complex

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) (E : ℝ → Submodule ℝ (M → ℝ))

/-- The complex-valued functions with real and imaginary parts in `V`: the complex span of `V`. -/
def complexSpace (V : Submodule ℝ (M → ℝ)) : Submodule ℂ (M → ℂ) where
  carrier := {f | (fun x ↦ (f x).re) ∈ V ∧ (fun x ↦ (f x).im) ∈ V}
  add_mem' := fun hf hg ↦ ⟨V.add_mem hf.1 hg.1, V.add_mem hf.2 hg.2⟩
  zero_mem' := ⟨V.zero_mem, V.zero_mem⟩
  smul_mem' := fun c f hf ↦ by
    constructor
    · have : (fun x ↦ ((c • f) x).re) =
          c.re • (fun x ↦ (f x).re) - c.im • (fun x ↦ (f x).im) := by
        funext x
        simp [Complex.mul_re]
      change (fun x ↦ ((c • f) x).re) ∈ V
      rw [this]
      exact V.sub_mem (V.smul_mem _ hf.1) (V.smul_mem _ hf.2)
    · have : (fun x ↦ ((c • f) x).im) =
          c.re • (fun x ↦ (f x).im) + c.im • (fun x ↦ (f x).re) := by
        funext x
        simp [Complex.mul_im]
      change (fun x ↦ ((c • f) x).im) ∈ V
      rw [this]
      exact V.add_mem (V.smul_mem _ hf.2) (V.smul_mem _ hf.1)

/-- Definition 2 for complex-valued functions. -/
def IsMZComplex (Z : TriangularFamily M) : Prop :=
  (∀ L : ℝ, 1 ≤ L → finrank ℝ (E L) ≤ Z.card L) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ complexSpace (E L),
    C⁻¹ / (finrank ℝ (E L) : ℝ) * ∑ j, ‖f (Z.pt L j)‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ ∧
    ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C / (finrank ℝ (E L) : ℝ) * ∑ j, ‖f (Z.pt L j)‖ ^ 2

/-- Definition 3 for complex-valued functions. -/
def IsInterpolatingComplex (Z : TriangularFamily M) : Prop :=
  (∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (E L)) ∧
  ∀ c : (L : ℝ) → Fin (Z.card L) → ℂ,
    (∃ B : ℝ, ∀ L : ℝ, 1 ≤ L → (1 / (finrank ℝ (E L) : ℝ)) * ∑ j, ‖c L j‖ ^ 2 ≤ B) →
    ∃ f : ℝ → M → ℂ, (∀ L : ℝ, 1 ≤ L → f L ∈ complexSpace (E L)) ∧
      (∃ B : ℝ, ∀ L : ℝ, 1 ≤ L → ∫ x, ‖f L x‖ ^ 2 ∂μ ≤ B) ∧
      ∀ L : ℝ, 1 ≤ L → ∀ j, f L (Z.pt L j) = c L j

variable {μ E}

omit [MeasurableSpace M] in
/-- A real function, seen as a complex one, is in the complex span. -/
private theorem ofReal_mem_complexSpace {V : Submodule ℝ (M → ℝ)} {f : M → ℝ} (hf : f ∈ V) :
    (fun x ↦ (f x : ℂ)) ∈ complexSpace V :=
  ⟨by simpa using hf, by
    change (fun _ ↦ (0 : ℝ)) ∈ V
    exact V.zero_mem⟩

/-- `‖z‖² = (re z)² + (im z)²`. -/
private theorem norm_sq_eq_re_add_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The squared norm of a complex function is the sum of those of its parts. -/
private theorem integral_norm_sq_eq {f : M → ℂ} (h1 : Integrable (fun x ↦ (f x).re ^ 2) μ)
    (h2 : Integrable (fun x ↦ (f x).im ^ 2) μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = (∫ x, (f x).re ^ 2 ∂μ) + ∫ x, (f x).im ^ 2 ∂μ := by
  simp only [norm_sq_eq_re_add_im]
  exact integral_add h1 h2

/-- Definition 2 is the same for real and for complex functions. -/
theorem isMZComplex_iff (hint : ∀ L, ∀ f ∈ E L,
    Integrable (fun x ↦ f x ^ 2) μ) (Z : TriangularFamily M) :
    IsMZComplex μ E Z ↔ IsMZ μ E Z := by
  refine and_congr_right fun _ ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
    forall_congr' fun L ↦ forall_congr' fun _ ↦ ⟨fun H f hf ↦ ?_, fun H f hf ↦ ?_⟩
  · simpa using H _ (ofReal_mem_complexSpace hf)
  · have h1 := H _ hf.1
    have h2 := H _ hf.2
    rw [integral_norm_sq_eq (hint L _ hf.1) (hint L _ hf.2)]
    simp only [norm_sq_eq_re_add_im, Finset.sum_add_distrib, mul_add]
    exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

/-- Definition 3 is the same for real and for complex functions. -/
theorem isInterpolatingComplex_iff (hint : ∀ L, ∀ f ∈ E L, Integrable (fun x ↦ f x ^ 2) μ)
    (Z : TriangularFamily M) : IsInterpolatingComplex μ E Z ↔ IsInterpolating μ E Z := by
  refine and_congr_right fun _ ↦ ⟨fun H c hc ↦ ?_, fun H c hc ↦ ?_⟩
  · obtain ⟨f, hfE, ⟨B, hB⟩, hfc⟩ := H (fun L j ↦ (c L j : ℂ)) (by simpa using hc)
    refine ⟨fun L x ↦ (f L x).re, fun L hL ↦ (hfE L hL).1, ⟨B, fun L hL ↦ ?_⟩,
      fun L hL j ↦ by simp [hfc L hL j]⟩
    have h1 := hB L hL
    rw [integral_norm_sq_eq (hint L _ (hfE L hL).1) (hint L _ (hfE L hL).2)] at h1
    exact le_trans (le_add_of_nonneg_right (integral_nonneg fun x ↦ sq_nonneg _)) h1
  · obtain ⟨B, hB⟩ := hc
    have hpart : ∀ π : ℂ → ℝ, (∀ z, π z ^ 2 ≤ ‖z‖ ^ 2) →
        ∃ B : ℝ, ∀ L : ℝ, 1 ≤ L → (1 / (finrank ℝ (E L) : ℝ)) * ∑ j, π (c L j) ^ 2 ≤ B :=
      fun π hπ ↦ ⟨B, fun L hL ↦ le_trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hπ _) (by positivity)) (hB L hL)⟩
    obtain ⟨f, hfE, ⟨B1, hB1⟩, hfc⟩ := H (fun L j ↦ (c L j).re) (hpart Complex.re fun z ↦ by
      rw [norm_sq_eq_re_add_im]
      exact le_add_of_nonneg_right (sq_nonneg _))
    obtain ⟨g, hgE, ⟨B2, hB2⟩, hgc⟩ := H (fun L j ↦ (c L j).im) (hpart Complex.im fun z ↦ by
      rw [norm_sq_eq_re_add_im]
      exact le_add_of_nonneg_left (sq_nonneg _))
    set F : ℝ → M → ℂ := fun L x ↦ ⟨f L x, g L x⟩
    refine ⟨F, fun L hL ↦ ⟨hfE L hL, hgE L hL⟩, ⟨B1 + B2, fun L hL ↦ ?_⟩,
      fun L hL j ↦ Complex.ext (hfc L hL j) (hgc L hL j)⟩
    rw [integral_norm_sq_eq (f := F L) (hint L _ (hfE L hL)) (hint L _ (hgE L hL))]
    exact add_le_add (hB1 L hL) (hB2 L hL)

end Complex

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [Nonempty M] in
/-- The integral against a normalized reproducing kernel is a normalized value. -/
private theorem integral_mul_normalized {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) (z : M) (a : ℝ) :
    ∫ w, f w * (S.K L z w / a) ∂μ = f z / a := by
  have : ∀ w, f w * (S.K L z w / a) = S.K L z w * f w / a := fun w ↦ by ring
  simp only [this]
  rw [integral_div, ← S.reproducing hf z]

/-- `∑_j |f(z_j)|² / K_L(z_j, z_j)` is comparable with `k_L⁻¹ ∑_j |f(z_j)|²`. -/
private theorem exists_sum_normalized_bounds (h : S.IsLocalized m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M) (v : Fin n → ℝ),
      a * (1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, v j ^ 2) ≤
        ∑ j, (v j / √(S.K L (x j) (x j))) ^ 2 ∧
      ∑ j, (v j / √(S.K L (x j) (x j))) ^ 2 ≤
        b * (1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, v j ^ 2) := by
  obtain ⟨c, C, hc, hC, hdiag⟩ := h.exists_diag_bounds
  obtain ⟨ck, Ck, hck, hCk, hk⟩ := h.exists_finrank_bounds
  refine ⟨ck / C, Ck / c, div_pos hck hC, div_pos hCk hc, fun L hL n x v ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hLm : 0 < L ^ m := pow_pos hL0 m
  set k : ℝ := (finrank ℝ (S.E L) : ℝ)
  have hk0 : 0 < k := (mul_pos hck hLm).trans_le (hk L hL).1
  have hsum : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hKpos : ∀ j, 0 < S.K L (x j) (x j) := fun j ↦
    (mul_pos hc hLm).trans_le (hdiag L hL (x j)).1
  have he : ∀ j, (v j / √(S.K L (x j) (x j))) ^ 2 = v j ^ 2 / S.K L (x j) (x j) := fun j ↦ by
    rw [div_pow, Real.sq_sqrt (hKpos j).le]
  simp only [he]
  constructor
  · have h1 : ck / C * (1 / k) ≤ 1 / (C * L ^ m) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hC hk0) (mul_pos hC hLm), one_mul]
      have := mul_le_mul_of_nonneg_left (hk L hL).1 hC.le
      linarith
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h1 hsum).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hKpos j) (hdiag L hL (x j)).2
  · have h1 : 1 / (c * L ^ m) ≤ Ck / c * (1 / k) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hc hLm) (mul_pos hc hk0), one_mul]
      have := mul_le_mul_of_nonneg_left (hk L hL).2 hc.le
      linarith
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hsum)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hLm) (hdiag L hL (x j)).1

/-- **Remark 2.** Marcinkiewicz–Zygmund families are those whose normalized reproducing kernels
`K̃_L(z_j, ·) = K_L(z_j, ·) / ‖K_L(z_j, ·)‖₂` are frames of `E_L`, uniformly in `L`. -/
theorem remark2 (h : S.IsLocalized m) (Z : TriangularFamily M) :
    IsMZ μ S.E Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L,
      C⁻¹ * ∫ x, f x ^ 2 ∂μ ≤ ∑ j, (∫ w,
        f w * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j))) ∂μ) ^ 2 ∧
      ∑ j, (∫ w, f w * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j))) ∂μ) ^ 2 ≤ C * ∫ x,
        f x ^ 2 ∂μ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_sum_normalized_bounds
  have key : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L,
      a * (1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2) ≤
        ∑ j, (∫ w, f w * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j))) ∂μ) ^ 2 ∧
      ∑ j, (∫ w, f w * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j))) ∂μ) ^ 2 ≤
        b * (1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2) := by
    intro L hL f hf
    simp only [integral_mul_normalized hf]
    exact hab L hL _ (Z.pt L) fun j ↦ f (Z.pt L j)
  have e1 : ∀ (C L : ℝ) (s : ℝ), C⁻¹ / (finrank ℝ (S.E L) : ℝ) * s =
      C⁻¹ * (1 / (finrank ℝ (S.E L) : ℝ) * s) := fun C L s ↦ by ring
  have e2 : ∀ (C L : ℝ) (s : ℝ), C / (finrank ℝ (S.E L) : ℝ) * s =
      C * (1 / (finrank ℝ (S.E L) : ℝ) * s) := fun C L s ↦ by ring
  constructor
  · rintro ⟨-, C, hC, hineq⟩
    refine ⟨max (b * C) (C / a), lt_max_of_lt_left (mul_pos hb hC), fun L hL f hf ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hineq L hL f hf
    rw [e1, inv_mul_le_iff₀ hC] at h1
    rw [e2] at h2
    obtain ⟨h3, h4⟩ := key L hL f hf
    have hI : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hD : 0 < max (b * C) (C / a) := lt_max_of_lt_left (mul_pos hb hC)
    constructor
    · rw [inv_mul_le_iff₀ hD]
      have h5 : ∫ x, f x ^ 2 ∂μ ≤ C / a *
          ∑ j, (∫ w, f w * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j))) ∂μ) ^ 2 := by
        refine h2.trans (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h3 (div_nonneg hC.le ha.le)))
        rw [← mul_assoc (C / a), div_mul_cancel₀ _ ha.ne']
      exact h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    · refine h4.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hI))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hb.le
  · rintro ⟨C, hC, hineq⟩
    have hD : 0 < max (C / a) (C * b) := lt_max_of_lt_right (mul_pos hC hb)
    have hlow : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L,
        ∫ x, f x ^ 2 ∂μ ≤
          max (C / a) (C * b) / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2 := by
      intro L hL f hf
      have h1 := (inv_mul_le_iff₀ hC).1 (hineq L hL f hf).1
      have h4 := (key L hL f hf).2
      have hs : 0 ≤ 1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      rw [e2]
      refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hs))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 hC.le
    refine ⟨fun L hL ↦ finrank_le_card_of_le (hlow L hL), _, hD, fun L hL f hf ↦
      ⟨?_, hlow L hL f hf⟩⟩
    have h2 := (hineq L hL f hf).2
    have h3 := (key L hL f hf).1
    have hI : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    rw [e1, inv_mul_le_iff₀ hD]
    have h5 : 1 / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2 ≤
        C / a * ∫ x, f x ^ 2 ∂μ := by
      rw [div_mul_eq_mul_div C, le_div_iff₀ ha, mul_comm _ a]
      exact h3.trans h2
    exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI)

/-- The combination `∑_j c_j K̃_L(z_j, ·)` of the normalized reproducing kernels. -/
private noncomputable def kernelComb (S : SpectralSystem M μ) (Z : TriangularFamily M) (L : ℝ)
    (c : Fin (Z.card L) → ℝ) (w : M) : ℝ :=
  ∑ j, c j * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j)))

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The combinations of normalized kernels belong to `E_L`. -/
private theorem kernelComb_mem_E (Z : TriangularFamily M) (L : ℝ) (c : Fin (Z.card L) → ℝ) :
    kernelComb S Z L c ∈ S.E L := by
  have e : kernelComb S Z L c =
      ∑ j, (c j / √(S.K L (Z.pt L j) (Z.pt L j))) • S.K L (Z.pt L j) := by
    funext w
    simp only [kernelComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (S.K_mem_E L _)

omit [Nonempty M] in
/-- The pairing of `f ∈ E_L` with a combination of normalized kernels. -/
private theorem integral_mul_kernelComb (Z : TriangularFamily M) (L : ℝ) (c : Fin (Z.card L) → ℝ)
    {f : M → ℝ} (hf : f ∈ S.E L) :
    ∫ w, f w * kernelComb S Z L c w ∂μ =
      ∑ j, c j * (f (Z.pt L j) / √(S.K L (Z.pt L j) (Z.pt L j))) := by
  simp only [kernelComb, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_normalized hf, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w ↦ by ring)
  · intro j _
    exact integrable_of_continuous_compact ((S.continuous_of_mem_E hf).mul
      (continuous_const.mul ((S.continuous_K L _).div_const _)))

omit [Nonempty M] in
/-- The squared norm of a combination of normalized kernels. -/
private theorem integral_sq_kernelComb (Z : TriangularFamily M) (L : ℝ)
    (c : Fin (Z.card L) → ℝ) :
    ∫ w, kernelComb S Z L c w ^ 2 ∂μ =
      ∑ j, c j * (kernelComb S Z L c (Z.pt L j) / √(S.K L (Z.pt L j) (Z.pt L j))) := by
  simp only [sq]
  exact integral_mul_kernelComb Z L c (kernelComb_mem_E Z L c)

/-- Remark 3, necessity of the Riesz sequence inequalities. -/
private theorem riesz_of_isInterpolating (h : S.IsLocalized m) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ S.E Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ,
      C⁻¹ * ∑ j, c j ^ 2 ≤ ∫ w, kernelComb S Z L c w ^ 2 ∂μ ∧
      ∫ w, kernelComb S Z L c w ^ 2 ∂μ ≤ C * ∑ j, c j ^ 2 := by
  obtain ⟨a, b, -, hb, hab⟩ := h.exists_sum_normalized_bounds
  obtain ⟨c₁, C₁, hc₁, hC₁, hdiag⟩ := h.exists_diag_bounds
  obtain ⟨ck, Ck, hck, -, hk⟩ := h.exists_finrank_bounds
  have hsum0 : ∀ L (c : Fin (Z.card L) → ℝ), 0 ≤ ∑ j, c j ^ 2 := fun L c ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  obtain ⟨s, hs, hsep⟩ := h.proposition1 hZ
  obtain ⟨Cu, hCu, hup⟩ := h.exists_sum_sq_le hs
  obtain ⟨C₂, hC₂, hint⟩ := hZ.lemma2 S.integrable_mul_of_mem_E
  set D : ℝ := C₂ * C₁ / ck with hD
  have hD0 : 0 < D := by positivity
  refine ⟨max D (b * Cu), lt_max_of_lt_left hD0, fun L hL c ↦ ?_⟩
  set I := ∫ w, kernelComb S Z L c w ^ 2 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg _
  have hLm : 0 < L ^ m := pow_pos (one_pos.trans_le hL) m
  have hKpos : ∀ j, 0 < S.K L (Z.pt L j) (Z.pt L j) := fun j ↦
    (mul_pos hc₁ hLm).trans_le (hdiag L hL _).1
  constructor
  · rw [inv_mul_le_iff₀ (lt_max_of_lt_left hD0)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hI0)
    set d : Fin (Z.card L) → ℝ := fun j ↦ c j * √(S.K L (Z.pt L j) (Z.pt L j)) with hd
    obtain ⟨f, hfE, hfd, hfI⟩ := hint L hL d
    have hfI' : ∫ x, f x ^ 2 ∂μ ≤ D * ∑ j, c j ^ 2 := by
      refine hfI.trans ?_
      have h1 : ∑ j, f (Z.pt L j) ^ 2 ≤ C₁ * L ^ m * ∑ j, c j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hfd, hd, mul_pow, Real.sq_sqrt (hKpos j).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hdiag L hL _).2 (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h1 (div_nonneg hC₂.le (Nat.cast_nonneg _))).trans ?_
      have h2 : C₂ / (finrank ℝ (S.E L) : ℝ) * (C₁ * L ^ m) ≤ D := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (h.finrank_E_pos hL), hD, div_mul_eq_mul_div,
          le_div_iff₀ hck]
        have := mul_le_mul_of_nonneg_left (hk L hL).1 (mul_pos hC₂ hC₁).le
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (hsum0 L c)
    have h3 : ∫ w, f w * kernelComb S Z L c w ∂μ = ∑ j, c j ^ 2 := by
      rw [integral_mul_kernelComb Z L c hfE]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := (Real.sqrt_pos.2 (hKpos j)).ne'
      rw [hfd, hd]
      field_simp
    have h4 := sq_integral_mul_le_of_continuous (ν := μ) (S.continuous_of_mem_E hfE)
      (S.continuous_of_mem_E (kernelComb_mem_E Z L c))
    rw [h3, ← hI] at h4
    have h5 : (∑ j, c j ^ 2) ^ 2 ≤ (D * I) * ∑ j, c j ^ 2 := by
      refine h4.trans ((mul_le_mul_of_nonneg_right hfI' hI0).trans_eq ?_)
      ring
    rcases (hsum0 L c).lt_or_eq with hpos | hzero
    · rw [sq] at h5
      exact le_of_mul_le_mul_right h5 hpos
    · rw [← hzero]
      exact mul_nonneg hD0.le hI0
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hsum0 L c))
    have h1 := hup L hL _ (Z.pt L) (hsep L hL) _ (kernelComb_mem_E Z L c)
    have h2 := (hab L hL _ (Z.pt L) fun j ↦ kernelComb S Z L c (Z.pt L j)).2.trans
      (mul_le_mul_of_nonneg_left h1 hb.le)
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c
      (fun j ↦ kernelComb S Z L c (Z.pt L j) / √(S.K L (Z.pt L j) (Z.pt L j)))
    rw [← integral_sq_kernelComb, ← hI] at h3
    rw [← hI] at h2
    have h4 : I ^ 2 ≤ (b * Cu * ∑ j, c j ^ 2) * I := by
      refine h3.trans ((mul_le_mul_of_nonneg_left h2 (hsum0 L c)).trans_eq ?_)
      ring
    rcases hI0.lt_or_eq with hpos | hzero
    · rw [sq] at h4
      exact le_of_mul_le_mul_right h4 hpos
    · rw [← hzero]
      exact mul_nonneg (mul_pos hb hCu).le (hsum0 L c)

/-- Remark 3, sufficiency of the Riesz sequence inequalities. -/
private theorem isInterpolating_of_riesz (h : S.IsLocalized m) {Z : TriangularFamily M} {C : ℝ}
    (hC : 0 < C)
    (hR : ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ,
      C⁻¹ * ∑ j, c j ^ 2 ≤ ∫ w, kernelComb S Z L c w ^ 2 ∂μ ∧
      ∫ w, kernelComb S Z L c w ^ 2 ∂μ ≤ C * ∑ j, c j ^ 2) :
    IsInterpolating μ S.E Z := by
  obtain ⟨c₁, C₁, hc₁, -, hdiag⟩ := h.exists_diag_bounds
  obtain ⟨ck, Ck, -, hCk, hk⟩ := h.exists_finrank_bounds
  have hsum0 : ∀ L (c : Fin (Z.card L) → ℝ), 0 ≤ ∑ j, c j ^ 2 := fun L c ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  -- the normalized values of the combinations of kernels determine the coefficients
  have hinj : ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ,
      (∀ j, kernelComb S Z L c (Z.pt L j) / √(S.K L (Z.pt L j) (Z.pt L j)) = 0) → c = 0 := by
    intro L hL c h0
    have h1 := (hR L hL c).1
    rw [integral_sq_kernelComb] at h1
    simp only [h0, mul_zero, Finset.sum_const_zero] at h1
    have h2 : ∑ j, c j ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (inv_pos.2 hC)) (hsum0 L c)
    funext j
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)).1 h2 j (Finset.mem_univ j))
  let P : (L : ℝ) → (Fin (Z.card L) → ℝ) →ₗ[ℝ] (Fin (Z.card L) → ℝ) := fun L ↦
    { toFun := fun c j ↦ kernelComb S Z L c (Z.pt L j) / √(S.K L (Z.pt L j) (Z.pt L j))
      map_add' := fun c d ↦ by
        funext k
        simp only [kernelComb, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
      map_smul' := fun t c ↦ by
        funext k
        simp only [kernelComb, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum, mul_div_assoc] }
  have hPinj : ∀ L : ℝ, 1 ≤ L → Function.Injective (P L) := fun L hL ↦
    LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun c hc ↦
      hinj L hL c fun j ↦ congrFun hc j)
  set D : ℝ := C * Ck / c₁ with hD
  have hD0 : 0 < D := by positivity
  refine isInterpolating_of_uniform (fun L hL ↦ ?_) (C := D) hD0.le fun L hL v ↦ ?_
  · let Q : (Fin (Z.card L) → ℝ) →ₗ[ℝ] S.E L :=
      { toFun := fun c ↦ ⟨kernelComb S Z L c, kernelComb_mem_E Z L c⟩
        map_add' := fun c d ↦ by
          ext w
          simp only [kernelComb, Pi.add_apply, add_mul, Finset.sum_add_distrib, Submodule.coe_add]
        map_smul' := fun t c ↦ by
          ext w
          simp only [kernelComb, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum, SetLike.val_smul] }
    have hQ : Function.Injective Q := fun c d hcd ↦ by
      have h1 : kernelComb S Z L c = kernelComb S Z L d := congrArg Subtype.val hcd
      refine hPinj L hL (funext fun j ↦ ?_)
      change kernelComb S Z L c (Z.pt L j) / _ = kernelComb S Z L d (Z.pt L j) / _
      rw [h1]
    simpa using LinearMap.finrank_le_finrank_of_injective hQ
  have hLm : 0 < L ^ m := pow_pos (one_pos.trans_le hL) m
  have hKpos : ∀ j, 0 < S.K L (Z.pt L j) (Z.pt L j) := fun j ↦
    (mul_pos hc₁ hLm).trans_le (hdiag L hL _).1
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective (hPinj L hL)
    fun j ↦ v j / √(S.K L (Z.pt L j) (Z.pt L j))
  have hcj : ∀ j, kernelComb S Z L c (Z.pt L j) / √(S.K L (Z.pt L j) (Z.pt L j)) =
      v j / √(S.K L (Z.pt L j) (Z.pt L j)) := fun j ↦ congrFun hc j
  refine ⟨kernelComb S Z L c, kernelComb_mem_E Z L c, fun j ↦ ?_, ?_⟩
  · exact (div_left_inj₀ (Real.sqrt_pos.2 (hKpos j)).ne').1 (hcj j)
  set I := ∫ x, kernelComb S Z L c x ^ 2 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg _
  set T := ∑ j, (v j / √(S.K L (Z.pt L j) (Z.pt L j))) ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h1 : I ^ 2 ≤ (C * T) * I := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c
      (fun j ↦ v j / √(S.K L (Z.pt L j) (Z.pt L j)))
    simp only [← hcj] at h2
    rw [← integral_sq_kernelComb, ← hI] at h2
    simp only [hcj, ← hT] at h2
    have h3 : ∑ j, c j ^ 2 ≤ C * I := (inv_mul_le_iff₀ hC).1 (hR L hL c).1
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 hT0).trans_eq ?_)
    ring
  have h4 : I ≤ C * T := by
    rcases hI0.lt_or_eq with hpos | hzero
    · rw [sq] at h1
      exact le_of_mul_le_mul_right h1 hpos
    · rw [← hzero]
      exact mul_nonneg hC.le hT0
  have h5 : T ≤ Ck / c₁ / (finrank ℝ (S.E L) : ℝ) * ∑ j, v j ^ 2 := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (hKpos j).le]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc₁ hLm)
      (hdiag L hL _).1).trans ?_
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_div, inv_eq_one_div, div_le_div_iff₀ (mul_pos hc₁ hLm)
      (mul_pos hc₁ (h.finrank_E_pos hL)), one_mul]
    have := mul_le_mul_of_nonneg_left (hk L hL).2 hc₁.le
    linarith
  refine h4.trans ((mul_le_mul_of_nonneg_left h5 hC.le).trans_eq ?_)
  rw [hD]
  ring

/-- **Remark 3**, corrected: interpolating families are those whose normalized reproducing kernels
are Riesz sequences, uniformly in `L`: `∑ |c_j|² ≃ ‖∑ c_j K̃_L(z_j, ·)‖₂²`. (The factor `1/k_L` of
the paper is superfluous.) -/
theorem remark3 (h : S.IsLocalized m) (Z : TriangularFamily M) :
    IsInterpolating μ S.E Z ↔ ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : Fin (Z.card L) → ℝ,
      C⁻¹ * ∑ j, c j ^ 2 ≤ ∫ w, (∑ j,
        c j * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j)))) ^ 2 ∂μ ∧
      ∫ w, (∑ j, c j * (S.K L (Z.pt L j) w / √(S.K L (Z.pt L j) (Z.pt L j)))) ^ 2 ∂μ ≤ C * ∑ j,
        c j ^ 2 := by
  exact ⟨h.riesz_of_isInterpolating, fun ⟨_, hC, hR⟩ ↦ h.isInterpolating_of_riesz hC hR⟩

end SpectralSystem.IsLocalized

end BL
