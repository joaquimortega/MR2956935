/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Density
public import BeurlingLandau.Fekete

/-!
# Equidistribution of Fekete points

Section 5.2: Theorem 11 (Theorem 2 of the introduction) for a localized spectral system.

## Implementation notes

* The paper compares with the points of degree `[(1 ± ε) L]`; we take `(1 ± ε) L`, so that all large
  degrees are reached.
* NOTEBOOK: in (25) the paper says that the quotient tends to `1` for `r_L = R / L`, which would
  need `R → ∞`. With `R` fixed the quotient is within `η` of `1`, and this is all that is used.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {m : ℕ}

omit [CompactSpace M] [Nonempty M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The volumes of small balls are positive and, for a fixed small radius, almost equal. -/
private theorem exists_volume_ratio
    (hvol : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ z : M, |μ.real (Metric.ball z r) - c₀ * r ^ m| ≤ η * r ^ m)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∃ v : ℝ, 0 < v ∧
      (∀ z : M, v ≤ μ.real (Metric.ball z r)) ∧
      ∀ z w : M, (1 - η) * μ.real (Metric.ball z r) ≤ μ.real (Metric.ball w r) ∧
        μ.real (Metric.ball w r) ≤ (1 + η) * μ.real (Metric.ball z r) := by
  obtain ⟨c₀, hc₀, hV⟩ := hvol
  obtain ⟨r₀, hr₀, hv⟩ := hV (c₀ * η / 3) (by positivity)
  refine ⟨r₀, hr₀, fun r hr hrr ↦ ?_⟩
  have hrm : 0 < r ^ m := pow_pos hr m
  set a := c₀ * r ^ m with ha
  have ha0 : 0 < a := mul_pos hc₀ hrm
  have hb : ∀ z : M, (1 - η / 3) * a ≤ μ.real (Metric.ball z r) ∧
      μ.real (Metric.ball z r) ≤ (1 + η / 3) * a := by
    intro z
    have h1 := abs_le.1 (hv r hr hrr z)
    rw [show c₀ * η / 3 * r ^ m = η / 3 * a by rw [ha]; ring] at h1
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨(1 - η / 3) * a, mul_pos (by linarith) ha0, fun z ↦ (hb z).1, fun z w ↦ ?_⟩
  have hηa : 0 ≤ η * a := (mul_pos hη ha0).le
  have hηηa : 0 ≤ η * (η * a) := mul_nonneg hη.le hηa
  have hηηa' : η * (η * a) ≤ η * a := mul_le_of_le_one_left hηa hη1
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (hb z).2 (sub_nonneg.2 hη1)
    linarith [(hb w).1]
  · have h1 := mul_le_mul_of_nonneg_left (hb z).1 (show 0 ≤ 1 + η by linarith)
    linarith [(hb w).2]

omit [CompactSpace M] [Nonempty M] in
/-- The discrete and the continuous averages of `z ↦ 1 / μ(B(z, r))` over `B(w, r)` are close. -/
private theorem abs_sum_inv_sub_setIntegral_le (hu0 : 0 < μ.real (Set.univ : Set M)) {r v η : ℝ}
    (hv0 : 0 < v) (hη : 0 < η) (hη1 : η ≤ 1) (hvV : ∀ z : M, v ≤ μ.real (Metric.ball z r))
    (hratio : ∀ z w : M, (1 - η) * μ.real (Metric.ball z r) ≤ μ.real (Metric.ball w r) ∧
      μ.real (Metric.ball w r) ≤ (1 + η) * μ.real (Metric.ball z r))
    (hVm : Measurable fun z : M ↦ μ.real (Metric.ball z r)) {n : ℕ} (x : Fin n → M) (w : M)
    (hb : |(Nat.card {j // x j ∈ Metric.ball w r} : ℝ) / n -
      μ.real (Metric.ball w r) / μ.real Set.univ| ≤
        η * (μ.real (Metric.ball w r) / μ.real Set.univ)) :
    |(∑ j, {p : M × M | dist p.1 p.2 < r}.indicator
        (fun p ↦ 1 / μ.real (Metric.ball p.1 r)) (x j, w)) / n -
      (∫ z in Metric.ball w r, 1 / μ.real (Metric.ball z r) ∂μ) / μ.real Set.univ| ≤
        4 * η / μ.real Set.univ := by
  set u := μ.real (Set.univ : Set M)
  set V : M → ℝ := fun z ↦ μ.real (Metric.ball z r)
  have hVpos : ∀ z, 0 < V z := fun z ↦ hv0.trans_le (hvV z)
  set s : Set (M × M) := {p | dist p.1 p.2 < r}
  set a : M → ℝ := fun w ↦ (∑ j, s.indicator (fun p ↦ 1 / V p.1) (x j, w)) / n
  set b : M → ℝ := fun w ↦ (∫ z in Metric.ball w r, 1 / V z ∂μ) / u
  change |a w - b w| ≤ 4 * η / u
  have hVw := hVpos w
  have hinv : ∀ z, (1 - η) / V w ≤ 1 / V z ∧ 1 / V z ≤ (1 + η) / V w := by
    intro z
    have h1 := hratio w z
    have h2 := hratio z w
    have hVz := hVpos z
    constructor
    · rw [div_le_div_iff₀ hVw hVz, one_mul]
      have h3 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.2 hη1)
      have : 0 ≤ η * η * V w := by positivity
      change (1 - η) * V z ≤ V w
      change (1 - η) * V z ≤ (1 - η) * ((1 + η) * V w) at h3
      linarith
    · rw [div_le_div_iff₀ hVz hVw, one_mul]
      exact h2.2
  -- the discrete part
  set N := Nat.card {j // x j ∈ Metric.ball w r} with hN
  have hsum : ∀ c : ℝ, (∑ j, s.indicator (fun _ ↦ c) (x j, w)) = N * c := by
    intro c
    classical
    simp only [Set.indicator_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hN,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hNn := abs_le.1 hb
  change -(η * (V w / u)) ≤ (N : ℝ) / n - V w / u ∧
    (N : ℝ) / n - V w / u ≤ η * (V w / u) at hNn
  have haux : ∀ c : ℝ, 0 ≤ c → (∑ j, s.indicator (fun _ ↦ c / V w) (x j, w)) / n =
      c * ((N : ℝ) / n) / V w := fun c _ ↦ by
    rw [hsum]
    ring
  have ha1 : (1 - η) * ((N : ℝ) / n) / V w ≤ a w := by
    rw [← haux _ (sub_nonneg.2 hη1)]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
    exact Set.indicator_le_indicator (hinv _).1
  have ha2 : a w ≤ (1 + η) * ((N : ℝ) / n) / V w := by
    rw [← haux _ (by linarith)]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
    exact Set.indicator_le_indicator (hinv _).2
  have ha3 : (1 - η) * (1 - η) / u ≤ a w := by
    refine le_trans ?_ ha1
    rw [le_div_iff₀ hVw]
    have h1 : (1 - η) * (V w / u) ≤ (N : ℝ) / n := by linarith [hNn.1]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hη1))
    ring
  have ha4 : a w ≤ (1 + η) * (1 + η) / u := by
    refine ha2.trans ?_
    rw [div_le_iff₀ hVw]
    have h1 : (N : ℝ) / n ≤ (1 + η) * (V w / u) := by linarith [hNn.2]
    refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_of_eq ?_)
    ring
  -- the continuous part
  have hVi : IntegrableOn (fun z ↦ 1 / V z) (Metric.ball w r) μ := by
    refine (Integrable.of_bound (measurable_const.div hVm).aestronglyMeasurable (1 / v)
      (.of_forall fun z ↦ ?_)).integrableOn
    rw [Real.norm_eq_abs, Pi.div_apply, abs_of_pos (one_div_pos.2 (hVpos z))]
    exact one_div_le_one_div_of_le hv0 (hvV z)
  have hb1 : (1 - η) / u ≤ b w := by
    refine div_le_div_of_nonneg_right ?_ hu0.le
    have := setIntegral_ge_of_const_le_real (c := (1 - η) / V w)
      Metric.isOpen_ball.measurableSet (measure_ne_top μ (Metric.ball w r))
      (fun z _ ↦ (hinv z).1) hVi
    refine le_trans (le_of_eq ?_) this
    change 1 - η = (1 - η) / V w * V w
    rw [div_mul_cancel₀ _ hVw.ne']
  have hb2 : b w ≤ (1 + η) / u := by
    refine div_le_div_of_nonneg_right ?_ hu0.le
    refine (setIntegral_mono_on hVi (integrable_const _).integrableOn
      Metric.isOpen_ball.measurableSet fun z _ ↦ (hinv z).2).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
    change V w * ((1 + η) / V w) = 1 + η
    rw [mul_div_cancel₀ _ hVw.ne']
  have hηη : η * η ≤ η := mul_le_of_le_one_left hη.le hη1
  have hηη0 : 0 ≤ η * η := mul_nonneg hη.le hη.le
  have h1 : (1 + η) * (1 + η) / u - (1 - η) / u ≤ 4 * η / u := by
    rw [div_sub_div_same]
    exact div_le_div_of_nonneg_right (by linarith) hu0.le
  have h2 : (1 + η) / u - (1 - η) * (1 - η) / u ≤ 4 * η / u := by
    rw [div_sub_div_same]
    exact div_le_div_of_nonneg_right (by linarith) hu0.le
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [Nonempty M] in
/-- The average over the points and the average over `M` of the ball averages of `f` are close, if
all the balls of radius `r` have almost the same volume and the right proportion of points. -/
private theorem abs_sum_ballAverage_sub_le {f : M → ℝ} (hf : Continuous f) {F : ℝ}
    (hF : ∀ x, |f x| ≤ F) (hF0 : 0 ≤ F) (hu0 : 0 < μ.real (Set.univ : Set M)) {r v η : ℝ}
    (hv0 : 0 < v) (hη : 0 < η) (hη1 : η ≤ 1) (hvV : ∀ z : M, v ≤ μ.real (Metric.ball z r))
    (hratio : ∀ z w : M, (1 - η) * μ.real (Metric.ball z r) ≤ μ.real (Metric.ball w r) ∧
      μ.real (Metric.ball w r) ≤ (1 + η) * μ.real (Metric.ball z r))
    {n : ℕ} (x : Fin n → M)
    (hb : ∀ ξ : M, |(Nat.card {j // x j ∈ Metric.ball ξ r} : ℝ) / n -
      μ.real (Metric.ball ξ r) / μ.real Set.univ| ≤
        η * (μ.real (Metric.ball ξ r) / μ.real Set.univ))
    {g : M → ℝ} (hg : g = fun z ↦ (∫ w in Metric.ball z r, f w ∂μ) / μ.real (Metric.ball z r)) :
    Integrable g μ ∧
      |(∑ j, g (x j)) / n - (∫ z, g z ∂μ) / μ.real Set.univ| ≤ 4 * η * F := by
  set u := μ.real (Set.univ : Set M) with hu
  set V : M → ℝ := fun z ↦ μ.real (Metric.ball z r)
  have hVpos : ∀ z, 0 < V z := fun z ↦ hv0.trans_le (hvV z)
  set s : Set (M × M) := {p | dist p.1 p.2 < r}
  have hsm : MeasurableSet s :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hsec : ∀ z, Prod.mk z ⁻¹' s = Metric.ball z r := fun z ↦ by
    ext w
    rw [Metric.mem_ball, dist_comm]
    rfl
  have hVm : Measurable V := by
    have : V = fun z ↦ (μ (Prod.mk z ⁻¹' s)).toReal := by
      funext z
      rw [hsec]
      rfl
    rw [this]
    exact (measurable_measure_prodMk_left hsm).ennreal_toReal
  set K : M → M → ℝ := fun z w ↦ s.indicator (fun p ↦ f p.2 / V p.1) (z, w) with hK
  have hKm : Measurable (Function.uncurry K) :=
    Measurable.indicator ((hf.measurable.comp measurable_snd).div (hVm.comp measurable_fst)) hsm
  have hKb : ∀ z w, |K z w| ≤ F / v := by
    intro z w
    simp only [hK, Set.indicator_apply]
    split_ifs
    · rw [abs_div, abs_of_pos (hVpos z)]
      exact div_le_div₀ hF0 (hF w) hv0 (hvV z)
    · rw [abs_zero]
      positivity
  have hKi : Integrable (Function.uncurry K) (μ.prod μ) :=
    Integrable.of_bound hKm.aestronglyMeasurable (F / v)
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hKb p.1 p.2)
  have hKi1 : ∀ z, Integrable (K z) μ := fun z ↦
    Integrable.of_bound (hKm.comp measurable_prodMk_left).aestronglyMeasurable (F / v)
      (.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hKb z w)
  have hgK : g = fun z ↦ ∫ w, K z w ∂μ := by
    rw [hg]
    funext z
    have : K z = (Metric.ball z r).indicator fun w ↦ f w / V z := by
      funext w
      rw [← hsec]
      rfl
    simp only [this]
    rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_div]
  have hgi : Integrable g μ := hgK ▸ hKi.integral_prod_left
  refine ⟨hgi, ?_⟩
  -- the two averages of `g`
  set a : M → ℝ := fun w ↦ (∑ j, s.indicator (fun p ↦ 1 / V p.1) (x j, w)) / n with ha
  set b : M → ℝ := fun w ↦ (∫ z in Metric.ball w r, 1 / V z ∂μ) / u
  have hKa : ∀ w, (∑ j, K (x j) w) / n = f w * a w := by
    intro w
    have : ∀ j, K (x j) w =
        f w * s.indicator (fun p ↦ 1 / V p.1) (x j, w) := fun j ↦ by
      simp only [hK, Set.indicator_apply]
      split_ifs <;> ring
    simp only [this, ← Finset.mul_sum, ha, mul_div_assoc]
  have hKbw : ∀ w, (∫ z, K z w ∂μ) / u = f w * b w := by
    intro w
    have : (fun z ↦ K z w) = (Metric.ball w r).indicator fun z ↦ f w * (1 / V z) := by
      funext z
      classical
      change (if dist z w < r then f w / V z else 0) = _
      rw [Set.indicator_apply, mul_one_div]
      exact if_congr Metric.mem_ball.symm rfl rfl
    rw [this, integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul,
      mul_div_assoc]
  have hA : (∑ j, g (x j)) / n = ∫ w, f w * a w ∂μ := by
    simp only [← hKa, hgK]
    rw [integral_div, integral_finsetSum _ fun j _ ↦ hKi1 _]
  have hB : (∫ z, g z ∂μ) / u = ∫ w, f w * b w ∂μ := by
    simp only [← hKbw, hgK]
    rw [integral_div, integral_integral_swap hKi]
  have hai : Integrable (fun w ↦ f w * a w) μ := by
    simp only [← hKa]
    exact (integrable_finsetSum _ fun j _ ↦ hKi1 _).div_const _
  have hbi : Integrable (fun w ↦ f w * b w) μ := by
    simp only [← hKbw]
    exact hKi.integral_prod_right.div_const _
  have hab : ∀ w, |a w - b w| ≤ 4 * η / u := fun w ↦
    abs_sum_inv_sub_setIntegral_le hu0 hv0 hη hη1 hvV hratio hVm x w (hb w)
  rw [hA, hB, ← integral_sub hai hbi]
  have h1 : ∀ᵐ w ∂μ, ‖f w * a w - f w * b w‖ ≤ F * (4 * η / u) := by
    refine .of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul (hF w) (hab w) (abs_nonneg _) hF0
  refine (norm_integral_le_of_norm_le_const h1).trans_eq ?_
  rw [← hu]
  field_simp

/-- (24) implies weak convergence: if for each `η > 0` there is `R` such that for large `L` all the
balls of radius `R/L` have the right proportion of points up to a factor `1 ± η`, then the
normalized counting measures converge weakly to the normalized measure. This is the second half of
the proof of Theorem 11. -/
theorem tendsto_average_of_balls
    (hvol : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ z : M,
      |μ.real (Metric.ball z r) - c₀ * r ^ m| ≤ η * r ^ m)
    (Z : TriangularFamily M)
    (hball : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      |(Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) / Z.card L -
        μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ| ≤
          η * (μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ))
    {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop (𝓝 ((∫ x,
      f x ∂μ) / μ.real Set.univ)) := by
  have hf_int : Integrable f μ := integrable_of_continuous_compact hf
  obtain ⟨F, hF⟩ : ∃ F : ℝ, ∀ x, |f x| ≤ F := by
    obtain ⟨F, hF⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨F, fun x ↦ hF x (Set.mem_univ x)⟩
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF (Classical.arbitrary M))
  set u := μ.real (Set.univ : Set M) with hu
  have hu0 : 0 < u := by
    obtain ⟨r₀, hr₀, hv⟩ := exists_volume_ratio (μ := μ) hvol (η := 1) one_pos le_rfl
    obtain ⟨v, hv0, hv1, -⟩ := hv (r₀ / 2) (by positivity) (by linarith)
    exact (hv0.trans_le (hv1 (Classical.arbitrary M))).trans_le
      (measureReal_mono (Set.subset_univ _))
  rw [Metric.tendsto_nhds]
  intro e he
  set η : ℝ := min 1 (e / (8 * (F + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηF : 4 * η * F ≤ e / 2 := by
    have h1 : η * (8 * (F + 1)) ≤ e := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) (e / 8) (by positivity)
  obtain ⟨r₀, hr₀, hv⟩ := exists_volume_ratio (μ := μ) hvol hη hη1
  obtain ⟨R, hR, hb⟩ := hball η hη
  have ht : Tendsto (fun L : ℝ ↦ R / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hb, ht.eventually (gt_mem_nhds hr₀), ht.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with L hbL hrr hrδ hL
  set r := R / L
  have hr0 : 0 < r := div_pos hR hL
  obtain ⟨v, hv0, hvV, hratio⟩ := hv r hr0 hrr
  set V : M → ℝ := fun z ↦ μ.real (Metric.ball z r)
  have hVpos : ∀ z, 0 < V z := fun z ↦ hv0.trans_le (hvV z)
  set g : M → ℝ := fun z ↦ (∫ w in Metric.ball z r, f w ∂μ) / V z with hg
  -- the averages over the balls are close to `f`
  have hgf : ∀ z, |g z - f z| ≤ e / 8 := by
    intro z
    have h1 : g z = (∫ w in Metric.ball z r, f w ∂μ) / V z := rfl
    have h2 : (∫ w in Metric.ball z r, f w ∂μ) - f z * V z =
        ∫ w in Metric.ball z r, (f w - f z) ∂μ := by
      rw [integral_sub hf_int.integrableOn (integrable_const _), setIntegral_const,
        smul_eq_mul, mul_comm]
    have h3 : |∫ w in Metric.ball z r, (f w - f z) ∂μ| ≤ e / 8 * V z := by
      have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Metric.ball z r)
        (f := fun w ↦ f w - f z) (C := e / 8) (measure_lt_top _ _) fun w hw ↦ by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hcont ((Metric.mem_ball.1 hw).trans hrδ)).le
      rwa [Real.norm_eq_abs] at this
    have h4 : g z - f z = (∫ w in Metric.ball z r, (f w - f z) ∂μ) / V z := by
      have := (hVpos z).ne'
      rw [h1, ← h2]
      field_simp
    rw [h4, abs_div, abs_of_pos (hVpos z), div_le_iff₀ (hVpos z)]
    exact h3
  set n := Z.card L
  obtain ⟨hgi, hmid⟩ := abs_sum_ballAverage_sub_le hf hF hF0 hu0 hv0 hη hη1 hvV hratio
    (Z.pt L) hbL hg
  rw [← hu] at hmid
  have h1 : |(∑ j, f (Z.pt L j)) / n - (∑ j, g (Z.pt L j)) / n| ≤ e / 8 := by
    rw [div_sub_div_same, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ (abs_sub_comm _ _).trans_le (hgf _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h2 : |(∫ z, g z ∂μ) / u - (∫ z, f z ∂μ) / u| ≤ e / 8 := by
    rw [div_sub_div_same, ← integral_sub hgi hf_int, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
    exact norm_integral_le_of_norm_le_const (μ := μ) (f := fun z ↦ g z - f z) (C := e / 8)
      (.of_forall hgf)
  rw [Real.dist_eq]
  have h3 := abs_sub_le ((∑ j, f (Z.pt L j)) / n) ((∑ j, g (Z.pt L j)) / n)
    ((∫ z, f z ∂μ) / u)
  have h4 := abs_sub_le ((∑ j, g (Z.pt L j)) / n) ((∫ z, g z ∂μ) / u) ((∫ z, f z ∂μ) / u)
  linarith

end

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Fekete points may be numbered arbitrarily. -/
private theorem isFekete_comp_equiv {V : Submodule ℝ (M → ℝ)} {n n' : ℕ} {z : Fin n → M}
    (hz : IsFekete V z) (e : Fin n' ≃ Fin n) : IsFekete V (z ∘ e) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨b.reindex e.symm, fun x ↦ ?_⟩
  have h1 : ∀ y : Fin n' → M,
      (Matrix.of fun i j ↦ (b.reindex e.symm i : M → ℝ) (y j)).det =
        (Matrix.of fun i j ↦ (b i : M → ℝ) (y (e.symm j))).det := by
    intro y
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp
  rw [h1, h1]
  refine (hb _).trans_eq ?_
  simp

/-- `k_{L/c} / k_L` tends to `c^{-m}`. -/
private theorem tendsto_finrank_div (h : S.IsLocalized m) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ ↦ (finrank ℝ (S.E (L / c)) : ℝ) / finrank ℝ (S.E L)) atTop
      (𝓝 (c ^ m)⁻¹) := by
  obtain ⟨κ, hκ, hweyl⟩ := h.weyl
  have h1 := tendsto_finrank (S := S) (m := m) hweyl
  have h2 := h1.comp (tendsto_id.atTop_div_const hc)
  have hw : κ * μ.real Set.univ ≠ 0 := (mul_pos hκ h.measure_univ_pos).ne'
  have h3 := (h2.div h1 hw).mul_const (c ^ m)⁻¹
  rw [div_self hw, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have := hc.ne'
  have := hL.ne'
  simp only [Pi.div_apply, Function.comp_apply, id_eq, div_pow]
  field_simp

/-- `(1 + a ε)^m → 1` as `ε → 0⁺`. -/
private theorem tendsto_one_add_mul_pow (a : ℝ) (m : ℕ) :
    Tendsto (fun ε : ℝ ↦ (1 + a * ε) ^ m) (𝓝[>] 0) (𝓝 1) := by
  have : Continuous (fun ε : ℝ ↦ (1 + a * ε) ^ m) := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- (22): the lower bound for the number of Fekete points in the balls of radius `R/L`. -/
private theorem eventually_le_card_fekete (h : S.IsLocalized m) (hm : 1 ≤ m)
    (hS : IsAdmissible S.E) {Z : TriangularFamily M} (hZ : IsFeketeFamily S.E Z) {η₀ : ℝ}
    (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1 / 2) : ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (1 - η₀) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) ≤
        (Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) := by
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (1 + 1 * ε) ^ m < (1 - η₀ / 4) / (1 - η₀) ∧ 0 < ε := by
    have h1 : 1 < (1 - η₀ / 4) / (1 - η₀) := by
      rw [one_lt_div (by linarith)]
      linarith
    exact (((tendsto_one_add_mul_pow 1 m).eventually (gt_mem_nhds h1)).and
      self_mem_nhdsWithin).exists
  rw [one_mul] at hε
  set c := 1 + ε with hc
  have hc0 : 0 < c := by linarith
  have hMZ := h.theorem9 hS hZ hε0
  rw [← hc] at hMZ
  have hsep : (⟨fun L ↦ Z.card (c * L), fun L ↦ Z.pt (c * L)⟩ :
      TriangularFamily M).UniformlySeparated := by
    obtain ⟨s, hs, hsZ⟩ := h.uniformlySeparated_of_isFeketeFamily hZ
    refine ⟨s / c, div_pos hs hc0, fun L hL j k hjk ↦ ?_⟩
    have h1 : 1 ≤ c * L := hL.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    rw [div_div]
    exact hsZ _ h1 j k hjk
  have h1 := h.exists_count_lower hm hsep hMZ (η := η₀ / 4) (by positivity)
  have h2 : 1 - η₀ < (1 - η₀ / 4) * (c ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ (pow_pos hc0 m), mul_comm]
    exact (lt_div_iff₀ (by linarith)).1 hε
  filter_upwards [(tendsto_id.atTop_div_const hc0).eventually h1] with R hR
  filter_upwards [(tendsto_id.atTop_div_const hc0).eventually hR,
    ((h.tendsto_finrank_div hc0).const_mul (1 - η₀ / 4)).eventually (lt_mem_nhds h2),
    eventually_ge_atTop 1] with L hL hratio hL1 ξ
  have hrad : R / c / (L / c) = R / L := div_div_div_cancel_right₀ hc0.ne' _ _
  have hcL : c * (L / c) = L := mul_div_cancel₀ _ hc0.ne'
  have h3 := hL ξ
  simp only [id_eq] at h3
  rw [hrad, hcL] at h3
  refine le_trans ?_ h3
  have hk0 := h.finrank_E_pos hL1
  rw [← mul_div_assoc, lt_div_iff₀ hk0] at hratio
  have h4 : 0 ≤ μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ := by positivity
  have h5 := mul_le_mul_of_nonneg_right hratio.le h4
  refine le_trans (le_of_eq ?_) (h5.trans_eq ?_) <;> ring

/-- (23): the upper bound for the number of Fekete points in the balls of radius `R/L`. -/
private theorem eventually_card_fekete_le (h : S.IsLocalized m) (hm : 1 ≤ m)
    (hS : IsAdmissible S.E) {Z : TriangularFamily M} (hZ : IsFeketeFamily S.E Z)
    (hcard : ∀ L : ℝ, 1 ≤ L → finrank ℝ (S.E L) = Z.card L) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) ≤
        (1 + η₀) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) := by
  have hY : ∀ L : ℝ, ∃ z : Fin (finrank ℝ (S.E L)) → M, IsFekete (S.E L) z ∧
      (1 ≤ L → ∀ A : Set M, Nat.card {j // z j ∈ A} = Nat.card {j // Z.pt L j ∈ A}) := by
    intro L
    by_cases hL : 1 ≤ L
    · set e := finCongr (hcard L hL)
      refine ⟨Z.pt L ∘ e, isFekete_comp_equiv (hZ L hL) e, fun _ A ↦ ?_⟩
      exact Nat.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)
    · obtain ⟨z, hz⟩ := exists_isFekete (S.E L) fun f hf ↦ S.continuous_of_mem_E hf
      exact ⟨z, hz, fun h1 ↦ absurd h1 hL⟩
  choose y hyF hyZ using hY
  set Y : TriangularFamily M := ⟨fun L ↦ finrank ℝ (S.E L), y⟩
  obtain ⟨ε, ⟨hε, hε1⟩, hε0⟩ : ∃ ε : ℝ,
      ((1 + η₀ / 4) / (1 + η₀) < (1 + (-1) * ε) ^ m ∧ ε < 1) ∧ 0 < ε := by
    have h1 : (1 + η₀ / 4) / (1 + η₀) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    exact ((((tendsto_one_add_mul_pow (-1) m).eventually (lt_mem_nhds h1)).and
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).and self_mem_nhdsWithin).exists
  rw [neg_one_mul, ← sub_eq_add_neg] at hε
  set c := 1 - ε with hc
  have hc0 : 0 < c := by linarith
  have hint := h.theorem10 hS (Z := Y) hε0 hε1 fun L _ ↦ hyF L
  rw [← hc] at hint
  have h1 := h.exists_count_upper hm hint (η := η₀ / 4) (by positivity)
  have h2 : (1 + η₀ / 4) * (c ^ m)⁻¹ < 1 + η₀ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hc0 m), mul_comm (1 + η₀)]
    exact (div_lt_iff₀ (by linarith)).1 hε
  filter_upwards [(tendsto_id.atTop_div_const hc0).eventually h1] with R hR
  filter_upwards [(tendsto_id.atTop_div_const hc0).eventually hR,
    ((h.tendsto_finrank_div hc0).const_mul (1 + η₀ / 4)).eventually (gt_mem_nhds h2),
    eventually_ge_atTop 1] with L hL hratio hL1 ξ
  have hrad : R / c / (L / c) = R / L := div_div_div_cancel_right₀ hc0.ne' _ _
  have hcL : c * (L / c) = L := mul_div_cancel₀ _ hc0.ne'
  have h3 := hL ξ
  simp only [id_eq] at h3
  rw [hrad, hcL, hyZ L hL1] at h3
  refine h3.trans ?_
  have hk0 := h.finrank_E_pos hL1
  rw [← mul_div_assoc, div_lt_iff₀ hk0] at hratio
  have h4 : 0 ≤ μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ := by positivity
  have h5 := mul_le_mul_of_nonneg_right hratio.le h4
  refine le_trans (le_of_eq ?_) (h5.trans_eq ?_) <;> ring

/-- (22)–(24): the proportion of Fekete points in the balls of radius `R/L`. -/
theorem fekete_balls (h : S.IsLocalized m) (hm : 1 ≤ m) (hS : IsAdmissible S.E)
    {Z : TriangularFamily M} (hZ : IsFeketeFamily S.E Z) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      |(Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) / Z.card L -
        μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ| ≤
          η * (μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) := by
  set η₀ := min η (1 / 2)
  have hη₀ : 0 < η₀ := lt_min hη (by norm_num)
  have hη₀1 : η₀ ≤ 1 / 2 := min_le_right _ _
  have hcard : ∀ L : ℝ, 1 ≤ L → finrank ℝ (S.E L) = Z.card L := fun L hL ↦ (hZ L hL).finrank_eq
  have hlow := h.eventually_le_card_fekete hm hS hZ hη₀ hη₀1
  have hup := h.eventually_card_fekete_le hm hS hZ hcard hη₀
  obtain ⟨R, ⟨hR1, hR2⟩, hR0⟩ := ((hlow.and hup).and (eventually_gt_atTop 0)).exists
  refine ⟨R, hR0, ?_⟩
  filter_upwards [hR1, hR2, eventually_ge_atTop 1] with L h1 h2 hL ξ
  have hk0 := h.finrank_E_pos hL
  have hZk : (Z.card L : ℝ) = finrank ℝ (S.E L) := by rw [hcard L hL]
  rw [hZk]
  set k : ℝ := (finrank ℝ (S.E L) : ℝ)
  set σ := μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ with hσ
  set N : ℝ := (Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ)
  have hσ0 : 0 ≤ σ := by positivity
  have e1 : k * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ = σ * k := by
    rw [hσ]
    ring
  have h3 : (1 - η₀) * σ ≤ N / k := by
    rw [le_div_iff₀ hk0, mul_assoc, ← e1]
    exact h1 ξ
  have h4 : N / k ≤ (1 + η₀) * σ := by
    rw [div_le_iff₀ hk0, mul_assoc, ← e1]
    exact h2 ξ
  have h5 : η₀ * σ ≤ η * σ := mul_le_mul_of_nonneg_right (min_le_left _ _) hσ0
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 11.** Fekete points are equidistributed. -/
theorem theorem11 (h : S.IsLocalized m) (hm : 1 ≤ m) (hS : IsAdmissible S.E)
    {Z : TriangularFamily M} (hZ : IsFeketeFamily S.E Z) {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop (𝓝 ((∫ x,
      f x ∂μ) / μ.real Set.univ)) := by
  exact tendsto_average_of_balls (m := m) h.volume_ball Z
    (fun _ he ↦ h.fekete_balls hm hS hZ he) hf

end SpectralSystem.IsLocalized

end BL
