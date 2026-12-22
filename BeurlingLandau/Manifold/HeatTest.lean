/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Chart
public import BeurlingLandau.Manifold.Gaussian

/-!
# Approximate heat kernels

For each `y ∈ M` a family `g y s` of smooth functions that solves the heat equation up to an error
that is integrable in
time, with bounds that do not depend on `y`. This replaces the parametrix of the heat kernel.

## Implementation notes

The functions are `χ (φ z - φ y) Γ_s (φ z - φ y)` in a chart `φ` chosen among finitely many, with
`Γ_s` the Gaussian function with the metric frozen at `y`, and `s₀ = 1`. The measurable structure
of the model space is the Borel one, installed locally. The estimates are proved for one chart, one
private lemma for each item of `IsHeatTest`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- Approximate heat kernels `g y s`, `0 < s < s₀`, with time derivative `g' y s`. -/
structure IsHeatTest (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C s₀ : ℝ) (g g' : M → ℝ → M → ℝ) : Prop where
  C_pos : 0 < C
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  contMDiff : ∀ y s, 0 < s → s < s₀ → ContMDiff I 𝓘(ℝ) ∞ (g y s)
  continuousOn : ∀ y, ContinuousOn (fun p : ℝ × M ↦ g y p.1 p.2) (Set.Ioo 0 s₀ ×ˢ Set.univ)
  continuousOn' : ∀ y, ContinuousOn (fun p : ℝ × M ↦ g' y p.1 p.2) (Set.Ioo 0 s₀ ×ˢ Set.univ)
  hasDerivAt : ∀ y s, 0 < s → s < s₀ → ∀ x, HasDerivAt (fun s ↦ g y s x) (g' y s x) s
  nonneg : ∀ y s, 0 < s → s < s₀ → ∀ x, 0 ≤ g y s x
  le : ∀ y s, 0 < s → s < s₀ → ∀ x, g y s x ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2)
  integral_le : ∀ y s, 0 < s → s < s₀ → ∫ x, g y s x ∂riemannianVolume I M ≤ C
  integral_error : ∀ y s, 0 < s → s < s₀ →
    ∫ x, |g' y s x - laplaceBeltrami I (g y s) x| ∂riemannianVolume I M ≤ C * s ^ (-(1 : ℝ) / 2)
  integral_error_sq : ∀ y s, 0 < s → s < s₀ →
    ∫ x, (g' y s x - laplaceBeltrami I (g y s) x) ^ 2 ∂riemannianVolume I M ≤
      C * s ^ (-1 - (finrank ℝ E : ℝ) / 2)
  tendsto : ∀ y, ∀ f : M → ℝ, Continuous f →
    Tendsto (fun s ↦ ∫ x, f x * g y s x ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (f y))
  integral_sq : ∀ η : ℝ, 0 < η → ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : ℝ, 0 < s → s < s₁ → ∀ y,
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) * ∫ x, g y s x ^ 2 ∂riemannianVolume I M - 1| ≤ η

/-! ### Gaussian integrals in the model space -/

section Model

omit [TopologicalSpace H] in
private lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2)) (finBasis ℝ E).addHaar := by
  set e := finBasis ℝ E
  set B : ℝ := 1 + ∑ i, ‖LinearMap.toContinuousLinearMap (e.coord i)‖ ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hQ : ∀ v, quadForm e 1 v ≤ B * ‖v‖ ^ 2 := by
    intro v
    have h1 : quadForm e 1 v = ∑ i, e.repr v i ^ 2 := by
      simp [quadForm, Matrix.one_apply, ite_mul, sq]
    have h2 : ∀ i, e.repr v i ^ 2 ≤ ‖LinearMap.toContinuousLinearMap (e.coord i)‖ ^ 2 * ‖v‖ ^ 2 :=
      fun i ↦ by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((LinearMap.toContinuousLinearMap (e.coord i)).le_opNorm v) 2
    rw [h1, hB, add_mul, one_mul, Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ ↦ h2 i).trans (le_add_of_nonneg_left (sq_nonneg _))
  set s : ℝ := B / (4 * c) with hs
  have hs0 : 0 < s := by positivity
  have hg := (integral_gaussian (e := e) (Matrix.PosDef.one) hs0).1
  refine (hg.const_mul ((4 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2))⁻¹).mono'
    (by fun_prop) (Eventually.of_forall fun v ↦ ?_)
  have h4 : (4 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), gaussian, inv_mul_cancel_left₀ h4,
    Real.exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, div_le_iff₀ (by positivity)]
  have h5 : c * ‖v‖ ^ 2 * (4 * s) = B * ‖v‖ ^ 2 := by
    rw [hs]
    field_simp
  rw [h5]
  exact hQ v

/-- `∫ exp (-c |v|²) dv`. -/
private noncomputable def gaussMass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) : ℝ :=
  ∫ v : E, Real.exp (-c * ‖v‖ ^ 2) ∂(finBasis ℝ E).addHaar

private lemma gaussMass_nonneg (c : ℝ) : 0 ≤ gaussMass E c :=
  integral_nonneg fun _ ↦ Real.exp_nonneg _

omit [TopologicalSpace H] in
private lemma integral_scaled_exp {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Integrable (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s))
      (finBasis ℝ E).addHaar ∧
    ∫ v : E, s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s)
      ∂(finBasis ℝ E).addHaar = gaussMass E c := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have h : (fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2 / s)) =
      fun v : E ↦ Real.exp (-c * ‖(√s)⁻¹ • v‖ ^ 2) := by
    funext v
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq.le, mul_pow, inv_pow, Real.sq_sqrt hs.le]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · refine Integrable.const_mul ?_ _
    rw [h]
    exact (integrable_exp_neg_mul_norm_sq hc).comp_smul (inv_ne_zero hsq.ne')
  · rw [integral_const_mul, h, Measure.integral_comp_inv_smul_of_nonneg _
      (fun v : E ↦ Real.exp (-c * ‖v‖ ^ 2)) hsq.le, smul_eq_mul, ← mul_assoc,
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
    have h0 : -(finrank ℝ E : ℝ) / 2 + 1 / 2 * (finrank ℝ E : ℝ) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul, gaussMass]

/-- The first moment of a function with a Gaussian bound is `O(√s)`. -/
private lemma integral_norm_mul_le {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A * √s := by
  set m : ℝ := min 1 (c / 2)
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hJ := gaussMass_nonneg (E := E) (c / 2)
  refine ⟨C * m⁻¹ * gaussMass E (c / 2), by positivity, fun s hs Γ hΓc hΓ0 hΓ ↦ ?_⟩
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  obtain ⟨hint, hval⟩ := integral_scaled_exp (E := E) (half_pos hc) hs
  have hpt : ∀ v : E, ‖v‖ * Γ v ≤ C * m⁻¹ * √s *
      (s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(c / 2) * ‖v‖ ^ 2 / s)) := by
    intro v
    set t : ℝ := ‖v‖ / √s with ht
    have : 0 ≤ t := by positivity
    have htv : ‖v‖ = √s * t := by rw [ht, mul_div_cancel₀ _ hsq.ne']
    have hexp : ∀ a : ℝ, -a * ‖v‖ ^ 2 / s = -a * t ^ 2 := fun a ↦ by
      rw [ht, div_pow, Real.sq_sqrt hs.le, mul_div_assoc]
    have h1 : t ≤ m⁻¹ * Real.exp (c / 2 * t ^ 2) := by
      rw [le_inv_mul_iff₀ hm0]
      have h2 : m ≤ 1 := min_le_left _ _
      have h3 : m * t ^ 2 ≤ c / 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have h4 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have h5 := Real.add_one_le_exp (c / 2 * t ^ 2)
      have h6 := mul_le_mul_of_nonneg_left h4 hm0.le
      linarith
    have h7 : t * Real.exp (-c * t ^ 2) ≤ m⁻¹ * Real.exp (-(c / 2) * t ^ 2) := by
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    refine (mul_le_mul_of_nonneg_left (hΓ v) (norm_nonneg _)).trans ?_
    rw [hexp c, hexp (c / 2)]
    have h8 : 0 ≤ √s * C * s ^ (-(finrank ℝ E : ℝ) / 2) := by positivity
    have h9 := mul_le_mul_of_nonneg_left h7 h8
    rw [htv]
    calc √s * t * (C * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c * t ^ 2))
        = √s * C * s ^ (-(finrank ℝ E : ℝ) / 2) * (t * Real.exp (-c * t ^ 2)) := by ring
      _ ≤ √s * C * s ^ (-(finrank ℝ E : ℝ) / 2) * (m⁻¹ * Real.exp (-(c / 2) * t ^ 2)) := h9
      _ = _ := by ring
  have hi : Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar := by
    refine (hint.const_mul (C * m⁻¹ * √s)).mono'
      (continuous_norm.mul hΓc).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hΓ0 v))]
    exact hpt v
  refine ⟨hi, (integral_mono hi (hint.const_mul _) hpt).trans_eq ?_⟩
  rw [integral_const_mul, hval]
  ring

/-- A weighted integral against a Gaussian is close to the value of the weight at the centre. -/
private lemma abs_integral_mul_sub_le {Φ Γ : E → ℝ} (hΓ0 : ∀ v, 0 ≤ Γ v)
    (hΓi : Integrable Γ (finBasis ℝ E).addHaar)
    (hΓm : Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar)
    (hΦ : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar) {y : E} {a ε L : ℝ}
    (h : ∀ x, |Φ x - a| ≤ ε + L * ‖x - y‖) :
    |∫ x, Φ x * Γ (x - y) ∂(finBasis ℝ E).addHaar - a * ∫ v, Γ v ∂(finBasis ℝ E).addHaar| ≤
      ε * ∫ v, Γ v ∂(finBasis ℝ E).addHaar + L * ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar := by
  set μ := (finBasis ℝ E).addHaar
  have h1 : Integrable (fun x ↦ Γ (x - y)) μ := hΓi.comp_sub_right y
  have h2 : Integrable (fun x ↦ ‖x - y‖ * Γ (x - y)) μ := hΓm.comp_sub_right y
  have h3 : Integrable (fun x ↦ ε * Γ (x - y) + L * (‖x - y‖ * Γ (x - y))) μ :=
    (h1.const_mul ε).add (h2.const_mul L)
  have hpt : ∀ x, ‖(Φ x - a) * Γ (x - y)‖ ≤ ε * Γ (x - y) + L * (‖x - y‖ * Γ (x - y)) := by
    intro x
    rw [norm_mul, Real.norm_of_nonneg (hΓ0 _), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (h x) (hΓ0 _)).trans_eq (by ring)
  have h4 : Integrable (fun x ↦ (Φ x - a) * Γ (x - y)) μ :=
    h3.mono' ((hΦ.sub aestronglyMeasurable_const).mul h1.aestronglyMeasurable)
      (Eventually.of_forall hpt)
  have h5 : ∫ x, Φ x * Γ (x - y) ∂μ - a * ∫ v, Γ v ∂μ = ∫ x, (Φ x - a) * Γ (x - y) ∂μ := by
    have h6 : (fun x ↦ Φ x * Γ (x - y)) = fun x ↦ (Φ x - a) * Γ (x - y) + a * Γ (x - y) := by
      funext x
      ring
    rw [h6, integral_add h4 (h1.const_mul a), integral_const_mul,
      integral_sub_right_eq_self Γ y]
    ring
  rw [h5, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h3 (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_add (h1.const_mul ε) (h2.const_mul L), integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self Γ y, integral_sub_right_eq_self (fun v ↦ ‖v‖ * Γ v) y]

end Model

/-! ### Extension by zero of a function read in a chart -/

/-- `z ↦ h (φ_p z - ŷ)` on the domain of the chart at `p`, and `0` elsewhere. -/
private noncomputable def chartLift (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (p : M) (y : E) (h : E → ℝ) : M → ℝ :=
  (extChartAt I p).source.indicator fun z ↦ h (extChartAt I p z - y)

section Lift

variable {p : M} {y : E} {a : ℝ} {h : E → ℝ}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [I.Boundaryless] in
private lemma chartLift_symm {x : E} (hx : x ∈ (extChartAt I p).target) :
    chartLift I p y h ((extChartAt I p).symm x) = h (x - y) := by
  rw [chartLift, Set.indicator_of_mem ((extChartAt I p).map_target hx),
    (extChartAt I p).right_inv hx]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] in
private lemma chartLift_comp_eventuallyEq {x : E} (hx : x ∈ (extChartAt I p).target) :
    (chartLift I p y h ∘ (extChartAt I p).symm) =ᶠ[𝓝 x] fun u ↦ h (u - y) := by
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds hx] with u hu
  exact chartLift_symm hu

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [I.Boundaryless] in
private lemma mem_of_chartLift_ne_zero (hh : ∀ v, a < ‖v‖ → h v = 0) {z : M}
    (hz : chartLift I p y h z ≠ 0) :
    z ∈ (extChartAt I p).source ∧ extChartAt I p z ∈ Metric.closedBall y a := by
  have h1 := Set.mem_of_indicator_ne_zero hz
  refine ⟨h1, ?_⟩
  rw [chartLift, Set.indicator_of_mem h1] at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact not_lt.1 fun h2 ↦ hz (hh _ h2)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] [I.Boundaryless] in
private lemma isClosed_image_closedBall (hya : Metric.closedBall y a ⊆ (extChartAt I p).target) :
    IsClosed ((extChartAt I p).symm '' Metric.closedBall y a) :=
  ((isCompact_closedBall y a).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hya)).isClosed

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] [I.Boundaryless]
  [FiniteDimensional ℝ E] in
private lemma chartLift_eventuallyEq_zero (hh : ∀ v, a < ‖v‖ → h v = 0) {z : M}
    (hz : z ∉ (extChartAt I p).symm '' Metric.closedBall y a)
    (hS : IsClosed ((extChartAt I p).symm '' Metric.closedBall y a)) :
    chartLift I p y h =ᶠ[𝓝 z] 0 := by
  filter_upwards [hS.isOpen_compl.mem_nhds hz] with u hu
  by_contra h0
  obtain ⟨h1, h2⟩ := mem_of_chartLift_ne_zero hh h0
  exact hu ⟨_, h2, (extChartAt I p).left_inv h1⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] in
private lemma contMDiff_chartLift (hya : Metric.closedBall y a ⊆ (extChartAt I p).target)
    (hh : ∀ v, a < ‖v‖ → h v = 0) (hc : ContDiff ℝ ∞ h) :
    ContMDiff I 𝓘(ℝ) ∞ (chartLift I p y h) := by
  intro z
  by_cases hz : z ∈ (extChartAt I p).symm '' Metric.closedBall y a
  · have hzs : z ∈ (chartAt H p).source := by
      obtain ⟨x, hx, rfl⟩ := hz
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I p).map_target (hya hx)
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun u ↦ h (extChartAt I p u - y)) z :=
      (hc.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp z
        (contMDiffAt_extChartAt' hzs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds
      (by rwa [extChartAt_source])] with u hu
    exact Set.indicator_of_mem hu _
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (chartLift_eventuallyEq_zero hh hz (isClosed_image_closedBall hya))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle
  (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] [IsManifold I ∞ M] in
private lemma continuousOn_chartLift (hya : Metric.closedBall y a ⊆ (extChartAt I p).target)
    {h : ℝ → E → ℝ} (hh : ∀ s v, a < ‖v‖ → h s v = 0)
    (hc : ContinuousOn (fun q : ℝ × E ↦ h q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ chartLift I p y (h q.1) q.2) (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have ho' : IsOpen (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  refine continuousOn_of_forall_continuousAt fun q hq ↦ ?_
  by_cases hz : q.2 ∈ (extChartAt I p).symm '' Metric.closedBall y a
  · have hzs : q.2 ∈ (extChartAt I p).source := by
      obtain ⟨x, hx, h'⟩ := hz
      rw [← h']
      exact (extChartAt I p).map_target (hya hx)
    have h1 : ContinuousAt (fun q : ℝ × M ↦ (q.1, extChartAt I p q.2 - y)) q :=
      continuousAt_fst.prodMk
        (((continuousAt_extChartAt' hzs).comp continuousAt_snd).sub continuousAt_const)
    have h2 : ContinuousAt (fun q : ℝ × E ↦ h q.1 q.2) (q.1, extChartAt I p q.2 - y) :=
      hc.continuousAt (ho'.mem_nhds ⟨hq.1, Set.mem_univ _⟩)
    refine (ContinuousAt.comp (f := fun q : ℝ × M ↦ (q.1, extChartAt I p q.2 - y)) (x := q)
      h2 h1).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) p).mem_nhds hzs)] with u hu
    exact (Set.indicator_of_mem (show u.2 ∈ (extChartAt I p).source from hu)
      (fun z ↦ h u.1 (extChartAt I p z - y))).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_image_closedBall hya).isOpen_compl.mem_nhds hz)] with u hu
    by_contra h0
    obtain ⟨h1, h2⟩ := mem_of_chartLift_ne_zero (hh u.1) (Ne.symm h0)
    exact hu ⟨_, h2, (extChartAt I p).left_inv h1⟩

omit [I.Boundaryless] in
/-- Integration of a function that is supported in the chart preimage of a set `U`. -/
private lemma integral_eq_setIntegral_chart {U : Set E} (hUt : U ⊆ (extChartAt I p).target)
    {F : M → ℝ} (hF : ∀ z, F z ≠ 0 → z ∈ (extChartAt I p).source ∧ extChartAt I p z ∈ U) :
    ∫ z, F z ∂riemannianVolume I M =
      ∫ x in U, chartVolumeDensity (I := I) p ((extChartAt I p).symm x) *
        F ((extChartAt I p).symm x) ∂(finBasis ℝ E).addHaar := by
  have hs : Function.support F ⊆ (chartAt H p).source := fun z hz ↦ by
    rw [← extChartAt_source (I := I)]
    exact (hF z hz).1
  rw [integral_riemannianVolume_eq_setIntegral_of_support_subset hs]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target p) hUt fun x hx ↦ ?_
  have h0 : F ((extChartAt I p).symm x) = 0 := by
    by_contra h0
    have h2 := (hF _ h0).2
    rw [(extChartAt I p).right_inv hx.1] at h2
    exact hx.2 h2
  rw [h0, smul_zero]

end Lift

/-! ### The estimates in one chart -/

/-- The properties of an approximate heat kernel at one point `y`, for `0 < s < 1`. -/
private structure HeatAt (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (C : ℝ) (y : M) (g g' : ℝ → M → ℝ) : Prop where
  contMDiff : ∀ s, 0 < s → s < 1 → ContMDiff I 𝓘(ℝ) ∞ (g s)
  continuousOn : ContinuousOn (fun p : ℝ × M ↦ g p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.univ)
  continuousOn' : ContinuousOn (fun p : ℝ × M ↦ g' p.1 p.2) (Set.Ioo 0 1 ×ˢ Set.univ)
  hasDerivAt : ∀ s, 0 < s → s < 1 → ∀ x, HasDerivAt (fun s ↦ g s x) (g' s x) s
  nonneg : ∀ s, 0 < s → s < 1 → ∀ x, 0 ≤ g s x
  le : ∀ s, 0 < s → s < 1 → ∀ x, g s x ≤ C * s ^ (-(finrank ℝ E : ℝ) / 2)
  integral_le : ∀ s, 0 < s → s < 1 → ∫ x, g s x ∂riemannianVolume I M ≤ C
  integral_error : ∀ s, 0 < s → s < 1 →
    ∫ x, |g' s x - laplaceBeltrami I (g s) x| ∂riemannianVolume I M ≤ C * s ^ (-(1 : ℝ) / 2)
  integral_error_sq : ∀ s, 0 < s → s < 1 →
    ∫ x, (g' s x - laplaceBeltrami I (g s) x) ^ 2 ∂riemannianVolume I M ≤
      C * s ^ (-1 - (finrank ℝ E : ℝ) / 2)
  tendsto : ∀ f : M → ℝ, Continuous f →
    Tendsto (fun s ↦ ∫ x, f x * g s x ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (f y))
  integral_sq : ∀ s : ℝ, 0 < s → s < 1 →
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) * ∫ x, g s x ^ 2 ∂riemannianVolume I M - 1| ≤
      C * √s

/-- The Gram matrix of the metric in the chart at `p`. -/
private noncomputable def chartG (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (x : E) : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Riemannian.Tensor.chartGramMatrix (I := I) p ((extChartAt I p).symm x)

/-- The density of the Riemannian volume in the chart at `p`. -/
private noncomputable def chartRho (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (x : E) : ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm x)

/-- A cut-off function which is `1` on the ball of radius `r` and vanishes outside the ball of
radius `2 r`. -/
private structure IsChartCutoff (r : ℝ) (χ : E → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  compactSupport : HasCompactSupport χ
  nonneg : ∀ v, 0 ≤ χ v
  le_one : ∀ v, χ v ≤ 1
  eq_one : ∀ v, ‖v‖ ≤ r → χ v = 1
  eq_zero : ∀ v, 2 * r < ‖v‖ → χ v = 0

omit [TopologicalSpace H] in
private lemma exists_isChartCutoff {r : ℝ} (hr : 0 < r) : ∃ χ : E → ℝ, IsChartCutoff r χ := by
  set χ : ContDiffBump (0 : E) := ⟨r, 2 * r, hr, by linarith⟩
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun _ ↦ χ.nonneg, fun _ ↦ χ.le_one,
    fun v hv ↦ χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv),
    fun v hv ↦ χ.zero_of_le_dist (by rw [dist_zero_right]; exact hv.le)⟩

private lemma continuousOn_gaussian_family (A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) :
    ContinuousOn (fun q : ℝ × E ↦ gaussian (finBasis ℝ E) A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) ∧
    ContinuousOn (fun q : ℝ × E ↦ gaussianDeriv (finBasis ℝ E) A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hQc : Continuous (quadForm (finBasis ℝ E) A) := by
    have h : ∀ i, Continuous (fun v : E ↦ (finBasis ℝ E).repr v i) := fun i ↦
      (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)).continuous
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (h i)).mul (h j)
  have h1 : ContinuousOn (fun q : ℝ × E ↦ gaussian (finBasis ℝ E) A q.1 q.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun q hq ↦ Or.inl ?_) ?_
    · have := hq.1.1
      positivity
    · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div
        (hQc.comp continuous_snd).neg.continuousOn (by fun_prop) fun q hq ↦ ?_)
      exact mul_ne_zero four_ne_zero hq.1.1.ne'
  refine ⟨h1, ContinuousOn.mul (ContinuousOn.sub ?_ ?_) h1⟩
  · refine ContinuousOn.div (hQc.comp continuous_snd).continuousOn (by fun_prop) fun q hq ↦ ?_
    exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hq.1.1.ne')
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ ?_
    exact mul_ne_zero two_ne_zero hq.1.1.ne'

section Chart

variable {p : M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
private lemma mem_baseSet_symm {x : E} (hx : x ∈ (extChartAt I p).target) :
    (extChartAt I p).symm x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
  exact (extChartAt I p).map_target hx

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma posDef_chartG {x : E} (hx : x ∈ (extChartAt I p).target) :
    (chartG I p x).PosDef :=
  Riemannian.Tensor.posDef_chartGramMatrix (I := I) p (mem_baseSet_symm hx)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
private lemma contDiffOn_chart {F : M → ℝ}
    (hF : ContMDiffOn I 𝓘(ℝ) 1 F (trivializationAt E (TangentSpace I) p).baseSet) :
    ContDiffOn ℝ 1 (fun x ↦ F ((extChartAt I p).symm x)) (extChartAt I p).target :=
  (hF.comp (contMDiffOn_extChartAt_symm p) fun _ hx ↦ mem_baseSet_symm hx).contDiffOn

omit [I.Boundaryless]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma contDiffOn_chartG (i j : Fin (finrank ℝ E)) :
    ContDiffOn ℝ 1 (fun x ↦ chartG I p x i j) (extChartAt I p).target := by
  have : IsManifold I (1 + 1) M := by
    rw [one_add_one_eq_two]
    infer_instance
  exact contDiffOn_chart
    (Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry (I := I) (n := 1) p i j)

omit [I.Boundaryless]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma contDiffOn_chartRho : ContDiffOn ℝ 1 (chartRho I p) (extChartAt I p).target := by
  have : IsManifold I (1 + 1) M := by
    rw [one_add_one_eq_two]
    infer_instance
  exact contDiffOn_chart (contMDiffOn_chartVolumeDensity (I := I) (n := 1) p)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma chartRho_nonneg (x : E) : 0 ≤ chartRho I p x := chartVolumeDensity_nonneg p _

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Bounds for the volume density near the centre of the chart. -/
private lemma exists_chartRho_bounds {r : ℝ} (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target) :
    ∃ R m L : ℝ, 0 ≤ R ∧ 0 < m ∧ 0 ≤ L ∧
      (∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartRho I p x ≤ R) ∧
      (∀ x ∈ Metric.closedBall (extChartAt I p p) r, m ≤ chartRho I p x) ∧
      ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
        ∀ y ∈ Metric.closedBall (extChartAt I p p) (4 * r),
          |chartRho I p x - chartRho I p y| ≤ L * ‖x - y‖ := by
  set c := extChartAt I p p
  have hKU : Metric.closedBall c r ⊆ Metric.closedBall c (4 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hUc : IsCompact (Metric.closedBall c (4 * r)) := isCompact_closedBall _ _
  have hρs := contDiffOn_chartRho (I := I) (p := p)
  have hρc : ContinuousOn (chartRho I p) (Metric.closedBall c (4 * r)) := hρs.continuousOn.mono hUt
  obtain ⟨R, hR⟩ := hUc.exists_bound_of_continuousOn hρc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR c (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨m, hm0, hm⟩ := (isCompact_closedBall c r).exists_forall_le' (a := (0 : ℝ))
    (hρc.mono hKU) fun x hx ↦ chartVolumeDensity_pos p (mem_baseSet_symm (hUt (hKU hx)))
  obtain ⟨L, hL⟩ := hUc.exists_bound_of_continuousOn
    ((hρs.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target p) le_rfl).mono hUt)
  refine ⟨R, m, max L 0, hR0, hm0, le_max_right _ _,
    fun x hx ↦ (le_abs_self _).trans (hR x hx), hm, fun x hx y hy ↦ ?_⟩
  exact (convex_closedBall c (4 * r)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := chartRho I p)
    (fun z hz ↦ (hρs.contDiffAt ((isOpen_extChartAt_target p).mem_nhds (hUt hz))).differentiableAt
      one_ne_zero) (fun z hz ↦ (hL z hz).trans (le_max_left _ _)) hy hx

omit [I.Boundaryless] in
/-- Integrals of functions of `chartLift` are coordinate integrals. -/
private lemma integral_mul_chartLift {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) {y : E} {a : ℝ} (hball : Metric.closedBall y a ⊆ U)
    {h : E → ℝ} (hh : ∀ v, a < ‖v‖ → h v = 0) {F : ℝ → ℝ} (hF0 : F 0 = 0) (f : M → ℝ) :
    ∫ z, f z * F (chartLift I p y h z) ∂riemannianVolume I M =
      ∫ x in U, chartRho I p x * (f ((extChartAt I p).symm x) * F (h (x - y)))
        ∂(finBasis ℝ E).addHaar := by
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt]
  · refine setIntegral_congr_fun hUm fun x hx ↦ ?_
    rw [chartLift_symm (hUt hx), chartRho]
  · intro z hz
    have h0 : chartLift I p y h z ≠ 0 := fun h0 ↦ hz (by rw [h0, hF0, mul_zero])
    obtain ⟨h1, h2⟩ := mem_of_chartLift_ne_zero hh h0
    exact ⟨h1, hball h2⟩

omit [TopologicalSpace H] in
/-- A coordinate integral is at most the integral of a majorant over the whole space. -/
private lemma setIntegral_le_of_le {U : Set E} (hUm : MeasurableSet U) {F k : E → ℝ}
    (hk0 : ∀ x, 0 ≤ k x) (hk : Integrable k (finBasis ℝ E).addHaar) (hF0 : ∀ x ∈ U, 0 ≤ F x)
    (hFk : ∀ x ∈ U, F x ≤ k x) :
    ∫ x in U, F x ∂(finBasis ℝ E).addHaar ≤ ∫ x, k x ∂(finBasis ℝ E).addHaar := by
  refine (integral_mono_of_nonneg ?_ hk.integrableOn ?_).trans
    (setIntegral_le_integral hk (Eventually.of_forall hk0))
  · exact (ae_restrict_iff' hUm).2 (Eventually.of_forall hF0)
  · exact (ae_restrict_iff' hUm).2 (Eventually.of_forall hFk)

/-! #### The approximate heat kernel at a point of the chart -/

variable {r : ℝ} {χ : E → ℝ} {y : E}

/-- `χ (φ z - y) Γ_s (φ z - y)`. -/
private noncomputable def chartTest (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) : M → ℝ :=
  chartLift I p y fun v ↦ χ v * gaussian (finBasis ℝ E) (chartG I p y) s v

/-- The time derivative of `chartTest`. -/
private noncomputable def chartTest' (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) : M → ℝ :=
  chartLift I p y fun v ↦ χ v * gaussianDeriv (finBasis ℝ E) (chartG I p y) s v

omit [TopologicalSpace H] [FiniteDimensional ℝ E] in
private lemma IsChartCutoff.mul_eq_zero (hχ : IsChartCutoff r χ) (h : E → ℝ) (v : E)
    (hv : 2 * r < ‖v‖) :
    χ v * h v = 0 := by
  rw [hχ.eq_zero v hv, zero_mul]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma contMDiff_chartTest (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) (s : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ (chartTest I p y χ s) :=
  contMDiff_chartLift hballt (hχ.mul_eq_zero _) (hχ.contDiff.mul (contDiff_gaussian _ _))

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuousOn_chartTest (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) :
    ContinuousOn (fun q : ℝ × M ↦ chartTest I p y χ q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.univ) ∧
    ContinuousOn (fun q : ℝ × M ↦ chartTest' I p y χ q.1 q.2) (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hχj : ContinuousOn (fun q : ℝ × E ↦ χ q.2) (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (hχ.contDiff.continuous.comp continuous_snd).continuousOn
  have h := continuousOn_gaussian_family (chartG I p y)
  exact ⟨continuousOn_chartLift hballt (fun s ↦ hχ.mul_eq_zero _) (hχj.mul h.1),
    continuousOn_chartLift hballt (fun s ↦ hχ.mul_eq_zero _) (hχj.mul h.2)⟩

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma hasDerivAt_chartTest {s : ℝ} (hs : 0 < s) (x : M) :
    HasDerivAt (fun s ↦ chartTest I p y χ s x) (chartTest' I p y χ s x) s := by
  by_cases hx : x ∈ (extChartAt I p).source
  · simp only [chartTest, chartTest', chartLift, Set.indicator_of_mem hx]
    exact (hasDerivAt_gaussian _ hs _).const_mul _
  · simp only [chartTest, chartTest', chartLift, Set.indicator_of_notMem hx]
    exact hasDerivAt_const _ _

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma chartTest_nonneg (hχ : IsChartCutoff r χ) {s : ℝ} (hs : 0 < s) (x : M) :
    0 ≤ chartTest I p y χ s x :=
  Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (hχ.nonneg _) (gaussian_nonneg _ hs _)) x

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma chartTest_le (hχ : IsChartCutoff r χ)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hΓ : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartG I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {s : ℝ} (hs : 0 < s) (x : M) :
    chartTest I p y χ s x ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) := by
  have hΓ0 := gaussian_nonneg (e := finBasis ℝ E) (chartG I p y) hs
  by_cases hx : x ∈ (extChartAt I p).source
  swap
  · simp only [chartTest, chartLift, Set.indicator_of_notMem hx]
    positivity
  simp only [chartTest, chartLift, Set.indicator_of_mem hx]
  refine (mul_le_of_le_one_left (hΓ0 _) (hχ.le_one _)).trans ((hΓ s hs _).trans ?_)
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_mul, neg_div]
  exact neg_nonpos.2 (by positivity)

omit [I.Boundaryless] in
private lemma integral_chartTest_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    (hApos : (chartG I p y).PosDef) {R m : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartRho I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartRho I p y) {s : ℝ} (hs : 0 < s) :
    ∫ x, chartTest I p y χ s x ∂riemannianVolume I M ≤ R / m := by
  set A := chartG I p y
  have hΓ0 := gaussian_nonneg (e := finBasis ℝ E) A hs
  have hΓint := integral_gaussian (e := finBasis ℝ E) hApos hs
  have hρA : chartRho I p y = √A.det := chartVolumeDensity_def p _
  have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
    (hχ.mul_eq_zero (gaussian (finBasis ℝ E) A s)) (F := id) rfl (fun _ ↦ 1)
  simp only [one_mul, id] at h
  rw [chartTest, h]
  refine (setIntegral_le_of_le hUm (k := fun x ↦ R * gaussian (finBasis ℝ E) A s (x - y))
    (fun x ↦ mul_nonneg hR0 (hΓ0 _)) ((hΓint.1.comp_sub_right y).const_mul R)
    (fun x _ ↦ mul_nonneg (chartRho_nonneg x) (mul_nonneg (hχ.nonneg _) (hΓ0 _)))
    fun x hx ↦ mul_le_mul (hρR x hx) (mul_le_of_le_one_left (hΓ0 _) (hχ.le_one _))
      (mul_nonneg (hχ.nonneg _) (hΓ0 _)) hR0).trans ?_
  rw [integral_const_mul, integral_sub_right_eq_self (gaussian (finBasis ℝ E) A s) y, hΓint.2,
    ← hρA, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hρy) hR0

/-- The error of `chartTest` in the heat equation. -/
private noncomputable def chartErr (I : ModelWithCorners ℝ E H) [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) (y : E) (χ : E → ℝ) (s : ℝ) (z : M) : ℝ :=
  chartTest' I p y χ s z - laplaceBeltrami I (chartTest I p y χ s) z

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma mem_of_chartErr_ne_zero (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target) {s : ℝ} {z : M}
    (hz : chartErr I p y χ s z ≠ 0) :
    z ∈ (extChartAt I p).source ∧ extChartAt I p z ∈ Metric.closedBall y (2 * r) := by
  by_cases hzS : z ∈ (extChartAt I p).symm '' Metric.closedBall y (2 * r)
  · obtain ⟨x, hx, rfl⟩ := hzS
    refine ⟨(extChartAt I p).map_target (hballt hx), ?_⟩
    rwa [(extChartAt I p).right_inv (hballt hx)]
  · have hS := isClosed_image_closedBall (I := I) (p := p) hballt
    have h1 : chartTest I p y χ s =ᶠ[𝓝 z] 0 :=
      chartLift_eventuallyEq_zero (hχ.mul_eq_zero _) hzS hS
    have h2 : chartTest' I p y χ s =ᶠ[𝓝 z] 0 :=
      chartLift_eventuallyEq_zero (hχ.mul_eq_zero _) hzS hS
    have h3 : laplaceBeltrami I (chartTest I p y χ s) z = 0 :=
      laplaceBeltrami_eq_zero_of_notMem_tsupport I (notMem_tsupport_iff_eventuallyEq.2 h1)
    exact absurd (by simp only [chartErr, h3, h2.eq_of_nhds, Pi.zero_apply, sub_zero]) hz

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise bound of the error, from the chart formula for the Laplacian. -/
private lemma abs_chartErr_le (hχ : IsChartCutoff r χ)
    (hballt : Metric.closedBall y (2 * r) ⊆ (extChartAt I p).target)
    {b : E → Fin (finrank ℝ E) → ℝ}
    (hlap : ∀ x ∈ (extChartAt I p).target, ∀ f : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x) →
        laplaceBeltrami I f ((extChartAt I p).symm x) =
          ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) i j *
            fderiv ℝ (fun u ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) u (finBasis ℝ E j)) x
              (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ (f ∘ (extChartAt I p).symm) x (finBasis ℝ E j))
    {s : ℝ} {x : E} (hx : x ∈ (extChartAt I p).target) {B : ℝ}
    (hB : |χ (x - y) * gaussianDeriv (finBasis ℝ E) (chartG I p y) s (x - y) -
        (∑ i, ∑ j, (chartG I p x)⁻¹ i j *
            fderiv ℝ (fun z ↦ fderiv ℝ
              (fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartG I p y) s (u - y)) z
              (finBasis ℝ E j)) x (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ
            (fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartG I p y) s (u - y)) x
            (finBasis ℝ E j))| ≤ B) :
    |chartErr I p y χ s ((extChartAt I p).symm x)| ≤ B := by
  set F : E → ℝ := fun u ↦ χ (u - y) * gaussian (finBasis ℝ E) (chartG I p y) s (u - y)
  have h1 : (chartTest I p y χ s ∘ (extChartAt I p).symm) =ᶠ[𝓝 x] F :=
    chartLift_comp_eventuallyEq hx
  have h2 : ∀ j, (fun u ↦ fderiv ℝ (chartTest I p y χ s ∘ (extChartAt I p).symm) u
      (finBasis ℝ E j)) =ᶠ[𝓝 x] fun u ↦ fderiv ℝ F u (finBasis ℝ E j) := fun j ↦ by
    filter_upwards [h1.eventuallyEq_nhds] with u hu
    rw [hu.fderiv_eq]
  have h3 := hlap x hx (chartTest I p y χ s)
    (((contMDiff_chartTest hχ hballt s).of_le
      (by exact WithTop.coe_le_coe.2 le_top)).contMDiffAt)
  have h4 : chartTest' I p y χ s ((extChartAt I p).symm x) =
      χ (x - y) * gaussianDeriv (finBasis ℝ E) (chartG I p y) s (x - y) :=
    chartLift_symm hx
  have h5 : Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) =
      (chartG I p x)⁻¹ :=
    Riemannian.Tensor.chartInvGramMatrix_def (I := I) p ((extChartAt I p).symm x)
  have h6 : ∀ j, fderiv ℝ (fun u ↦ fderiv ℝ (chartTest I p y χ s ∘ (extChartAt I p).symm) u
      (finBasis ℝ E j)) x = fderiv ℝ (fun u ↦ fderiv ℝ F u (finBasis ℝ E j)) x :=
    fun j ↦ (h2 j).fderiv_eq
  simp only [chartErr, h3, h4, h5, h1.fderiv_eq, h6]
  exact hB

private lemma integral_abs_chartErr_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    {R cE CE : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartRho I p x ≤ R) (hcE : 0 < cE) (hCE : 0 < CE)
    {s : ℝ} (hs : 0 < s)
    (herr : ∀ x ∈ U, |chartErr I p y χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - y‖ ^ 2 / s)) :
    ∫ z, |chartErr I p y χ s z| ∂riemannianVolume I M ≤
      R * CE * gaussMass E cE * s ^ (-(1 : ℝ) / 2) := by
  have hballt := hball.trans hUt
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt fun z hz ↦
    ⟨(mem_of_chartErr_ne_zero hχ hballt (abs_ne_zero.1 hz)).1,
      hball (mem_of_chartErr_ne_zero hχ hballt (abs_ne_zero.1 hz)).2⟩]
  obtain ⟨hi, hv⟩ := integral_scaled_exp (E := E) hcE hs
  have hi' := (hi.comp_sub_right y).const_mul (R * CE * s ^ (-(1 : ℝ) / 2))
  refine (setIntegral_le_of_le hUm (fun x ↦ by positivity) hi' (fun x _ ↦
    mul_nonneg (chartRho_nonneg x) (abs_nonneg _)) fun x hx ↦ ?_).trans_eq ?_
  · refine (mul_le_mul (hρR x hx) (herr x hx) (abs_nonneg _) hR0).trans_eq ?_
    ring
  · rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-cE * ‖v‖ ^ 2 / s)) y, hv]
    ring

private lemma integral_sq_chartErr_le (hχ : IsChartCutoff r χ) {U : Set E} (hUm : MeasurableSet U)
    (hUt : U ⊆ (extChartAt I p).target) (hball : Metric.closedBall y (2 * r) ⊆ U)
    {R cE CE : ℝ} (hR0 : 0 ≤ R) (hρR : ∀ x ∈ U, chartRho I p x ≤ R) (hcE : 0 < cE)
    {s : ℝ} (hs : 0 < s)
    (herr : ∀ x ∈ U, |chartErr I p y χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - y‖ ^ 2 / s)) :
    ∫ z, chartErr I p y χ s z ^ 2 ∂riemannianVolume I M ≤
      R * CE ^ 2 * gaussMass E (2 * cE) * s ^ (-1 - (finrank ℝ E : ℝ) / 2) := by
  have hballt := hball.trans hUt
  rw [integral_eq_setIntegral_chart (I := I) (p := p) hUt fun z hz ↦
    ⟨(mem_of_chartErr_ne_zero hχ hballt (ne_zero_pow two_ne_zero hz)).1,
      hball (mem_of_chartErr_ne_zero hχ hballt (ne_zero_pow two_ne_zero hz)).2⟩]
  obtain ⟨hi, hv⟩ := integral_scaled_exp (E := E) (show 0 < 2 * cE by positivity) hs
  have hi' := (hi.comp_sub_right y).const_mul (R * CE ^ 2 * s ^ (-1 - (finrank ℝ E : ℝ) / 2))
  refine (setIntegral_le_of_le hUm (fun x ↦ by positivity) hi' (fun x _ ↦
    mul_nonneg (chartRho_nonneg x) (sq_nonneg _)) fun x hx ↦ ?_).trans_eq ?_
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) (herr x hx) 2
    rw [sq_abs] at h1
    refine (mul_le_mul (hρR x hx) h1 (sq_nonneg _) hR0).trans_eq ?_
    have h2 : (s ^ (-(1 : ℝ) / 2)) ^ 2 * s ^ (-(finrank ℝ E : ℝ) / 2) =
        s ^ (-1 - (finrank ℝ E : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (-cE * ‖x - y‖ ^ 2 / s) ^ 2 =
        Real.exp (-(2 * cE) * ‖x - y‖ ^ 2 / s) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [← h2, ← h3]
    ring
  · rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : E ↦ s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(2 * cE) * ‖v‖ ^ 2 / s)) y, hv]
    ring

private lemma tendsto_chartTest (hχ : IsChartCutoff r χ) (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hy : y ∈ Metric.closedBall (extChartAt I p p) r)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {R m A1 c0 C0 : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartRho I p x ≤ R)
    (hm0 : 0 < m) (hρy : m ≤ chartRho I p y)
    (hmom : ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A1 * √s)
    (hΓle : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartG I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun s ↦ ∫ x, f x * chartTest I p y χ s x ∂riemannianVolume I M) (𝓝[>] 0)
      (𝓝 (f ((extChartAt I p).symm y))) := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  set A := chartG I p y
  have hApos : A.PosDef := posDef_chartG (hUt hyU)
  set Γ : ℝ → E → ℝ := fun s ↦ gaussian (finBasis ℝ E) A s
  have hΓ0 : ∀ s, 0 < s → ∀ v, 0 ≤ Γ s v := fun s hs v ↦ gaussian_nonneg A hs v
  have hΓc : ∀ s, Continuous (Γ s) := fun s ↦ (contDiff_gaussian A s).continuous
  have hρA : chartRho I p y = √A.det := chartVolumeDensity_def p _
  have hΓint : ∀ s, 0 < s → Integrable (Γ s) (finBasis ℝ E).addHaar ∧
      ∫ v, Γ s v ∂(finBasis ℝ E).addHaar = (chartRho I p y)⁻¹ := fun s hs ↦ by
    rw [hρA]
    exact integral_gaussian (e := finBasis ℝ E) hApos hs
  have hρ0 := chartRho_nonneg (I := I) (p := p)
  have hρs := contDiffOn_chartRho (I := I) (p := p)
  have hρc : ContinuousOn (chartRho I p) U := hρs.continuousOn.mono hUt
  have hρyy : 0 < chartRho I p y := hm0.trans_le hρy
  have hχc := hχ.contDiff.continuous
  obtain ⟨Fb, hFb⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn hf.continuousOn
  have hFb' : ∀ z, |f z| ≤ Fb := fun z ↦ hFb z (Set.mem_univ z)
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb' p)
  set Φ : E → ℝ := U.indicator fun x ↦
    chartRho I p x * (χ (x - y) * f ((extChartAt I p).symm x)) with hΦ
  have hΦm : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar := by
    refine (aestronglyMeasurable_indicator_iff hUm).2
      (ContinuousOn.aestronglyMeasurable ?_ hUm)
    exact hρc.mul ((hχc.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hf.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hUt)))
  have hI : ∀ s, ∫ z, f z * chartTest I p y χ s z ∂riemannianVolume I M =
      ∫ x, Φ x * Γ s (x - y) ∂(finBasis ℝ E).addHaar := by
    intro s
    have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
      (hχ.mul_eq_zero (Γ s)) (F := id) rfl f
    simp only [id] at h
    rw [chartTest, h, ← integral_indicator hUm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ U
    · simp only [hΦ]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      ring
    · simp only [hΦ]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε * m / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hcont : ContinuousAt
      (fun x ↦ chartRho I p x * (χ (x - y) * f ((extChartAt I p).symm x))) y := by
    have hyt := (isOpen_extChartAt_target (I := I) p).mem_nhds (hUt hyU)
    exact (hρs.continuousOn.continuousAt hyt).mul
      ((hχc.comp (continuous_id.sub continuous_const)).continuousAt.mul
        (hf.continuousAt.comp ((continuousOn_extChartAt_symm p).continuousAt hyt)))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont ε' hε'0
  set δ₁ := min δ r
  have hδ₁0 : 0 < δ₁ := lt_min hδ hr
  set B : ℝ := 2 * R * Fb
  have hB0 : 0 ≤ B := by positivity
  set a : ℝ := chartRho I p y * f ((extChartAt I p).symm y) with ha
  have hpt : ∀ x, |Φ x - a| ≤ ε' + B / δ₁ * ‖x - y‖ := by
    intro x
    rcases lt_or_ge ‖x - y‖ δ₁ with h | h
    · have hxU : x ∈ U := hball (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have := h.trans_le (min_le_right δ r)
        linarith)
      have h1 := hδ' (x := x) (by rw [dist_eq_norm]; exact h.trans_le (min_le_left _ _))
      rw [Real.dist_eq, sub_self, hχ.eq_one 0 (by rw [norm_zero]; exact hr.le), one_mul] at h1
      rw [hΦ, Set.indicator_of_mem hxU]
      exact h1.le.trans (le_add_of_nonneg_right (by positivity))
    · have h1 : |Φ x| ≤ R * Fb := by
        by_cases hx : x ∈ U
        · rw [hΦ, Set.indicator_of_mem hx, abs_mul, abs_mul, abs_of_nonneg (hρ0 x),
            abs_of_nonneg (hχ.nonneg _)]
          exact mul_le_mul (hρR x hx)
            ((mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one _)).trans (hFb' _))
            (mul_nonneg (hχ.nonneg _) (abs_nonneg _)) hR0
        · rw [hΦ, Set.indicator_of_notMem hx, abs_zero]
          positivity
      have h2 : |a| ≤ R * Fb := by
        rw [ha, abs_mul, abs_of_nonneg (hρ0 _)]
        exact mul_le_mul (hρR _ hyU) (hFb' _) (abs_nonneg _) hR0
      have h3 : B ≤ B / δ₁ * ‖x - y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ₁0]
        exact mul_le_mul_of_nonneg_left h hB0
      refine (abs_sub _ _).trans ?_
      linarith
  have htend : Tendsto (fun s : ℝ ↦ B / δ₁ * (A1 * √s)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ ↦ B / δ₁ * (A1 * √s)) := by fun_prop
    have h0 := h.tendsto 0
    rw [Real.sqrt_zero, mul_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with s h1 hs
  replace hs : 0 < s := hs
  obtain ⟨hmi, hmv⟩ := hmom s hs (Γ s) (hΓc s) (hΓ0 s hs) (hΓle s hs)
  have h2 := abs_integral_mul_sub_le (hΓ0 s hs) (hΓint s hs).1 hmi hΦm (y := y) hpt
  have h3 : a * (chartRho I p y)⁻¹ = f ((extChartAt I p).symm y) := by
    rw [ha]
    field_simp
  rw [(hΓint s hs).2, h3, ← hI] at h2
  rw [Real.dist_eq]
  refine h2.trans_lt ?_
  have h4 : ε' * (chartRho I p y)⁻¹ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hρy) hε'0.le).trans_eq ?_
    rw [hε']
    field_simp
  have h5 := mul_le_mul_of_nonneg_left hmv (div_nonneg hB0 hδ₁0.le)
  linarith

omit [I.Boundaryless] in
private lemma abs_integral_sq_chartTest_le (hχ : IsChartCutoff r χ) (hr : 0 < r)
    (hUt : Metric.closedBall (extChartAt I p p) (4 * r) ⊆ (extChartAt I p).target)
    (hy : y ∈ Metric.closedBall (extChartAt I p p) r)
    (hball : Metric.closedBall y (2 * r) ⊆ Metric.closedBall (extChartAt I p p) (4 * r))
    {R L A1 c0 C0 : ℝ} (hR0 : 0 ≤ R)
    (hρR : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r), chartRho I p x ≤ R)
    (hρy : 0 < chartRho I p y) (hL0 : 0 ≤ L)
    (hρL : ∀ x ∈ Metric.closedBall (extChartAt I p p) (4 * r),
      ∀ z ∈ Metric.closedBall (extChartAt I p p) (4 * r),
        |chartRho I p x - chartRho I p z| ≤ L * ‖x - z‖)
    (hA10 : 0 ≤ A1)
    (hmom : ∀ s : ℝ, 0 < s → ∀ Γ : E → ℝ, Continuous Γ → (∀ v, 0 ≤ Γ v) →
      (∀ v, Γ v ≤ C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s)) →
      Integrable (fun v ↦ ‖v‖ * Γ v) (finBasis ℝ E).addHaar ∧
      ∫ v, ‖v‖ * Γ v ∂(finBasis ℝ E).addHaar ≤ A1 * √s)
    (hΓle : ∀ s : ℝ, 0 < s → ∀ v : E, gaussian (finBasis ℝ E) (chartG I p y) s v ≤
      C0 * s ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-c0 * ‖v‖ ^ 2 / s))
    {s : ℝ} (hs : 0 < s) :
    |(8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
        ∫ x, chartTest I p y χ s x ^ 2 ∂riemannianVolume I M - 1| ≤ (L + 2 * R / r) * A1 * √s := by
  set c := extChartAt I p p
  set U := Metric.closedBall c (4 * r) with hU
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hyU : y ∈ U := Metric.closedBall_subset_closedBall (by linarith) hy
  have hyc : ‖y - c‖ ≤ r := by rwa [← dist_eq_norm]
  set A := chartG I p y
  have hApos : A.PosDef := posDef_chartG (hUt hyU)
  set Γ : ℝ → E → ℝ := fun s ↦ gaussian (finBasis ℝ E) A s
  have hΓ0 : ∀ s, 0 < s → ∀ v, 0 ≤ Γ s v := fun s hs v ↦ gaussian_nonneg A hs v
  have hΓc : ∀ s, Continuous (Γ s) := fun s ↦ (contDiff_gaussian A s).continuous
  have hρA : chartRho I p y = √A.det := chartVolumeDensity_def p _
  have hΓint : ∀ s, 0 < s → Integrable (Γ s) (finBasis ℝ E).addHaar ∧
      ∫ v, Γ s v ∂(finBasis ℝ E).addHaar = (chartRho I p y)⁻¹ := fun s hs ↦ by
    rw [hρA]
    exact integral_gaussian (e := finBasis ℝ E) hApos hs
  have hρ0 := chartRho_nonneg (I := I) (p := p)
  have hρc : ContinuousOn (chartRho I p) U :=
    (contDiffOn_chartRho (I := I) (p := p)).continuousOn.mono hUt
  have hχc := hχ.contDiff.continuous
  set Lsq : ℝ := L + 2 * R / r
  have hLsq0 : 0 ≤ Lsq := by positivity
  have hs2 : 0 < s / 2 := by positivity
  set Φ : E → ℝ := U.indicator fun x ↦ chartRho I p x * χ (x - y) ^ 2 with hΦ
  have hΦm : AEStronglyMeasurable Φ (finBasis ℝ E).addHaar := by
    refine (aestronglyMeasurable_indicator_iff hUm).2 (ContinuousOn.aestronglyMeasurable ?_ hUm)
    exact hρc.mul ((hχc.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
  have hI : (8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
      ∫ z, chartTest I p y χ s z ^ 2 ∂riemannianVolume I M =
      ∫ x, Φ x * Γ (s / 2) (x - y) ∂(finBasis ℝ E).addHaar := by
    have h := integral_mul_chartLift (I := I) (p := p) (y := y) hUm hUt hball
      (hχ.mul_eq_zero (Γ s)) (F := fun t ↦ t ^ 2) (zero_pow two_ne_zero) (fun _ ↦ 1)
    simp only [one_mul] at h
    rw [chartTest, h, ← integral_indicator hUm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ U
    swap
    · simp only [hΦ]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, mul_zero]
    have h1 : Γ s (x - y) ^ 2 =
        (8 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) * Γ (s / 2) (x - y) := gaussian_sq A hs _
    have h2 : (8 * Real.pi * s) ^ ((finrank ℝ E : ℝ) / 2) *
        (8 * Real.pi * s) ^ (-(finrank ℝ E : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
    simp only [hΦ]
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_pow, h1]
    linear_combination (chartRho I p x * χ (x - y) ^ 2 * Γ (s / 2) (x - y)) * h2
  have hpt : ∀ x, |Φ x - chartRho I p y| ≤ 0 + Lsq * ‖x - y‖ := by
    intro x
    rw [zero_add]
    have hfar : r ≤ ‖x - y‖ → 2 * R ≤ Lsq * ‖x - y‖ := fun h ↦ by
      have h1 : 2 * R ≤ 2 * R / r * ‖x - y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact le_add_of_nonneg_left hL0
    by_cases hx : x ∈ U
    · rw [hΦ, Set.indicator_of_mem hx]
      rcases le_or_gt ‖x - y‖ r with h | h
      · rw [hχ.eq_one _ h, one_pow, mul_one]
        refine (hρL x hx y hyU).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact le_add_of_nonneg_right (by positivity)
      · refine le_trans ?_ (hfar h.le)
        have h1 : chartRho I p x * χ (x - y) ^ 2 ≤ R :=
          (mul_le_of_le_one_right (hρ0 x) (pow_le_one₀ (hχ.nonneg _) (hχ.le_one _))).trans
            (hρR x hx)
        have h2 : 0 ≤ chartRho I p x * χ (x - y) ^ 2 := mul_nonneg (hρ0 x) (sq_nonneg _)
        have h3 := hρR y hyU
        have := hρ0 y
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [hΦ, Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg (hρ0 _)]
      have h1 : r ≤ ‖x - y‖ := by
        rw [hU, Metric.mem_closedBall, dist_eq_norm, not_le] at hx
        have := norm_sub_le_norm_sub_add_norm_sub x y c
        linarith
      refine le_trans ?_ (hfar h1)
      have := hρR y hyU
      linarith
  obtain ⟨hmi, hmv⟩ := hmom (s / 2) hs2 (Γ (s / 2)) (hΓc _) (hΓ0 _ hs2) (hΓle _ hs2)
  have h2 := abs_integral_mul_sub_le (hΓ0 _ hs2) (hΓint _ hs2).1 hmi hΦm (y := y) hpt
  rw [(hΓint _ hs2).2, mul_inv_cancel₀ hρy.ne', zero_mul, zero_add, ← hI] at h2
  have h3 : √(s / 2) ≤ √s := Real.sqrt_le_sqrt (by linarith)
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left h3 hA10)) hLsq0

end Chart

private lemma exists_heatAt_chart (p : M) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧
    ∀ y ∈ (extChartAt I p).source, extChartAt I p y ∈ Metric.closedBall (extChartAt I p p) r →
      ∀ C' : ℝ, C ≤ C' → ∃ g g' : ℝ → M → ℝ, HeatAt I C' y g g' := by
  set c := extChartAt I p p
  -- the radius
  obtain ⟨r, hr, hUt⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall c (4 * r) ⊆ (extChartAt I p).target := by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target (I := I) p))
    refine ⟨ε / 4, by positivity, ?_⟩
    rwa [mul_div_cancel₀ ε four_ne_zero]
  set K := Metric.closedBall c r
  set U := Metric.closedBall c (4 * r)
  have hUm : MeasurableSet U := measurableSet_closedBall
  have hKU : K ⊆ U := Metric.closedBall_subset_closedBall (by linarith)
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨b, hbc, hlap⟩ := exists_laplaceBeltrami_chart (I := I) (M := M) p
  obtain ⟨χ, hχ⟩ := exists_isChartCutoff (E := E) hr
  -- uniform constants
  obtain ⟨c0, C0, hc0, hC0, hΓ⟩ := exists_gaussian_le (e := finBasis ℝ E) (G := chartG I p) hKc
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (contDiffOn_chartG i j).continuousOn.mono (hKU.trans hUt))
    fun y hy ↦ posDef_chartG (hUt (hKU hy))
  obtain ⟨cE, CE, hcE, hCE, hheat⟩ := exists_heat_error_le (e := finBasis ℝ E) (G := chartG I p)
    (b := b) hKc hKU (isCompact_closedBall _ _) (convex_closedBall _ _)
    (fun y hy ↦ posDef_chartG (hUt hy))
    (fun i j ↦ ⟨_, isOpen_extChartAt_target p, hUt, contDiffOn_chartG i j⟩) (hbc.mono hUt)
    hχ.contDiff hχ.compactSupport hr hχ.eq_one
  obtain ⟨R, m, L, hR0, hm0, hL0, hρR, hm, hρL⟩ := exists_chartRho_bounds hr hUt
  obtain ⟨A1, hA10, hmom⟩ := integral_norm_mul_le (E := E) hc0 hC0
  have hJ1 := gaussMass_nonneg (E := E) cE
  have hJ2 := gaussMass_nonneg (E := E) (2 * cE)
  set C1 : ℝ := R / m
  set C2 : ℝ := R * CE * gaussMass E cE
  set C3 : ℝ := R * CE ^ 2 * gaussMass E (2 * cE)
  set C4 : ℝ := (L + 2 * R / r) * A1
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  refine ⟨r, hr, C0 + C1 + C2 + C3 + C4, by linarith, fun y hy hyK C' hC' ↦ ?_⟩
  have hyy : (extChartAt I p).symm (extChartAt I p y) = y := (extChartAt I p).left_inv hy
  set ŷ := extChartAt I p y
  change ŷ ∈ K at hyK
  have hŷc : ‖ŷ - c‖ ≤ r := by rwa [← dist_eq_norm]
  have hball : Metric.closedBall ŷ (2 * r) ⊆ U :=
    Metric.closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  have hballt := hball.trans hUt
  have hρy : m ≤ chartRho I p ŷ := hm ŷ hyK
  have herr : ∀ s, 0 < s → s < 1 → ∀ x ∈ U, |chartErr I p ŷ χ s ((extChartAt I p).symm x)| ≤
      CE * s ^ (-(1 : ℝ) / 2) * s ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-cE * ‖x - ŷ‖ ^ 2 / s) := fun s hs hs1 x hx ↦
    abs_chartErr_le hχ hballt hlap (hUt hx) (hheat ŷ hyK s hs hs1.le x hx)
  have hC'0 : C0 ≤ C' ∧ C1 ≤ C' ∧ C2 ≤ C' ∧ C3 ≤ C' ∧ C4 ≤ C' :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hC'0, hC'1, hC'2, hC'3, hC'4⟩ := hC'0
  refine ⟨chartTest I p ŷ χ, chartTest' I p ŷ χ,
    { contMDiff := fun s _ _ ↦ contMDiff_chartTest hχ hballt s
      continuousOn := (continuousOn_chartTest hχ hballt).1
      continuousOn' := (continuousOn_chartTest hχ hballt).2
      hasDerivAt := fun s hs _ x ↦ hasDerivAt_chartTest hs x
      nonneg := fun s hs _ x ↦ chartTest_nonneg hχ hs x
      le := fun s hs _ x ↦ (chartTest_le hχ hc0 hC0 (hΓ ŷ hyK) hs x).trans
        (mul_le_mul_of_nonneg_right hC'0 (Real.rpow_nonneg hs.le _))
      integral_le := fun s hs _ ↦ (integral_chartTest_le hχ hUm hUt hball
        (posDef_chartG (hUt (hKU hyK))) hR0 hρR hm0 hρy hs).trans hC'1
      integral_error := fun s hs hs1 ↦ (integral_abs_chartErr_le hχ hUm hUt hball hR0 hρR hcE hCE
        hs (herr s hs hs1)).trans (mul_le_mul_of_nonneg_right hC'2 (Real.rpow_nonneg hs.le _))
      integral_error_sq := fun s hs hs1 ↦ (integral_sq_chartErr_le hχ hUm hUt hball hR0 hρR hcE
        hs (herr s hs hs1)).trans (mul_le_mul_of_nonneg_right hC'3 (Real.rpow_nonneg hs.le _))
      tendsto := fun f hf ↦ ?_
      integral_sq := fun s hs _ ↦ (abs_integral_sq_chartTest_le hχ hr hUt hyK hball hR0 hρR
        (hm0.trans_le hρy) hL0 hρL hA10 hmom (hΓ ŷ hyK) hs).trans
        (mul_le_mul_of_nonneg_right hC'4 (Real.sqrt_nonneg _)) }⟩
  have h := tendsto_chartTest hχ hr hUt hyK hball hR0 hρR hm0 hρy hmom (hΓ ŷ hyK) hf
  rwa [hyy] at h

variable (I M) in
theorem exists_isHeatTest : ∃ (C s₀ : ℝ) (g g' : M → ℝ → M → ℝ), IsHeatTest I C s₀ g g' := by
  choose r hr C hC h using exists_heatAt_chart (I := I) (M := M)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p : M ↦ (extChartAt I p).source ∩
      extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r p)) fun p _ ↦
    (isOpen_extChartAt_preimage' p Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr p)⟩
  set C' : ℝ := 1 + ∑ p ∈ t, C p
  have hC'0 : 0 < C' := by
    have := Finset.sum_nonneg (s := t) fun p _ ↦ (hC p).le
    linarith
  have hy : ∀ y : M, ∃ g g' : ℝ → M → ℝ, HeatAt I C' y g g' := fun y ↦ by
    obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ y))
    refine h p y hyp.1 (Metric.ball_subset_closedBall hyp.2) C' ?_
    have := Finset.single_le_sum (f := C) (fun p _ ↦ (hC p).le) hp
    linarith
  choose g g' hg using hy
  refine ⟨C', 1, g, g',
    { C_pos := hC'0
      s₀_pos := one_pos
      s₀_le := le_rfl
      contMDiff := fun y ↦ (hg y).contMDiff
      continuousOn := fun y ↦ (hg y).continuousOn
      continuousOn' := fun y ↦ (hg y).continuousOn'
      hasDerivAt := fun y ↦ (hg y).hasDerivAt
      nonneg := fun y ↦ (hg y).nonneg
      le := fun y ↦ (hg y).le
      integral_le := fun y ↦ (hg y).integral_le
      integral_error := fun y ↦ (hg y).integral_error
      integral_error_sq := fun y ↦ (hg y).integral_error_sq
      tendsto := fun y ↦ (hg y).tendsto
      integral_sq := fun η hη ↦ ?_ }⟩
  refine ⟨min 1 ((η / C') ^ 2), lt_min one_pos (by positivity), fun s hs hs1 y ↦ ?_⟩
  refine ((hg y).integral_sq s hs (hs1.trans_le (min_le_left _ _))).trans ?_
  have h1 : √s ≤ η / C' := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (hs1.trans_le (min_le_right _ _)).le
  refine (mul_le_mul_of_nonneg_left h1 hC'0.le).trans_eq ?_
  rw [mul_div_cancel₀ η hC'0.ne']

end BL
