/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Chart

/-!
# Finite propagation speed

Smooth approximation of Lipschitz functions with bounded gradient, and finite propagation speed of
`cos (t √Δ)` by the energy
method.

## Implementation notes

* The energy `∫ θ(ψ - at) (u_t² + |∇u|²)` is differentiated under the integral sign, with `|∇u|²`
  expanded in the finite sum. The sign of the derivative is a separate lemma,
  `integral_energyDeriv_nonpos`, stated for general functions `w = u_t`, `u`, `Δu`.
* The speed obtained in `exists_hasPropagation` is the gradient bound of `exists_smooth_approx`,
  not the optimal speed `1`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- Mollification of a Lipschitz function on a finite-dimensional space: smooth, with the same
Lipschitz constant, and uniformly close. -/
private theorem exists_contDiff_lipschitzWith_approx {K : NNReal} {g : E → ℝ}
    (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ LipschitzWith K G ∧ ∀ x, |G x - g x| ≤ K * ε := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let η : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hex : ∀ x, Integrable (fun t ↦ η.normed μ t * g (x - t)) μ := fun x ↦
    (η.continuous_normed.mul (hg.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport η.hasCompactSupport_normed.mul_right
  refine ⟨convolution (η.normed μ) g (ContinuousLinearMap.lsmul ℝ ℝ) μ, ?_, ?_, fun x ↦ ?_⟩
  · exact η.hasCompactSupport_normed.contDiff_convolution_left _ η.contDiff_normed
      hg.continuous.locallyIntegrable
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.dist_eq]
    rw [← integral_sub (hex x) (hex y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (η.integrable_normed.mul_const (K * dist x y))
      (ae_of_all _ fun t ↦ ?_)).trans_eq ?_
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (η.nonneg_normed t), ← dist_eq_norm]
      refine mul_le_mul_of_nonneg_left ?_ (η.nonneg_normed t)
      exact (hg.dist_le_mul _ _).trans_eq (by rw [dist_sub_right])
    · rw [integral_mul_const, η.integral_normed, one_mul]
  · rw [← Real.dist_eq]
    refine η.dist_normed_convolution_le hg.continuous.aestronglyMeasurable fun y hy ↦ ?_
    exact (hg.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le K.coe_nonneg)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The gradient of a finite sum. -/
private theorem mgradient_finsetSum {κ : Type*} (s : Finset κ) {f : κ → M → ℝ} {x : M}
    [FiniteDimensional ℝ E] (hf : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (f i) x) :
    mgradient I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mgradient I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (f i) x := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have e : (fun y ↦ ∑ i ∈ insert j s, f i y) = f j + fun y ↦ ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert hj
    have hsum : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ i ∈ s, f i y) x := by
      have := MDifferentiableAt.sum (t := s) (f := f) hs
      simpa only [Finset.sum_fn] using this
    rw [e, mgradient_add_apply (hf j (Finset.mem_insert_self _ _)) hsum, ih hs,
      Finset.sum_insert hj]

omit [MeasurableSpace M] [BorelSpace M] in
variable (I M) in
/-- Functions with Lipschitz constant 1 are uniformly approximated by smooth functions with a
uniform bound for the gradient. -/
theorem exists_smooth_approx [IsRiemannianManifold I M] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ, (∀ x y, |f x - f y| ≤ dist x y) → ∀ δ : ℝ, 0 < δ →
      ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, |ψ x - f x| ≤ δ) ∧ ∀ x, ‖mgradient I ψ x‖ ≤ C := by
  have hchart : ∀ p : M, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      Metric.closedBall (extChartAt I p p) (2 * r) ⊆ (extChartAt I p).target ∧
      (∀ x ∈ Metric.closedBall (extChartAt I p p) (2 * r),
        ∀ y ∈ Metric.closedBall (extChartAt I p p) (2 * r),
        dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) ≤ C * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall (extChartAt I p p) (2 * r), ∀ f : M → ℝ,
        MDifferentiableAt I 𝓘(ℝ) f ((extChartAt I p).symm x) →
        ‖mgradient I f ((extChartAt I p).symm x)‖ ≤
          C * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) x‖) := by
    intro p
    obtain ⟨r₁, C₁, hr₁, -, hsub, h1⟩ := exists_dist_chart (I := I) p
    obtain ⟨r₂, C₂, hr₂, hC₂, -, h2⟩ := exists_norm_mgradient_le_chart (I := I) p
    have hmin : 2 * (min r₁ r₂ / 2) = min r₁ r₂ := by ring
    have s1 := Metric.closedBall_subset_closedBall (x := extChartAt I p p) (min_le_left r₁ r₂)
    have s2 := Metric.closedBall_subset_closedBall (x := extChartAt I p p) (min_le_right r₁ r₂)
    refine ⟨min r₁ r₂ / 2, max C₁ C₂, half_pos (lt_min hr₁ hr₂),
      lt_max_of_lt_right hC₂, ?_, ?_, ?_⟩
    · rw [hmin]
      exact s1.trans hsub
    · rw [hmin]
      intro x hx y hy
      exact (h1 x (s1 hx) y (s1 hy)).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [hmin]
      intro x hx f hf
      exact (h2 x (s2 hx) f hf).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  choose r C hr hC htarget hdist hgrad using hchart
  set U : M → Set M := fun p ↦
    (extChartAt I p).source ∩ extChartAt I p ⁻¹' Metric.ball (extChartAt I p p) (r p)
  have hUo : ∀ p, IsOpen (U p) := fun p ↦
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      Metric.isOpen_ball
  have hpU : ∀ p, p ∈ U p := fun p ↦ ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun p _ ↦ Set.mem_iUnion.2 ⟨p, hpU p⟩)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_univ (X := M))
    (fun k : t ↦ U k) (fun k ↦ hUo k) (fun x hx ↦ by
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩)
  have hχs : ∀ k : t, ContMDiff I 𝓘(ℝ) ∞ (χ k) := fun k ↦ (χ k).contMDiff
  have hsum : ∀ x, ∑ k : t, χ k x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]
    exact χ.sum_eq_one (Set.mem_univ x)
  have hbound : ∀ k : t, ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖mgradient I (χ k) x‖ ≤ D := by
    intro k
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_norm_mgradient (I := I) ((hχs k).of_le (by simp))).continuousOn
    refine ⟨max D 0, le_max_right _ _, fun x ↦ le_trans ?_ (le_max_left _ _)⟩
    simpa only [norm_norm] using hD x (Set.mem_univ x)
  choose D hD0 hD using hbound
  set C₀ : ℝ := ∑ k : t, C k
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ (hC k).le
  have hCle : ∀ k : t, C k ≤ C₀ := fun k ↦
    Finset.single_le_sum (f := fun k : t ↦ C k) (fun k _ ↦ (hC k).le) (Finset.mem_univ k)
  set D₀ : ℝ := ∑ k : t, D k
  have hD₀0 : 0 ≤ D₀ := Finset.sum_nonneg fun k _ ↦ hD0 k
  refine ⟨C₀ * C₀ + D₀ * C₀ + 1, by positivity, fun f hf δ hδ ↦ ?_⟩
  set ε : ℝ := min 1 (δ / (C₀ + 1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hCε : C₀ * ε ≤ δ := by
    have h1 : ε * (C₀ + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have hCε' : C₀ * ε ≤ C₀ := mul_le_of_le_one_right hC₀0 (min_le_left _ _)
  have hF : ∀ k : t, ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ LipschitzWith C₀.toNNReal G ∧
      ∀ x ∈ U k, |G (extChartAt I (k : M) x) - f x| ≤ C₀ * ε := by
    intro k
    have hlip : LipschitzOnWith C₀.toNNReal (f ∘ (extChartAt I (k : M)).symm)
        (Metric.closedBall (extChartAt I (k : M) k) (2 * r k)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.coe_toNNReal _ hC₀0, dist_eq_norm x y, Real.dist_eq]
      exact (hf _ _).trans ((hdist k x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hCle k) (norm_nonneg _)))
    obtain ⟨g, hg, hgf⟩ := hlip.extend_real
    obtain ⟨G, hG, hGl, hGg⟩ := exists_contDiff_lipschitzWith_approx hg hε
    refine ⟨G, hG, hGl, fun x hx ↦ ?_⟩
    have hmem : extChartAt I (k : M) x ∈
        Metric.closedBall (extChartAt I (k : M) k) (2 * r k) :=
      Metric.mem_closedBall.2 ((Metric.mem_ball.1 hx.2).le.trans (by linarith [hr k]))
    have e : f x = g (extChartAt I (k : M) x) := by
      rw [← hgf hmem, Function.comp_apply, (extChartAt I (k : M)).left_inv hx.1]
    rw [e]
    simpa only [Real.coe_toNNReal _ hC₀0] using hGg (extChartAt I (k : M) x)
  choose G hG hGl hGf using hF
  set g : t → M → ℝ := fun k x ↦ G k (extChartAt I (k : M) x) with hgdef
  have hsupp : ∀ (k : t) x, x ∈ tsupport (χ k) → x ∈ U k := fun k x hx ↦ hχ k hx
  have hgs : ∀ (k : t) x, x ∈ tsupport (χ k) → ContMDiffAt I 𝓘(ℝ) ∞ (g k) x := by
    intro k x hx
    have hx' : x ∈ (chartAt H (k : M)).source := by
      simpa only [extChartAt_source] using (hsupp k x hx).1
    exact (hG k).contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx')
  have hprod : ∀ k : t, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ χ k x * g k x) := by
    intro k x
    by_cases hx : x ∈ tsupport (χ k)
    · exact (hχs k x).mul (hgs k x hx)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  set ψ : M → ℝ := fun x ↦ ∑ k : t, χ k x * g k x with hψdef
  refine ⟨ψ, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact contMDiff_finsetSum fun k _ ↦ hprod k
  · have e : ψ x - f x = ∑ k : t, χ k x * (g k x - f x) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hψdef]
    rw [e]
    calc |∑ k : t, χ k x * (g k x - f x)| ≤ ∑ k : t, χ k x * (C₀ * ε) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (χ.nonneg k x)]
          by_cases hx : x ∈ tsupport (χ k)
          · exact mul_le_mul_of_nonneg_left (hGf k x (hsupp k x hx)) (χ.nonneg k x)
          · simp [image_eq_zero_of_notMem_tsupport hx]
      _ ≤ δ := by rw [← Finset.sum_mul, hsum, one_mul]; exact hCε
  · have hχd : ∀ k : t, MDifferentiableAt I 𝓘(ℝ) (χ k) x := fun k ↦
      (hχs k x).mdifferentiableAt (by simp)
    have hzero : ∑ k : t, mgradient I (χ k) x = 0 := by
      rw [← mgradient_finsetSum _ fun k _ ↦ hχd k]
      simp only [hsum, mgradient_const, Pi.zero_apply]
    have hterm : ∀ k : t, mgradient I (fun y ↦ χ k y * g k y) x =
        χ k x • mgradient I (g k) x + (g k x - f x) • mgradient I (χ k) x +
          f x • mgradient I (χ k) x := by
      intro k
      rw [add_assoc, ← add_smul, sub_add_cancel]
      by_cases hx : x ∈ tsupport (χ k)
      · exact mgradient_mul_apply (hχd k) ((hgs k x hx).mdifferentiableAt (by simp))
      · have h0 : (fun y ↦ χ k y * g k y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
          simp [hy]
        have h1 : mgradient I (fun y ↦ χ k y * g k y) x = 0 := by
          rw [mgradient_def, h0.mvfderiv_eq, mvfderiv_const, LinearIsometryEquiv.map_zero]
        rw [h1, mgradient_eq_zero_of_notMem_tsupport hx,
          image_eq_zero_of_notMem_tsupport hx, zero_smul, smul_zero, add_zero]
    have e : mgradient I ψ x = ∑ k : t, (χ k x • mgradient I (g k) x +
        (g k x - f x) • mgradient I (χ k) x) := by
      rw [hψdef, mgradient_finsetSum _ fun k _ ↦ (hprod k x).mdifferentiableAt (by simp),
        Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.smul_sum,
        hzero, smul_zero, add_zero]
    rw [e]
    have hb : ∀ k : t, ‖χ k x • mgradient I (g k) x + (g k x - f x) • mgradient I (χ k) x‖ ≤
        χ k x * (C₀ * C₀) + D k * C₀ := by
      intro k
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (χ.nonneg k x)]
        by_cases hx : x ∈ tsupport (χ k)
        swap
        · simp [image_eq_zero_of_notMem_tsupport hx]
        refine mul_le_mul_of_nonneg_left ?_ (χ.nonneg k x)
        have hxU := hsupp k x hx
        set z := extChartAt I (k : M) x
        have hzb : z ∈ Metric.ball (extChartAt I (k : M) k) (r k) := hxU.2
        have hzc : z ∈ Metric.closedBall (extChartAt I (k : M) k) (2 * r k) :=
          Metric.mem_closedBall.2 ((Metric.mem_ball.1 hzb).le.trans (by linarith [hr k]))
        have hzx : (extChartAt I (k : M)).symm z = x := (extChartAt I (k : M)).left_inv hxU.1
        have hd : MDifferentiableAt I 𝓘(ℝ) (g k) ((extChartAt I (k : M)).symm z) := by
          rw [hzx]
          exact (hgs k x hx).mdifferentiableAt (by simp)
        have h1 := hgrad k z hzc (g k) hd
        rw [hzx] at h1
        have h2 : g k ∘ (extChartAt I (k : M)).symm =ᶠ[𝓝 z] G k := by
          have hzt : (extChartAt I (k : M)).target ∈ 𝓝 z :=
            (isOpen_extChartAt_target (k : M)).mem_nhds (htarget k hzc)
          filter_upwards [hzt] with y hy
          simp only [hgdef, Function.comp_apply, (extChartAt I (k : M)).right_inv hy]
        rw [h2.fderiv_eq] at h1
        have h3 : ‖fderiv ℝ (G k) z‖ ≤ C₀ :=
          (norm_fderiv_le_of_lipschitz ℝ (hGl k)).trans_eq (Real.coe_toNNReal _ hC₀0)
        exact h1.trans (mul_le_mul (hCle k) h3 (norm_nonneg _) hC₀0)
      · rw [norm_smul, Real.norm_eq_abs]
        by_cases hx : x ∈ tsupport (χ k)
        · rw [mul_comm (D k)]
          exact mul_le_mul ((hGf k x (hsupp k x hx)).trans hCε') (hD k x) (norm_nonneg _) hC₀0
        · rw [mgradient_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
          exact mul_nonneg (hD0 k) hC₀0
    calc _ ≤ ∑ k : t, (χ k x * (C₀ * C₀) + D k * C₀) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hb k)
      _ = C₀ * C₀ + D₀ * C₀ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, ← Finset.sum_mul]
      _ ≤ C₀ * C₀ + D₀ * C₀ + 1 := by linarith

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The Laplacian of a finite linear combination of `C²` functions. -/
private theorem laplaceBeltrami_finsetSum {κ : Type*} (s : Finset κ) (c : κ → ℝ) {f : κ → M → ℝ}
    (hf : ∀ i, ContMDiff I 𝓘(ℝ) 2 (f i)) (x : M) :
    laplaceBeltrami I (fun y ↦ ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * laplaceBeltrami I (f i) x := by
  classical
  have hc : ∀ i, ContMDiff I 𝓘(ℝ) 2 (c i • f i) := fun i ↦
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c i)).smul (hf i)
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have h0 := laplaceBeltrami_smul I (0 : ℝ)
      (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (M := M) (n := 2) (c := (0 : ℝ))) x
    rw [zero_smul, zero_mul] at h0
    simp only [Finset.sum_empty]
    exact h0
  | insert j s hj ih =>
    have hs : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ∑ i ∈ s, c i * f i y) :=
      contMDiff_finsetSum fun i _ ↦ hc i
    have e : (fun y ↦ ∑ i ∈ insert j s, c i * f i y) =
        c j • f j + fun y ↦ ∑ i ∈ s, c i * f i y :=
      funext fun y ↦ Finset.sum_insert hj
    rw [e, laplaceBeltrami_add I (hc j) hs x, laplaceBeltrami_smul I (c j) (hf j) x, ih x,
      Finset.sum_insert hj]

/-- Differentiation under the integral sign for jointly continuous integrands on a compact
space. -/
private theorem hasDerivAt_integral_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F F' : ℝ → X → ℝ} (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F')) (h : ∀ t x, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (t₀ : ℝ) : HasDerivAt (fun t ↦ ∫ x, F t x ∂μ) (∫ x, F' t₀ x ∂μ) t₀ := by
  have hc : ∀ t, Continuous (F t) := fun t ↦ hF.comp (Continuous.prodMk_right t)
  have hc' : ∀ t, Continuous (F' t) := fun t ↦ hF'.comp (Continuous.prodMk_right t)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t₀ 1).prod (isCompact_univ (X := X))
    ).exists_bound_of_continuousOn hF'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Metric.closedBall_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t ↦
      (hc t).aestronglyMeasurable_of_compactSpace)
    ((hc t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc' t₀).aestronglyMeasurable_of_compactSpace
    (ae_of_all _ fun x t ht ↦ hB (t, x) ⟨ht, Set.mem_univ x⟩)
    (integrable_const B) (ae_of_all _ fun x t _ ↦ h t x)).2

/-- The sign of the derivative of the energy: Green's formula and `|⟨∇ψ, ∇u⟩| ≤ a |∇u|`. -/
private theorem integral_energyDeriv_nonpos {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ}
    (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ)
    {w u L : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hΔu : ∀ x, laplaceBeltrami I u x = L x) (β : ℝ) :
    ∫ x, (deriv θ (ψ x - β) * (-a) * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) +
      θ (ψ x - β) * (2 * w x * L x + 2 * inner ℝ (mgradient I w x) (mgradient I u x)))
      ∂riemannianVolume I M ≤ 0 := by
  let μ := riemannianVolume I M
  set χ : M → ℝ := fun x ↦ θ (ψ x - β)
  set χ' : M → ℝ := fun x ↦ deriv θ (ψ x - β)
  set P : M → ℝ := fun x ↦ inner ℝ (mgradient I w x) (mgradient I u x) with hPdef
  set R : M → ℝ := fun x ↦ inner ℝ (mgradient I ψ x) (mgradient I u x) with hRdef
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ :=
    (hθ.comp (contDiff_id.sub contDiff_const)).contMDiff.comp hψ
  have hχ1 : ContMDiff I 𝓘(ℝ) 1 χ := hχs.of_le (by simp)
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le one_le_two
  have hψ1 : ContMDiff I 𝓘(ℝ) 1 ψ := hψ.of_le (by simp)
  have hgχ : ∀ x, mgradient I χ x = χ' x • mgradient I ψ x := fun x ↦
    mgradient_comp_hasDerivAt (g := fun y ↦ θ (y - β)) (f := ψ)
      (((hθ.differentiable (by simp)) (ψ x - β)).hasDerivAt.comp_sub_const (ψ x) β)
      ((hψ x).mdifferentiableAt (by simp))
  have hgreen := integral_mul_laplaceBeltrami (I := I) (f := χ * w) (g := u)
    (hχ1.mul hw) (HasCompactSupport.of_compactSpace _) hu
  have hprod : ∀ x, inner ℝ (mgradient I (χ * w) x) (mgradient I u x) =
      χ x * P x + w x * χ' x * R x := by
    intro x
    rw [mgradient_mul_apply ((hχ1 x).mdifferentiableAt one_ne_zero)
      ((hw x).mdifferentiableAt one_ne_zero), hgχ, inner_add_left]
    simp only [real_inner_smul_left, hPdef, hRdef, mul_assoc]
  simp only [hprod, hΔu, Pi.mul_apply] at hgreen
  have hχc : Continuous χ := hχs.continuous
  have hχ'c : Continuous χ' :=
    (hθ.continuous_deriv (WithTop.coe_le_coe.2 le_top)).comp
      (hψ.continuous.sub continuous_const)
  have hwc : Continuous w := hw.continuous
  have hLc : Continuous L := by
    rw [← funext hΔu]
    exact continuous_laplaceBeltrami hu
  have hQc : Continuous fun x ↦ ‖mgradient I u x‖ ^ 2 := continuous_norm_sq_mgradient hu1
  have hPc : Continuous P := continuous_inner_mgradient hw hu1
  have hRc : Continuous R := continuous_inner_mgradient hψ1 hu1
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun x ↦ χ x * w x * L x) μ := hint _ ((hχc.mul hwc).mul hLc)
  have i2 : Integrable (fun x ↦ χ x * P x + w x * χ' x * R x) μ :=
    hint _ ((hχc.mul hPc).add ((hwc.mul hχ'c).mul hRc))
  set N : M → ℝ := fun x ↦
    -(χ' x * (a * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) + 2 * w x * R x)) with hNdef
  have iN : Integrable N μ := hint _ (hχ'c.mul
    ((continuous_const.mul ((hwc.pow 2).add hQc)).add ((continuous_const.mul hwc).mul hRc))).neg
  have hsplit : ∀ x, χ' x * (-a) * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) +
      χ x * (2 * w x * L x + 2 * P x) = N x + (2 * (χ x * w x * L x) +
      2 * (χ x * P x + w x * χ' x * R x)) := by
    intro x
    simp only [hNdef]
    ring
  have hzero : ∫ x, (2 * (χ x * w x * L x) + 2 * (χ x * P x + w x * χ' x * R x)) ∂μ = 0 := by
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
      integral_const_mul, hgreen]
    ring
  have i3 : Integrable (fun x ↦ 2 * (χ x * w x * L x) +
      2 * (χ x * P x + w x * χ' x * R x)) μ := (i1.const_mul 2).add (i2.const_mul 2)
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add iN i3, hzero, add_zero]
  refine integral_nonpos fun x ↦ ?_
  have hχ'0 : 0 ≤ χ' x := hθm.deriv_nonneg
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha x)
  have hR : |R x| ≤ a * ‖mgradient I u x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
  have hkey : 0 ≤ a * (w x ^ 2 + ‖mgradient I u x‖ ^ 2) + 2 * w x * R x := by
    have h3 : |w x * R x| ≤ |w x| * (a * ‖mgradient I u x‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
    have h4 := mul_nonneg ha0 (sq_nonneg (|w x| - ‖mgradient I u x‖))
    have h5 := neg_abs_le (w x * R x)
    rw [sub_sq, sq_abs] at h4
    linarith
  exact neg_nonpos.2 (mul_nonneg hχ'0 hkey)

variable {S : SpectralSystem M (riemannianVolume I M)}

/-- The energy estimate for the finite sums `u = ∑ c_i (sin (t λ_i) / λ_i) φ_i`. -/
theorem SpectralSystem.IsLaplace.energy_le (h : S.IsLaplace I) {ψ : M →
    ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {a : ℝ}
    (ha : ∀ x, ‖mgradient I ψ x‖ ≤ a) {θ : ℝ →
      ℝ} (hθ : ContDiff ℝ ∞ θ) (hθm : Monotone θ) (hθ0 : ∀ x, 0 ≤ θ x)
    (F : Finset S.ι) (c : S.ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, θ (ψ x - a * t) * (∑ i ∈ F,
      c i * Real.cos (t * S.lam i) * S.φ i x) ^ 2 ∂riemannianVolume I M ≤
      ∫ x, θ (ψ x) * (∑ i ∈ F, c i * S.φ i x) ^ 2 ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  have h1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 (S.φ i) := fun i ↦ (h.contMDiff i).of_le (by simp)
  have h2 : ∀ i, ContMDiff I 𝓘(ℝ) 2 (S.φ i) := fun i ↦
    (h.contMDiff i).of_le (WithTop.coe_le_coe.2 le_top)
  -- the primitives of `cos (t λ_i)`
  set σ : S.ι → ℝ → ℝ := fun i s ↦
    if S.lam i = 0 then s else Real.sin (s * S.lam i) / S.lam i with hσdef
  have hσ : ∀ i s, HasDerivAt (σ i) (Real.cos (s * S.lam i)) s := by
    intro i s
    by_cases hl : S.lam i = 0
    · simp only [hσdef, hl, mul_zero, Real.cos_zero]
      exact hasDerivAt_id' s
    · simp only [hσdef, ite_eq_right hl]
      have := (((hasDerivAt_id' s).mul_const (S.lam i)).sin).div_const (S.lam i)
      rwa [one_mul, mul_div_cancel_right₀ _ hl] at this
  have hσ0 : ∀ i, σ i 0 = 0 := fun i ↦ by simp [hσdef]
  have hcos : ∀ i s, HasDerivAt (fun τ ↦ Real.cos (τ * S.lam i))
      (-S.lam i ^ 2 * σ i s) s := by
    intro i s
    have := ((hasDerivAt_id' s).mul_const (S.lam i)).cos
    refine this.congr_deriv ?_
    by_cases hl : S.lam i = 0
    · simp [hl]
    · simp only [hσdef, ite_eq_right hl]
      field_simp
  have hσc : ∀ i, Continuous (σ i) := fun i ↦
    continuous_iff_continuousAt.2 fun s ↦ (hσ i s).continuousAt
  -- `w = ∂_t u`, `L = Δ u`, `Q = |∇u|²`, `P = ⟨∇u_t, ∇u⟩`
  set w : ℝ → M → ℝ := fun s x ↦ ∑ i ∈ F, c i * Real.cos (s * S.lam i) * S.φ i x with hwdef
  set L : ℝ → M → ℝ := fun s x ↦ ∑ i ∈ F, (c i * σ i s) * (-S.lam i ^ 2) * S.φ i x
  set V : ℝ → (x : M) → TangentSpace I x := fun s x ↦
    ∑ i ∈ F, (c i * σ i s) • mgradient I (S.φ i) x with hVdef
  set W : ℝ → (x : M) → TangentSpace I x := fun s x ↦
    ∑ i ∈ F, (c i * Real.cos (s * S.lam i)) • mgradient I (S.φ i) x with hWdef
  set Q : ℝ → M → ℝ := fun s x ↦ ‖V s x‖ ^ 2 with hQdef
  set P : ℝ → M → ℝ := fun s x ↦ inner ℝ (W s x) (V s x) with hPdef
  have hQeq : ∀ s x, Q s x = ∑ i ∈ F, ∑ j ∈ F, (c i * σ i s) * (c j * σ j s) *
      inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := by
    intro s x
    simp only [hQdef, hVdef, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
      fun j _ ↦ by rw [real_inner_comm]; ring)
  have hPeq : ∀ s x, P s x = ∑ i ∈ F, ∑ j ∈ F,
      (c i * Real.cos (s * S.lam i)) * (c j * σ j s) *
      inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := by
    intro s x
    simp only [hPdef, hWdef, hVdef, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hQd : ∀ s x, HasDerivAt (fun τ ↦ Q τ x) (2 * P s x) s := by
    intro s x
    have hd := HasDerivAt.fun_sum (u := F) fun i _ ↦ HasDerivAt.fun_sum (u := F) fun j _ ↦
      (((hσ i s).const_mul (c i)).mul ((hσ j s).const_mul (c j))).mul_const
        (inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x))
    have e : (fun τ ↦ Q τ x) = fun τ ↦ ∑ i ∈ F, ∑ j ∈ F, (c i * σ i τ) * (c j * σ j τ) *
        inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := funext fun τ ↦ hQeq τ x
    rw [e]
    refine hd.congr_deriv ?_
    have e2 : P s x = ∑ i ∈ F, ∑ j ∈ F, (c i * σ i s) * (c j * Real.cos (s * S.lam j)) *
        inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := by
      rw [hPeq, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm]; ring
    rw [two_mul]
    conv_rhs => arg 1; rw [hPeq]
    rw [e2]
    simp only [← Finset.sum_add_distrib, add_mul]
  have hwd : ∀ s x, HasDerivAt (fun τ ↦ w τ x) (L s x) s := fun s x ↦
    (HasDerivAt.fun_sum fun i _ ↦ ((hcos i s).const_mul (c i)).mul_const (S.φ i x)).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  -- continuity
  have hθd : ∀ y, HasDerivAt θ (deriv θ y) y := fun y ↦
    (hθ.differentiable (by simp) y).hasDerivAt
  have hθ' : Continuous (deriv θ) := hθ.continuous_deriv (WithTop.coe_le_coe.2 le_top)
  have hθc : Continuous θ := hθ.continuous
  have hψc : Continuous ψ := hψ.continuous
  have hcφ : ∀ i, Continuous (S.φ i) := S.continuous_φ
  have hg : ∀ i j, Continuous fun x ↦
      inner ℝ (mgradient I (S.φ i) x) (mgradient I (S.φ j) x) := fun i j ↦
    continuous_inner_mgradient (h1 i) (h1 j)
  have hcosc : ∀ i, Continuous fun p : ℝ × M ↦ c i * Real.cos (p.1 * S.lam i) := fun i ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_fst.mul continuous_const))
  have hσc' : ∀ i, Continuous fun p : ℝ × M ↦ c i * σ i p.1 := fun i ↦
    continuous_const.mul ((hσc i).comp continuous_fst)
  have hφc : ∀ i, Continuous fun p : ℝ × M ↦ S.φ i p.2 := fun i ↦ (hcφ i).comp continuous_snd
  have hwc : Continuous fun p : ℝ × M ↦ w p.1 p.2 :=
    continuous_finsetSum F fun i _ ↦ (hcosc i).mul (hφc i)
  have hLc : Continuous fun p : ℝ × M ↦ L p.1 p.2 :=
    continuous_finsetSum F fun i _ ↦ ((hσc' i).mul continuous_const).mul (hφc i)
  have hQc : Continuous fun p : ℝ × M ↦ Q p.1 p.2 := by
    simp only [hQeq]
    exact continuous_finsetSum F fun i _ ↦ continuous_finsetSum F fun j _ ↦
      ((hσc' i).mul (hσc' j)).mul ((hg i j).comp continuous_snd)
  have hPc : Continuous fun p : ℝ × M ↦ P p.1 p.2 := by
    simp only [hPeq]
    exact continuous_finsetSum F fun i _ ↦ continuous_finsetSum F fun j _ ↦
      ((hcosc i).mul (hσc' j)).mul ((hg i j).comp continuous_snd)
  have hsc : ∀ G : ℝ → M → ℝ, (Continuous fun p : ℝ × M ↦ G p.1 p.2) → ∀ s, Continuous (G s) :=
    fun G hG s ↦ hG.comp (Continuous.prodMk_right s)
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f μ := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the energy and its derivative
  set 𝓔 : ℝ → ℝ := fun s ↦ ∫ x, θ (ψ x - a * s) * (w s x ^ 2 + Q s x) ∂μ with h𝓔
  set D : ℝ → M → ℝ := fun s x ↦ deriv θ (ψ x - a * s) * (-a) * (w s x ^ 2 + Q s x) +
    θ (ψ x - a * s) * (2 * w s x * L s x + 2 * P s x) with hDdef
  have h𝓔d : ∀ s, HasDerivAt 𝓔 (∫ x, D s x ∂μ) s := by
    refine fun s ↦ hasDerivAt_integral_of_compact μ ?_ ?_ (fun s x ↦ ?_) s
    · exact (hθc.comp ((hψc.comp continuous_snd).sub
        (continuous_const.mul continuous_fst))).mul ((hwc.pow 2).add hQc)
    · have harg : Continuous fun p : ℝ × M ↦ ψ p.2 - a * p.1 :=
        (hψc.comp continuous_snd).sub (continuous_const.mul continuous_fst)
      exact (((hθ'.comp harg).mul continuous_const).mul ((hwc.pow 2).add hQc)).add
        ((hθc.comp harg).mul (((continuous_const.mul hwc).mul hLc).add
          (continuous_const.mul hPc)))
    · have harg : HasDerivAt (fun τ ↦ ψ x - a * τ) (-a) s := by
        simpa using ((hasDerivAt_id' s).const_mul a).const_sub (ψ x)
      have hθa := (hθd (ψ x - a * s)).comp s harg
      have hw2 := ((hwd s x).fun_pow 2).add (hQd s x)
      refine (hθa.mul hw2).congr_deriv ?_
      simp only [hDdef, Function.comp_apply, Pi.add_apply, Nat.cast_ofNat, pow_one,
        Nat.add_one_sub_one]
  have hD : ∀ s, ∫ x, D s x ∂μ ≤ 0 := by
    intro s
    set u : M → ℝ := fun x ↦ ∑ i ∈ F, (c i * σ i s) * S.φ i x with hudef
    have hws : ContMDiff I 𝓘(ℝ) 1 (w s) :=
      contMDiff_finsetSum fun i _ ↦
        (contMDiff_const (c := c i * Real.cos (s * S.lam i))).mul (h1 i)
    have hus : ContMDiff I 𝓘(ℝ) 2 u :=
      contMDiff_finsetSum fun i _ ↦ (contMDiff_const (c := c i * σ i s)).mul (h2 i)
    have hΔu : ∀ x, laplaceBeltrami I u x = L s x := by
      intro x
      rw [hudef, laplaceBeltrami_finsetSum F _ h2 x]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [h.laplaceBeltrami_eq]; ring
    have hgrad : ∀ (b : S.ι → ℝ) x, mgradient I (fun y ↦ ∑ i ∈ F, b i * S.φ i y) x =
        ∑ i ∈ F, b i • mgradient I (S.φ i) x := by
      intro b x
      rw [mgradient_finsetSum (f := fun i y ↦ b i * S.φ i y) F fun i _ ↦
        ((contMDiff_const (c := b i)).mul (h1 i) x).mdifferentiableAt one_ne_zero]
      exact Finset.sum_congr rfl fun i _ ↦
        congrFun (mgradient_smul (I := I) (f := S.φ i) (b i)) x
    have eV : ∀ x, mgradient I u x = V s x := hgrad _
    have eW : ∀ x, mgradient I (w s) x = W s x := hgrad _
    have key := integral_energyDeriv_nonpos hψ ha hθ hθm hws hus hΔu (a * s)
    simp only [eV, eW] at key
    exact key
  have hanti : Antitone 𝓔 :=
    antitone_of_hasDerivAt_nonpos h𝓔d fun s ↦ hD s
  have hmono := hanti ht
  have hQ0 : ∀ x, Q 0 x = 0 := fun x ↦ by simp [hQdef, hVdef, hσ0]
  have hw0 : ∀ x, w 0 x = ∑ i ∈ F, c i * S.φ i x := fun x ↦ by simp [hwdef]
  have h0 : 𝓔 0 = ∫ x, θ (ψ x) * (∑ i ∈ F, c i * S.φ i x) ^ 2 ∂μ := by
    simp only [h𝓔, hQ0, hw0, mul_zero, sub_zero, add_zero]
  refine le_trans ?_ (hmono.trans_eq h0)
  have hwt := hsc w hwc t
  have hQt := hsc Q hQc t
  have hθt : Continuous fun x ↦ θ (ψ x - a * t) := hθc.comp (hψc.sub continuous_const)
  refine integral_mono (hint _ (hθt.mul (hwt.pow 2)))
    (hint _ (hθt.mul ((hwt.pow 2).add hQt))) fun x ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hθ0 _)

theorem SpectralSystem.IsLaplace.exists_hasPropagation [IsRiemannianManifold I M]
    (h : S.IsLaplace I) : ∃ c : ℝ, 0 < c ∧
    S.HasPropagation c := by
  obtain ⟨C, hC, happ⟩ := exists_smooth_approx I M
  refine ⟨C, hC, fun f v hf hv t r htr hsep ↦ ?_⟩
  -- the cosine is even
  obtain ⟨s, hs, hsr, hcos⟩ : ∃ s : ℝ, 0 ≤ s ∧ C * s < r ∧
      ∀ i, Real.cos (t * S.lam i) = Real.cos (s * S.lam i) := by
    refine ⟨|t|, abs_nonneg t, htr, fun i ↦ ?_⟩
    rcases abs_choice t with e | e
    · rw [e]
    · rw [e, neg_mul, Real.cos_neg]
  simp only [hcos]
  let μ := riemannianVolume I M
  rcases Set.eq_empty_or_nonempty {x | f x ≠ 0} with hA | hA
  · have hf0 : ∀ x, f x = 0 := fun x ↦ by
      by_contra hx
      exact Set.notMem_empty x (hA ▸ hx)
    simp [SpectralSystem.coef, hf0]
  set A : Set M := {x | f x ≠ 0}
  set δ : ℝ := (r - C * s) / 4 with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    linarith
  obtain ⟨ψ₀, hψ₀, happrox, hgrad⟩ := happ (fun x ↦ Metric.infDist x A) (fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt A).dist_le_mul x y) δ hδ
  set ψ : M → ℝ := fun x ↦ ψ₀ x - δ with hψdef
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := hψ₀.sub contMDiff_const
  have hψa : ∀ x, ‖mgradient I ψ x‖ ≤ C := fun x ↦ by
    rw [hψdef, mgradient_sub_const]
    exact hgrad x
  set θ : ℝ → ℝ := fun y ↦ Real.smoothTransition (y / δ)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have hθm : Monotone θ := fun a b hab ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hδ.le)
  have hθ0 : ∀ y, 0 ≤ θ y := fun y ↦ Real.smoothTransition.nonneg _
  have hθ1 : ∀ y, θ y ≤ 1 := fun y ↦ Real.smoothTransition.le_one _
  have hθf : ∀ x, f x ≠ 0 → θ (ψ x) = 0 := by
    intro x hx
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hδ.le)
    have := (abs_le.1 (happrox x)).2
    rw [Metric.infDist_zero_of_mem (show x ∈ A from hx)] at this
    simp only [hψdef]
    linarith
  have hθv : ∀ x, v x ≠ 0 → θ (ψ x - C * s) = 1 := by
    intro x hx
    refine Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ?_)
    have h1 := (abs_le.1 (happrox x)).1
    have h2 : r ≤ Metric.infDist x A := (Metric.le_infDist hA).2 fun y hy ↦ by
      rw [dist_comm]
      exact hsep y x hy hx
    simp only [hψdef]
    rw [hδdef] at h1 ⊢
    linarith
  -- the partial sums
  set a : S.ι → ℝ := fun i ↦ S.coef f i with hadef
  set b : S.ι → ℝ := fun i ↦ S.coef v i with hbdef
  set Sf : Finset S.ι → M → ℝ := fun F x ↦ ∑ i ∈ F, a i * S.φ i x with hSf
  set w : Finset S.ι → M → ℝ := fun F x ↦
    ∑ i ∈ F, a i * Real.cos (s * S.lam i) * S.φ i x with hwdef
  have hint : ∀ g : M → ℝ, Continuous g → Integrable g μ := fun g hg ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφL : ∀ i, MemLp (S.φ i) 2 μ := fun i ↦
    (S.continuous_φ i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcφ : ∀ i, Continuous (S.φ i) := S.continuous_φ
  have hSfc : ∀ F, Continuous (Sf F) := fun F ↦ by simp only [hSf]; fun_prop
  have hwc : ∀ F, Continuous (w F) := fun F ↦ by simp only [hwdef]; fun_prop
  have hpair : ∀ (g : M → ℝ), MemLp g 2 μ → ∀ (F : Finset S.ι) (d : S.ι → ℝ),
      ∫ x, (∑ i ∈ F, d i * S.φ i x) * g x ∂μ = ∑ i ∈ F, d i * S.coef g i := by
    intro g hg F d
    have hi : ∀ i, Integrable (fun x ↦ d i * (g x * S.φ i x)) μ := fun i ↦
      (hg.integrable_mul (hφL i)).const_mul (d i)
    have e : ∀ x, (∑ i ∈ F, d i * S.φ i x) * g x = ∑ i ∈ F, d i * (g x * S.φ i x) := by
      intro x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum F fun i _ ↦ hi i]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, SpectralSystem.coef]
  have hSfL : ∀ F, MemLp (Sf F) 2 μ := fun F ↦
    (hSfc F).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrem : ∀ F, ∫ x, (Sf F x - f x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) - ∑ i ∈ F, a i ^ 2 := by
    intro F
    have hself : ∫ x, Sf F x * Sf F x ∂μ = ∑ i ∈ F, a i ^ 2 := by
      rw [hpair _ (hSfL F) F a]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hco : S.coef (Sf F) i = a i := by
        have e : ∫ x, (∑ j ∈ F, a j * S.φ j x) * S.φ i x ∂μ =
            ∑ j ∈ F, a j * S.coef (S.φ j) i := by
          have e' : ∀ x, (∑ j ∈ F, a j * S.φ j x) * S.φ i x =
              ∑ j ∈ F, a j * (S.φ j x * S.φ i x) := fun x ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hi' : ∀ j, Integrable (fun x ↦ a j * (S.φ j x * S.φ i x)) μ := fun j ↦
            ((hφL j).integrable_mul (hφL i)).const_mul (a j)
          rw [integral_congr_ae (ae_of_all _ e'), integral_finsetSum F fun j _ ↦ hi' j]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, SpectralSystem.coef]
        rw [SpectralSystem.coef]
        refine e.trans ?_
        simp only [SpectralSystem.coef, S.integral_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', ite_eq_left hi]
      rw [hco, sq]
    have hcross : ∫ x, Sf F x * f x ∂μ = ∑ i ∈ F, a i ^ 2 := by
      rw [hpair f hf F a]
      exact Finset.sum_congr rfl fun i _ ↦ (sq (a i)).symm
    have i1 : Integrable (fun x ↦ Sf F x * Sf F x) μ := (hSfL F).integrable_mul (hSfL F)
    have i2 : Integrable (fun x ↦ Sf F x * f x) μ := (hSfL F).integrable_mul hf
    have i3 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
    have e : ∀ x, (Sf F x - f x) ^ 2 = Sf F x * Sf F x - 2 * (Sf F x * f x) + f x ^ 2 :=
      fun x ↦ by ring
    have i4 : Integrable (fun x ↦ Sf F x * Sf F x - 2 * (Sf F x * f x)) μ :=
      i1.sub (i2.const_mul 2)
    rw [integral_congr_ae (ae_of_all _ e), integral_add i4 i3,
      integral_sub i1 (i2.const_mul 2), integral_const_mul, hself, hcross]
    ring
  set e : Finset S.ι → ℝ := fun F ↦ ∫ x, θ (ψ x - C * s) * w F x ^ 2 ∂μ
  have hθt : Continuous fun x ↦ θ (ψ x - C * s) :=
    hθ.continuous.comp (hψ.continuous.sub continuous_const)
  have he0 : ∀ F, 0 ≤ e F := fun F ↦ integral_nonneg fun x ↦ mul_nonneg (hθ0 _) (sq_nonneg _)
  have hele : ∀ F, e F ≤ (∫ x, f x ^ 2 ∂μ) - ∑ i ∈ F, a i ^ 2 := by
    intro F
    refine (h.energy_le hψ hψa hθ hθm hθ0 F a hs).trans ?_
    rw [← hrem F]
    have hle : ∀ x, θ (ψ x) * (∑ i ∈ F, a i * S.φ i x) ^ 2 ≤ (Sf F x - f x) ^ 2 := by
      intro x
      by_cases hx : f x = 0
      · rw [hx, sub_zero]
        exact mul_le_of_le_one_left (sq_nonneg _) (hθ1 _)
      · rw [hθf x hx, zero_mul]
        exact sq_nonneg _
    have hi : Integrable (fun x ↦ θ (ψ x) * (∑ i ∈ F, a i * S.φ i x) ^ 2) μ :=
      hint _ ((hθ.continuous.comp hψ.continuous).mul ((hSfc F).pow 2))
    exact integral_mono hi ((hSfL F).sub hf).integrable_sq hle
  have hetend : Tendsto e atTop (𝓝 0) := by
    have hsub : Tendsto (fun F : Finset S.ι ↦ (∫ x, f x ^ 2 ∂μ) - ∑ i ∈ F, a i ^ 2) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun F : Finset S.ι ↦ ∑ i ∈ F, a i ^ 2) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
        h.complete f hf
      have h2 := h1.const_sub (∫ x, f x ^ 2 ∂μ)
      rwa [sub_self] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub he0 hele
  set V : ℝ := ∫ x, v x ^ 2 ∂μ
  have hV : 0 ≤ V := integral_nonneg fun x ↦ sq_nonneg _
  have hbound : ∀ q : ℝ, 0 < q → ∀ F : Finset S.ι,
      |∑ i ∈ F, Real.cos (s * S.lam i) * a i * b i| ≤ (q⁻¹ * e F + q * V) / 2 := by
    intro q hq F
    have hsumeq : ∑ i ∈ F, Real.cos (s * S.lam i) * a i * b i = ∫ x, w F x * v x ∂μ := by
      rw [hpair v hv F fun i ↦ a i * Real.cos (s * S.lam i)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hbdef]; ring
    have i1 : Integrable (fun x ↦ q⁻¹ * (θ (ψ x - C * s) * w F x ^ 2)) μ :=
      (hint _ (hθt.mul ((hwc F).pow 2))).const_mul _
    have i2 : Integrable (fun x ↦ q * v x ^ 2) μ := hv.integrable_sq.const_mul _
    have hle : ∀ x, ‖w F x * v x‖ ≤
        (q⁻¹ * (θ (ψ x - C * s) * w F x ^ 2) + q * v x ^ 2) / 2 := by
      intro x
      by_cases hx : v x = 0
      · rw [hx, mul_zero, norm_zero]
        have := mul_nonneg (inv_nonneg.2 hq.le)
          (mul_nonneg (hθ0 (ψ x - C * s)) (sq_nonneg (w F x)))
        positivity
      · rw [hθv x hx, one_mul, Real.norm_eq_abs, abs_mul, le_div_iff₀ two_pos]
        have h1 := mul_nonneg (inv_nonneg.2 hq.le) (sq_nonneg (|w F x| - q * |v x|))
        have h2 : q⁻¹ * (|w F x| - q * |v x|) ^ 2 =
            q⁻¹ * w F x ^ 2 + q * v x ^ 2 - |w F x| * |v x| * 2 := by
          rw [← sq_abs (w F x), ← sq_abs (v x)]
          field_simp
          ring
        linarith
    have i3 : Integrable (fun x ↦
        (q⁻¹ * (θ (ψ x - C * s) * w F x ^ 2) + q * v x ^ 2) / 2) μ := (i1.add i2).div_const 2
    rw [hsumeq, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i3 (ae_of_all _ hle)).trans_eq ?_
    rw [integral_div, integral_add i1 i2, integral_const_mul, integral_const_mul]
  have htend : Tendsto (fun F : Finset S.ι ↦ ∑ i ∈ F, Real.cos (s * S.lam i) * a i * b i)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set q : ℝ := ε / (V + 1) with hqdef
    have hq : 0 < q := div_pos hε (by linarith)
    have hqV : q * V ≤ ε := by
      rw [hqdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    filter_upwards [hetend.eventually_lt_const (mul_pos hq hε)] with F hF
    rw [Real.dist_eq, sub_zero]
    have h1 : q⁻¹ * e F < ε := (inv_mul_lt_iff₀ hq).2 hF
    exact (hbound q hq F).trans_lt (by linarith)
  have hsummable : Summable fun i ↦ Real.cos (s * S.lam i) * a i * b i := by
    refine Summable.of_norm_bounded
      (((h.complete f hf).summable.add (h.complete v hv).summable).div_const 2) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |Real.cos (s * S.lam i)| * |a i| * |b i| ≤ |a i| * |b i| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 := two_mul_le_add_sq (|a i|) (|b i|)
    rw [sq_abs, sq_abs] at h2
    simp only [hadef, hbdef] at h1 h2 ⊢
    linarith
  exact tendsto_nhds_unique hsummable.hasSum htend

end BL
