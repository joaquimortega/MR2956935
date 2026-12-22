/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Setup
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Chart
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
public import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Bounds

/-!
# The Laplacian, the distance and the gradient in charts

Local facts: the Laplacian in coordinates, comparison of the Riemannian distance and gradient with
those of a chart, the
Bochner inequality and the mean value inequality.

## Implementation notes
The hypothesis `I.Boundaryless` is omitted where a proof does not use it. The chart formula comes
from Tau Ceti's coordinate formula for the divergence, applied to the gradient; the comparison of
distances from the local Lipschitz estimates for the extended chart and its inverse.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Laplacian in the chart at `p`: `Δ f = ∑ g^{ij} ∂_i ∂_j F + ∑ b_j ∂_j F`, `F = f ∘ φ⁻¹`,
with `b` continuous. -/
theorem exists_laplaceBeltrami_chart (p : M) :
    ∃ b : E → Fin (finrank ℝ E) → ℝ, ContinuousOn b (extChartAt I p).target ∧
      ∀ x ∈ (extChartAt I p).target, ∀ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 f ((extChartAt I p).symm x) →
        laplaceBeltrami I f ((extChartAt I p).symm x) =
          ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) p ((extChartAt I p).symm x) i j *
            fderiv ℝ (fun y ↦ fderiv ℝ (f ∘ (extChartAt I p).symm) y (finBasis ℝ E j)) x
              (finBasis ℝ E i) +
          ∑ j, b x j * fderiv ℝ (f ∘ (extChartAt I p).symm) x (finBasis ℝ E j) := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  set φ := extChartAt I p
  set bs := finBasis ℝ E
  set ρ : M → ℝ := chartVolumeDensity (I := I) p
  set g := fun y ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) p y
  set A : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ :=
    fun k j z ↦ ρ (φ.symm z) * g (φ.symm z) k j
  have hopen : IsOpen φ.target := isOpen_extChartAt_target p
  have hbase : Set.MapsTo φ.symm φ.target (trivializationAt E (TangentSpace I) p).baseSet :=
    fun z hz ↦ by
      rw [TangentBundle.trivializationAt_baseSet]
      exact extChartAt_symm_mem_chart_source hz
  have hA (k j) : ContDiffOn ℝ ∞ (A k j) φ.target := by
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
    have hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ (trivializationAt E (TangentSpace I) p).baseSet :=
      contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p
    have hg : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ g y k j)
        (trivializationAt E (TangentSpace I) p).baseSet :=
      Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p k j
    exact ((hρ.comp hsymm hbase).contDiffOn).mul (hg.comp hsymm hbase).contDiffOn
  refine ⟨fun x j ↦ (ρ (φ.symm x))⁻¹ * ∑ k, fderiv ℝ (A k j) x (bs k), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j ↦ ContinuousOn.mul (ContinuousOn.inv₀ ?_ ?_) ?_
    · exact ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).continuousOn).comp
        (continuousOn_extChartAt_symm p) hbase
    · exact fun z hz ↦ (chartVolumeDensity_pos (I := I) p (hbase hz)).ne'
    · refine continuousOn_finsetSum _ fun k _ ↦ ContinuousOn.clm_apply ?_ continuousOn_const
      exact (hA k j).continuousOn_fderiv_of_isOpen hopen (WithTop.coe_le_coe.2 le_top)
  · intro x hx f hf
    set F : E → ℝ := f ∘ φ.symm
    set D : Fin (finrank ℝ E) → E → ℝ := fun j z ↦ fderiv ℝ F z (bs j)
    have hsymm : ContMDiffAt 𝓘(ℝ, E) I 2 φ.symm x :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (hopen.mem_nhds hx)).of_le h2
    have hF2 : ContDiffAt ℝ 2 F x := (hf.comp x hsymm).contDiffAt
    have hDd (j) : DifferentiableAt ℝ (D j) x :=
      ((hF2.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt
        one_ne_zero).clm_apply (differentiableAt_const _)
    have hAd (k j) : DifferentiableAt ℝ (A k j) x :=
      ((hA k j).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hx)
    have hX : MDiffAt (T% (mgradient I f)) (φ.symm x) :=
      (contMDiffAt_mgradient (I := I) (n := 1) (by rwa [one_add_one_eq_two])).mdifferentiableAt
        one_ne_zero
    -- the coefficients of the gradient near `x`
    have hev : ∀ᶠ z in 𝓝 x, z ∈ φ.target ∧ MDiffAt f (φ.symm z) := by
      have h1 : ∀ᶠ y in 𝓝 (φ.symm x), MDiffAt f y :=
        ((contMDiffAt_iff_contMDiffAt_nhds (by decide)).1 hf).mono fun y hy ↦
          hy.mdifferentiableAt two_ne_zero
      exact (hopen.eventually_mem hx).and (hsymm.continuousAt.eventually h1)
    have hflux (k) : bs.chartFlux ρ p (mgradient I f) k =ᶠ[𝓝 x]
        fun z ↦ ∑ j, A k j z * D j z := by
      filter_upwards [hev] with z hz
      obtain ⟨hz, _⟩ := hz
      have hsrc : φ.symm z ∈ (chartAt H p).source := extChartAt_symm_mem_chart_source hz
      have hfr (j) : mvfderiv I f (φ.symm z)
          (Riemannian.Tensor.chartLocalFrame (I := I) p j (φ.symm z)) = D j z := by
        have := bs.fderivWithin_comp_extChartAt_symm_apply (I := I) p hz f j
        rw [I.range_eq_univ, fderivWithin_univ] at this
        rw [Riemannian.Tensor.chartLocalFrame_def]
        exact this.symm
      have hcoeff : (trivializationAt E (TangentSpace I) p).localFrameCoeff I bs k (φ.symm z)
          (mgradient I f (φ.symm z)) = ∑ j, g (φ.symm z) k j * D j z := by
        have hmem := hbase hz
        rw [mgradient_def, Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := I) p hsrc,
          map_sum]
        simp only [map_smul, smul_eq_mul, hfr]
        have hδ (i) : (trivializationAt E (TangentSpace I) p).localFrameCoeff I bs k (φ.symm z)
            (Riemannian.Tensor.chartLocalFrame (I := I) p i (φ.symm z)) =
            if i = k then 1 else 0 := by
          rw [Riemannian.Tensor.chartLocalFrame_def,
            (trivializationAt E (TangentSpace I) p).localFrameCoeff_apply_of_mem_baseSet bs hmem
              ((trivializationAt E (TangentSpace I) p).localFrame bs i) k,
            (trivializationAt E (TangentSpace I) p).localFrame_apply_of_mem_baseSet bs hmem]
          simp [Finsupp.single_apply]
        simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl
      rw [bs.chartFlux_apply_of_mem ρ k hz, hcoeff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
    have hder (k) : fderiv ℝ (bs.chartFlux ρ p (mgradient I f) k) x (bs k) =
        ∑ j, (A k j x * fderiv ℝ (D j) x (bs k) + D j x * fderiv ℝ (A k j) x (bs k)) := by
      have hs : HasFDerivAt (fun z ↦ ∑ j, A k j z * D j z)
          (∑ j, (A k j x • fderiv ℝ (D j) x + D j x • fderiv ℝ (A k j) x)) x :=
        HasFDerivAt.fun_sum fun j _ ↦ (hAd k j).hasFDerivAt.mul (hDd j).hasFDerivAt
      rw [(hflux k).fderiv_eq, hs.fderiv, sum_apply]
      rfl
    have hdiv := sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence (I := I) p hx hX
    rw [Finset.sum_congr rfl fun k _ ↦ hder k, ← laplaceBeltrami_def] at hdiv
    have hρ0 : ρ (φ.symm x) ≠ 0 := (chartVolumeDensity_pos (I := I) p (hbase hx)).ne'
    refine mul_left_cancel₀ hρ0 (hdiv.symm.trans ?_)
    rw [mul_add, Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_inv_cancel_left₀ hρ0, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Near `p` the Riemannian distance is comparable to the distance in the chart. -/
theorem exists_dist_chart [IsRiemannianManifold I M] (p : M) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ Metric.closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      ∀ x ∈ Metric.closedBall (extChartAt I p p) r, ∀ y ∈ Metric.closedBall (extChartAt I p p) r,
        C⁻¹ * ‖x - y‖ ≤ dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) ∧
        dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) ≤ C * ‖x - y‖ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨U, hU, hpU, C₁, h₁⟩ := exists_open_lipschitzOnWith_extChartAt (I := I) p
  have hn : (extChartAt I p).symm ⁻¹' U ∩ (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) := by
    refine inter_mem ?_ (extChartAt_target_mem_nhds p)
    refine (continuousAt_extChartAt_symm p).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact hU.mem_nhds hpU
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨C₂, h₂⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_extChartAt_symm_of_isCompact
      (I := I) p (isCompact_closedBall (extChartAt I p p) r) (fun x hx ↦ (hsub hx).2)
  set C : ℝ := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨r, C, hr, hC, fun x hx ↦ (hsub hx).2, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · have := h₁.dist_le_mul _ (hsub hx).1 _ (hsub hy).1
    rw [(extChartAt I p).right_inv (hsub hx).2, (extChartAt I p).right_inv (hsub hy).2,
      dist_eq_norm] at this
    rw [inv_mul_le_iff₀ (by positivity)]
    exact this.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have := h₂.dist_le_mul _ hx _ hy
    rw [dist_eq_norm x y] at this
    exact this.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

/-- Near `p` the gradient is bounded by the derivative in the chart. -/
theorem exists_norm_mgradient_le_chart (p : M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      ∀ x ∈ Metric.closedBall (extChartAt I p p) r, ∀ f : M →
        ℝ, MDifferentiableAt I 𝓘(ℝ) f ((extChartAt I p).symm x) →
        ‖mgradient I f ((extChartAt I p).symm x)‖ ≤
          C * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) x‖ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨C, hC, hev⟩ :=
    exists_eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) p
  have hn : ∀ᶠ z in 𝓝 (extChartAt I p p), z ∈ (extChartAt I p).target ∧ ∀ f : M → ℝ,
      DifferentiableAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p ((extChartAt I p).symm z)) →
      ‖mgradient I f ((extChartAt I p).symm z)‖ ≤
        C * ‖fderiv ℝ (f ∘ (extChartAt I p).symm)
          (extChartAt I p ((extChartAt I p).symm z))‖ := by
    have ht : Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
      have := (continuousAt_extChartAt_symm (I := I) p).tendsto
      rwa [extChartAt_to_inv] at this
    exact Filter.Eventually.and (extChartAt_target_mem_nhds (I := I) p) (ht.eventually hev)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  refine ⟨r, C, hr, hC, fun x hx ↦ (hsub hx).1, fun x hx f hf ↦ ?_⟩
  obtain ⟨hxt, h⟩ := hsub hx
  rw [(extChartAt I p).right_inv hxt] at h
  refine h f ?_
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm x :=
    ((contMDiffOn_extChartAt_symm (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hxt)).mdifferentiableAt one_ne_zero
  exact (hf.comp x hsymm).differentiableAt

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A bound for the gradient is a Lipschitz constant. -/
theorem abs_sub_le_of_norm_mgradient_le [IsRiemannianManifold I M] {f : M →
    ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {B : ℝ}
    (hB : ∀ x, ‖mgradient I f x‖ ≤ B) (x y : M) : |f x - f y| ≤ B * dist x y := by
  have h1 : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have : IsManifold I 1 M := .of_le (n := ∞) h1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (dist x y + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hC : (B + δ).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hlip : LipschitzWith (B + δ).toNNReal f := by
    refine IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le (I := I) (J := 𝓘(ℝ))
      (hf.of_le h1) hC fun z v ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hv : ‖mfderiv I 𝓘(ℝ) f z v‖ = ‖mvfderiv I f z v‖ := by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, ← norm_tangentSpace_vectorSpace]
    rw [hv]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [← norm_mgradient_eq_norm_mvfderiv]
    gcongr
    exact (hB z).trans (by linarith)
  have h := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
  refine h.trans ?_
  have : δ * dist x y ≤ ε := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith

omit [I.Boundaryless] in
theorem laplaceBeltrami_sq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    laplaceBeltrami I (fun y ↦ f y ^ 2) x =
      2 * f x * laplaceBeltrami I f x + 2 * ‖mgradient I f x‖ ^ 2 := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have h := laplaceBeltrami_comp_of_contMDiffAt (I := I) (h := fun t : ℝ ↦ t ^ 2) (f := f) (x := x)
    (contDiff_id.pow 2).contDiffAt ((hf x).of_le h2)
  have hd : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
    funext t
    simp
  rw [hd, deriv_const_mul_field', deriv_id''] at h
  simpa only [Function.comp_def, mul_one] using h

omit [I.Boundaryless] in
variable (I M) in
/-- The Bochner inequality, with a lower bound `-K` of the Ricci curvature. -/
theorem exists_bochner [CompactSpace M] : ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ x,
    2 * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ - 2 * K * ‖mgradient I f x‖ ^ 2 ≤
      laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x := by
  obtain ⟨K, hK, hric⟩ := (CovariantDerivative.leviCivitaConnection I M
    ).exists_bound_abs_ricciTensor_unit_of_isCompact (isCompact_univ (X := M))
  refine ⟨K, hK, fun f hf x ↦ ?_⟩
  set v := mgradient I f x with hv
  set Ric := (CovariantDerivative.leviCivitaConnection I M).ricciTensor x with hRic
  have hbound : -(K * ‖v‖ ^ 2) ≤ Ric v v := by
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have h1 := hric x (Set.mem_univ x) (‖v‖⁻¹ • v) (norm_smul_inv_norm h0)
    rw [← hRic] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : Ric v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * Ric v v)) := by
      field_simp
    rw [h3]
    nlinarith [sq_nonneg ‖v‖]
  have hB := laplaceBeltrami_norm_sq_mgradient (I := I) hf x
    (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [← hv, ← hRic, ← inner_mgradient, real_inner_comm] at hB
  rw [hB]
  have hH : 0 ≤ ∑ i, ∑ j, hessian I f x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

end BL
