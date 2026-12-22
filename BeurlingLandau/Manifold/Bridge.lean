/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Coordinates
public import BeurlingLandau.Manifold.Setup
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence

/-!
# The definitions in coordinates agree with those of Tau Ceti

The Laplacian, the volume and the space `E_L` of `BeurlingLandau.Coordinates` are the Laplacian
`div grad`, the Riemannian volume and `BL.bandlimited`.

## Implementation notes
The proof of `laplacian_eq` applies Tau Ceti's coordinate formula for the divergence to the
gradient; its computation of the coefficients of the gradient is the one of
`BL.exists_laplaceBeltrami_chart`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold Riemannian.Tensor
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The matrix of the metric is the Gram matrix of the chart. -/
theorem metricMatrix_eq (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    metricMatrix I α y = chartGramMatrix (I := I) α ((extChartAt I α).symm y) := by
  ext i j
  have h (k) : coordVector I α k y =
      chartLocalFrame (I := I) α k ((extChartAt I α).symm y) := by
    have := mfderivWithin_extChartAt_symm_finBasis_reindex_eq_chartLocalFrame (I := I)
      (Equiv.refl _) α hy k
    rw [I.range_eq_univ, mfderivWithin_univ, Basis.reindex_apply] at this
    exact this
  rw [chartGramMatrix_apply]
  simp only [metricMatrix, Matrix.of_apply, h]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem density_eq (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    density I α y = chartVolumeDensity (I := I) α ((extChartAt I α).symm y) := by
  rw [density, metricMatrix_eq α hy, chartVolumeDensity_def]

theorem laplacian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    laplacian I f x = laplaceBeltrami I f x := by
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I ((⊤ : ℕ∞) : ℕ∞ω) M)
  set φ := extChartAt I x with hφ
  set z := φ x with hz_def
  set bs := finBasis ℝ E
  set ρ : M → ℝ := chartVolumeDensity (I := I) x
  set g := fun y ↦ chartInvGramMatrix (I := I) x y
  set A : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ :=
    fun k j w ↦ ρ (φ.symm w) * g (φ.symm w) k j
  set F : E → ℝ := f ∘ φ.symm
  set D : Fin (finrank ℝ E) → E → ℝ := fun j w ↦ fderiv ℝ F w (bs j)
  have hopen : IsOpen φ.target := isOpen_extChartAt_target x
  have hz : z ∈ φ.target := mem_extChartAt_target x
  have hzx : φ.symm z = x := extChartAt_to_inv x
  have hbase : Set.MapsTo φ.symm φ.target (trivializationAt E (TangentSpace I) x).baseSet :=
    fun w hw ↦ by
      rw [TangentBundle.trivializationAt_baseSet]
      exact extChartAt_symm_mem_chart_source hw
  have hA (k j) : ContDiffOn ℝ ∞ (A k j) φ.target := by
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm x
    have hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ (trivializationAt E (TangentSpace I) x).baseSet :=
      contMDiffOn_chartVolumeDensity (I := I) (n := ∞) x
    have hg : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ g y k j)
        (trivializationAt E (TangentSpace I) x).baseSet :=
      contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) x k j
    exact ((hρ.comp hsymm hbase).contDiffOn).mul (hg.comp hsymm hbase).contDiffOn
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 2 φ.symm z :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (hopen.mem_nhds hz)).of_le h2
  have hF2 : ContDiffAt ℝ 2 F z := ((hf.of_le h2 (φ.symm z)).comp z hsymm).contDiffAt
  have hDd (j) : DifferentiableAt ℝ (D j) z :=
    ((hF2.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hAd (k j) : DifferentiableAt ℝ (A k j) z :=
    ((hA k j).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hz)
  have hX : MDiffAt (T% (mgradient I f)) (φ.symm z) :=
    (contMDiffAt_mgradient (I := I) (n := 1)
      (by rw [one_add_one_eq_two]; exact hf.of_le h2 (φ.symm z))).mdifferentiableAt one_ne_zero
  -- the coefficients of the gradient near `z`
  have hflux (k) : bs.chartFlux ρ x (mgradient I f) k =ᶠ[𝓝 z]
      fun w ↦ ∑ j, A k j w * D j w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hsrc : φ.symm w ∈ (chartAt H x).source := extChartAt_symm_mem_chart_source hw
    have hfr (j) : mvfderiv I f (φ.symm w)
        (chartLocalFrame (I := I) x j (φ.symm w)) = D j w := by
      have := bs.fderivWithin_comp_extChartAt_symm_apply (I := I) x hw f j
      rw [I.range_eq_univ, fderivWithin_univ] at this
      rw [chartLocalFrame_def]
      exact this.symm
    have hcoeff : (trivializationAt E (TangentSpace I) x).localFrameCoeff I bs k (φ.symm w)
        (mgradient I f (φ.symm w)) = ∑ j, g (φ.symm w) k j * D j w := by
      have hmem := hbase hw
      rw [mgradient_def, rieszDual_eq_sum_chartLocalFrame (I := I) x hsrc, map_sum]
      simp only [map_smul, smul_eq_mul, hfr]
      have hδ (i) : (trivializationAt E (TangentSpace I) x).localFrameCoeff I bs k (φ.symm w)
          (chartLocalFrame (I := I) x i (φ.symm w)) = if i = k then 1 else 0 := by
        rw [chartLocalFrame_def,
          (trivializationAt E (TangentSpace I) x).localFrameCoeff_apply_of_mem_baseSet bs hmem
            ((trivializationAt E (TangentSpace I) x).localFrame bs i) k,
          (trivializationAt E (TangentSpace I) x).localFrame_apply_of_mem_baseSet bs hmem]
        simp [Finsupp.single_apply]
      simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [bs.chartFlux_apply_of_mem ρ k hw, hcoeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  have hder (k) : fderiv ℝ (bs.chartFlux ρ x (mgradient I f) k) z (bs k) =
      ∑ j, fderiv ℝ (fun w ↦ A k j w * D j w) z (bs k) := by
    rw [(hflux k).fderiv_eq, fderiv_fun_sum (A := fun j w ↦ A k j w * D j w)
      fun j _ ↦ (hAd k j).mul (hDd j), sum_apply]
  have hterm (i j) : (fun w ↦ density I x w * (metricMatrix I x w)⁻¹ i j *
      fderiv ℝ (f ∘ (extChartAt I x).symm) w (finBasis ℝ E j)) =ᶠ[𝓝 z]
      fun w ↦ A i j w * D j w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [density_eq x hw, metricMatrix_eq x hw, ← chartInvGramMatrix_def]
  have hdiv := sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence (I := I) x hz hX
  rw [Finset.sum_congr rfl fun k _ ↦ hder k, ← laplaceBeltrami_def] at hdiv
  have hρ0 : ρ (φ.symm z) ≠ 0 := (chartVolumeDensity_pos (I := I) x (hbase hz)).ne'
  rw [laplacian, ← hφ, ← hz_def, density_eq x hz]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦
      congrArg (fun T : E →L[ℝ] ℝ ↦ T (bs i)) (hterm i j).fderiv_eq
  rw [hsum, hdiv, inv_mul_cancel_left₀ hρ0, hzx]

variable (I M) in
theorem eigenspaces_eq : eigenspaces I M = bandlimited I M := by
  funext L
  unfold eigenspaces bandlimited
  congr 1
  ext u
  refine and_congr_right fun hu ↦ ?_
  simp only [laplacian_eq hu]

/-- The Riemannian volume is the only measure with `dV = |g|^{1/2} dx` in each chart. -/
theorem isVolume_iff [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} : IsVolume I μ ↔ μ = riemannianVolume I M := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hdens (α : M) (s : Set M) (hs : MeasurableSet s) (hsub : s ⊆ (chartAt H α).source) :
      ∫⁻ y in extChartAt I α '' s, ENNReal.ofReal (density I α y) ∂(finBasis ℝ E).addHaar =
        riemannianVolume I M s := by
    rw [riemannianVolume_apply_eq_setLIntegral_of_subset hsub hs]
    rw [← extChartAt_source (I := I)] at hsub
    have himage : extChartAt I α '' s =
        (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' s := by
      rw [(extChartAt I α).image_eq_target_inter_inv_preimage hsub]
    have hmeas : MeasurableSet (extChartAt I α '' s) := by
      have : (extChartAt I α).source.domRestrict (extChartAt I α) '' (Subtype.val ⁻¹' s) =
          extChartAt I α '' s := by
        rw [Set.domRestrict_eq, Set.image_comp, Subtype.image_preimage_coe,
          Set.inter_eq_right.2 hsub]
      rw [← this]
      exact (measurableEmbedding_extChartAt_restrict α).measurableSet_image.2
        (measurable_subtypeVal hs)
    refine setLIntegral_congr_fun hmeas fun y hy ↦ ?_
    rw [himage] at hy
    rw [density_eq α hy.1]
  constructor
  · intro h
    rw [eq_riemannianVolume_iff]
    intro α
    ext s hs
    have hs' : MeasurableSet (s ∩ (chartAt H α).source) :=
      hs.inter (chartAt H α).open_source.measurableSet
    rw [Measure.restrict_apply hs, ← riemannianVolume_restrict_source, Measure.restrict_apply hs,
      h α _ hs' Set.inter_subset_right, hdens α _ hs' Set.inter_subset_right]
  · rintro rfl α s hs hsub
    exact (hdens α s hs hsub).symm

end BL
