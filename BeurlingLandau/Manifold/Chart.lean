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
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Bounds

/-!
# The Laplacian, the distance and the gradient in charts

Local facts: the Laplacian in coordinates, comparison of the Riemannian distance and gradient with
those of a chart, the
Bochner inequality and the mean value inequality.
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
  sorry

/-- Near `p` the Riemannian distance is comparable to the distance in the chart. -/
theorem exists_dist_chart [IsRiemannianManifold I M] (p : M) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ Metric.closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      ∀ x ∈ Metric.closedBall (extChartAt I p p) r, ∀ y ∈ Metric.closedBall (extChartAt I p p) r,
        C⁻¹ * ‖x - y‖ ≤ dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) ∧
        dist ((extChartAt I p).symm x) ((extChartAt I p).symm y) ≤ C * ‖x - y‖ := by
  sorry

/-- Near `p` the gradient is bounded by the derivative in the chart. -/
theorem exists_norm_mgradient_le_chart (p : M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      ∀ x ∈ Metric.closedBall (extChartAt I p p) r, ∀ f : M →
        ℝ, MDifferentiableAt I 𝓘(ℝ) f ((extChartAt I p).symm x) →
        ‖mgradient I f ((extChartAt I p).symm x)‖ ≤
          C * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) x‖ := by
  sorry

/-- A bound for the gradient is a Lipschitz constant. -/
theorem abs_sub_le_of_norm_mgradient_le [IsRiemannianManifold I M] {f : M →
    ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {B : ℝ}
    (hB : ∀ x, ‖mgradient I f x‖ ≤ B) (x y : M) : |f x - f y| ≤ B * dist x y := by
  sorry

theorem laplaceBeltrami_sq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    laplaceBeltrami I (fun y ↦ f y ^ 2) x =
      2 * f x * laplaceBeltrami I f x + 2 * ‖mgradient I f x‖ ^ 2 := by
  sorry

variable (I M) in
/-- The Bochner inequality, with a lower bound `-K` of the Ricci curvature. -/
theorem exists_bochner [CompactSpace M] : ∃ K : ℝ, 0 ≤ K ∧ ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ x,
    2 * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ - 2 * K * ‖mgradient I f x‖ ^ 2 ≤
      laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x := by
  sorry

end BL
