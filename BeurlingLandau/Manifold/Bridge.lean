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

/-- The matrix of the metric is the Gram matrix of the chart. -/
theorem metricMatrix_eq (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    metricMatrix I α y = chartGramMatrix (I := I) α ((extChartAt I α).symm y) := by
  sorry

theorem density_eq (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    density I α y = chartVolumeDensity (I := I) α ((extChartAt I α).symm y) := by
  sorry

theorem laplacian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    laplacian I f x = laplaceBeltrami I f x := by
  sorry

variable (I M) in
theorem eigenspaces_eq : eigenspaces I M = bandlimited I M := by
  sorry

/-- The Riemannian volume is the only measure with `dV = |g|^{1/2} dx` in each chart. -/
theorem isVolume_iff [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} : IsVolume I μ ↔ μ = riemannianVolume I M := by
  sorry

end BL
