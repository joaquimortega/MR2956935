/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Weyl
public import BeurlingLandau.Manifold.Propagation
public import BeurlingLandau.Manifold.Volume

/-!
# The spectral system of a compact Riemannian manifold is localized

The four facts of `BL.SpectralSystem.IsLocalized` for the eigenfunctions of the Laplacian.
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
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

variable [Nonempty M]

theorem SpectralSystem.IsLaplace.isLocalized {S : SpectralSystem M (riemannianVolume I M)}
    (h : S.IsLaplace I)
    (hm : 1 ≤ finrank ℝ E) : S.IsLocalized (finrank ℝ E) := by
  sorry

end BL
