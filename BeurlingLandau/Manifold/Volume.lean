/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Setup
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls

/-!
# The volume of balls

The volume of small balls, uniformly in the centre, and the volume of annuli.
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

variable (I M) in
theorem exists_volume_ball :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ z : M,
      |(riemannianVolume I M).real (Metric.ball z r) - c₀ * r ^ finrank ℝ E| ≤
        η * r ^ finrank ℝ E := by
  sorry

variable (I M) in
/-- The volume of the annuli, used in the proof of Lemma 5. -/
theorem exists_volume_annulus_le (hm : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : M) (r t : ℝ), 0 ≤ r → 0 < t →
      (riemannianVolume I M).real (Metric.ball z (r + t) \ Metric.ball z r) ≤
        C * t * (r + t) ^ (finrank ℝ E - 1) := by
  sorry

end BL
