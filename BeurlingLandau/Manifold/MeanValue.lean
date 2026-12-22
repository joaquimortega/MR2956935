/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.HeatTest

/-!
# Mean value inequality for subsolutions and the bounds for band-limited functions

The mean value inequality for nonnegative subsolutions of `∂_t w - Δ w ≤ K w`, applied to `u²` and
to `|∇u|²`, gives the bounds
`|f|² ≤ C L^m ‖f‖²` and `|∇f|² ≤ C L^{m+2} ‖f‖²` for `f ∈ E_L`.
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

variable (I M) in
/-- The mean value inequality. -/
theorem exists_mean_value (K : ℝ) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ T₀ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ → ∀ (w w' : ℝ → M → ℝ) (B : ℝ),
      Continuous (fun p : ℝ × M ↦ w p.1 p.2) → Continuous (fun p : ℝ × M ↦ w' p.1 p.2) →
      (∀ t x, HasDerivAt (fun t ↦ w t x) (w' t x) t) → (∀ t, ContMDiff I 𝓘(ℝ) ∞ (w t)) →
        (∀ t x, 0 ≤ w t x) →
      (∀ t x, w' t x - laplaceBeltrami I (w t) x ≤ K * w t x) →
      (∀ t : ℝ, T / 2 ≤ t → t ≤ T → ∀ x, w t x ≤ B) → ∀ y,
        w T y ≤ C * T ^ (-(finrank ℝ E : ℝ) / 2) * ∫ x,
          w (T / 2) x ∂riemannianVolume I M + C * √T * B := by
  sorry

variable {S : SpectralSystem M (riemannianVolume I M)}

theorem SpectralSystem.IsLaplace.hasSupBound (h : S.IsLaplace I) : S.HasSupBound (finrank ℝ E) := by
  sorry

theorem SpectralSystem.IsLaplace.exists_gradient_le (h : S.IsLaplace I) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L, ∀ x,
      ‖mgradient I f x‖ ^ 2 ≤ C * L ^ (finrank ℝ E + 2) * ∫ y, f y ^ 2 ∂riemannianVolume I M := by
  sorry

theorem SpectralSystem.IsLaplace.hasLipschitzBound [IsRiemannianManifold I M]
    (h : S.IsLaplace I) : S.HasLipschitzBound
    (finrank ℝ E) := by
  sorry

end BL
