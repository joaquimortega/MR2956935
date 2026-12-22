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

variable (I M) in
theorem exists_isHeatTest : ∃ (C s₀ : ℝ) (g g' : M → ℝ → M → ℝ), IsHeatTest I C s₀ g g' := by
  sorry

end BL
