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
/-- Functions with Lipschitz constant 1 are uniformly approximated by smooth functions with a
uniform bound for the gradient. -/
theorem exists_smooth_approx [IsRiemannianManifold I M] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ, (∀ x y, |f x - f y| ≤ dist x y) → ∀ δ : ℝ, 0 < δ →
      ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ (∀ x, |ψ x - f x| ≤ δ) ∧ ∀ x, ‖mgradient I ψ x‖ ≤ C := by
  sorry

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
  sorry

theorem SpectralSystem.IsLaplace.exists_hasPropagation [IsRiemannianManifold I M]
    (h : S.IsLaplace I) : ∃ c : ℝ, 0 < c ∧
    S.HasPropagation c := by
  sorry

end BL
