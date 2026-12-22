/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.MeanValue
public import BeurlingLandau.Karamata

/-!
# The local Weyl law

The heat kernel on the diagonal, `∑ e^{-t λ_i²} φ_i(y)² ~ (4πt)^{-m/2}` uniformly in `y`, and the
local Weyl law
`∑_{λ_i ≤ L} φ_i(y)² = κ L^m + o(L^m)`, `κ = (4π)^{-m/2} / Γ(m/2 + 1)`.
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

variable {S : SpectralSystem M (riemannianVolume I M)}

theorem SpectralSystem.IsLaplace.summable_heat (h : S.IsLaplace I) (y : M) {t : ℝ} (ht : 0 < t) :
    Summable fun i ↦ S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) := by
  sorry

theorem SpectralSystem.IsLaplace.heat_diagonal (h : S.IsLaplace I) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y : M,
      |t ^ ((finrank ℝ E : ℝ) / 2) * ∑' i, S.φ i y ^ 2 * Real.exp (-t * S.lam i ^ 2) -
        (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2)| ≤ η := by
  sorry

/-- **The local Weyl law.** -/
theorem SpectralSystem.IsLaplace.weyl (h : S.IsLaplace I) (hm : 1 ≤
    finrank ℝ E) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ z : M,
      |S.K L z z - (4 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) / Real.Gamma
        ((finrank ℝ E : ℝ) / 2 + 1) *
        L ^ finrank ℝ E| ≤ η * L ^ finrank ℝ E := by
  sorry

end BL
