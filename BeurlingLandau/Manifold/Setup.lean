/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Kernel
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# Band-limited functions on a compact Riemannian manifold

`M` is a compact (connected) Riemannian manifold without boundary, with its Riemannian distance and
volume. The Laplacian is
`Δ = div grad`; `bandlimited I M L` is the space `E_L` of the paper, spanned by the eigenfunctions
`Δ u = -l² u`, `0 ≤ l ≤ L`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Def

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The space `E_L` of the paper: the span of the (smooth) eigenfunctions of the Laplacian, `Δ u =
-l² u`, with frequency
`0 ≤ l ≤ L`. -/
def bandlimited (L : ℝ) : Submodule ℝ (M → ℝ) :=
  Submodule.span ℝ {u | ContMDiff I 𝓘(ℝ) ∞ u ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ L ∧
    ∀ x, laplaceBeltrami I u x = -l ^ 2 * u x}

end Def

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- A spectral system that consists of a complete family of eigenfunctions of the Laplacian. -/
structure SpectralSystem.IsLaplace (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : SpectralSystem M (riemannianVolume I M)) : Prop where
  contMDiff : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (S.φ i)
  laplaceBeltrami_eq : ∀ i x, laplaceBeltrami I (S.φ i) x = -S.lam i ^ 2 * S.φ i x
  complete : S.IsComplete

variable (I M) in
/-- The spectral theorem for the Laplacian. -/
theorem exists_isLaplace :
    ∃ S : SpectralSystem.{u, u} M (riemannianVolume I M), S.IsLaplace I := by
  sorry

namespace SpectralSystem.IsLaplace

variable {S : SpectralSystem M (riemannianVolume I M)}

theorem E_eq (h : S.IsLaplace I) (L : ℝ) : S.E L = bandlimited I M L := by
  sorry

theorem contMDiff_of_mem (h : S.IsLaplace I) {L : ℝ} {f : M →
    ℝ} (hf : f ∈ S.E L) : ContMDiff I 𝓘(ℝ) ∞ f := by
  sorry

/-- The constants are in `E_0`. -/
theorem diag_pos [Nonempty M] (h : S.IsLaplace I) : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 ≤ L →
    ∀ z : M, c ≤ S.K L z z := by
  sorry

/-- `∫ |∇f|² = ∑ λ_i² ⟨f, φ_i⟩²` for `f ∈ E_L`. -/
theorem integral_norm_mgradient_sq (h : S.IsLaplace I) {L : ℝ} {f : M → ℝ} (hf : f ∈ S.E L) :
    ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M = ∑ i ∈ S.idx L,
      S.lam i ^ 2 * S.coef f i ^ 2 := by
  sorry

end SpectralSystem.IsLaplace

end BL
