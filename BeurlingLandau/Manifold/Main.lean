/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Localized
public import BeurlingLandau.Equidistribution
public import BeurlingLandau.Remarks

/-!
# The theorems of the paper for compact Riemannian manifolds

`M` is a compact connected Riemannian manifold without boundary of dimension `m ≥ 1`, with its
Riemannian distance and volume.
(It is connected because the distance is finite.) `bandlimited I M L` is the space `E_L`.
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

local notation "vol" => riemannianVolume I M

local notation "𝓔" => bandlimited I M

namespace Manifold

/-- **Theorem 3.** -/
theorem theorem3 (hm : 1 ≤ finrank ℝ E) (Z : TriangularFamily M) :
    Z.FiniteUnionSeparated ↔ PlancherelPolya vol 𝓔 Z := by
  sorry

/-- **Proposition 1.** -/
theorem proposition1 (hm : 1 ≤
    finrank ℝ E) {Z : TriangularFamily M} (hZ : IsInterpolating vol 𝓔 Z) :
    Z.UniformlySeparated := by
  sorry

/-- **Theorem 4.** -/
theorem theorem4 (hm : 1 ≤ finrank ℝ E) {Z : TriangularFamily M} (hZ : IsInterpolating vol 𝓔 Z) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (z' L j) (Z.pt L j) < δ / L) →
        IsInterpolating vol 𝓔 ⟨Z.card, z'⟩ := by
  sorry

variable (I M) in
/-- **Proposition 2.** -/
theorem proposition2 (hm : 1 ≤ finrank ℝ E) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ Z : TriangularFamily M,
      (∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (𝓔 L)) → Z.IsSeparated R →
        IsInterpolating vol 𝓔 Z := by
  sorry

/-- **Theorem 5.** -/
theorem theorem5 (hm : 1 ≤ finrank ℝ E) {Z : TriangularFamily M} (hZ : IsMZ vol 𝓔 Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ IsMZ vol 𝓔 Z' := by
  sorry

/-- **Theorem 6.** -/
theorem theorem6 (hm : 1 ≤ finrank ℝ E) {Z : TriangularFamily M} (hZ : IsMZ vol 𝓔 Z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (⟨Z.card, z'⟩ : TriangularFamily M).UniformlySeparated →
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (Z.pt L j) (z' L j) < ε / L) → IsMZ vol 𝓔 ⟨Z.card, z'⟩ := by
  sorry

variable (I M) in
/-- **Theorem 7.** -/
theorem theorem7 (hm : 1 ≤ finrank ℝ E) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Z : TriangularFamily M, Z.IsDense ε →
      ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ Z'.IsDense (2 * ε) ∧
        (2 * ε ≤ ε₀ → IsMZ vol 𝓔 Z') := by
  sorry

/-- **Lemma 5**, for all `L ≥ 1`. -/
theorem lemma5 (hm : 1 ≤ finrank ℝ E) {S : SpectralSystem M (riemannianVolume I M)}
    (hS : S.IsLaplace I) {G : ℝ → ℝ} (hG : IsMultiplier G) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
      ∫ z in Metric.ball ξ (R / L), ∫ w in (Metric.ball ξ (R / L))ᶜ,
        S.kernel G L z w ^ 2 ∂vol ∂vol ≤ C * R ^ (finrank ℝ E - 1) := by
  sorry

/-- **Theorem 1 (= Theorem 8)**, Marcinkiewicz–Zygmund families. -/
theorem theorem1_sampling (hm : 1 ≤ finrank ℝ E) {Z : TriangularFamily M} (hZ : IsMZ vol 𝓔 Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ IsMZ vol 𝓔 Z' ∧
      1 ≤ lowerDensity vol 𝓔 Z' := by
  sorry

/-- **Theorem 1 (= Theorem 8)**, interpolating families. -/
theorem theorem1_interpolation (hm : 1 ≤
    finrank ℝ E) {Z : TriangularFamily M} (hZ : IsInterpolating vol 𝓔 Z) :
    Z.UniformlySeparated ∧ upperDensity vol 𝓔 Z ≤ 1 := by
  sorry

/-- **Theorem 9.** -/
theorem theorem9 (hm : 1 ≤
    finrank ℝ E) (hE : IsAdmissible 𝓔) {Z : TriangularFamily M} (hZ : IsFeketeFamily 𝓔 Z) {ε : ℝ}
    (hε : 0 < ε) : IsMZ vol 𝓔 ⟨fun L ↦ Z.card ((1 + ε) * L), fun L ↦ Z.pt ((1 + ε) * L)⟩ := by
  sorry

/-- **Theorem 10.** -/
theorem theorem10 (hm : 1 ≤
    finrank ℝ E) (hE : IsAdmissible 𝓔) {Z : TriangularFamily M} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (𝓔 L) (Z.pt L)) :
    IsInterpolating vol 𝓔 ⟨fun L ↦ Z.card ((1 - ε) * L), fun L ↦ Z.pt ((1 - ε) * L)⟩ := by
  sorry

/-- **Theorem 2 (= Theorem 11).** -/
theorem theorem2 (hm : 1 ≤
    finrank ℝ E) (hE : IsAdmissible 𝓔) {Z : TriangularFamily M} (hZ : IsFeketeFamily 𝓔 Z)
    {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop (𝓝 ((∫ x,
      f x ∂vol) / (vol).real Set.univ)) := by
  sorry

end Manifold

end BL
