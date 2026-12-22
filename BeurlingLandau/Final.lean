/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Bridge
public import BeurlingLandau.Manifold.Main

/-!
# The main theorems, with the definitions of the paper in coordinates

The theorems of `BeurlingLandau.Manifold.Main` for the Laplacian and the volume as they are defined
in
the introduction of the paper (`BeurlingLandau.Coordinates`). These statements use only definitions
of
Mathlib and of this project. `M` is a compact connected Riemannian manifold without boundary of
dimension `m ≥ 1`, with its Riemannian distance.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace BL

attribute [local instance]
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

namespace Final

variable (I M) in
/-- The Riemannian volume exists and is unique. -/
theorem existsUnique_isVolume : ∃! ν : Measure M, IsVolume I ν :=
  ⟨TauCeti.riemannianVolume I M, isVolume_iff.2 rfl, fun _ h ↦ isVolume_iff.1 h⟩

variable [IsRiemannianManifold I M] [Nonempty M] {μ : Measure M}

/-- **Theorem 3.** -/
theorem theorem3 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (Z : TriangularFamily M) :
    Z.FiniteUnionSeparated ↔ PlancherelPolya μ (eigenspaces I M) Z := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq]
  exact Manifold.theorem3 hm Z

/-- **Proposition 1.** -/
theorem proposition1 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ (eigenspaces I M) Z) :
    Z.UniformlySeparated := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.proposition1 hm hZ

/-- **Theorem 4.** -/
theorem theorem4 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ (eigenspaces I M) Z) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (z' L j) (Z.pt L j) < δ / L) →
        IsInterpolating μ (eigenspaces I M) ⟨Z.card, z'⟩ := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem4 hm hZ

variable (I M) in
/-- **Proposition 2.** -/
theorem proposition2 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ Z : TriangularFamily M,
      (∀ L : ℝ, 1 ≤ L → Z.card L ≤ finrank ℝ (eigenspaces I M L)) → Z.IsSeparated R →
        IsInterpolating μ (eigenspaces I M) Z := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq]
  exact Manifold.proposition2 I M hm

/-- **Theorem 5.** -/
theorem theorem5 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {Z : TriangularFamily M}
    (hZ : IsMZ μ (eigenspaces I M) Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧
      IsMZ μ (eigenspaces I M) Z' := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem5 hm hZ

/-- **Theorem 6.** -/
theorem theorem6 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {Z : TriangularFamily M}
    (hZ : IsMZ μ (eigenspaces I M) Z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (⟨Z.card, z'⟩ : TriangularFamily M).UniformlySeparated →
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (Z.pt L j) (z' L j) < ε / L) →
        IsMZ μ (eigenspaces I M) ⟨Z.card, z'⟩ := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem6 hm hZ

variable (I M) in
/-- **Theorem 7.** -/
theorem theorem7 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Z : TriangularFamily M, Z.IsDense ε →
      ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ Z'.IsDense (2 * ε) ∧
        (2 * ε ≤ ε₀ → IsMZ μ (eigenspaces I M) Z') := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq]
  exact Manifold.theorem7 I M hm

/-- **Theorem 1 (= Theorem 8)**, Marcinkiewicz–Zygmund families. -/
theorem theorem1_sampling (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {Z : TriangularFamily M}
    (hZ : IsMZ μ (eigenspaces I M) Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧
      IsMZ μ (eigenspaces I M) Z' ∧
      1 ≤ lowerDensity μ (eigenspaces I M) Z' := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem1_sampling hm hZ

/-- **Theorem 1 (= Theorem 8)**, interpolating families. -/
theorem theorem1_interpolation (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ (eigenspaces I M) Z) :
    Z.UniformlySeparated ∧ upperDensity μ (eigenspaces I M) Z ≤ 1 := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem1_interpolation hm hZ

/-- **Theorem 9.** -/
theorem theorem9 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (hE : IsAdmissible (eigenspaces I M))
    {Z : TriangularFamily M} (hZ : IsFeketeFamily (eigenspaces I M) Z) {ε : ℝ} (hε : 0 < ε) :
    IsMZ μ (eigenspaces I M)
      ⟨fun L ↦ Z.card ((1 + ε) * L), fun L ↦ Z.pt ((1 + ε) * L)⟩ := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem9 hm hE hZ hε

/-- **Theorem 10.** -/
theorem theorem10 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (hE : IsAdmissible (eigenspaces I M))
    {Z : TriangularFamily M} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hZ : ∀ L : ℝ, 1 - ε ≤ L → IsFekete (eigenspaces I M L) (Z.pt L)) :
    IsInterpolating μ (eigenspaces I M)
      ⟨fun L ↦ Z.card ((1 - ε) * L), fun L ↦ Z.pt ((1 - ε) * L)⟩ := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem10 hm hE hε hε1 hZ

/-- **Theorem 2 (= Theorem 11).** -/
theorem theorem2 (hm : 1 ≤ finrank ℝ E) (hμ : IsVolume I μ) (hE : IsAdmissible (eigenspaces I M))
    {Z : TriangularFamily M} (hZ : IsFeketeFamily (eigenspaces I M) Z) {f : M → ℝ}
    (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop
      (𝓝 ((∫ x, f x ∂μ) / μ.real Set.univ)) := by
  obtain rfl := isVolume_iff.1 hμ
  rw [eigenspaces_eq] at *
  exact Manifold.theorem2 hm hE hZ hf

end Final

end BL
