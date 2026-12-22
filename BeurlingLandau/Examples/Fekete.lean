/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Final
public import BeurlingLandau.Examples.Sphere
public import BeurlingLandau.Examples.Torus

/-!
# Fekete points on spheres and tori

Applications of Theorem 2. In `BeurlingLandau.Final` the manifold has its Riemannian distance as a
metric space. The distance of Mathlib on the sphere is the one of the ambient space, so the theorem
is stated here again for a manifold without a given distance, `tendsto_average_isFeketeFamily`: the
Riemannian distance is only used in the proof.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti
open scoped ContDiff Topology Manifold

namespace BL

/-- **Theorem 2** for a compact connected manifold with a smooth Riemannian metric, without a given
distance. -/
theorem tendsto_average_isFeketeFamily {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hm : 1 ≤ finrank ℝ E)
    (hμ : IsVolume I μ) (hE : IsAdmissible (eigenspaces I M)) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily (eigenspaces I M) Z) {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop
      (𝓝 ((∫ x, f x ∂μ) / μ.real Set.univ)) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
  exact Final.theorem2 hm hμ hE hZ hf

/-- The Fekete points of the spherical harmonics are equidistributed on the sphere `𝕊ⁿ`, `n ≥ 1`. -/
theorem tendsto_average_isFeketeFamily_sphere {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hμ : IsVolume (𝓡 n) μ)
    {Z : TriangularFamily (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hZ : IsFeketeFamily
      (eigenspaces (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) Z)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop
      (𝓝 ((∫ x, f x ∂μ) / μ.real Set.univ)) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Subtype.connectedSpace
      (isConnected_sphere (by simpa [← finrank_eq_rank] using by omega) 0 zero_le_one)
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le le_top
  exact tendsto_average_isFeketeFamily (by simpa using hn) hμ
    (by rw [eigenspaces_eq]; exact isAdmissible_sphere_euclidean hn) hZ hf

/-- The Fekete points of the trigonometric polynomials are equidistributed on the flat torus
`ℝⁿ/ℤⁿ`, `n ≥ 1`. -/
theorem tendsto_average_isFeketeFamily_flatTorus {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (FlatTorus n)} (hμ : IsVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) μ)
    {Z : TriangularFamily (FlatTorus n)}
    (hZ : IsFeketeFamily (eigenspaces 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n)) Z)
    {f : FlatTorus n → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop
      (𝓝 ((∫ x, f x ∂μ) / μ.real Set.univ)) :=
  Final.theorem2 (by simpa using hn) hμ (by rw [eigenspaces_eq]; exact isAdmissible_flatTorus n)
    hZ hf

end BL
