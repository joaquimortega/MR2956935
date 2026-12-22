/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Setup
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry

/-!
# Admissible manifolds

General facts on the product property (20) of Definition 7: an equivalent form for all pairs of
frequencies, products of admissible
manifolds, and quotients of admissible manifolds.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]

/-- The product property holds for all the pairs of frequencies: `E_a · E_b ⊆ E_{a + C b}`. In the
passage from (20) the
constant depends on the first positive eigenvalue. -/
theorem isAdmissible_iff_forall_add :
    IsAdmissible (bandlimited I M) ↔ ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∀ f ∈ bandlimited I M a, ∀ g ∈ bandlimited I M b, f * g ∈ bandlimited I M (a + C * b) := by
  sorry

/-- A product of admissible manifolds is admissible. -/
theorem IsAdmissible.prod (hM : IsAdmissible (bandlimited I M)) (hN : IsAdmissible
    (bandlimited J N)) :
    IsAdmissible (bandlimited (I.prod J) (M × N)) := by
  sorry

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- A smooth function is in `E_L` if its composition with a map `p` onto `M` that commutes with the
Laplacians is in the space
`E_L` of `N`. -/
theorem mem_bandlimited_of_comp {p : N → M} (hp : ContMDiff J I ∞ p) (hsurj : Function.Surjective p)
    (hΔ : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ x, laplaceBeltrami J (f ∘ p) x = laplaceBeltrami I f (p x)) {L : ℝ}
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
      (h : f ∘ p ∈ bandlimited J N L) : f ∈ bandlimited I M L := by
  sorry

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- Quotients of admissible manifolds. It applies to coverings by local isometries (real projective
spaces, the Klein bottle) and
to Riemannian submersions with minimal fibres (the other projective spaces). -/
theorem IsAdmissible.of_surjective {p : N → M}
    (hp : ContMDiff J I ∞ p) (hsurj : Function.Surjective p)
    (hΔ : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ x, laplaceBeltrami J (f ∘ p) x = laplaceBeltrami I f (p x))
    (hN : IsAdmissible (bandlimited J N)) : IsAdmissible (bandlimited I M) := by
  sorry

end BL
