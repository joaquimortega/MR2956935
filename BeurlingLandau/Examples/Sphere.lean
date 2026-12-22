/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Admissible
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.RealProjectiveSpace

/-!
# The sphere and the real projective space are admissible

On the sphere `E_L` consists of the spherical harmonics of the degrees `d` with `d (d + n - 1) ≤
L²`, and the product of polynomials
of degrees `d` and `d'` is a polynomial of degree `d + d'`. The real projective space is a quotient
of the sphere.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V =
  n + 1)]

/-- The unit sphere of `ℝⁿ⁺¹`, `n ≥ 1`, is admissible. -/
theorem isAdmissible_sphere_euclidean (hn : 1 ≤ n) :
    IsAdmissible (bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  sorry

/-- The sphere `𝕊ⁿ`, `n ≥ 1`, is admissible. -/
theorem isAdmissible_sphere (hn : 1 ≤
    n) : IsAdmissible (bandlimited (𝓡 n) (Metric.sphere (0 : V) 1)) := by
  sorry

/-- The real projective space is admissible. -/
theorem isAdmissible_realProjectiveSpace (hn : 1 ≤
    n) : IsAdmissible (bandlimited (𝓡 n) (RealProjectiveSpace n)) := by
  sorry

end BL
