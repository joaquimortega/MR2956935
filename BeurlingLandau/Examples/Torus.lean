/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Manifold.Admissible
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic

/-!
# The flat torus is admissible

The eigenfunctions of the Laplacian of `ℝⁿ / ℤⁿ` are combinations of the characters `e^{2πi⟨k,
x⟩}`, `k ∈ ℤⁿ`.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

/-- The torus `ℝⁿ / ℤⁿ` is admissible. -/
theorem isAdmissible_flatTorus (n : ℕ) : IsAdmissible (bandlimited 𝓘(ℝ,
    EuclideanSpace ℝ (Fin n)) (FlatTorus n)) := by
  sorry

end BL
