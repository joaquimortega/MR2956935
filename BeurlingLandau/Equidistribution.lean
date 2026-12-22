/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Density
public import BeurlingLandau.Fekete

/-!
# Equidistribution of Fekete points

Section 5.2: Theorem 11 (Theorem 2 of the introduction) for a localized spectral system.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {m : ℕ}

/-- (24) implies weak convergence: if for each `η > 0` there is `R` such that for large `L` all the
balls of radius `R/L`
have the right proportion of points up to a factor `1 ± η`, then the normalized counting measures
converge weakly to the
normalized measure. This is the second half of the proof of Theorem 11. -/
theorem tendsto_average_of_balls (hm : 1 ≤ m)
    (hvol : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ z : M,
      |μ.real (Metric.ball z r) - c₀ * r ^ m| ≤ η * r ^ m)
    (Z : TriangularFamily M) (hcard : ∀ᶠ L : ℝ in atTop, 0 < Z.card L)
    (hball : ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      |(Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) / Z.card L -
        μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ| ≤
          η * (μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ))
    {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop (𝓝 ((∫ x,
      f x ∂μ) / μ.real Set.univ)) := by
  sorry

end

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

/-- (22)–(24): the proportion of Fekete points in the balls of radius `R/L`. -/
theorem fekete_balls (h : S.IsLocalized m) (hm : 1 ≤
    m) (hS : IsAdmissible S.E) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily S.E Z) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      |(Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) / Z.card L -
        μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ| ≤
          η * (μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) := by
  sorry

/-- **Theorem 11.** Fekete points are equidistributed. -/
theorem theorem11 (h : S.IsLocalized m) (hm : 1 ≤
    m) (hS : IsAdmissible S.E) {Z : TriangularFamily M}
    (hZ : IsFeketeFamily S.E Z) {f : M → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℝ ↦ (∑ j, f (Z.pt L j)) / Z.card L) atTop (𝓝 ((∫ x,
      f x ∂μ) / μ.real Set.univ)) := by
  sorry

end SpectralSystem.IsLocalized

end BL
