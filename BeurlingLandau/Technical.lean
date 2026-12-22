/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Concentration
public import BeurlingLandau.Interpolation
public import BeurlingLandau.Sampling

/-!
# The technical lemmas of Section 4.5

Lemmas 6 and 7 (localization of the discrete norm) and Lemmas 3 and 4 (number of large eigenvalues
of the modified
concentration operator).
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

open scoped Classical in
/-- **Lemma 6.** `C` depends only on the system and on the separation `s`, and `t₀` only on `s` and
`η`. -/
theorem lemma6 (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ L : ℝ, 1 ≤ L →
      ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ R : ℝ, 0 < R →
        ∀ ξ : M, ∀ f ∈ S.E L,
        (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j with x j ∉ Metric.ball ξ ((R + t) / L), f (x j) ^ 2 ≤
          C * ∫ y in (Metric.ball ξ (R / L))ᶜ, f y ^ 2 ∂μ + C * η * ∫ y in Metric.ball ξ (R / L),
            f y ^ 2 ∂μ := by
  sorry

open scoped Classical in
/-- **Lemma 7.** -/
theorem lemma7 (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ L : ℝ, 1 ≤ L →
      ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ R : ℝ, 0 < R →
        ∀ ξ : M, ∀ f ∈ S.E L,
        (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j with x j ∈ Metric.ball ξ ((R - t) / L), f (x j) ^ 2 ≤
          C * ∫ y in Metric.ball ξ (R / L), f y ^ 2 ∂μ + C * η * ∫ y in (Metric.ball ξ (R / L))ᶜ,
            f y ^ 2 ∂μ := by
  sorry

/-- **Lemma 3.** At most `N_L = #(𝒵(L) ∩ B(ξ, (R + t)/L))` eigenvalues of the modified
concentration operator are larger
than `γ`; `t₀` and `γ < 1` do not depend on `ε`, `R`, `L`, `ξ`. -/
theorem lemma3 (h : S.IsLocalized m) {Z : TriangularFamily M} (hsep : Z.UniformlySeparated)
    (hZ : IsMZ μ S.E Z) :
    ∃ t₀ γ : ℝ, 0 < t₀ ∧ 0 < γ ∧ γ < 1 ∧ ∀ t : ℝ, t₀ ≤ t → ∀ ε : ℝ, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
        Nat.card {i // γ < (S.isHermitian_concMatrix β L (Metric.ball ξ (R / L))).eigenvalues i} ≤
          Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R + t) / L)} := by
  sorry

/-- **Lemma 4.** At least `n_L = #(𝒵(L) ∩ B(ξ, (R - t)/L))` eigenvalues of `T_{L(1+ρ), A_L}` are at
least
`δ = C β_ε(1/(1+ρ))²`; `t₁` and `C` do not depend on `ε`, `ρ`, `R`, `L`, `ξ`. -/
theorem lemma4 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsInterpolating μ S.E Z) :
    ∃ t₁ C : ℝ, 0 < t₁ ∧ 0 < C ∧ ∀ t : ℝ, t₁ ≤ t → ∀ ε : ℝ, ∀ β : ℝ → ℝ, IsCutoff ε β →
      ∀ ρ : ℝ, 0 < ρ →
      0 < β (1 / (1 + ρ)) → ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
        Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R - t) / L)} ≤
          Nat.card {i // C * β (1 / (1 + ρ)) ^ 2 ≤
            (S.isHermitian_concMatrix β (L * (1 + ρ)) (Metric.ball ξ (R / L))).eigenvalues i} := by
  sorry

end SpectralSystem.IsLocalized

end BL
