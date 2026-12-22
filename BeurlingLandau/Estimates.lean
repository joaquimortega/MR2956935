/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Basics

/-!
# Estimates of sums and integrals of the decay function

Consequences of the volume of small balls and of the local Weyl law: `k_L ≃ L^m`, `K_L(z, z) ≃
L^m`, integrals of
`(1 + L d(z, w))^{-N}` over the space and outside a ball, and sums over separated points. The
points are given by a
finite type of indices, so that repeated points are allowed where the statement makes sense.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

theorem exists_volume_le (h : S.IsLocalized m) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ z : M, μ.real (Metric.ball z r) ≤ C * r ^ m := by
  sorry

theorem exists_le_volume (h : S.IsLocalized m) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : M, c * r ^ m ≤ μ.real (Metric.ball z r) := by
  sorry

theorem measure_univ_pos (h : S.IsLocalized m) : 0 < μ.real Set.univ := by
  sorry

theorem exists_diag_bounds (h : S.IsLocalized m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ z : M, c * L ^ m ≤ S.K L z z ∧ S.K L z z ≤ C * L ^ m := by
  sorry

/-- The kernel of a cut-off with `ε = 1/2` is at least `c L^m` on the diagonal. -/
theorem exists_le_kernel_diag (h : S.IsLocalized m) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ → ℝ, IsCutoff (1 / 2) β → ∀ L : ℝ, 1 ≤ L → ∀ z : M,
      c * L ^ m ≤ S.kernel β L z z := by
  sorry

theorem exists_finrank_bounds (h : S.IsLocalized m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      c * L ^ m ≤ (finrank ℝ (S.E L) : ℝ) ∧ (finrank ℝ (S.E L) : ℝ) ≤ C * L ^ m := by
  sorry

/-- (2) of Section 1, with `o(L^m)`: `k_L = κ vol(M) L^m + o(L^m)` with the constant `κ` of the
local Weyl law. -/
theorem tendsto_finrank {κ : ℝ}
    (hκ : ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ z : M, |S.K L z z - κ * L ^ m| ≤ η * L ^ m) :
    Tendsto (fun L : ℝ ↦ (finrank ℝ (S.E L) : ℝ) / L ^ m) atTop (𝓝 (κ * μ.real Set.univ)) := by
  sorry

/-- `∫_{d(z, w) ≥ ρ/L} L^m (1 + L d(z, w))^{-N} dμ(z) ≤ C (1 + ρ)^{-(N - m)}` for `N > m`. -/
theorem exists_integral_decay_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ ρ : ℝ, 0 ≤ ρ → ∀ w : M,
      ∫ z in {z | ρ / L ≤ dist z w}, L ^ m / (1 + L * dist z w) ^ N ∂μ ≤ C / (1 + ρ) ^ (N - m) := by
  sorry

/-- Sums over points separated by `s / L`: `∑_{d(z_j, w) ≥ ρ/L} (1 + L d(z_j, w))^{-N} ≤ C (1 +
ρ)^{-(N - m)}`. -/
theorem exists_sum_decay_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j →
      s / L ≤ dist (x i) (x j)) →
      ∀ ρ : ℝ, 0 ≤ ρ → ∀ w : M,
        ∑ j with ρ / L ≤ dist (x j) w, 1 / (1 + L * dist (x j) w) ^ N ≤ C / (1 + ρ) ^ (N - m) := by
  sorry

/-- The sum in the claim (6): if the points are separated by `R / L` with `R ≥ 2`, then
`∑_{j ≠ k} (1 + L d(z_j, z_k))^{-N} ≤ C R^{-(N - m)}`, with `C` independent of `R`. -/
theorem exists_sum_offDiag_le (h : S.IsLocalized m) {N : ℕ} (hN : m < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 2 ≤ R → ∀ (n : ℕ) (x : Fin n → M),
      (∀ i j, i ≠ j → R / L ≤ dist (x i) (x j)) → ∀ k,
        ∑ j with j ≠ k, 1 / (1 + L * dist (x j) (x k)) ^ N ≤ C / R ^ (N - m) := by
  sorry

/-- The number of separated points in a ball. -/
theorem exists_card_ball_le (h : S.IsLocalized m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (n : ℕ) (x : Fin n → M), (∀ i j, i ≠ j →
      s / L ≤ dist (x i) (x j)) →
      ∀ R : ℝ, 0 < R → ∀ w : M,
        (Nat.card {j // x j ∈ Metric.ball w (R / L)} : ℝ) ≤ C * (1 + R) ^ m := by
  sorry

/-- The number of separated points in an annulus of width `t / L` (Remarks 7 and 8): for each `R`,
if `L` is large, it
is at most `C R^{m-1}`, with `C` independent of `R` and `L`. -/
theorem exists_card_annulus_le (h : S.IsLocalized m) (hm : 1 ≤
    m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ L : ℝ in atTop, ∀ (n : ℕ) (x : Fin n → M),
      (∀ i j, i ≠ j → s / L ≤ dist (x i) (x j)) → ∀ ξ : M,
        (Nat.card {j // x j ∈ Metric.ball ξ ((R + t) / L) ∧
          x j ∉ Metric.ball ξ (R / L)} : ℝ) ≤ C * R ^ (m - 1) := by
  sorry

end SpectralSystem.IsLocalized

/-- Interpolation between `L¹` and `L^∞` (Riesz–Thorin) for an operator `v ↦ ∑_j a(·, j) v_j` with
`∑_j |a(x, j)| ≤ A` and `∫ |a(·, j)| ≤ B`. The hypothesis `0 ≤ A` is needed if `X` is empty. -/
theorem integral_sq_sum_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {n : ℕ} {a : X →
    Fin n → ℝ}
    (ha : ∀ j, Integrable (fun x ↦ a x j) ν) {A B : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, ∑ j, |a x j| ≤ A)
    (hB : ∀ j, ∫ x, |a x j| ∂ν ≤ B) (v : Fin n → ℝ) :
    ∫ x, (∑ j, a x j * v j) ^ 2 ∂ν ≤ A * B * ∑ j, v j ^ 2 := by
  sorry

end BL
