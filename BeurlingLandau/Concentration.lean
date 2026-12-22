/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Estimates
public import BeurlingLandau.LinAlg

/-!
# Concentration operators

Sections 4.1, 4.2 and 4.4: the classical and the modified concentration operators, their matrices
in the basis `φ_i`,
the traces, the estimates (8)–(11), Lemma 5 and Proposition 3.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (S : SpectralSystem M μ)

/-- **Definition 5.** The classical concentration operator (7). -/
noncomputable def concentration (L : ℝ) (A : Set M) (f : M →
    ℝ) (z : M) : ℝ := ∫ w in A, S.K L z w * f w ∂μ

/-- **Definition 6.** The modified concentration operator `T f = B(χ_A · B f)`, where `B` has the
multiplier `β`. -/
noncomputable def modConcentration (β : ℝ → ℝ) (L : ℝ) (A : Set M) (f : M → ℝ) : M → ℝ :=
  S.transform β L (A.indicator (S.transform β L f))

/-- The matrix of the modified concentration operator in the basis `φ_i`, `λ_i ≤ L`. For `β = 1` it
is the matrix
`D_L = (∫_A φ_i φ_j)` of the classical operator. -/
noncomputable def concMatrix (β : ℝ → ℝ) (L : ℝ) (A : Set M) : Matrix (S.idx L) (S.idx L) ℝ :=
  Matrix.of fun i j ↦ β (S.lam i / L) * β (S.lam j / L) * ∫ x in A, S.φ i x * S.φ j x ∂μ

variable {A : Set M}

theorem isHermitian_concMatrix (β : ℝ →
    ℝ) (L : ℝ) (A : Set M) : (S.concMatrix β L A).IsHermitian := by
  sorry

theorem modConcentration_sum (β : ℝ → ℝ) (L : ℝ) (hA : MeasurableSet A) (c : S.idx L → ℝ) (z : M) :
    S.modConcentration β L A (fun x ↦ ∑ i : S.idx L, c i * S.φ i x) z =
      ∑ i : S.idx L, (S.concMatrix β L A).mulVec c i * S.φ i z := by
  sorry

theorem concentration_sum (L : ℝ) (hA : MeasurableSet A) (c : S.idx L → ℝ) (z : M) :
    S.concentration L A (fun x ↦ ∑ i : S.idx L, c i * S.φ i x) z =
      ∑ i : S.idx L, (S.concMatrix (fun _ ↦ 1) L A).mulVec c i * S.φ i z := by
  sorry

/-- `⟨T f, f⟩ = ∫_A |B f|²`. -/
theorem dotProduct_concMatrix_mulVec (β : ℝ → ℝ) (L : ℝ) (hA : MeasurableSet A) (c : S.idx L → ℝ) :
    c ⬝ᵥ (S.concMatrix β L A).mulVec c = ∫ x in A, (∑ i : S.idx L,
      β (S.lam i / L) * c i * S.φ i x) ^ 2 ∂μ := by
  sorry

theorem eigenvalues_concMatrix_nonneg (β : ℝ → ℝ) (L : ℝ) (hA : MeasurableSet A) (i : S.idx L) :
    0 ≤ (S.isHermitian_concMatrix β L A).eigenvalues i := by
  sorry

theorem eigenvalues_concMatrix_le_one {β : ℝ →
    ℝ} (hβ : ∀ x, |β x| ≤ 1) (L : ℝ) (hA : MeasurableSet A) (i : S.idx L) :
    (S.isHermitian_concMatrix β L A).eigenvalues i ≤ 1 := by
  sorry

/-- `tr T = ∫_A B̃(z, z)`, where `B̃` has the multiplier `β²`. -/
theorem trace_concMatrix (β : ℝ → ℝ) (L : ℝ) (hA : MeasurableSet A) :
    (S.concMatrix β L A).trace = ∫ z in A, S.kernel (fun x ↦ β x ^ 2) L z z ∂μ := by
  sorry

/-- `tr (T ∘ T) = ∫∫_{A × A} |B̃(z, w)|²`. -/
theorem trace_concMatrix_mul (β : ℝ → ℝ) (L : ℝ) (hA : MeasurableSet A) :
    (S.concMatrix β L A * S.concMatrix β L A).trace =
      ∫ z in A, ∫ w in A, S.kernel (fun x ↦ β x ^ 2) L z w ^ 2 ∂μ ∂μ := by
  sorry

/-- `tr K_A^{L(1-ε)} ≤ tr T ≤ tr K_A^L`. -/
theorem trace_concMatrix_bounds {ε L : ℝ} (hL : 0 < L) {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) (hA : MeasurableSet A) :
    ∫ z in A, S.K (L * (1 - ε)) z z ∂μ ≤ (S.concMatrix β L A).trace ∧
      (S.concMatrix β L A).trace ≤ ∫ z in A, S.K L z z ∂μ := by
  sorry

/-- The decomposition `tr T - tr T² = I₁ + I₂` in the proof of Proposition 3, with the bound for
`I₁`. -/
theorem trace_sub_trace_sq_le {ε L : ℝ} (hL : 0 < L) {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) (hA : MeasurableSet A) :
    (S.concMatrix β L A).trace - (S.concMatrix β L A * S.concMatrix β L A).trace ≤
      ∫ z in A, (S.K L z z - S.K (L * (1 - ε)) z z) ∂μ +
        ∫ z in A, ∫ w in Aᶜ, S.kernel (fun x ↦ β x ^ 2) L z w ^ 2 ∂μ ∂μ := by
  sorry

namespace IsLocalized

variable [Nonempty M] {S} {m : ℕ}

/-- **Lemma 5**, for `L` large: `∫_B ∫_{M ∖ B} |∑ H(λ_i / L) φ_i(z) φ_i(w)|² ≤ C R^{m-1}` for `B =
B(ξ, R/L)`, with `C`
independent of `L`, `R` and `ξ`. See `lemma5_of_annulus` for all `L ≥ 1`. -/
theorem lemma5 (h : S.IsLocalized m) (hm : 1 ≤ m) {H : ℝ → ℝ} (hH : IsMultiplier H) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      ∫ z in Metric.ball ξ (R / L), ∫ w in (Metric.ball ξ (R / L))ᶜ,
        S.kernel H L z w ^ 2 ∂μ ∂μ ≤ C * R ^ (m - 1) := by
  sorry

/-- **Lemma 5** as in the paper, from the bound for the measure of all the annuli. -/
theorem lemma5_of_annulus (h : S.IsLocalized m) (hm : 1 ≤ m)
    (hann : ∃ C : ℝ, 0 < C ∧ ∀ (z : M) (r t : ℝ), 0 ≤ r → 0 < t →
      μ.real (Metric.ball z (r + t) \ Metric.ball z r) ≤ C * t * (r + t) ^ (m - 1))
    {H : ℝ → ℝ} (hH : IsMultiplier H) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 0 < R → ∀ ξ : M,
      ∫ z in Metric.ball ξ (R / L), ∫ w in (Metric.ball ξ (R / L))ᶜ,
        S.kernel H L z w ^ 2 ∂μ ∂μ ≤ C * R ^ (m - 1) := by
  sorry

/-- (8): `tr K_A^L = k_L vol(A) / vol(M) + o(1)` for `A = B(ξ, R/L)`, uniformly in `ξ`. -/
theorem trace_classical (h : S.IsLocalized m) {R : ℝ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      |∫ z in Metric.ball ξ (R / L), S.K L z z ∂μ -
        finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ| ≤ η := by
  sorry

/-- (12): `k_L vol(B(ξ, R/L)) / vol(M) ≃ R^m` for `L` large. -/
theorem exists_normalization_bounds (h : S.IsLocalized m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      c * R ^ m ≤ finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ ∧
      finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ ≤ C * R ^ m := by
  sorry

/-- (9): the trace of `T` is at least `((1 - ε)^m - η) k_L vol(A) / vol(M)` for `L` large. -/
theorem trace_lower (h : S.IsLocalized m) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) {R : ℝ}
    (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      ((1 - ε) ^ m - η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) ≤
        (S.concMatrix β L (Metric.ball ξ (R / L))).trace := by
  sorry

/-- (10) and (11): the trace of `T_{L(1+ρ), A_L}` is at most `((1 + ρ)^m + η) k_L vol(A_L) /
vol(M)` for `L` large. -/
theorem trace_upper (h : S.IsLocalized m) {ε : ℝ} {β : ℝ →
    ℝ} (hβ : IsCutoff ε β) {ρ : ℝ} (hρ : 0 ≤ ρ) {R : ℝ}
    (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (S.concMatrix β (L * (1 + ρ)) (Metric.ball ξ (R / L))).trace ≤
        ((1 + ρ) ^ m + η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ
          (R / L)) / μ.real Set.univ) := by
  sorry

/-- **Proposition 3**, both parts (`ρ = 0` is the first one). `C₁` depends only on the system, and
`C₂` does not depend
on `L`, `R` and `ξ`. The statement for `L` large is a form of the bound of the upper limit that is
uniform in `ξ`. -/
theorem proposition3 (h : S.IsLocalized m) (hm : 1 ≤ m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ β : ℝ → ℝ, IsCutoff ε β → ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
        let T := S.concMatrix β (L * (1 + ρ)) (Metric.ball ξ (R / L))
        T.trace - (T * T).trace ≤
          C₁ * (1 + ρ) ^ m * (1 - (1 - ε) ^ m) * R ^ m + C₂ * R ^ (m - 1) := by
  sorry

end IsLocalized

end SpectralSystem

end BL
