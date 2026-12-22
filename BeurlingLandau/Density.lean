/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.Technical

/-!
# The density theorem

Theorem 8 (Theorem 1 of the introduction) for a localized spectral system.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The part of the points in a ball of radius `(R + t) / L` outside the ball of radius `R / L`. -/
private theorem card_ball_le_add {n : ℕ} (x : Fin n → M) (ξ : M) (r r' : ℝ) :
    Nat.card {j // x j ∈ Metric.ball ξ r'} ≤ Nat.card {j // x j ∈ Metric.ball ξ r} +
      Nat.card {j // x j ∈ Metric.ball ξ r' ∧ x j ∉ Metric.ball ξ r} := by
  change {j | x j ∈ Metric.ball ξ r'}.ncard ≤ {j | x j ∈ Metric.ball ξ r}.ncard +
    {j | x j ∈ Metric.ball ξ r' ∧ x j ∉ Metric.ball ξ r}.ncard
  refine le_trans (Set.ncard_le_ncard (fun j hj ↦ ?_) (Set.toFinite _))
    (Set.ncard_union_le _ _)
  by_cases hr : x j ∈ Metric.ball ξ r
  · exact Or.inl hr
  · exact Or.inr ⟨hj, hr⟩

/-- There are arbitrarily small `ε > 0` with `1 - (1 - ε) ^ m` small. -/
private theorem exists_small_eps (m : ℕ) {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < a ∧ 1 - (1 - ε) ^ m < τ := by
  have hc : Tendsto (fun ε : ℝ ↦ 1 - (1 - ε) ^ m) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun ε : ℝ ↦ 1 - (1 - ε) ^ m) := by fun_prop
    simpa using this.tendsto 0
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 ∧ ε < a ∧ 1 - (1 - ε) ^ m < τ :=
    nhdsWithin_le_nhds ((gt_mem_nhds one_pos).and
      ((gt_mem_nhds ha).and (hc.eventually (gt_mem_nhds hτ))))
  obtain ⟨ε, hε, h0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h0, hε.1, hε.2.1, hε.2.2⟩

/-- The estimate behind the first part of Theorem 8: for a uniformly separated
Marcinkiewicz–Zygmund family, for each
`η > 0`, if `R` is large and then `L` is large, all the balls `B(ξ, R/L)` contain at least `(1 - η)
k_L vol(B) / vol(M)`
points. -/
theorem exists_count_lower (h : S.IsLocalized m) (hm : 1 ≤
    m) {Z : TriangularFamily M} (hsep : Z.UniformlySeparated)
    (hZ : IsMZ μ S.E Z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (1 - η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) ≤
        (Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) := by
  obtain ⟨s, hs, hsepZ⟩ := hsep
  obtain ⟨t, γ, ht, -, hγ1, h3⟩ := h.lemma3 ⟨s, hs, hsepZ⟩ hZ
  obtain ⟨c, C, hc, _, hnorm⟩ := h.exists_normalization_bounds
  obtain ⟨C₁, hC₁, hprop⟩ := h.proposition3 hm
  obtain ⟨C₄, -, hann⟩ := h.exists_card_annulus_le hm hs ht
  have : 0 < 1 - γ := by linarith
  obtain ⟨ε, hε0, hε1, -, hδ⟩ := exists_small_eps m
    (τ := min (η / 4) (η * c * (1 - γ) / (4 * C₁)))
    (lt_min (by positivity) (by positivity)) one_pos
  obtain ⟨β, hβ⟩ := exists_isCutoff hε0 hε1
  obtain ⟨C₂, -, hpr⟩ := hprop ε hε0 hε1 β hβ 0 le_rfl
  set K := C₂ / (1 - γ) + C₄ with hK
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 * K / (η * c))] with R hR1 hRK
  have hR0 : 0 < R := one_pos.trans_le hR1
  filter_upwards [eventually_ge_atTop 1, hnorm R hR0, hpr R hR1, hann R hR1,
    h.trace_lower hε1 hβ hR0 (η := η / 4) (by positivity)] with L hL1 hn hp ha htr ξ
  set A := Metric.ball ξ (R / L) with hA
  set Λ := (finrank ℝ (S.E L) : ℝ) * μ.real A / μ.real Set.univ
  set δ := 1 - (1 - ε) ^ m with hδdef
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  have hcΛ : c * R ^ m ≤ Λ := (hn ξ).1
  have hΛ0 : 0 ≤ Λ := (by positivity : 0 ≤ c * R ^ m).trans hcΛ
  set H := S.isHermitian_concMatrix β L A
  have hβ1 : ∀ x, |β x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hβ.nonneg x)]
    exact hβ.le_one x
  have h4 := trace_sub_le_card_eigenvalues_gt H (S.eigenvalues_concMatrix_nonneg β L A)
    (S.eigenvalues_concMatrix_le_one hβ1 L A) hγ1
  have h5 : (Nat.card {i // γ < H.eigenvalues i} : ℝ) ≤
      (Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R + t) / L)} : ℝ) :=
    Nat.cast_le.2 (h3 t le_rfl ε β hβ L hL1 R hR0 ξ)
  have h6 : (Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R + t) / L)} : ℝ) ≤
      (Nat.card {j // Z.pt L j ∈ A} : ℝ) + C₄ * R ^ (m - 1) := by
    refine le_trans ?_ (add_le_add le_rfl (ha _ (Z.pt L) (hsepZ L hL1) ξ))
    exact_mod_cast card_ball_le_add (Z.pt L) ξ (R / L) ((R + t) / L)
  have h7 : ∀ L', L' = L * (1 + 0) →
      (S.concMatrix β L' A).trace - (S.concMatrix β L' A * S.concMatrix β L' A).trace ≤
        C₁ * δ * R ^ m + C₂ * R ^ (m - 1) := by
    rintro _ rfl
    refine (hp ξ).trans_eq ?_
    rw [add_zero, one_pow, mul_one]
  have h8 : ((1 - ε) ^ m - η / 4) * Λ ≤ (S.concMatrix β L A).trace := htr ξ
  have h9 : 1 / (1 - γ) * ((S.concMatrix β L A).trace -
      (S.concMatrix β L A * S.concMatrix β L A).trace) ≤
      1 / (1 - γ) * (C₁ * δ * R ^ m + C₂ * R ^ (m - 1)) :=
    mul_le_mul_of_nonneg_left (h7 L (by ring)) (by positivity)
  have hmain : 1 / (1 - γ) * (C₁ * δ * R ^ m) ≤ η / 4 * Λ := by
    have h10 : δ ≤ η * c * (1 - γ) / (4 * C₁) := hδ.le.trans (min_le_right _ _)
    calc 1 / (1 - γ) * (C₁ * δ * R ^ m)
        ≤ 1 / (1 - γ) * (C₁ * (η * c * (1 - γ) / (4 * C₁)) * R ^ m) := by gcongr
      _ = η / 4 * (c * R ^ m) := by field_simp
      _ ≤ η / 4 * Λ := mul_le_mul_of_nonneg_left hcΛ (by positivity)
  have hrest : K * R ^ (m - 1) ≤ η / 4 * Λ := by
    have h10 : K ≤ η / 4 * c * R := by
      rw [div_le_iff₀ (by positivity)] at hRK
      linarith
    calc K * R ^ (m - 1) ≤ η / 4 * c * R * R ^ (m - 1) :=
          mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = η / 4 * (c * R ^ m) := by
          rw [← mul_pow_sub_one (show m ≠ 0 by lia) R]
          ring
      _ ≤ η / 4 * Λ := mul_le_mul_of_nonneg_left hcΛ (by positivity)
  have hsplit : 1 / (1 - γ) * (C₁ * δ * R ^ m + C₂ * R ^ (m - 1)) + C₄ * R ^ (m - 1) =
      1 / (1 - γ) * (C₁ * δ * R ^ m) + K * R ^ (m - 1) := by
    rw [hK]
    ring
  have hpow : (1 - η / 4) * Λ ≤ (1 - ε) ^ m * Λ := by
    refine mul_le_mul_of_nonneg_right ?_ hΛ0
    have : δ ≤ η / 4 := hδ.le.trans (min_le_left _ _)
    linarith
  linarith

/-- The estimate behind the second part of Theorem 8. -/
theorem exists_count_upper (h : S.IsLocalized m) (hm : 1 ≤ m) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ S.E Z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      (Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) ≤
        (1 + η) * (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ) := by
  obtain ⟨s, hs, hsepZ⟩ := h.proposition1 hZ
  obtain ⟨t, C, ht, hC, h4⟩ := h.lemma4 hZ
  obtain ⟨c, C', hc, _, hnorm⟩ := h.exists_normalization_bounds
  obtain ⟨C₁, hC₁, hprop⟩ := h.proposition3 hm
  obtain ⟨C₄, hC₄, hann⟩ := h.exists_card_annulus_le hm hs ht
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (1 + ρ) ^ m < 1 + η / 4 := by
    have hc' : Tendsto (fun ρ : ℝ ↦ (1 + ρ) ^ m) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun ρ : ℝ ↦ (1 + ρ) ^ m) := by fun_prop
      simpa using this.tendsto 0
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (1 + ρ) ^ m < 1 + η / 4 :=
      nhdsWithin_le_nhds (hc'.eventually (gt_mem_nhds (by linarith)))
    obtain ⟨ρ, hρ, h0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h0, hρ⟩
  set P := (1 + ρ) ^ m
  have hP0 : 0 < P := by positivity
  obtain ⟨ε, hε0, hε1, hερ, hδ⟩ := exists_small_eps m (τ := η * c * C / (4 * C₁ * P))
    (a := ρ / (1 + ρ)) (by positivity) (by positivity)
  obtain ⟨β, hβ⟩ := exists_isCutoff hε0 hε1
  have hβ1 : β (1 / (1 + ρ)) = 1 := by
    refine hβ.eq_one _ ?_
    rw [abs_of_pos (by positivity)]
    have : 1 / (1 + ρ) = 1 - ρ / (1 + ρ) := by
      field_simp
      ring
    linarith
  obtain ⟨C₂, -, hpr⟩ := hprop ε hε0 hε1 β hβ ρ hρ0.le
  set K := C₂ / C + C₄ with hK
  filter_upwards [eventually_ge_atTop (t + 1), eventually_ge_atTop (4 * K / (η * c))]
    with R hRt hRK
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hRt1 : 1 ≤ R - t := by linarith
  filter_upwards [eventually_ge_atTop 1, hnorm R hR0, hpr R hR1, hann (R - t) hRt1,
    h.trace_upper hβ hρ0.le hR0 (η := η / 4) (by positivity)] with L hL1 hn hp ha htr ξ
  set A := Metric.ball ξ (R / L) with hA
  set Λ := (finrank ℝ (S.E L) : ℝ) * μ.real A / μ.real Set.univ
  set δ := 1 - (1 - ε) ^ m with hδdef
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  have hcΛ : c * R ^ m ≤ Λ := (hn ξ).1
  have hΛ0 : 0 ≤ Λ := (by positivity : 0 ≤ c * R ^ m).trans hcΛ
  set H := S.isHermitian_concMatrix β (L * (1 + ρ)) A
  have hβ1' : ∀ x, |β x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hβ.nonneg x)]
    exact hβ.le_one x
  have h5 := card_eigenvalues_ge_le_trace_add H
    (S.eigenvalues_concMatrix_nonneg β (L * (1 + ρ)) A)
    (S.eigenvalues_concMatrix_le_one hβ1' (L * (1 + ρ)) A) hC
  have h6 := h4 t le_rfl ε β hβ ρ hρ0 (by rw [hβ1]; exact one_pos) L hL1 R hR0 ξ
  rw [hβ1, one_pow, mul_one] at h6
  have h6' : (Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R - t) / L)} : ℝ) ≤
      (Nat.card {i // C ≤ H.eigenvalues i} : ℝ) := Nat.cast_le.2 h6
  have h7 : (Nat.card {j // Z.pt L j ∈ A} : ℝ) ≤
      (Nat.card {j // Z.pt L j ∈ Metric.ball ξ ((R - t) / L)} : ℝ) + C₄ * R ^ (m - 1) := by
    have h8 := ha _ (Z.pt L) (hsepZ L hL1) ξ
    rw [sub_add_cancel] at h8
    have h9 : C₄ * (R - t) ^ (m - 1) ≤ C₄ * R ^ (m - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC₄.le
    refine le_trans ?_ (add_le_add le_rfl (h8.trans h9))
    exact_mod_cast card_ball_le_add (Z.pt L) ξ ((R - t) / L) (R / L)
  have h8 := hp ξ
  have h9 : (S.concMatrix β (L * (1 + ρ)) A).trace ≤ (P + η / 4) * Λ := htr ξ
  have h10 : 1 / C * ((S.concMatrix β (L * (1 + ρ)) A).trace -
      (S.concMatrix β (L * (1 + ρ)) A * S.concMatrix β (L * (1 + ρ)) A).trace) ≤
      1 / C * (C₁ * P * δ * R ^ m + C₂ * R ^ (m - 1)) :=
    mul_le_mul_of_nonneg_left h8 (by positivity)
  have hmain : 1 / C * (C₁ * P * δ * R ^ m) ≤ η / 4 * Λ := by
    calc 1 / C * (C₁ * P * δ * R ^ m)
        ≤ 1 / C * (C₁ * P * (η * c * C / (4 * C₁ * P)) * R ^ m) := by gcongr
      _ = η / 4 * (c * R ^ m) := by field_simp
      _ ≤ η / 4 * Λ := mul_le_mul_of_nonneg_left hcΛ (by positivity)
  have hrest : K * R ^ (m - 1) ≤ η / 4 * Λ := by
    have h11 : K ≤ η / 4 * c * R := by
      rw [div_le_iff₀ (by positivity)] at hRK
      linarith
    calc K * R ^ (m - 1) ≤ η / 4 * c * R * R ^ (m - 1) :=
          mul_le_mul_of_nonneg_right h11 (by positivity)
      _ = η / 4 * (c * R ^ m) := by
          rw [← mul_pow_sub_one (show m ≠ 0 by lia) R]
          ring
      _ ≤ η / 4 * Λ := mul_le_mul_of_nonneg_left hcΛ (by positivity)
  have hsplit : 1 / C * (C₁ * P * δ * R ^ m + C₂ * R ^ (m - 1)) + C₄ * R ^ (m - 1) =
      1 / C * (C₁ * P * δ * R ^ m) + K * R ^ (m - 1) := by
    rw [hK]
    ring
  have hpow : (P + η / 4) * Λ ≤ (1 + η / 2) * Λ :=
    mul_le_mul_of_nonneg_right (by linarith) hΛ0
  have : 0 ≤ η * Λ := mul_nonneg hη.le hΛ0
  linarith

/-- For `R` large and then `L` large, the quotient of Definition 4 is the number of points in the
ball divided by `k_L vol(B) / vol(M)`, and the latter is positive. -/
private theorem eventually_densityQuotient_eq (h : S.IsLocalized m) (Z : TriangularFamily M) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∀ ξ : M,
      0 < finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ ∧
      densityQuotient μ S.E Z R L ξ = ENNReal.ofReal
        ((Nat.card {j // Z.pt L j ∈ Metric.ball ξ (R / L)} : ℝ) /
          (finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ)) := by
  obtain ⟨c, C, hc, _, hnorm⟩ := h.exists_normalization_bounds
  obtain ⟨ck, Ck, hck, _, hk⟩ := h.exists_finrank_bounds
  filter_upwards [eventually_gt_atTop 0] with R hR
  filter_upwards [eventually_ge_atTop 1, hnorm R hR] with L hL hn ξ
  have hL0 : 0 < L := one_pos.trans_le hL
  have hΛ : 0 < finrank ℝ (S.E L) * μ.real (Metric.ball ξ (R / L)) / μ.real Set.univ :=
    (by positivity : 0 < c * R ^ m).trans_le (hn ξ).1
  refine ⟨hΛ, ?_⟩
  have hk0 : (0 : ℝ) < finrank ℝ (S.E L) := (mul_pos hck (pow_pos hL0 m)).trans_le (hk L hL).1
  have hu : 0 < μ.real (Set.univ : Set M) := h.measure_univ_pos
  have hb : 0 < μ.real (Metric.ball ξ (R / L)) := by
    refine measureReal_nonneg.lt_of_ne' fun h0 ↦ ?_
    rw [h0, mul_zero, zero_div] at hΛ
    exact lt_irrefl _ hΛ
  have e : ∀ A : Set M, μ A = ENNReal.ofReal (μ.real A) := fun A ↦
    (ofReal_measureReal (measure_ne_top μ A)).symm
  rw [densityQuotient, e (Metric.ball ξ (R / L)), e Set.univ, ← ENNReal.ofReal_natCast
    (Nat.card _), ← ENNReal.ofReal_natCast (finrank ℝ (S.E L)), ← ENNReal.ofReal_div_of_pos hk0,
    ← ENNReal.ofReal_div_of_pos hu, ← ENNReal.ofReal_div_of_pos (div_pos hb hu)]
  congr 1
  field_simp

theorem one_le_lowerDensity (h : S.IsLocalized m) (hm : 1 ≤
    m) {Z : TriangularFamily M} (hsep : Z.UniformlySeparated)
    (hZ : IsMZ μ S.E Z) : 1 ≤ lowerDensity μ S.E Z := by
  have key : ∀ η : ℝ, 0 < η → ENNReal.ofReal (1 - η) ≤ lowerDensity μ S.E Z := by
    intro η hη
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h.exists_count_lower hm hsep hZ hη, h.eventually_densityQuotient_eq Z]
      with R h1 h2
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h1, h2] with L h3 h4
    refine le_iInf fun ξ ↦ ?_
    rw [(h4 ξ).2]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (h4 ξ).1).2 (h3 ξ))
  have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 - η)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous (fun η : ℝ ↦ ENNReal.ofReal (1 - η)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- **Theorem 8**, first part. -/
theorem theorem8_sampling (h : S.IsLocalized m) (hm : 1 ≤
    m) {Z : TriangularFamily M} (hZ : IsMZ μ S.E Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ IsMZ μ S.E Z' ∧
      1 ≤ lowerDensity μ S.E Z' := by
  obtain ⟨Z', hsub, hsep, hMZ⟩ := h.theorem5 hZ
  exact ⟨Z', hsub, hsep, hMZ, h.one_le_lowerDensity hm hsep hMZ⟩

/-- **Theorem 8**, second part. -/
theorem theorem8_interpolation (h : S.IsLocalized m) (hm : 1 ≤ m) {Z : TriangularFamily M}
    (hZ : IsInterpolating μ S.E Z) : Z.UniformlySeparated ∧ upperDensity μ S.E Z ≤ 1 := by
  refine ⟨h.proposition1 hZ, ?_⟩
  have key : ∀ η : ℝ, 0 < η → upperDensity μ S.E Z ≤ ENNReal.ofReal (1 + η) := by
    intro η hη
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h.exists_count_upper hm hZ hη, h.eventually_densityQuotient_eq Z]
      with R h1 h2
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h1, h2] with L h3 h4
    refine iSup_le fun ξ ↦ ?_
    rw [(h4 ξ).2]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (h4 ξ).1).2 (h3 ξ))
  have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end SpectralSystem.IsLocalized

end BL
