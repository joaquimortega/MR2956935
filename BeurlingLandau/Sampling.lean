/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BeurlingLandau.PlancherelPolya

/-!
# Marcinkiewicz–Zygmund families

Section 3.2: a Marcinkiewicz–Zygmund family contains a uniformly separated one (Theorem 5),
stability under small perturbations (Theorem 6), and very dense families (Theorem 7).

## Implementation notes

The separated subfamilies are maximal `ε/L`-separated sets of indices. In `theorem7` the hypothesis
`ε ≤ ε₀` is not needed: the subfamily exists for every `ε > 0`.
-/

@[expose] public section

open MeasureTheory Module Filter
open scoped ContDiff ENNReal Topology

namespace BL

namespace SpectralSystem.IsLocalized

variable {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M]
  [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {S : SpectralSystem M μ} {m : ℕ}

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- A maximal `r`-separated subset of a finite family of points: every point of the family is at
distance less than `r` of a point of the subset. -/
private theorem exists_maximal_separated {n : ℕ} (x : Fin n → M) {r : ℝ} (hr : 0 < r) :
    ∃ J : Finset (Fin n), (∀ i ∈ J, ∀ j ∈ J, i ≠ j → r ≤ dist (x i) (x j)) ∧
      ∃ p : Fin n → Fin n, (∀ i, p i ∈ J) ∧ ∀ i, dist (x i) (x (p i)) < r := by
  set T : Finset (Finset (Fin n)) := Finset.univ.powerset.filter
    fun J ↦ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → r ≤ dist (x i) (x j) with hT
  have hne : T.Nonempty := ⟨∅, by simp [hT]⟩
  obtain ⟨J, hJ, hmax⟩ := T.exists_max_image Finset.card hne
  have hJsep := (Finset.mem_filter.1 hJ).2
  have hcov : ∀ i, ∃ j ∈ J, dist (x i) (x j) < r := by
    intro i
    by_contra hcon
    push Not at hcon
    have hiJ : i ∉ J := fun hi ↦ by
      have := hcon i hi
      rw [dist_self] at this
      exact absurd hr this.not_gt
    have hins : insert i J ∈ T := by
      refine Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.subset_univ _), fun a ha b hb hab ↦ ?_⟩
      rcases Finset.mem_insert.1 ha with hai | haJ <;>
        rcases Finset.mem_insert.1 hb with hbi | hbJ
      · exact absurd (hai.trans hbi.symm) hab
      · rw [hai]
        exact hcon b hbJ
      · rw [hbi, dist_comm]
        exact hcon a haJ
      · exact hJsep a haJ b hbJ hab
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hiJ] at this
    omega
  choose p hpJ hp using hcov
  exact ⟨J, hJsep, p, hpJ, hp⟩

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- For all `L ≥ 1` at once: maximal `ε/L`-separated sets of indices of the generations of `Z`. -/
private theorem exists_maximal_separated_family (Z : TriangularFamily M) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : (L : ℝ) → Finset (Fin (Z.card L)), ∀ L : ℝ, 1 ≤ L →
      (∀ i ∈ J L, ∀ j ∈ J L, i ≠ j → ε / L ≤ dist (Z.pt L i) (Z.pt L j)) ∧
      ∃ p : Fin (Z.card L) → Fin (Z.card L),
        (∀ i, p i ∈ J L) ∧ ∀ i, dist (Z.pt L i) (Z.pt L (p i)) < ε / L := by
  have hex : ∀ L : ℝ, ∃ J : Finset (Fin (Z.card L)), 1 ≤ L →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ε / L ≤ dist (Z.pt L i) (Z.pt L j)) ∧
      ∃ p : Fin (Z.card L) → Fin (Z.card L),
        (∀ i, p i ∈ J) ∧ ∀ i, dist (Z.pt L i) (Z.pt L (p i)) < ε / L := by
    intro L
    by_cases hL : 1 ≤ L
    · obtain ⟨J, hJ⟩ := exists_maximal_separated (Z.pt L)
        (div_pos hε (lt_of_lt_of_le one_pos hL))
      exact ⟨J, fun _ ↦ hJ⟩
    · exact ⟨∅, fun h ↦ absurd h hL⟩
  choose J hJ using hex
  exact ⟨J, hJ⟩

/-- The subfamily of `Z` given by a finite set of indices in each generation. -/
private noncomputable def subfamily (Z : TriangularFamily M)
    (J : (L : ℝ) → Finset (Fin (Z.card L))) :
    TriangularFamily M where
  card L := (J L).card
  pt L j := Z.pt L ((J L).equivFin.symm j).val

omit [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- Sums over a subfamily are sums over its set of indices. -/
private theorem sum_subfamily (Z : TriangularFamily M) (J : (L : ℝ) → Finset (Fin (Z.card L)))
    (L : ℝ) (g : M → ℝ) :
    ∑ j, g ((subfamily Z J).pt L j) = ∑ i ∈ J L, g (Z.pt L i) := by
  rw [← Finset.sum_coe_sort (J L)]
  exact (J L).equivFin.symm.sum_comp fun i : J L ↦ g (Z.pt L i.val)

omit [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- `subfamily Z J` is a subfamily of `Z`. -/
private theorem isSubfamily_subfamily (Z : TriangularFamily M)
    (J : (L : ℝ) → Finset (Fin (Z.card L))) : (subfamily Z J).IsSubfamily Z := fun L _ ↦
  ⟨(J L).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _), fun _ ↦ rfl⟩

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- A subfamily is separated if its sets of indices are. -/
private theorem isSeparated_subfamily (Z : TriangularFamily M)
    (J : (L : ℝ) → Finset (Fin (Z.card L))) {r : ℝ}
    (h : ∀ L : ℝ, 1 ≤ L → ∀ i ∈ J L, ∀ j ∈ J L, i ≠ j → r / L ≤ dist (Z.pt L i) (Z.pt L j)) :
    (subfamily Z J).IsSeparated r := fun L hL j k hjk ↦
  h L hL _ ((J L).equivFin.symm j).property _ ((J L).equivFin.symm k).property
    fun heq ↦ hjk ((J L).equivFin.symm.injective (Subtype.ext heq))

omit [Nonempty M] in
/-- The condition `m_L ≥ k_L` of Definition 2 follows from the lower inequality. -/
theorem finrank_le_card_of_le {L : ℝ} {n : ℕ} {x : Fin n → M} {C : ℝ}
    (hC : ∀ f ∈ S.E L, ∫ y, f y ^ 2 ∂μ ≤ C * ∑ j, f (x j) ^ 2) : finrank ℝ (S.E L) ≤ n := by
  let ev : S.E L →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun j ↦ (LinearMap.proj (x j)).comp (S.E L).subtype
  have hinj : Function.Injective ev := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun f hf ↦ ?_)
    have h0 : ∀ j, (f : M → ℝ) (x j) = 0 := fun j ↦ congrFun hf j
    have h1 := hC f f.property
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h1
    exact Subtype.ext (S.eq_zero_of_integral_sq_nonpos f.property h1)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

omit [Nonempty M] in
/-- A criterion for `L²`-Marcinkiewicz–Zygmund families with two constants. -/
private theorem isMZ_of_bounds {Z : TriangularFamily M} {A B : ℝ}
    (hA : 0 < A)
    (hup : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L,
      (1 / (finrank ℝ (S.E L) : ℝ)) * ∑ j, f (Z.pt L j) ^ 2 ≤ A * ∫ x, f x ^ 2 ∂μ)
    (hlow : ∀ L : ℝ, 1 ≤ L → ∀ f ∈ S.E L,
      ∫ x, f x ^ 2 ∂μ ≤ B / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2) :
    IsMZ μ S.E Z := by
  refine ⟨fun L hL ↦ finrank_le_card_of_le (hlow L hL), max A B, lt_max_of_lt_left hA,
    fun L hL f hf ↦ ⟨?_, ?_⟩⟩
  · have hC : 0 < max A B := lt_max_of_lt_left hA
    have h1 := (hup L hL f hf).trans (mul_le_mul_of_nonneg_right (le_max_left A B)
      (integral_nonneg fun y ↦ sq_nonneg _))
    rw [← inv_mul_le_iff₀ hC] at h1
    refine le_trans (le_of_eq ?_) h1
    ring
  · refine (hlow L hL f hf).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    gcongr
    exact le_max_right _ _

omit [Nonempty M] [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ] in
/-- The upper inequality from the upper inequality of an `IsMZ` family. -/
private theorem plancherelPolya_of_isMZ {Z : TriangularFamily M} (hZ : IsMZ μ S.E Z) :
    PlancherelPolya μ S.E Z := by
  obtain ⟨-, C, hC, hineq⟩ := hZ
  refine ⟨C, hC, fun L hL f hf ↦ ?_⟩
  have h1 := (hineq L hL f hf).1
  rw [← inv_mul_le_iff₀ hC]
  refine le_trans (le_of_eq ?_) h1
  ring

/-- **Theorem 5.** -/
theorem theorem5 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsMZ μ S.E Z) :
    ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ IsMZ μ S.E Z' := by
  classical
  have hPP := plancherelPolya_of_isMZ hZ
  obtain ⟨K, s, hs, hcol⟩ := (h.theorem3 Z).2 hPP
  obtain ⟨N, δ, hδ, hball⟩ := h.exists_card_ball_le_of_plancherelPolya hPP
  obtain ⟨C2, hC2, hosc⟩ := h.exists_sum_osc_le_colour hs K
  obtain ⟨A, hA, hup⟩ := hPP
  obtain ⟨-, C, hC, hineq⟩ := hZ
  set ε : ℝ := min (min δ 1) (Real.sqrt (1 / (4 * C * C2)))
  have hε0 : 0 < ε := lt_min (lt_min hδ one_pos) (Real.sqrt_pos.2 (by positivity))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hsmall : 2 * C * C2 * ε ^ 2 ≤ 1 / 2 := by
    have h1 := mul_sq_le_of_le_sqrt (A := C * C2) (mul_pos hC hC2) hε0.le
      (by rw [← mul_assoc]; exact min_le_right _ _)
    linarith
  obtain ⟨J, hJ⟩ := exists_maximal_separated_family Z hε0
  refine ⟨subfamily Z J, isSubfamily_subfamily Z J,
    ⟨ε, hε0, isSeparated_subfamily Z J fun L hL ↦ (hJ L hL).1⟩, ?_⟩
  refine isMZ_of_bounds hA (B := 4 * C * (N + 1)) (fun L hL f hf ↦ ?_) (fun L hL f hf ↦ ?_)
  · rw [sum_subfamily Z J L fun y ↦ f y ^ 2]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hup L hL f hf)
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
  rw [sum_subfamily Z J L fun y ↦ f y ^ 2]
  have : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨p, hpJ, hp⟩ := (hJ L hL).2
  obtain ⟨col, hsep⟩ := hcol L hL
  set k : ℝ := (finrank ℝ (S.E L) : ℝ) with hk
  set I : ℝ := ∫ x, f x ^ 2 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ sq_nonneg _
  set T : ℝ := ∑ i ∈ J L, f (Z.pt L i) ^ 2 with hT
  have : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hosc' := hosc L hL _ (Z.pt L) (fun j ↦ Z.pt L (p j)) col hsep ε hε0.le hε1
    (fun j ↦ (hp j).le) f hf
  rw [← hk, ← hI] at hosc'
  have hcount : ∑ j, f (Z.pt L (p j)) ^ 2 ≤ N * T := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := J L) (fun i _ ↦ hpJ i), hT,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ f (Z.pt L i) ^ 2)
      (fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]), Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 := hball L hL (Z.pt L i)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun j hj ↦ ?_) h1)
    have h2 := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Metric.mem_ball.2 ?_⟩
    rw [← h2]
    exact (hp j).trans_le (by gcongr)
  have hsplit : ∑ j, f (Z.pt L j) ^ 2 ≤ 2 * ∑ j, f (Z.pt L (p j)) ^ 2
      + 2 * ∑ j, (f (Z.pt L j) - f (Z.pt L (p j))) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (f (Z.pt L j) - 2 * f (Z.pt L (p j)))]
  have h1 := (hineq L hL f hf).2
  rw [← hk, ← hI] at h1
  have hk0 : 0 ≤ 1 / k := by positivity
  have h2 : 1 / k * ∑ j, f (Z.pt L j) ^ 2 ≤ 2 * N * T / k + 2 * (C2 * ε ^ 2 * I) := by
    refine (mul_le_mul_of_nonneg_left hsplit hk0).trans ?_
    have h3 : 1 / k * (2 * ∑ j, f (Z.pt L (p j)) ^ 2) ≤ 2 * N * T / k := by
      rw [one_div_mul_eq_div, mul_assoc]
      gcongr
    linear_combination h3 + 2 * hosc'
  have h4 : I ≤ 2 * C * N * T / k + 2 * C * C2 * ε ^ 2 * I := by
    refine h1.trans ?_
    have h5 := mul_le_mul_of_nonneg_left h2 hC.le
    refine le_trans (le_of_eq (by ring)) (h5.trans_eq (by ring))
  have h6 : 2 * C * C2 * ε ^ 2 * I ≤ 1 / 2 * I := mul_le_mul_of_nonneg_right hsmall hI0
  have h7 : 4 * C * (N + 1) / k * T = 2 * (2 * C * N * T / k) + 4 * C * T / k := by ring
  have h8 : 0 ≤ 4 * C * T / k := by positivity
  linarith

/-- **Theorem 6.** -/
theorem theorem6 (h : S.IsLocalized m) {Z : TriangularFamily M} (hZ : IsMZ μ S.E Z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z' : (L : ℝ) → Fin (Z.card L) → M,
      (⟨Z.card, z'⟩ : TriangularFamily M).UniformlySeparated →
      (∀ L : ℝ, 1 ≤ L → ∀ j, dist (Z.pt L j) (z' L j) < ε / L) → IsMZ μ S.E ⟨Z.card, z'⟩ := by
  have hPP := plancherelPolya_of_isMZ hZ
  obtain ⟨K, s, hs, hcol⟩ := (h.theorem3 Z).2 hPP
  obtain ⟨C2, hC2, hosc⟩ := h.exists_sum_osc_le_colour hs K
  obtain ⟨-, C, hC, hineq⟩ := hZ
  set ε₀ : ℝ := min 1 (Real.sqrt (1 / (4 * C * C2)))
  have hε₀0 : 0 < ε₀ := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  refine ⟨ε₀, hε₀0, fun ε hε hεle z' hsep' hz' ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hsmall : 2 * C * C2 * ε ^ 2 ≤ 1 / 2 := by
    have h1 := mul_sq_le_of_le_sqrt (A := C * C2) (mul_pos hC hC2) hε.le
      (by rw [← mul_assoc]; exact hεle.trans (min_le_right _ _))
    linarith
  obtain ⟨s', hs', hsz'⟩ := hsep'
  obtain ⟨A, hA, hup⟩ := h.exists_sum_sq_le hs'
  refine isMZ_of_bounds hA (B := 4 * C) (fun L hL f hf ↦ hup L hL _ (z' L) (hsz' L hL) f hf)
    (fun L hL f hf ↦ ?_)
  change ∫ x, f x ^ 2 ∂μ ≤ 4 * C / (finrank ℝ (S.E L) : ℝ) * ∑ j : Fin (Z.card L), f (z' L j) ^ 2
  obtain ⟨col, hsep⟩ := hcol L hL
  set k : ℝ := (finrank ℝ (S.E L) : ℝ) with hk
  set I : ℝ := ∫ x, f x ^ 2 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ sq_nonneg _
  set T : ℝ := ∑ j, f (z' L j) ^ 2 with hT
  have hosc' := hosc L hL _ (Z.pt L) (z' L) col hsep ε hε.le hε1
    (fun j ↦ (hz' L hL j).le) f hf
  rw [← hk, ← hI] at hosc'
  have hsplit : ∑ j, f (Z.pt L j) ^ 2 ≤ 2 * T + 2 * ∑ j, (f (Z.pt L j) - f (z' L j)) ^ 2 := by
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (f (Z.pt L j) - 2 * f (z' L j))]
  have h1 := (hineq L hL f hf).2
  rw [← hk, ← hI] at h1
  have hk0 : 0 ≤ 1 / k := by positivity
  have h2 : 1 / k * ∑ j, f (Z.pt L j) ^ 2 ≤ 2 * T / k + 2 * (C2 * ε ^ 2 * I) := by
    refine (mul_le_mul_of_nonneg_left hsplit hk0).trans ?_
    linear_combination 2 * hosc'
  have h4 : I ≤ 2 * C * T / k + 2 * C * C2 * ε ^ 2 * I := by
    refine h1.trans ?_
    have h5 := mul_le_mul_of_nonneg_left h2 hC.le
    refine le_trans (le_of_eq (by ring)) (h5.trans_eq (by ring))
  have h6 : 2 * C * C2 * ε ^ 2 * I ≤ 1 / 2 * I := mul_le_mul_of_nonneg_right hsmall hI0
  have h7 : 4 * C / k * T = 2 * (2 * C * T / k) := by ring
  linarith

omit [CompactSpace M] [Nonempty M] in
/-- If the balls `B(x_j, r)` cover `M`, the points of `M` can be distributed measurably among the
indices `j`. -/
private theorem exists_measurable_choice {n : ℕ} (x : Fin n → M) {r : ℝ}
    (hcov : ∀ y, ∃ j, dist y (x j) < r) :
    ∃ ι : M → Fin n, (∀ j, MeasurableSet (ι ⁻¹' {j})) ∧ (∀ y, dist y (x (ι y)) < r) ∧
      ∀ j, ι ⁻¹' {j} ⊆ Metric.ball (x j) r := by
  have hcov' : ∀ y, (Finset.univ.filter fun j ↦ dist y (x j) < r).Nonempty := by
    intro y
    obtain ⟨j, hj⟩ := hcov y
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  -- the least index `ι y` of a point close to `y`
  set ι : M → Fin n := fun y ↦ (Finset.univ.filter fun j ↦ dist y (x j) < r).min' (hcov' y)
  have hιd : ∀ y, dist y (x (ι y)) < r := fun y ↦
    (Finset.mem_filter.1 (Finset.min'_mem _ (hcov' y))).2
  have hfiber : ∀ j, ι ⁻¹' {j} = Metric.ball (x j) r \
      ⋃ i ∈ Finset.univ.filter (· < j), Metric.ball (x i) r := by
    intro j
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Metric.mem_ball,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, not_exists,
      not_and]
    constructor
    · rintro rfl
      refine ⟨hιd y, fun i hi hd ↦ ?_⟩
      exact (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)).not_gt hi
    · rintro ⟨hj, hlt⟩
      refine le_antisymm (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
        (not_lt.1 fun hcon ↦ hlt _ hcon (hιd y))
  refine ⟨ι, fun j ↦ ?_, hιd, fun j ↦ (hfiber j).trans_subset Set.sdiff_subset⟩
  rw [hfiber]
  exact measurableSet_ball.diff (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball)

/-- A dense family with the upper inequality is a Marcinkiewicz–Zygmund family. -/
theorem exists_isMZ_of_isDense (h : S.IsLocalized m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Z : TriangularFamily M, Z.IsDense ε →
      PlancherelPolya μ S.E Z → IsMZ μ S.E Z := by
  obtain ⟨C3, hC3, hosc⟩ := h.exists_integral_osc_le
  obtain ⟨Cv, hCv, hvol⟩ := h.exists_volume_le
  obtain ⟨c, Ck, hc, _, hk⟩ := h.exists_finrank_bounds
  set ε₀ : ℝ := min 1 (Real.sqrt (1 / (4 * C3)))
  have hε₀0 : 0 < ε₀ := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  refine ⟨ε₀, hε₀0, fun ε hε hεle Z hdense ⟨A, hA, hup⟩ ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hsmall : 2 * C3 * ε ^ 2 ≤ 1 / 2 := by
    have h1 := mul_sq_le_of_le_sqrt hC3 hε.le (hεle.trans (min_le_right _ _))
    linarith
  refine isMZ_of_bounds hA (B := 4 * (Cv * Ck)) hup (fun L hL f hf ↦ ?_)
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hLm : 0 < L ^ m := pow_pos hL0 m
  have hkpos : 0 < (finrank ℝ (S.E L) : ℝ) := lt_of_lt_of_le (mul_pos hc hLm) (hk L hL).1
  obtain ⟨r, hr, hcov⟩ := hdense L hL
  obtain ⟨ι, hmeas, hιd, hfiber⟩ := exists_measurable_choice (Z.pt L) (r := ε / L) fun x ↦ by
    obtain ⟨j, hj⟩ := hcov x
    exact ⟨j, hj.trans_lt hr⟩
  have hιm : Measurable ι := measurable_to_countable' hmeas
  set p : M → M := fun x ↦ Z.pt L (ι x)
  have hpm : Measurable p := (measurable_of_finite (Z.pt L)).comp hιm
  have hfc := S.continuous_of_mem_E hf
  have h1 := hosc L hL p hpm ε hε.le hε1 (fun x ↦ (hιd x).le) f hf
  have hsum : ∀ x, f (p x) ^ 2
      = ∑ j, (ι ⁻¹' {j}).indicator (fun _ ↦ f (Z.pt L j) ^ 2) x := by
    intro x
    rw [Finset.sum_eq_single (ι x)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro j _ hj
      exact Set.indicator_of_notMem (by simpa using hj.symm) _
    · simp
  have hgi : Integrable (fun x ↦ f (p x) ^ 2) μ := by
    simp only [hsum]
    exact integrable_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hmeas j)
  have hg : ∫ x, f (p x) ^ 2 ∂μ
      ≤ Cv * Ck / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2 := by
    simp only [hsum]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_const _).indicator (hmeas j), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_indicator_const _ (hmeas j), smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 : μ.real (ι ⁻¹' {j}) ≤ Cv * (ε / L) ^ m :=
      (measureReal_mono (hfiber j)).trans (hvol _ (div_pos hε hL0) _)
    refine h2.trans ?_
    have h3 : (ε / L) ^ m ≤ 1 / L ^ m := by
      rw [div_pow]
      gcongr
      exact pow_le_one₀ hε.le hε1
    refine (mul_le_mul_of_nonneg_left h3 hCv.le).trans ?_
    rw [mul_one_div, div_le_div_iff₀ hLm hkpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk L hL).2 hCv.le
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖f x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range hfc.norm).bddAbove
    exact ⟨B, fun x ↦ hB ⟨x, rfl⟩⟩
  have hdi : Integrable (fun x ↦ (f x - f (p x)) ^ 2) μ := by
    refine Integrable.of_bound
      ((hfc.measurable.sub (hfc.measurable.comp hpm)).pow_const 2).aestronglyMeasurable
      ((B + B) ^ 2) (ae_of_all _ fun x ↦ ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _))) 2
  have h4 : ∫ x, f x ^ 2 ∂μ
      ≤ 2 * ∫ x, (f x - f (p x)) ^ 2 ∂μ + 2 * ∫ x, f (p x) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hdi.const_mul _) (hgi.const_mul _)]
    refine integral_mono (integrable_of_continuous_compact (hfc.pow 2))
      ((hdi.const_mul _).add (hgi.const_mul _)) fun x ↦ ?_
    change f x ^ 2 ≤ 2 * (f x - f (p x)) ^ 2 + 2 * f (p x) ^ 2
    nlinarith [sq_nonneg (f x - 2 * f (p x))]
  set I : ℝ := ∫ x, f x ^ 2 ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ sq_nonneg _
  have h6 : 2 * C3 * ε ^ 2 * I ≤ 1 / 2 * I := mul_le_mul_of_nonneg_right hsmall hI0
  have h7 : 4 * (Cv * Ck) / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2
      = 4 * (Cv * Ck / (finrank ℝ (S.E L) : ℝ) * ∑ j, f (Z.pt L j) ^ 2) := by ring
  linarith

/-- **Theorem 7.** An `ε`-dense family with `ε ≤ ε₀` has a uniformly separated subfamily that is
`2ε`-dense, and this subfamily is a Marcinkiewicz–Zygmund family if `2ε ≤ ε₀`. (`ε̃ = 2ε` in the
paper.) -/
theorem theorem7 (h : S.IsLocalized m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Z : TriangularFamily M, Z.IsDense ε →
      ∃ Z' : TriangularFamily M, Z'.IsSubfamily Z ∧ Z'.UniformlySeparated ∧ Z'.IsDense (2 * ε) ∧
        (2 * ε ≤ ε₀ → IsMZ μ S.E Z') := by
  obtain ⟨ε₀, hε₀, hMZ⟩ := h.exists_isMZ_of_isDense
  refine ⟨ε₀, hε₀, fun ε hε _ Z hdense ↦ ?_⟩
  obtain ⟨J, hJ⟩ := exists_maximal_separated_family Z hε
  have hsep : (subfamily Z J).IsSeparated ε :=
    isSeparated_subfamily Z J fun L hL ↦ (hJ L hL).1
  have hd : (subfamily Z J).IsDense (2 * ε) := by
    intro L hL
    obtain ⟨r, hr, hcov⟩ := hdense L hL
    obtain ⟨p, hpJ, hp⟩ := (hJ L hL).2
    obtain ⟨j₀, -⟩ := hcov (Classical.arbitrary M)
    have hne : (Finset.univ : Finset (Fin (Z.card L))).Nonempty := ⟨j₀, Finset.mem_univ _⟩
    set r' : ℝ := Finset.univ.sup' hne fun i ↦ dist (Z.pt L i) (Z.pt L (p i))
    have hr'lt : r' < ε / L := (Finset.sup'_lt_iff hne).2 fun i _ ↦ hp i
    refine ⟨r + r', ?_, fun ξ ↦ ?_⟩
    · rw [mul_div_assoc]
      linarith
    obtain ⟨j, hj⟩ := hcov ξ
    refine ⟨(J L).equivFin ⟨p j, hpJ j⟩, ?_⟩
    have h1 : (subfamily Z J).pt L ((J L).equivFin ⟨p j, hpJ j⟩) = Z.pt L (p j) := by
      simp [subfamily]
    rw [h1]
    refine (dist_triangle ξ (Z.pt L j) (Z.pt L (p j))).trans (add_le_add hj ?_)
    exact Finset.le_sup' (fun i ↦ dist (Z.pt L i) (Z.pt L (p i))) (Finset.mem_univ j)
  refine ⟨subfamily Z J, isSubfamily_subfamily Z J, ⟨ε, hε, hsep⟩, hd, fun h2 ↦ ?_⟩
  obtain ⟨A, hA, hup⟩ := h.exists_sum_sq_le hε
  exact hMZ (2 * ε) (by positivity) h2 _ hd
    ⟨A, hA, fun L hL f hf ↦ hup L hL _ _ (hsep L hL) f hf⟩

end SpectralSystem.IsLocalized

end BL
