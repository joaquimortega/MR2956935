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

The eigenfunctions of the Laplacian of `ℝⁿ / ℤⁿ` are combinations of the characters `e^{2πi⟨k, x⟩}`,
`k ∈ ℤⁿ`.

## Implementation notes

The characters are used in the real form `cos (2π⟨k, x⟩ + θ)`, one family with a phase `θ`, closed
under products. They separate points, so by Stone–Weierstrass they are dense, which gives the
spectral decomposition. The constant of the product property is `C = 1`.
NOTEBOOK: the paper has the constant `5/2` and writes `m, n ∈ ℕ` for indices that are integers.
-/

@[expose] public section

open MeasureTheory Module Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold InnerProductSpace

namespace BL

/-- The frequency vector `2πk` of the character with index `k`. -/
private noncomputable def freqVec {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ 2 * Real.pi * k i

/-- The function `x ↦ cos (2π⟨k, x⟩ + θ)` on the torus. -/
private noncomputable def wave {n : ℕ} (k : Fin n → ℤ) (θ : ℝ) (q : FlatTorus n) : ℝ :=
  Real.cos (inner ℝ (freqVec k) (Function.surjInv FlatTorus.mk_surjective q) + θ)

/-- `freqVec` is additive. -/
private theorem freqVec_add {n : ℕ} (k k' : Fin n → ℤ) :
    freqVec (k + k') = freqVec k + freqVec k' := by
  ext i
  simp [freqVec, mul_add]

/-- `freqVec` respects subtraction. -/
private theorem freqVec_sub {n : ℕ} (k k' : Fin n → ℤ) :
    freqVec (k - k') = freqVec k - freqVec k' := by
  ext i
  simp [freqVec, mul_sub]

/-- The value of a wave at the class of `x`. -/
private theorem wave_mk {n : ℕ} (k : Fin n → ℤ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    wave k θ (FlatTorus.mk x) = Real.cos (inner ℝ (freqVec k) x + θ) := by
  set y := Function.surjInv FlatTorus.mk_surjective (FlatTorus.mk x) with hy
  have hyx : y - x ∈ FlatTorus.lattice n := by
    rw [← FlatTorus.mk_eq_mk_iff, hy, Function.surjInv_eq FlatTorus.mk_surjective]
  choose m hm using FlatTorus.mem_lattice_iff.1 hyx
  have hinner : inner ℝ (freqVec k) y =
      inner ℝ (freqVec k) x + (∑ i, k i * m i : ℤ) * (2 * Real.pi) := by
    have : inner ℝ (freqVec k) (y - x) = (∑ i, k i * m i : ℤ) * (2 * Real.pi) := by
      rw [PiLp.inner_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hm i]
      simp only [freqVec, RCLike.inner_apply, conj_trivial]
      ring
    rw [inner_sub_right] at this
    linarith
  rw [wave, ← hy, hinner, add_right_comm, Real.cos_add_int_mul_two_pi]

/-- Waves are smooth. -/
private theorem contMDiff_wave {n : ℕ} (k : Fin n → ℤ) (θ : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ (wave k θ) := by
  intro q
  obtain ⟨x, rfl⟩ := FlatTorus.mk_surjective q
  have hloc := FlatTorus.isLocalDiffeomorph_mk (n := n) (k := ∞) x
  have hcomp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞
      fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos (inner ℝ (freqVec k) y + θ) :=
    (Real.contDiff_cos.comp
      (((innerSL ℝ (freqVec k)).contDiff).add contDiff_const)).contMDiff
  refine ((hcomp _).comp (FlatTorus.mk x)
    hloc.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_eventuallyEq_right] with z hz
  rw [Function.comp_apply, ← wave_mk, show FlatTorus.mk (hloc.localInverse z) = z from hz]

/-- Waves are eigenfunctions, `Δ w = -|2πk|² w`. -/
private theorem laplaceBeltrami_wave {n : ℕ} (k : Fin n → ℤ) (θ : ℝ) (q : FlatTorus n) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (wave k θ) q =
      -‖freqVec k‖ ^ 2 * wave k θ q := by
  obtain ⟨x, rfl⟩ := FlatTorus.mk_surjective q
  have hcomp : wave k θ ∘ FlatTorus.mk =
      fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos (inner ℝ (freqVec k) y + θ) :=
    funext fun y ↦ wave_mk k θ y
  rw [← FlatTorus.isLocalRiemannianIsometry_mk.laplaceBeltrami_comp
    ((contMDiff_wave k θ _).of_le (by exact WithTop.coe_le_coe.2 le_top)), hcomp, wave_mk]
  set v := freqVec k
  set φ := innerSL ℝ v with hφ
  have hf : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos (inner ℝ v y + θ) :=
    Real.contDiff_cos.comp ((φ.contDiff).add contDiff_const)
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos (inner ℝ v y + θ)) =
      fun y ↦ (-Real.sin (inner ℝ v y + θ)) • φ := by
    funext y
    exact ((φ.hasFDerivAt.add_const θ).cos).fderiv
  have h2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (-Real.sin (inner ℝ v y + θ)) • φ) x =
      (-(Real.cos (inner ℝ v x + θ) • φ)).smulRight φ :=
    (((φ.hasFDerivAt.add_const θ).sin).neg.smul_const φ).fderiv
  rw [laplaceBeltrami_eq_laplacian hf,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)))]
  simp only [iteratedFDeriv_two_apply, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, smul_eq_mul, hφ,
    innerSL_apply_apply]
  rw [← OrthonormalBasis.sum_sq_inner_left (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) v,
    neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The product of two waves is a combination of two waves. -/
private theorem wave_mul {n : ℕ} (k k' : Fin n → ℤ) (θ θ' : ℝ) :
    wave k θ * wave k' θ' =
      (1 / 2 : ℝ) • wave (k + k') (θ + θ') + (1 / 2 : ℝ) • wave (k - k') (θ - θ') := by
  funext q
  obtain ⟨x, rfl⟩ := FlatTorus.mk_surjective q
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wave_mk, freqVec_add,
    freqVec_sub, inner_add_left, inner_sub_left]
  set a := inner ℝ (freqVec k) x
  set b := inner ℝ (freqVec k') x
  rw [show a + b + (θ + θ') = (a + θ) + (b + θ') by ring,
    show a - b + (θ - θ') = (a + θ) - (b + θ') by ring, Real.cos_add (a + θ) (b + θ'),
    Real.cos_sub (a + θ) (b + θ')]
  ring

/-- A wave with any phase is a combination of the phases `0` and `π/2`. -/
private theorem wave_phase {n : ℕ} (k : Fin n → ℤ) (θ : ℝ) :
    wave k θ = Real.cos θ • wave k 0 + Real.sin θ • wave k (Real.pi / 2) := by
  funext q
  simp only [wave, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, Real.cos_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- The waves separate the points of the torus. -/
private theorem wave_separates {n : ℕ} {q q' : FlatTorus n} (h : ∀ k θ, wave k θ q = wave k θ q') :
    q = q' := by
  obtain ⟨x, rfl⟩ := FlatTorus.mk_surjective q
  obtain ⟨y, rfl⟩ := FlatTorus.mk_surjective q'
  rw [FlatTorus.mk_eq_mk_iff, FlatTorus.mem_lattice_iff]
  intro j
  have hinner : ∀ z : EuclideanSpace ℝ (Fin n),
      inner ℝ (freqVec (Pi.single j 1)) z = 2 * Real.pi * z j := by
    intro z
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [freqVec, mul_comm]
    · intro i _ hij
      simp [freqVec, hij]
    · simp
  have hc := h (Pi.single j 1) 0
  have hs := h (Pi.single j 1) (-(Real.pi / 2))
  simp only [wave_mk, hinner, add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two] at hc hs
  have hang : ((2 * Real.pi * x j : ℝ) : Real.Angle) = (2 * Real.pi * y j : ℝ) :=
    Real.Angle.cos_sin_inj hc hs
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  refine ⟨m, ?_⟩
  refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
  rw [PiLp.sub_apply, mul_sub]
  exact hm

/-- The wave as a continuous map. -/
private noncomputable def waveMap {n : ℕ} (k : Fin n → ℤ) (θ : ℝ) : C(FlatTorus n, ℝ) :=
  ⟨wave k θ, (contMDiff_wave k θ).continuous⟩

/-- A continuous function orthogonal to all the waves vanishes, by the Stone–Weierstrass theorem. -/
private theorem eq_zero_of_forall_inner_toLp_wave_eq_zero {n : ℕ} {h : C(FlatTorus n, ℝ)}
    (horth : ∀ k θ, inner ℝ
      (ContinuousMap.toLp (E := ℝ) 2
        (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n)) ℝ h)
      (ContinuousMap.toLp 2
        (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n)) ℝ (waveMap k θ)) = 0) :
    h = 0 := by
  let μ := riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n)
  let T : C(FlatTorus n, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let W : (Fin n → ℤ) → ℝ → C(FlatTorus n, ℝ) := waveMap
  let A : Submodule ℝ C(FlatTorus n, ℝ) := Submodule.span ℝ {w | ∃ k θ, w = W k θ}
  have one_mem : (1 : C(FlatTorus n, ℝ)) ∈ A := by
    refine Submodule.subset_span ⟨0, 0, ContinuousMap.ext fun q ↦ ?_⟩
    have : freqVec (0 : Fin n → ℤ) = 0 := by
      ext i
      simp [freqVec]
    simp [W, waveMap, wave, this]
  have mul_mem : ∀ a b, a ∈ A → b ∈ A → a * b ∈ A := by
    intro a b ha hb
    have : A * A ≤ A := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, θ, rfl⟩, _, ⟨k', θ', rfl⟩, rfl⟩
      have : W k θ * W k' θ' =
          (1 / 2 : ℝ) • W (k + k') (θ + θ') + (1 / 2 : ℝ) • W (k - k') (θ - θ') :=
        ContinuousMap.ext fun q ↦ congrFun (wave_mul k k' θ θ') q
      change W k θ * W k' θ' ∈ A
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))
    exact this (Submodule.mul_mem_mul ha hb)
  let B : Subalgebra ℝ C(FlatTorus n, ℝ) := A.toSubalgebra one_mem mul_mem
  have hsep : B.SeparatesPoints := by
    intro q q' hne
    by_contra! hcon
    refine hne (wave_separates fun k θ ↦ ?_)
    exact hcon _ (Set.mem_image_of_mem _
      (show W k θ ∈ B from Submodule.subset_span ⟨k, θ, rfl⟩))
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep
  let Φ : C(FlatTorus n, ℝ) →L[ℝ] ℝ := (innerSL ℝ (T h)).comp T
  have hΦA : ∀ a ∈ A, Φ a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨k, θ, rfl⟩ := ha
      exact horth k θ
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have hΦ : Φ h = 0 := by
    have hmem : h ∈ B.topologicalClosure := by
      rw [hdense]
      exact Algebra.mem_top
    exact closure_minimal (t := {a | Φ a = 0}) (fun a ha ↦ hΦA a ha)
      (isClosed_eq Φ.continuous continuous_const) hmem
  have hTh0 : T h = 0 := inner_self_eq_zero.1 hΦ
  exact ContinuousMap.toLp_injective _ (hTh0.trans (map_zero T).symm)

/-- The waves of a given frequency span a finite-dimensional space. -/
private theorem finiteDimensional_span_waveMap (n : ℕ) (l : ℝ) :
    FiniteDimensional ℝ
      (Submodule.span ℝ {w | ∃ k θ, ‖freqVec (n := n) k‖ = l ∧ w = waveMap k θ}) := by
  let W : (Fin n → ℤ) → ℝ → C(FlatTorus n, ℝ) := waveMap
  let V : Submodule ℝ C(FlatTorus n, ℝ) :=
    Submodule.span ℝ {w | ∃ k θ, ‖freqVec (n := n) k‖ = l ∧ w = W k θ}
  change FiniteDimensional ℝ V
  have hfin : {k : Fin n → ℤ | ‖freqVec k‖ = l}.Finite := by
    refine (Set.Finite.pi' fun _ : Fin n ↦ Set.finite_Icc (-⌈l⌉) ⌈l⌉).subset fun k hk i ↦ ?_
    have h1 : |(k i : ℝ)| ≤ l := by
      have h2 := PiLp.norm_apply_le (freqVec k) i
      rw [show ‖freqVec k‖ = l from hk] at h2
      refine le_trans ?_ h2
      have h3 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      simp only [freqVec, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat,
        abs_of_pos Real.pi_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) h3
    have h4 := abs_le.1 (h1.trans (Int.le_ceil l))
    exact ⟨by exact_mod_cast h4.left, by exact_mod_cast h4.right⟩
  have hsub : V ≤ Submodule.span ℝ ((fun k ↦ W k 0) '' {k | ‖freqVec k‖ = l} ∪
      (fun k ↦ W k (Real.pi / 2)) '' {k | ‖freqVec k‖ = l}) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, θ, hk, rfl⟩
    have : W k θ = Real.cos θ • W k 0 + Real.sin θ • W k (Real.pi / 2) :=
      ContinuousMap.ext fun q ↦ congrFun (wave_phase k θ) q
    rw [this]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ?_)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ?_)))
    exacts [⟨k, hk, rfl⟩, ⟨k, hk, rfl⟩]
  have := FiniteDimensional.span_of_finite ℝ
    ((hfin.image fun k ↦ W k 0).union (hfin.image fun k ↦ W k (Real.pi / 2)))
  exact Submodule.finiteDimensional_of_le hsub

/-- A smooth eigenfunction of frequency `l ≤ L` is a combination of waves of frequency at most `L`.
-/
private theorem mem_span_wave_of_eigen {n : ℕ} {f : FlatTorus n → ℝ} {l L : ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞ f) (hl : 0 ≤ l) (hlL : l ≤ L)
    (heq : ∀ x, laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x = -l ^ 2 * f x) :
    f ∈ Submodule.span ℝ {w | ∃ k θ, ‖freqVec (n := n) k‖ ≤ L ∧ w = wave k θ} := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let μ := riemannianVolume I (FlatTorus n)
  let W : (Fin n → ℤ) → ℝ → C(FlatTorus n, ℝ) := waveMap
  let V : Submodule ℝ C(FlatTorus n, ℝ) :=
    Submodule.span ℝ {w | ∃ k θ, ‖freqVec (n := n) k‖ = l ∧ w = W k θ}
  have : FiniteDimensional ℝ V := finiteDimensional_span_waveMap n l
  have V_prop : ∀ g ∈ V, ContMDiff I 𝓘(ℝ) ∞ (g : FlatTorus n → ℝ) ∧
      ∀ x, laplaceBeltrami I g x = -l ^ 2 * g x := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, θ, hk, rfl⟩ := hg
      exact ⟨contMDiff_wave k θ, fun x ↦ by rw [← hk]; exact laplaceBeltrami_wave k θ x⟩
    | zero =>
      refine ⟨contMDiff_const, fun x ↦ ?_⟩
      rw [FunLike.coe_zero, laplaceBeltrami_zero, Pi.zero_apply, mul_zero]
    | add a b _ _ ha hb =>
      refine ⟨ha.left.add hb.left, fun x ↦ ?_⟩
      rw [FunLike.coe_add, laplaceBeltrami_add I
        (ha.left.of_le (by exact WithTop.coe_le_coe.2 le_top))
        (hb.left.of_le (by exact WithTop.coe_le_coe.2 le_top)), ha.right, hb.right, Pi.add_apply]
      ring
    | smul c a _ ha =>
      refine ⟨(contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul ha.left, fun x ↦ ?_⟩
      rw [FunLike.coe_smul, laplaceBeltrami_smul I c
        (ha.left.of_le (by exact WithTop.coe_le_coe.2 le_top)), ha.right, Pi.smul_apply,
        smul_eq_mul]
      ring
  -- subtract the orthogonal projection of `f` on `V`
  let T : C(FlatTorus n, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let K : Submodule ℝ (Lp ℝ 2 μ) := V.map T.toLinearMap
  let fC : C(FlatTorus n, ℝ) := ⟨f, hf.continuous⟩
  obtain ⟨g, hg, hgp⟩ := Submodule.mem_map.1 (K.starProjection_apply_mem (T fC))
  set h := fC - g with hh
  have hTh : T h ∈ Kᗮ := by
    rw [hh, map_sub, show T g = K.starProjection (T fC) from hgp]
    exact K.sub_starProjection_mem_orthogonal (T fC)
  have inner_T : ∀ a b : C(FlatTorus n, ℝ), inner ℝ (T a) (T b) = ∫ x, a x * b x ∂μ := by
    intro a b
    rw [ContinuousMap.inner_toLp]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  have hhs : ContMDiff I 𝓘(ℝ) ∞ (h : FlatTorus n → ℝ) := hf.sub (V_prop g hg).left
  have hhe : ∀ x, laplaceBeltrami I h x = -l ^ 2 * h x := by
    intro x
    rw [hh, FunLike.coe_sub, laplaceBeltrami_sub I
      (f := (fC : FlatTorus n → ℝ)) (hf.of_le (by exact WithTop.coe_le_coe.2 le_top))
      ((V_prop g hg).left.of_le (by exact WithTop.coe_le_coe.2 le_top)), (V_prop g hg).right,
      show laplaceBeltrami I fC x = -l ^ 2 * fC x from heq x, Pi.sub_apply]
    ring
  have horth : ∀ k θ, inner ℝ (T h) (T (W k θ)) = 0 := by
    intro k θ
    by_cases hk : ‖freqVec k‖ = l
    · rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_map_of_mem (f := T.toLinearMap)
          (show W k θ ∈ V from Submodule.subset_span ⟨k, θ, hk, rfl⟩)) hTh
    · rw [inner_T]
      refine integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul (I := I) (lam₁ := l ^ 2)
        (lam₂ := ‖freqVec k‖ ^ 2) (hhs.of_le (by exact WithTop.coe_le_coe.2 le_top))
        (HasCompactSupport.of_compactSpace _)
        ((contMDiff_wave k θ).of_le (by exact WithTop.coe_le_coe.2 le_top)) hhe
        (laplaceBeltrami_wave k θ) fun e ↦ hk ?_
      exact ((pow_left_inj₀ hl (norm_nonneg _) two_ne_zero).1 e).symm
  have h0 : h = 0 := eq_zero_of_forall_inner_toLp_wave_eq_zero horth
  have hfg : f = g := by
    have := sub_eq_zero.1 h0
    exact congrArg DFunLike.coe this
  have key : ∀ a ∈ V, (a : FlatTorus n → ℝ) ∈
      Submodule.span ℝ {w | ∃ k θ, ‖freqVec (n := n) k‖ ≤ L ∧ w = wave k θ} := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨k, θ, hk, rfl⟩ := ha
      exact Submodule.subset_span ⟨k, θ, hk.le.trans hlL, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
  rw [hfg]
  exact key g hg

/-- The torus `ℝⁿ / ℤⁿ` is admissible. -/
theorem isAdmissible_flatTorus (n : ℕ) :
    IsAdmissible (bandlimited 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (FlatTorus n)) := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
  let gens : ℝ → Set (FlatTorus n → ℝ) := fun L ↦
    {w | ∃ k θ, ‖freqVec (n := n) k‖ ≤ L ∧ w = wave k θ}
  have wave_mem : ∀ (k : Fin n → ℤ) θ (L : ℝ), ‖freqVec k‖ ≤ L →
      wave k θ ∈ bandlimited I (FlatTorus n) L := fun k θ L hk ↦
    mem_bandlimited_of_eigen (contMDiff_wave k θ) (norm_nonneg _) hk
      (laplaceBeltrami_wave k θ)
  have span_gens : ∀ L, bandlimited I (FlatTorus n) L ≤ Submodule.span ℝ (gens L) := fun L ↦
    Submodule.span_le.2 fun f ⟨hf, l, hl, hlL, heq⟩ ↦ mem_span_wave_of_eigen hf hl hlL heq
  refine ⟨1, one_pos, fun ε _ _ L _ f hf g hg ↦ ?_⟩
  have key : Submodule.span ℝ (gens L) * Submodule.span ℝ (gens (ε * L)) ≤
      bandlimited I (FlatTorus n) (L * (1 + 1 * ε)) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, θ, hk, rfl⟩, _, ⟨k', θ', hk', rfl⟩, rfl⟩
    have e : L * (1 + 1 * ε) = L + ε * L := by ring
    change wave k θ * wave k' θ' ∈ bandlimited I (FlatTorus n) (L * (1 + 1 * ε))
    rw [wave_mul, e]
    refine add_mem (Submodule.smul_mem _ _ (wave_mem _ _ _ ?_))
      (Submodule.smul_mem _ _ (wave_mem _ _ _ ?_))
    · rw [freqVec_add]
      exact (norm_add_le _ _).trans (add_le_add hk hk')
    · rw [freqVec_sub]
      exact (norm_sub_le _ _).trans (add_le_add hk hk')
  exact key (Submodule.mul_mem_mul (span_gens L hf) (span_gens (ε * L) hg))

end BL
