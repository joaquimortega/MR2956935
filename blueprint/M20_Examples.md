# M20 — `Manifold/Admissible.lean`, `Examples/*.lean` (Section 5.3)
Depends on: M15.

1. `isAdmissible_iff_forall_add`. (⇐) `a=L`, `b=εL`. (⇒) Let `C₀` be the constant of (20) and `l₁>0` the smallest positive frequency (finitely many frequencies below any bound; if there is none, `E_b=E_0`). If `b<l₁`, `E_b=E_0`: `g∈E_0` has `Δg=0`, `∫|∇g|²=-∫gΔg=0`, so `∇g=0` and for an eigenfunction `f`: `Δ(fg)=gΔf`; thus `fg∈E_a`.
If `b≥l₁`: when `a ≥ max(2b,1)` apply (20) with `L=a`, `ε=b/a≤1/2`: `fg∈E_{a+C₀b}`. Otherwise `a<max(2b,1)≤(2+1/l₁)b`; apply (20) with `L=2max(2b,1)`, `ε=b/L<1` (`f∈E_L`): `fg∈E_{L+C₀b}`, `L≤(4+2/l₁)b`. So `C=C₀+4+2/l₁`.
Existence of `l₁`: from the spectral system of M15 (needs a measurable structure: use `borel M`), or from finite dimension of `E_1`.
2. `IsAdmissible.prod`. `E^{M×N}_L` is spanned by `u(x)v(y)`, `Δu=-p²u`, `Δv=-q²v`, `p²+q²≤L²` (`eigenspace_smoothLaplaceBeltrami_prod_eq_span`, `Prod/Eigenbasis`). By 1: for `u∈E^M_p`, `u'∈E^M_{p'}`, `uu'∈E^M_{p+Cp'}`, `vv'∈E^N_{q+Cq'}`, so `uu'⊗vv'` is a combination of products of eigenfunctions with frequencies `r≤p+Cp'`, `s≤q+Cq'`: `√(r²+s²) ≤ √(p²+q²)+C√(p'²+q'²)` (Minkowski) `≤L+CεL`.
**The paper takes `C=2max(C₁,C₂)`.** The factors can have frequencies `p<1`, or `p'>p`, where (20) says nothing; the constant obtained here depends on the first eigenvalues too.
3. `mem_bandlimited_of_comp`. Let `l_1,…,l_k` be the frequencies of the terms of `f∘π∈E^N_L`. `∏_j(Δ_N+l_j²)(f∘π)=0`, so `(∏_j(Δ_M+l_j²)f)∘π=0` and, `π` being onto, `∏_j(Δ_M+l_j²)f=0` on `C^∞(M)`. For distinct `l_j²` the kernel of the product is the sum of the kernels (linear algebra: `Module.End`, `Polynomial.aeval`, coprime factors, `sup_ker_aeval_eq_ker_aeval_mul_of_coprime`, or Lagrange interpolation: `f=∑_jP_j(Δ)f`).
4. `IsAdmissible.of_surjective`: `f∈E^M_L` ⇒ `f∘π∈E^N_L` (`hΔ`); `(fg)∘π=(f∘π)(g∘π)∈E^N_{L(1+Cε)}`; 3.
**Change with respect to the paper.** For the projective spaces the paper identifies `E_L` with spaces of polynomials through the zonal functions, the Jacobi polynomials and the radial part of the Laplacian. The computation has slips (a constant and the definition of `Pol_L`, see NOTEBOOK A.10). The argument with the quotient map only uses that the Laplacians commute with it.
5. `isAdmissible_sphere`. Eigenfunctions of `𝕊ⁿ` are the spherical harmonics (`laplaceBeltrami_eq_neg_mul_iff_exists_harmonicSphereRestriction`), with `l²=d(d+n-1)`. The product of the harmonics of degrees `d`, `d'` is the restriction of a polynomial of degree `d+d'`, which is a sum of harmonics of degree `≤d+d'` (search in `Sphere/Harmonic` and `MvPolynomial` harmonic decomposition). `(d+d')(d+d'+n-1) ≤ (√(d(d+n-1))+√(d'(d'+n-1)))²` because `dd' ≤ √(d(d+n-1))√(d'(d'+n-1))`. So `C=1`.
6. `isAdmissible_realProjectiveSpace`: 4 with the covering `𝕊ⁿ→ℝℙⁿ`, a local isometry (`isLocalRiemannianIsometry_mk`), and `laplaceBeltrami_comp` (`Hessian/Isometry`).
7. `isAdmissible_flatTorus`. For `k ∈ ℤⁿ` the functions `cos 2π⟨k,x⟩`, `sin 2π⟨k,x⟩` are invariant by `ℤⁿ` (`FlatTorus.mk_eq_mk_iff`), so they define `c_k, s_k : FlatTorus n → ℝ`. They are smooth (`FlatTorus.isLocalDiffeomorph_mk`) and `Δc_k = -4π²|k|²c_k`, the same for `s_k` (`isLocalRiemannianIsometry_mk`, `laplaceBeltrami_comp`, and `laplaceBeltrami_eq_laplacian` in `ℝⁿ`).
Their span `𝒜` is an algebra (formulas for the products of sines and cosines), contains the constants and separates points: if `x-y ∉ ℤⁿ`, some coordinate `j` has `x_j-y_j ∉ ℤ` and `(c_{e_j}, s_{e_j})` separates. By Stone–Weierstrass `𝒜` is dense in `C(FlatTorus n, ℝ)`, hence in `L²`.
Let `Δf = -l²f` and let `V_l` be the span of the `c_k, s_k` with `2π|k| = l`; it is finite dimensional. Let `h` be `f` minus its orthogonal projection on `V_l`. Then `Δh = -l²h`, so `h` is orthogonal to the `c_k, s_k` with `2π|k| ≠ l` (`integral_mul_eq_zero_of_laplaceBeltrami_eq_neg_mul`) and to `V_l`. So `h ⟂ 𝒜`, and `h = 0`.
Thus `E_L` is the span of the `c_k, s_k` with `2π|k| ≤ L`. The product of those of `k` and `k'` is a combination of those of `k±k'`, and `2π|k±k'| ≤ 2π|k|+2π|k'|`: `C = 1`. For `n = 0` the torus is a point and the argument is still valid.
The paper has the constant `5/2` and "`m,n∈ℕ`" (they are integers).
8. Not formalized unless time permits: the Klein bottle (a quotient of the torus `ℝ²/(2ℤ×ℤ)`, 4 applies), `ℂℙ^k`, `ℍℙ^k`, the Cayley plane (4 applies to the Hopf fibrations once their Laplacians are related).

## Added after the review (follow this where it differs from the text above)
**`isAdmissible_sphere` (M20.5): the library results are only for `EuclideanSpace`.**
The theorem is for any inner product space `V` with `finrank ℝ V = n+1`. The results of `Sphere/Harmonic` are for the unit sphere of `EuclideanSpace ℝ σ`. The transport is not mentioned.
Fix (the transport below compiled without `sorry`). State first the case of coordinates, which is also what `isAdmissible_realProjectiveSpace` needs:
```lean
theorem isAdmissible_sphere_euclidean (hn : 1 ≤ n) :
    IsAdmissible (bandlimited (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  sorry
```
and deduce `isAdmissible_sphere` from `h := isAdmissible_sphere_euclidean hn`:
```lean
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  let e : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out (p := finrank ℝ V = n + 1)))).repr.symm
  have hi := e.isLocalRiemannianIsometry_unitSphereEquiv (n := n) (k := n)
  refine IsAdmissible.of_surjective (hi.contMDiff.of_le (by simp)) (Equiv.surjective _) ?_ h
  intro f hf x
  exact hi.laplaceBeltrami_comp ((hf _).of_le (by simp))
```
It needs `Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1)`, which is `⟨finrank_euclideanSpace_fin⟩`, and `Isometry/Sphere/Basic`, `Hessian/Isometry`.
Exact names for the harmonic part, to replace "search in …":
- eigenfunction ⇒ harmonic: `TauCeti.eq_harmonicSphereRestriction_of_laplaceBeltrami_eq_neg_mul`. It asks for `f ≠ 0`; treat `f = 0` apart.
- harmonic ⇒ eigenfunction: `laplaceBeltrami_harmonicSphereRestriction`, `contMDiff_harmonicSphereRestriction`.
- a homogeneous polynomial is a sum of `|x|^{2k}`·harmonic of degree `d-2k`: `MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow`.
- `|x|² = 1` on the sphere: `MvPolynomial.sphereEval_normSq`.

**`isAdmissible_iff_forall_add`, `IsAdmissible.prod` (M20.1–2): the instances for the spectral theorem are missing.**
In `Admissible.lean` the manifold is only a compact `T2` topological space. `exists_isLaplace`, `S.E` and `E_eq` need `MetricSpace M`, `MeasurableSpace M`, `BorelSpace M`. The document only says "use `borel M`". The product also needs `SecondCountableTopology` (`eigenspace_smoothLaplaceBeltrami_prod_eq_span`).
Fix: add to M20.1 (compiled: these instances suffice to call `exists_isLaplace`; the statements do not change):
```lean
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  letI : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
```
The auxiliary distance has the right topology. `IsRiemannianManifold` is not needed for `exists_isLaplace` and `E_eq`. For the product, take the bases asked by `eigenspace_smoothLaplaceBeltrami_prod_eq_span` from `SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`.

**M20.8: Klein bottle.** Tau Ceti has `KleinBottle.lean`, with a local isometry from `ℂ`, not from a torus. To use item 4, factor it through the torus.

## Implementation notes

`IsAdmissible.prod` uses `tensor_mem_bandlimited`; `mem_bandlimited_of_comp` uses
`exists_aeval_lapEnd_eq_zero`; on the torus the steps are `eq_zero_of_forall_inner_toLp_wave_eq_zero`
(Stone–Weierstrass), `finiteDimensional_span_waveMap` and `mem_span_wave_of_eigen`. Item 8 is not
formalized.
