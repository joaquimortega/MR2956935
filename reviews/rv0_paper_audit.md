# MR2956935: independent audit of the paper (referee rv0)

Source of record: `literature/2012JFABharti.pdf` (39 PDF pages, journal pp. 2102-2140), all pages read as images.
The TeX `literature/DensitiesFeketefinal.tex` was used only for grep. No Lean was run. Numerics: `scratch/rv0_num.py`.

Severity: **F** = statement false as printed, **G** = gap or false proof step (statement survives), **H** = missing hypothesis or convention, **M** = misprint, wrong constant or wrong reference.

**Overall.** The main results (Theorems 1 = 8, 2 = 11, Propositions 1-3, Lemmas 2-7) survive. Every repair below is short. The false statements are auxiliary: (1), Lemma 1, Remark 3, the definition of Pol_L and the eigenvalues on p. 2138, and Theorem 9 if L is a real parameter.

## Part A. My own list (written before opening NOTEBOOK.md)

### Statements that are false as printed
- **A1 (F) Estimate (1), p. 2105, for N > m.** The kernel is defined with (1 - λ_i/L)^N. The function (1-|ξ|)_+^N has the singular term -N|ξ| at the origin, so off the diagonal S_L^N(z,w) = -(N/L)·[√(-Δ)](z,w)(1+o(1)), of exact order 1/L, because the kernel of √(-Δ) is strictly negative off the diagonal (subordination to the heat kernel). (1) would give O(L^{m-N-1}). (num) On S², d = 1, N = 3: L·S = 0.6649, 0.6644, 0.6642, 0.6642, 0.6643 for L = 50, ..., 800, and |S|/(L²(1+L)^{-4}) = 36, 69, 136, 268, 534. For N = 2 = m the ratio stays at 0.43-0.51. With (1 - λ_i²/L²)^N it stays bounded for N = 3 and 5. Repair: use (1 - λ_i²/L²)^N, or restrict (1) to N ≤ m. Proposition 2 is not affected: it needs only N+1 > m, so take N = m.
- **A2 (F) Lemma 1, p. 2106, for N ≥ m+2,** for the same reason. H is only asked to be C^N on [0,∞), and nothing is said at 0. H(x) = (1-x)_+^5 is C^4, and on S² with N = 4 the ratio of the two sides is 60, 115, 226, 447, 890 for L = 50, ..., 800 (for N = 3 = m+1 it is bounded, 1.1-1.2). Repair: assume that H is constant near 0 (or that its even extension is C^N). β_ε and β_ε² satisfy this when ε < 1, so all the applications to them are correct. Lemma 5 as stated (H of class C^∞ on [0,∞)) stays true, because N = m+1 is enough there.
- **A3 (F) Remark 3, p. 2107.** The functions K̃_L(z,·) have norm 1, so the factor 1/k_L cannot be there: for c = one unit vector the left side is 1/k_L and the right side is 1. Repair: Σ|c_Lj|² ≃ ‖Σ c_Lj K̃_L(z_Lj,·)‖². The TeX has the same error. Not used later.
- **A4 (F) Pol_L and Harm_L, p. 2136.** The condition p(γx) = |γ|^L p(x) for all γ in K makes p homogeneous of degree L and even, so Pol_L = {0} for odd L. For non-integral L (L* on p. 2138 is not an integer in general) it has no sense. Also {p ∈ Pol_L : Δp ≡ 0} contains only harmonics of degree exactly L, not Harm(0) ⊕ ... ⊕ Harm(2[L/2]). Repair: Pol_L = restrictions to the sphere of polynomials of degree ≤ L with p(γx) = p(x) for |γ| = 1, and Harm_L = the span of the restrictions of their harmonic elements. Then the decomposition and the product property are correct.
- **A5 (F, constant) Eigenvalues of the projective spaces, p. 2138.** "All the eigenvalues of Δ are of the form -k(k+dm/2-1)" is wrong by a factor 2 in the metric used on p. 2137 (|⟨x,y⟩| = cos(ρ/√2)): they are -2k(k+dm/2-1) (num, d = 1, 2, 4, k = 1, 2, 3: ratio 2.0000). In the quotient metric of the unit sphere they are -4k(k+dm/2-1). The factor is lost in the prefactor: the c' of A(r) cancels in (1/A)∂(A∂), and the change of variable gives 2. With 2k(k+dm/2-1), L* = √((dm/2-1)²+2L²) - (dm/2-1) and L*/(√2 L) → 1. Admissibility is not affected.
- **A6 (F/H) Theorem 9, p. 2128, when L is a real parameter.** E_L is defined for real L ≥ 1. On S², ε = 0.01, L = 1.9: L_ε = [1.919] = 1, so Z_ε(L) is one point, while dim E_1.9 = 4; not M-Z. For integral L the statement is true. Repair: say that arrays are indexed by L ∈ ℕ, or use ⌈(1+ε)L⌉.

### Conventions and missing hypotheses
- **A7 (H) β_ε, p. 2105.** Lemma 4 uses two properties that are not in the definition: β_ε is nonincreasing (first inequality of the last display chain on p. 2126) and β_ε > 0 on [0,1) (B^ε_{L(1+ρ)} bijective on E_L, p. 2125; "0 < δ", p. 2127). The figure shows both. Alternatively take ε < ρ/(1+ρ), so that β_ε(λ_i/(L(1+ρ))) = 1 on E_L; this is enough, since ε → 0 before ρ → 0.
- **A8 (H) Range of ε.** "Fix ε > 0" (pp. 2105, 2114), "∀ε > 0" (9), Theorem 10: 0 < ε < 1 is needed.
- **A9 (H) Theorem 10, small L.** L_{-ε} = [(1-ε)L] = 0 for L < 1/(1-ε), and Z(0) is not defined. Put Z(0) = one point (E_0 = constants), or take L ≥ L_0.
- **A10 (H) t_0 and t_1 in Lemmas 3 and 4 (pp. 2116-2117)** are written t_0(M,s), t_1(M,s). By the proofs they depend also on the M-Z constant, respectively the interpolation constant, through η. Also γ and C depend on Z. In Lemmas 6 and 7, t_0(η) depends also on s and must be uniform in f_L, L, R, ξ; the order "given f_L and η there exists t_0" does not say so.
- **A11 (H) L large.** Lemma 3 needs N_L + 1 ≤ k_L (the proof writes N_L ≤ k_L), and Lemma 4 with the index n_L - 1 needs n_L ≥ 2.
- **A12 (H) Uniformity in the centre (pp. 2117-2119).** D^± have min/max over ξ inside the limit in L; the proof works with a fixed ξ. One must let ξ = ξ_L. All the estimates are uniform in ξ (p. 2114 says so for the constants), so this is only a matter of writing.
- **A13 (H) max and min in Definition 4, p. 2112,** should be sup and inf: for open balls the quotient is only lower semicontinuous in ξ, so the max may not be attained. The values of D^± do not change.
- **A14 (H) Remark 9, p. 2139,** applies admissibility to S¹, although m ≥ 2 is assumed throughout. Definition 7 makes sense for m = 1.
- **A15 (H) Definition 7 is applied with ε/C in place of ε** (p. 2129), so ε < C is needed; one may enlarge C.

### Gaps and wrong steps in proofs
- **A16 (G) Interpolation in Lemma 6 (p. 2122), and so in Lemma 7.** (15) and (16) are proved only for f_L in E_L, a subspace, and E_L is not preserved by f ↦ χ_A f, so no L¹-L^∞ interpolation theorem applies. "(16) is trivially true" uses f_L ∈ E_L. Moreover (16) has the weight η in a sup norm, so even for a linear operator on all of L^p the two parts must be interpolated separately. Repair in one line, without interpolation: by (13), (14) and Cauchy-Schwarz |f_L(z)|² ≤ ‖B_2L(z,·)‖_1 ∫|B_2L(z,w)||f_L(w)|²dV(w) ≤ C∫|B_2L(z,w)||f_L(w)|²dV(w); then the printed proof of (15) applies word for word to |f_L|². (Alternatively: the operator f ↦ (B_2L f(z_Lj))_j on L^p(M), split as χ_{M∖A} and χ_A, with (16) proved from the kernel.) The interpolations in Proposition 2 and in Theorems 9 and 10 are correct, because there the operators are defined on all of ℂ^n.
- **A17 (G) Theorem 9, integer part (p. 2129).** (20) gives R ∈ E_{(1+ε)L}, not R ∈ E_{L_ε}, since L_ε = [(1+ε)L] ≤ (1+ε)L. Repair: p(z,·) ∈ E_{ε'L/C} with ε' = ε/2 for L ≥ 2/ε, and finite dimension for the finitely many other integers L. In Theorem 10 the integer part goes in the right direction.
- **A18 (G) Theorem 10, membership in E_L (p. 2132).** With p(z,w) = B(z,w)/B(z,z) from Theorem 9, p(z,·) is in E but p(·,w) is not, unless B(z,z) is constant. So R_L[v] ∈ E_L is not justified, and it is essential here. Repair: use p̃(z,w) = B(z,w)/B(w,w). All the bounds are the same, since the diagonal is ≃ L^m. The same remark applies to "Q_L from ℂ^{k_{L_ε}} to E_{L_2ε}" (p. 2129), which is not needed. On p. 2131 the factor 1/B(z_j,z_j) belongs to p̃, not to p, and stands outside a sum over j.
- **A19 (G) Theorem 11, skipped degrees (p. 2133).** (22) is claimed for Z(L) for all L ≥ L(R(ε)), but Z_ε contains only the degrees [(1+ε)L]. For ε = 0.1 and integral L the degrees 10, 21, 32, 43, 54, ... never appear, so the density bound says nothing about them. Repair: for every N, the Fekete points Z(N) are M-Z, uniformly in N, for E_{[N/(1+ε)]} (same proof), and any choice of one N for each L gives an M-Z array. (23) is not affected: L ↦ [(1-ε)L] is onto.
- **A20 (G) (22) and (23), constants.** After the change of index L → L_ε one gets (1+ε)^{-m}(1-o(1)) and (1-ε)^{-m}(1+o(1)), not 1-ε and 1+ε. Harmless, since ε is arbitrary, but the step is not mentioned.
- **A21 (G) (25), p. 2133.** With r_L = R/L and R = R(ε) fixed, (24) gives only 1-ε ≤ liminf ≤ limsup ≤ 1+ε, not limit 1. Repair: R = R_L → ∞ slowly with R_L/L → 0 (diagonal choice), or keep ε to the end of the proof and then let ε → 0.
- **A22 (G) Disjoint balls (p. 2122, also used on p. 2131).** If d(z_Lj,z_Lk) ≥ s/L, the balls B(z_Lj,s/L) need not be disjoint. Use radius s/(2L); only constants change.
- **A23 (G) Lemma 4, "each f_j ∈ e(L) and so g_L is the function of minimal norm" (p. 2125).** e(L) is not a linear space, so f_j ∈ e(L) does not give Σc_j f_j ∈ e(L). One must choose each f_j as the minimal norm solution, i.e. orthogonal to {f ∈ E_L : f = 0 on Z(L)}; this is a linear condition. The sentence before suggests this choice.
- **A24 (G) "1 > λ_1 ≥ ... ≥ λ_{k_L} > 0", p. 2116.** The last inequality fails when L is itself one of the λ_i, since β_ε(1) = 0 (on S², L = √(l(l+1))). Should be ≥ 0. Not used.
- **A25 (G) p. 2120, K_L(z,z) - K_{L(1-ε)}(z,z).** The factor (1-(1-ε)^{m-1}) in the remainder does not come from Hörmander's estimate: the two remainders do not subtract in this way. For fixed ε the formula is true with a constant that depends on ε, and only O_ε(L^{m-1}) is used, so nothing else changes. "lim I_1" should be limsup.
- **A26 (G) Proposition 2, p. 2110.** "If ‖R∘S - Id‖ < 1 then R is invertible": R∘S is invertible, so R is onto. R is not injective when m_L < k_L.
- **A27 (G) Products, p. 2139.** The "straightforward computation" must apply (20) at the frequencies λ and λ' of the factors, not at L (otherwise one gets √2 L). Then it meets λ' ≥ λ and λ < 1, which Definition 7 does not cover. Both can be treated: φφ' has frequency ≤ λ + C'λ' with C' = max(1+C_i, C_i + 1/λ_min), λ_min the least positive frequency, and Minkowski gives √(...) ≤ L(1+C'ε). So M×N is admissible; I could not confirm the constant 2max(C_1,C_2) in general.
- **A28 (G) Cayley plane, p. 2135.** It is announced among the basic examples, but 5.3.1 treats only K = ℝ, ℂ, ℍ. The result is true by the same argument (eigenvalues proportional to k(k+11)).
- **A29 (G) Sphere and projective spaces, pp. 2136, 2138.** In S^m, E_L is not Π_L, because λ² = l(l+m-1): E_L = Π_{l(L)} with l(L) ≤ L. The product property still holds with C = 1: (a+b)(a+b+c) ≤ a(a+c) + b(b+c) + 2ab. For the projective spaces "because Pol_{L*} verify it" needs L* + (εL)* ≤ (L(1+ε))*, true because L ↦ L* is convex and vanishes at 0.

### Misprints and references
- **A30 (M)** Abstract: "eigenvalue less than L" should be ≤ L² (λ_i ≤ L). p. 2103: in E_L, k_L should be the largest index with λ_{k_L} ≤ L.
- **A31 (M)** Lemma 4 and pp. 2126-2127: with λ_1 ≥ λ_2 ≥ ..., Courant-Fischer gives λ_k ≥ inf over E with dim E = k, so λ_{n_L} ≥ δ. The printed λ_{n_L-1} ≥ δ is true but weaker, and "+1" in Remark 8 and C_1/R^m on p. 2119 are not needed.
- **A32 (M)** p. 2109: E should contain only the sequences with finite norm. p. 2110: sup_L |w_Lk| should be sup over L and k.
- **A33 (M)** p. 2120 "0 ≤ 0 ≤ 1-ε" should be 0 ≤ x ≤ 1-ε. p. 2118: ∫_γ^1 should be over (γ,1].
- **A34 (M)** p. 2136: S^{m-1} ⊂ K^m is the real sphere S^{dm-1}; m is also the dimension of M. "(s_ki)_{I=1}" should be i = 1. p. 2138: P^(α,β) has lost the index k.
- **A35 (M)** p. 2138: m, n ∈ ℕ should be ℤ; p. 2139: then |n|, |m| ≤ L/2π. The bound 5/2 is correct; the triangle inequality gives C = 1.
- **A36 (M)** p. 2139: E^N_{mL} should be E^N_L.
- **A37 (M)** p. 2124: say that the c_j^L are not all zero.
- **A38 (M)** p. 2140, [17]: "Isometrics embeddings" should be "Isometric embeddings".

## Part B. Comparison with NOTEBOOK.md, entry by entry

(num) = recomputed in python, `scratch/rv0_num.py`.

| Entry | Verdict | My verification |
|---|---|---|
| A.1 | agree | A1; p. 2105, (1). (num) bounded for N = 2 = m, growing linearly in L for N = 3, bounded for (1-λ²/L²)^N. The size L^m(Ld)^{-(m+1)} is right for fixed d. That (1) holds for every N with λ²/L² agrees with my memory of the literature and with the numerics; I did not consult [8] or [18]. |
| A.2 | agree with the gap, **quotation and one detail wrong** | A16; p. 2122. (i) The paper does not name Riesz-Thorin here and does not write "for f ∈ E_L". It says "by interpolating between the L^1-norm and L^∞-norm, we will have the claimed result for the L^2-norm". Riesz-Thorin is named only in Theorems 9 and 10, where it is legitimate. Remove the quotation marks. (ii) The reproducing formula (13) is used for (15), not for (16); (16) is called trivial because the points lie outside A_L. (iii) In the first repair, f ↦ (B_2L f(z_j))_j must also be split into the parts from A_L and from M∖A_L, and (16) must be proved again from the kernel; otherwise the factor η is lost. The Cauchy-Schwarz repair is complete. |
| A.3 | agree, slightly imprecise | A18; p. 2132. "R[v] is not in E_L" should be "need not be in E_L": it is when B(z,z) is constant (sphere, projective spaces, flat torus). In fairness: p. 2132 says "p(·,z) ∈ E_{Lε/C}" and p. 2131 divides by B(z_j,z_j), so the authors had the right normalization in mind; the slip is in the order of the arguments. |
| A.4 | agree in part, **incomplete and imprecise** | A6, A9, A17, A19. The inclusion problem is real in Theorem 9 only. In Theorem 10 the integer part is harmless, since [(1-ε)L] ≤ (1-ε)L. "The families are defined for all real L ≥ 1" is a reading, not a fact of the paper: it writes "L ≥ 1" and uses integer parts, which suggests L ∈ ℕ. Missing: with real L and the integer part, Theorem 9 is false (A6); with integral L, the integer part skips degrees in Theorem 11 (A19). Dropping the integer part with real L repairs all three points, so the choice made is good. |
| A.5 | agree, wording too weak | A3; p. 2107. The factor is not "superfluous": with it the equivalence is false. |
| A.6 | agree | A27; p. 2139. "Not justified" is the fair wording; I have no counterexample to 2max(C_1,C_2). The missing cases listed are the right ones. |
| A.7 | **wrong in part** | A4, A5; pp. 2136-2138. The remark on |γ| = 1 is right. "Slips in constants **and exponents** of the change of variable" is a false accusation: I recomputed every exponent on p. 2137 (A(r) in the variable t, the operator, α, β) and all are correct. (num) P_k^{(α,β)}(cos √2 r) is an eigenfunction of (30) for d = 1, 2, 4. The only slip there is the constant: the prefactor should be 2, not c', hence the eigenvalues on p. 2138 are -2k(k+dm/2-1). Missing: Pol_L = {0} for odd L, and {Δp ≡ 0} selects only degree L. |
| Heading of A | agree | "None of them affects the truth of the main theorems": yes, for Theorems 1, 2, 8, 11. Theorem 9 needs the convention of A6. |
| B.1 | right, **wrong place** | A30. The phrase is in the abstract only. The introduction (p. 2103) has the correct λ_{k_L} ≤ L. "Eigenvalues less than L²" on p. 2138 is also correct. |
| B.2 | agree, **wrong section** | A2; p. 2106. As printed Lemma 1 is false for N ≥ m+2, so this belongs to section A, next to A.1. C^N at 0 is enough. |
| B.3 | agree, wording | A7; pp. 2117, 2126. Say "nonincreasing", since β_ε is constant on [0,1-ε]. The condition is β_ε(1/(1+ρ)) > 0 ("1/(1+ρ) < 1 in the region" is unclear). With ε < ρ/(1+ρ) monotonicity is not needed. The figure on p. 2105 shows a decreasing function, so this is an omission in the text only. |
| B.4 | **half wrong** | A24; p. 2116. λ = 0 can occur. λ = 1 cannot when M∖A_L has interior points, which is the case for R ≪ L: Tf = f gives B_L^ε f = 0 on M∖A_L, and a finite sum of eigenfunctions that vanishes on an open set is 0 (unique continuation for the harmonic function Σ c_i sinh(λ_i t)/λ_i φ_i on M×ℝ). So the printed "1 >" is true, though unproved; only "> 0" is false. |
| B.5 | agree | A11, A31; pp. 2117, 2124, 2127. The printed index is true but not sharp: not an error. |
| B.6 | agree | A13; p. 2112. For open balls the min is attained (lower semicontinuity), for closed balls the max. |
| B.7 | agree, wording | A21; p. 2133. For R fixed both the lower and the upper limits are within ε of 1; "the upper limit is close to 1" is not enough alone. This is a false step of the paper and could be in section A. |
| B.8 | agree, ambiguous | "(2)" is item (2) of the list on p. 2104, but it is also the number of the displayed equation (2) on p. 2105. The same o(L^m) is needed in item (1). Say that the paper's O(L^{m-1}) is correct. m_L → ∞ is indeed not needed. |
| B.9 | agree | A35. The constant 5/2 of the paper is also correct. |
| C.1 | agree | For fixed R and L → ∞ the volume asymptotics of balls also give the annuli in Lemma 5 and Remarks 7, 8. Section 5 needs the product property too. |
| C.2 | agree | The closed graph argument of the paper (p. 2108) is correct. |
| C.3 | agree | B(ξ,R/L) = B(ξ,R'/L'). |
| C.4 | agree | Consistent with B.8. |
| C.5 | imprecise | (4) on p. 2106 is ‖∇f‖_∞ ≲ L‖f‖_∞. An L² form is a different inequality ([14, Prop. 3.4] is the one with ‖f‖_2). Theorem 9 needs the sup norm form; it follows from the Lipschitz version of Lemma 1. |
| C.6 | agree | If f, g are in E^M, then (fg)∘π is in E^N_{L(1+Cε)}; the spectral projections of fg pull back to those of (fg)∘π, and π is onto. It applies to ℝℙ, ℂℙ, ℍℙ through the Hopf fibrations. It does not give the Cayley plane from a sphere; use the compact group F_4. |

**Status words.** C.1 says that the four facts "are proved for compact manifolds", and other entries say "we use", "is replaced by". When I read the files, the theorems of `BeurlingLandau/Manifold/Main.lean` and most modules were `sorry`. These sentences are plans for now and must not be published before the proofs are done.

**Same error elsewhere.** `blueprint/M20_Examples.md` (line 11) also says that the exponents of the projective space computation have slips; correct it together with A.7.

## Part C. New findings, not in the notebook

- **C1 (G)** Theorem 11: (22) says nothing about the skipped degrees, e.g. 10, 21, 32, 43 for ε = 0.1 and L ∈ ℕ (A19).
- **C2 (F/H)** Theorem 9 is false for real L with the integer part: S², ε = 0.01, L = 1.9 (A6).
- **C3 (F)** Lemma 1 is false as printed for N ≥ m+2; the notebook has it only as a clarification (A2).
- **C4 (F)** p. 2138: the eigenvalues are -2k(k+dm/2-1) in the metric of p. 2137; L* changes (A5).
- **C5 (F)** p. 2136: Pol_L = {0} for odd L, no meaning for the non-integral L*, and {p ∈ Pol_L : Δp ≡ 0} is not the direct sum (A4).
- **C6 (G)** pp. 2122, 2131: the balls B(z_Lj,s/L) are not disjoint; use s/(2L) (A22).
- **C7 (G)** p. 2125: f_j ∈ e(L) does not give Σc_j f_j ∈ e(L); take f_j of minimal norm (A23).
- **C8 (G)** p. 2110: R∘S is invertible, R is only onto (A26).
- **C9 (G)** p. 2120: the factor (1-(1-ε)^{m-1}) in the remainder is unjustified; harmless (A25).
- **C10 (G)** p. 2133: constants (1±ε)^{∓m} in (22), (23) after the change of index (A20).
- **C11 (G)** Cayley plane announced, not proved (A28); E_L ≠ Π_L on the sphere, and the inequality L* + (εL)* ≤ (L(1+ε))* is needed for the projective spaces (A29).
- **C12 (H)** t_0, t_1 depend on the M-Z or interpolation constant and must be uniform in f_L, L, R, ξ (A10); uniformity in ξ in the proof of Theorem 8 (A12).
- **C13 (H)** 0 < ε < 1 (A8); ε < C when (20) is used with ε/C (A15); n_L ≥ 2 for the index n_L - 1 (A11); S¹ in Remark 9 (A14).
- **C14 (M)** A30 (definition of k_L), A32, A33, A34, A36, A37, A38.

Change made to Part A after opening the notebook: only the wording of A25, made more favourable to the paper (the printed formula is true for fixed ε). Nothing in it comes from the notebook.
