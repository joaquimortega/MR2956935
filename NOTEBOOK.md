# Notebook
Mistakes, clarifications and simplifications found while formalizing J. Ortega-Cerdà, B. Pridhnani, *Beurling–Landau's density on compact manifolds*, J. Funct. Anal. 263 (2012), 2102–2140. Page and equation numbers are those of the journal. Theorems 1, 2, 8, 11 and the other results of Sections 3 and 4 are true, with the short repairs below. The independent audit is in `reviews/rv0_paper_audit.md`.

## A. Mistakes
1. **Estimate (1), p. 2105, for `N>m`.** The multiplier `(1-|ξ|)_+^N` is not smooth at `ξ=0`; this gives the kernel a term of size `L^m(Ld)^{-(m+1)}`, so the decay `(1+Ld)^{-(N+1)}` holds only for `N≤m`. For `(1-λ²/L²)^N` it holds for all `N`. Proposition 2 uses (1); there `N=m`, or a smooth cut-off as in Lemma 1, is enough. We use the second.
2. **Lemma 1, p. 2106**, as it is printed. `H` is only defined on `[0,∞)`, and its derivatives at `0` have to be compatible with an even extension: `H(x)=(1-x)_+^5` on `𝕊²` is a counterexample for `N≥m+2`. The lemma is right if the even extension of `H` is smooth. The functions `β_ε`, constant near `0`, satisfy this, so the applications are right.
3. **Lemma 6, p. 2122 (and Lemma 7).** (15) and (16) are proved for `f∈E_L`, and the `L²` inequality is obtained "by interpolating between the `L¹`-norm and `L^∞`-norm". Interpolation needs a linear operator bounded on the whole spaces, and (16) is trivial only because `f(z_j)` is a value of `f` itself. The Cauchy–Schwarz inequality with the same estimates of `∑h_j(w)` gives the `L²` inequality directly.
4. **Theorem 9, p. 2128, integer part.** `𝒵_ε(L)=𝒵([(1+ε)L])`. The product property gives `E_L·E_{ε'L}⊂E_{(1+ε)L}`, which is not contained in `E_{[(1+ε)L]}`. For real `L` the statement with the integer part is false: on `𝕊²` with `ε=0.01`, `L=1.9`, there is one point for a space of dimension 4. It is right for integer `L`, or for real `L` without the integer part. We use the second. In Theorem 10 the integer part does no harm, but `𝒵((1-ε)L)` must be defined for `1≤L<1/(1-ε)` too.
5. **Theorem 11, p. 2133.** If `L` runs over the integers, `[(1+ε)L]` skips some degrees (10, 21, 32, … for `ε=0.1`), and nothing is said about them. With real `L` and no integer part the argument is complete. In (22), (23) the change from `L` to `(1±ε)L` gives factors `(1±ε)^{∓m}`; this is harmless.
6. **Theorem 10, p. 2132.** In `R[v]` the weight is written `p(z,z_j)`, normalized by `B(z,z)`; then `R[v]` need not be in `E_L`. It should be `p(z_j,z)`. (The text around it uses the right normalization.)
7. **(25), p. 2134.** For fixed `R` the quotient does not tend to `1`; its lower and upper limits are close to `1` if `R` is large. This is enough for the proof; or one takes `R=R(L)→∞` slowly.
8. **Remark 3, p. 2107.** The factor `1/k_L` on the left must be deleted: with normalized kernels the condition is `∑|c_j|² ≃ ‖∑c_jK̃_L(z_j,·)‖²`.
9. **Products of admissible manifolds, p. 2139.** The constant `2max(C₁,C₂)` is not justified: (20) is assumed for `L≥1` and `ε<1`, but in one of the factors the frequency of `f` can be smaller than `1`, or smaller than that of `g`. The result is true with a constant that depends also on the first positive eigenvalues.
10. **Projective spaces, pp. 2136–2138.** With the metric of p. 2137 the eigenvalues are `-2k(k+dm/2-1)` (the operator in the variable `t` has the factor `2`, not `c'`). In `Pol_L` the condition should be `p(γx)=p(x)` for `|γ|=1`: as printed, `Pol_L={0}` for odd `L`, and `Harm_L` contains only the harmonics of degree `L`, not the direct sum. The conclusion is true. We use a simpler argument, see C.6.

## B. Clarifications
1. "Eigenvalue less than `L`" in the abstract means `λ_i≤L`, where the eigenvalue of `Δ` is `-λ_i²`.
2. `0<ε<1` in all the paper, and `ε<C` when (20) is used with `ε/C` (the constant `C` can be increased).
3. In Lemma 4 one needs `β_ε(1/(1+ρ))>0`, and that `β_ε` is nonincreasing, for `β_ε(λ/(L(1+ρ)))≥β_ε(1/(1+ρ))`, `λ≤L`. If `ε<ρ/(1+ρ)`, `β_ε=1` there and both hold.
4. The smallest eigenvalue of the modified concentration operator can be `0` (if `L` is one of the frequencies `λ_i`, since `β_ε(1)=0`), and the largest can be `1` (if the set is all of `M`). This is not used.
5. In the use of the Weyl–Courant lemma (Lemma 4) the index `n_L-1` can be `n_L`. Lemma 3 needs `N_L<k_L` as it is written; for the statement "at most `N_L` eigenvalues are larger than `γ`" no condition is needed.
6. In the proof of Lemma 4 the interpolants `f_j` must be those of least norm, that is, orthogonal to the functions of `E_L` that vanish on `𝒵(L)`: this is a linear condition, so the combinations `∑c_jf_j` also have least norm.
7. In Theorem 4 `‖R∘S-Id‖<1` shows that `R∘S` is invertible, so `R` is onto.
8. In Lemma 6 and Theorem 9 the balls `B(z_j,s/L)` are not disjoint; one takes the radius `s/2L`.
9. In Definition 4 `max` and `min` over `ξ` are `sup` and `inf`. The proof of Theorem 8 is written for a fixed centre `ξ`; all the estimates are uniform in `ξ`, as is needed.
10. In Lemmas 6, 7, 3 and 4 the numbers `t₀`, `t₁` do not depend on `f_L`, `L`, `R`, `ξ`; in Lemmas 3 and 4 they depend also on the constant of the Marcinkiewicz–Zygmund or interpolation inequality.
11. In p. 2120 the remainder `O(L^{m-1})` for `K_L-K_{L(1-ε)}` has a constant that depends on `ε`; its factor `1-(1-ε)^{m-1}` is not justified and not needed.
12. For all the results the local Weyl law with the error `o(L^m)`, uniform in the point, is enough. The assumption `m_L→∞` is not needed.
13. The torus: `m,n∈ℤ`; the triangle inequality gives the constant `C=1`.
14. Section 5.3 mentions the Cayley plane, but its product property is not discussed.
15. *Statements of the formalization.* The dimension is `m≥1` instead of `m≥2`. The functions are real valued; `Remarks.lean` has the equivalence with complex values. Repeated points are allowed, and are counted with multiplicity in the sums and in the densities. In Theorem 7, `ε̃=2ε`. In Proposition 2, `R₀` depends only on `M`.
16. *Real `L`.* The results for real `L` contain those for integer `L`: extend a Marcinkiewicz–Zygmund family by `𝒵(⌈L⌉)`, an interpolating family by `𝒵(⌊L⌋)` and a Fekete family by any Fekete points. Theorems 9 and 10 with the integer part, for `L` large, follow from the real versions at the degrees `[(1+ε)L]/(1+ε/2)≥L` and `[(1-ε)L]/(1-ε)≤L`.
17. *The distance.* It is the Riemannian distance. On the sphere the chordal distance is equivalent to it, but the densities and the constants of the paper are written with the Riemannian one. `Examples/Fekete.lean` has Theorem 2 for manifolds without a given distance.

## C. Simplifications and changes in the proofs
1. *Two layers.* The arguments of the paper use only four facts on the manifold: the volume of small balls, the local Weyl law, Lemma 1 and its Lipschitz version (which gives Bernstein's inequality (4)). They are stated for a "localized spectral system", and proved for compact manifolds in a second layer. The paper quotes these facts.
2. *Lemma 2.* The closed graph theorem is replaced by its elementary proof (a sequence of worst data).
3. *Proposition 3* is stated as a bound for `L` large that is uniform in `ξ`; `A_L` with `ρ` is reduced to `ρ=0` by the substitution `L'=L(1+ρ)`, `R'=R(1+ρ)`.
4. *Local Weyl law.* From approximate heat kernels of order zero (Gaussian functions in charts), a mean value inequality, and the theorem of Karamata uniformly in the point. Only `o(L^m)` is obtained, which suffices.
5. *Lemma 1.* From finite propagation speed for the wave equation, with some finite speed (not necessarily `1`), and the Fourier transform. The Lipschitz version uses `|∇f|² ≤ CL^{m+2}‖f‖₂²` on `E_L`, from Bochner's formula and the mean value inequality for `|∇u|²`.
6. *Projective spaces.* If `π:N→M` is onto and `Δ_N(f∘π)=(Δ_Mf)∘π`, `M` is admissible when `N` is.
7. *Theorems 9 and 10.* The two proofs share the weights `p(z,w)=b(z,w)/b(z,z)`, where `b` is the kernel of a smooth cut-off.
8. *Theorem 7.* The subfamily exists for all `ε>0`; the condition `ε≤ε₀` is kept as in the paper.

## D. How the formalized proofs compare with those of the paper
| Result | Proof |
|---|---|
| Theorem 3 | as in the paper; the mean value estimates are written with the kernel of a smooth cut-off instead of a gradient bound |
| Lemma 2 | elementary, without the closed graph theorem (C.2) |
| Proposition 1, Theorems 4, 5, 6 | as in the paper |
| Proposition 2 | as in the paper, with a smooth cut-off instead of `S_L^N` (A.1) |
| Theorem 7 | as in the paper: a maximal separated subfamily |
| Lemma 5, Proposition 3, trace estimates | as in the paper |
| Lemmas 6, 7 | Cauchy–Schwarz with the kernel instead of interpolation of operators (A.3) |
| Lemmas 3, 4 | as in the paper, with the details of B.3, B.5 and B.6 |
| Theorem 8 (= 1) | as in the paper |
| Theorems 9, 10 | as in the paper, with real degrees and the weight of Theorem 10 corrected (A.4, A.6) |
| Theorem 11 (= 2) | as in the paper, with real degrees and (25) for fixed `R` (A.5, A.7) |
| Local Weyl law, Lemma 1, Bernstein's inequality | quoted in the paper; proved here (C.4, C.5) |
| Spheres | spherical harmonics, as in the paper |
| Real projective spaces | as a quotient of the sphere, instead of Jacobi polynomials (C.6, A.10) |
| Tori | trigonometric functions, as in the paper |
| Products | as in the paper, with another constant (A.9) |

The complex and quaternionic projective spaces and the Klein bottle, whose product property is stated in Section 5.3, are not formalized: no Riemannian metric on them was found in Tau Ceti. The argument of C.6 would reduce them to the spheres and to a torus.
