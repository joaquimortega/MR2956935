# Notebook
Mistakes, clarifications and simplifications found while formalizing J. Ortega-Cerdà, B. Pridhnani, *Beurling–Landau's density on compact manifolds*, J. Funct. Anal. 263 (2012), 2102–2140. Page and equation numbers are those of the journal. None of them affects the truth of the main theorems.

## A. Mistakes
1. **The estimate (1) for `S_L^N` with large `N`.** The kernel of `(1-λ/L)_+^N` does not have the decay `(1+Ld)^{-(N+1)}` for `N>m`: the multiplier `(1-|ξ|)^N` is not smooth at `ξ=0`, and this gives a term of size `L^m(Ld)^{-(m+1)}`. The estimate is right for `N ≤ m`, and for all `N` for the multiplier `(1-λ²/L²)^N`. Proposition 2 uses it; there `N=m`, or a smooth cut-off as in Lemma 1, is enough. We use the second.
2. **Lemma 6 (and 7).** (16) is proved only for functions of `E_L`, using the reproducing formula, and then the Riesz–Thorin theorem is applied "for `f∈E_L`". The theorem needs a linear operator with bounds on the whole `L¹` and `L^∞` (or a projection onto `E_L` bounded on these spaces). It can be repaired: apply it to `f ↦ (B_{2L}f(z_j))_j` on `L^p(M)`, or, as we do, use the Cauchy–Schwarz inequality with the same estimates.
3. **Theorem 10.** The weight in the definition of `R[v]` is `p(z,z_j)`, normalized by `B(z,z)`, so `R[v]` is not in `E_L`. It must be `p(z_j,z)`.
4. **Theorems 9–11, integer parts.** `𝒵_ε(L)=𝒵([(1+ε)L])`. The product property gives `E_L·E_{ε'L}⊂E_{(1+ε)L}`, which is not contained in `E_{[(1+ε)L]}`. Without the integer part the argument is right, since the families are defined for all real `L≥1`. In Theorem 10, `𝒵((1-ε)L)` is not defined for `1≤L<1/(1-ε)`; one has to ask for Fekete points for `L≥1-ε`.
5. **Remark 3.** The factor `1/k_L` on the left is superfluous: with normalized kernels the condition is `∑|c_j|² ≃ ‖∑c_jK̃_L(z_j,·)‖²`.
6. **Products of admissible manifolds (Section 5.3).** The constant `2max(C₁,C₂)` is not justified: the property (20) is assumed for `L≥1` and `ε<1`, but the factors of an eigenfunction of the product can have a frequency smaller than `1`, or `f` can have a smaller frequency than `g` in one of the factors. The result is true with a constant that depends also on the first positive eigenvalue.
7. **Projective spaces.** In the definition of `Pol_L`, `p(γx)=|γ|^Lp(x)` for polynomials of degree `≤L` is meant for `|γ|=1` only (otherwise `Pol_L` consists of homogeneous polynomials); there are slips in constants and exponents of the change of variable. We use a simpler argument, see C.6.

## B. Clarifications
1. "Eigenvalues less than `L`" in the abstract and the introduction means `λ_i² ≤ L²`: `E_L` is spanned by the eigenfunctions with *frequency* `λ_i≤L`.
2. Lemma 1 needs that `H`, extended as an even function, is smooth at `0`. For the functions `β_ε`, constant near `0`, this is clear.
3. `β_ε` has to be decreasing on `[0,1]`: this is used in Lemma 4 (`β_ε(λ/(L(1+ρ))) ≥ β_ε(1/(1+ρ))` for `λ≤L`). And `δ=Cβ_ε²(1/(1+ρ))>0` needs `1/(1+ρ)<1` in the region where `β_ε>0`; we choose `ε<ρ/(1+ρ)`.
4. The eigenvalues of the modified concentration operator satisfy `0≤λ≤1`, with possible equalities.
5. In the use of the Weyl–Courant lemma the index `n_L-1` can be `n_L`. Lemma 3 needs `N_L<k_L` as it is written; if the statement is "at most `N_L` eigenvalues are larger than `γ`", no condition is needed.
6. In Definition 4 `max` and `min` over `ξ∈M` are `sup` and `inf` (the counting function is not continuous).
7. In (25) the quotient tends to `1` if `R=R(L)→∞` slowly; with `R` fixed the upper limit is close to `1`, which is enough.
8. (2) holds with the error `o(L^m)` and nothing more is needed. The assumption `m_L→∞` for the families of points is not needed.
9. The torus: the frequencies are `m,n∈ℤ`; the triangle inequality gives the constant `C=1`.

## C. Simplifications and changes in the proofs
1. *Two layers.* The arguments of the paper use only four facts on the manifold: the volume of small balls, the local Weyl law, Lemma 1 and its Lipschitz version. They are stated for a "localized spectral system" and proved for compact manifolds in a second layer. The paper quotes these facts.
2. *Lemma 2.* The closed graph theorem is replaced by its elementary proof (a sequence of worst data).
3. *Proposition 3* is stated as a bound for `L` large that is uniform in `ξ`; `A_L` with `ρ` is reduced to `ρ=0` by the substitution `L'=L(1+ρ)`, `R'=R(1+ρ)`.
4. *Local Weyl law.* From approximate heat kernels of order zero (Gaussian functions in charts), the mean value inequality, and the theorem of Karamata uniformly in the point. Only `o(L^m)` is obtained, which suffices.
5. *Lemma 1.* From finite propagation speed for the wave equation, with some finite speed (not necessarily `1`), and the Fourier transform; Bernstein's inequality (4) in `L²` form from Bochner's formula and the mean value inequality for `|∇u|²`.
6. *Projective spaces.* If `π:N→M` is onto and `Δ_N(f∘π)=(Δ_Mf)∘π`, `M` is admissible when `N` is.
