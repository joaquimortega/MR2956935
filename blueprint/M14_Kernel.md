# M14 — `Kernel.lean` (Lemma 1, from finite propagation speed)
Depends on: M02, M13. The paper quotes Lemma 1 from the literature (Sogge, Filbir–Mhaskar). The proof here is the usual one with `cos(t√Δ)`.
Notation: `c_i(f) = S.coef f i`. `S` complete, propagation speed `c`.

1. `hasSum_mul`: polarization. `exists_multiplier`: the map `f ↦ (c_i(f))_i`, `L² → ℓ²`, is isometric (completeness) and onto because the `φ_i` are orthonormal; `(a_ic_i(f))∈ℓ²`. In Lean: the classes of `φ_i` form an orthonormal family of `Lp ℝ 2 μ`; `Orthonormal.…summable_smul`/`HilbertBasis.mk`; or `U` = limit of the finite sums (complete space).
2. `diag_le`: `f = K_L(z,·)`: `K_L(z,z)² ≤ CL^mK_L(z,z)`.
3. Averages. For `z∈M`, `n≥1`: `u_n^z = μ(B(z,1/n))^{-1}1_{B(z,1/n)}`; `μ(B)>0`. `c_i(u_n^z)` is the mean of `φ_i` over the ball, and tends to `φ_i(z)`.
For `Λ≥1`: `∑_{λ_i≤Λ}c_i(u_n^z)² ≤ CΛ^m`: by Jensen it is `≤` the mean of `K_Λ(x,x)`. For `z,z'`: `∑_{λ_i≤Λ}(c_i(u_n^z)-c_i(u_n^{z'}))² ≤ CΛ^{m+2}(d(z,z')+2/n)²`: for `f=∑_{λ_i≤Λ}b_iφ_i`, `∑b_i(c_i(u^z_n)-c_i(u^{z'}_n))` = mean of `f` over `B(z,1/n)` minus mean over `B(z',1/n)`, `≤ sup_{x,y}|f(x)-f(y)|` over `x∈B(z,1/n)`, `y∈B(z',1/n)`; take `b_i=c_i(u_n^z)-c_i(u_n^{z'})`.
4. Let `Φ,η` be a localizer. `U_n^z∈L²` with `c_i(U_n^z)=Φ(λ_i/L)c_i(u_n^z)` (1). By `exists_sum_weight_le` with `W=Φ²` (decay of order `m+2`): `‖U_n^z‖² ≤ C L^m`; by the same lemma with `p=m+2`: `‖U_n^z-U_n^{z'}‖² ≤ CL^{m+2}(d(z,z')+2/n)²`.
**Support**: if `v∈L²` vanishes on `B(z,ρ)`, `ρ > c/L+1/n`, then `∫U_n^zv = ∑_iΦ(λ_i/L)c_i(u_n^z)c_i(v) = ∫η(t)∑_icos(tλ_i/L)c_i(u_n^z)c_i(v)dt = 0` (`|t|≤1`; `HasPropagation` with `r=ρ-1/n > c|t|/L`; exchange by absolute convergence: `∑|c_i(u)c_i(v)|<∞`). So `U_n^z=0` a.e. outside `B(z,ρ)` (take `v=U_n^z1_{B(z,ρ)^c}`); change it on a null set.
5. Let `g` be the function of `exists_fourier` for `H`, `G(x)=∫g(t)cos(tx)dt`. For fixed `L`, the finite sum `S.kernel H L z w = lim_n ∑_{λ_i≤L}H(λ_i/L)c_i(u_n^z)c_i(u_n^w)`; the terms with `λ_i>L` vanish because `H(x)=0` for `x≥1`. So it is the limit of
`I_n = ∑_iG(λ_i/L)c_i(U_n^z)c_i(U_n^w) = ∫g(t)∑_icos(tλ_i/L)c_i(U_n^z)c_i(U_n^w)dt`. If `c|t|/L < d(z,w)-2ρ` the inner sum is `0`; it is always `≤ ‖U_n^z‖‖U_n^w‖ ≤ CL^m`. With `ρ=2c/L+2/n`-type choices and `n→∞`:
`|K_H(z,w)| ≤ CL^m∫_{|t| ≥ Ld(z,w)/c-5-1/c}|g(t)|dt ≤ C_NL^m(1+Ld(z,w))^{-N}` (decay of `g` of order `N+2`; if `Ld(z,w) ≤ 10c+2`, the trivial bound).
6. Lipschitz version: replace `U_n^z` by `U_n^z-U_n^{z'}`, supported in `B(z,ρ+1/L)` since `d(z,z')≤1/L`, with norm `≤ CL^{m/2}·L(d(z,z')+2/n)`; `n→∞`.

## Added after the review (follow this where it differs from the text above)
**M14.5–6, `kernel_decay`, `kernel_lipschitz`: constants.** With `ρ = 2c/L+2/n` the inner sum vanishes for `|t| < Ld/c-4-4L/(nc)`, so `-5` is right for `n` large. In step 6 the first support has radius `ρ+1/L`, so the threshold is `Ld/c-5-1/c`. Write there "`|t| ≥ Ld(z,w)/c-5-1/c`; if `Ld(z,w) ≤ 10c+2`, the trivial bound". For `Ld > 10c+2` the threshold is at least `Ld/(2c)`.

## Implementation notes

The coefficients of the normalised indicators are bounded by testing against `E_Λ`, not by Jensen.
The times are cut at `L d(z, w) / c - 5 - 2 / c` in both estimates, with no separate case for small
`L d(z, w)`. The common Fourier data are `exists_fourier_tail`.
