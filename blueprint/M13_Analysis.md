# M13 — `Summation.lean`, `Karamata.lean`, `Multiplier.lean` (one-variable analysis)
Depends on: `Defs`, `System`.

## `exists_sum_weight_le`
Let `k(i) = ⌊x_i/L⌋ ∈ ℕ`. If `k(i)=k`, then `x_i ≤ (k+1)L` and `W(x_i/L) ≤ A/(1+k)^{p+2}` (as `x_i/L ≥ k`). Hence the sum over `{k(i)=k}` is at most `A(1+k)^{-p-2}B((k+1)L)^p = ABL^p(1+k)^{-2}`. Only `k` with `k+1 > R` occur.
`∑_{k ≥ 0, k+1>R}(1+k)^{-2} ≤ C/(1+R)`: `(1+k)^{-2} ≤ 2(1/(k+1)-1/(k+2))`, telescopic; the first `k` has `k+1 ≥ max(R,1) ≥ (1+R)/2`. Use `Finset.sum_fiberwise`.

## `karamata_uniform` (Karamata's proof; `T(t,y) = t^γ∑a_i(y)e^{-tx_i}`)
Let `ν_{t,y}(q) = t^γ∑_i a_i(y)e^{-tx_i}q(e^{-tx_i})` for bounded `q` on `[0,1]`, and `σ(q) = (κ/Γ(γ))∫_0^∞e^{-u}u^{γ-1}q(e^{-u})du`. (`κ ≥ 0` follows if `Y` is not empty.)
1. `q(u)=u^k`: `ν_{t,y}(q) = t^γ∑a_ie^{-(k+1)tx_i} = (k+1)^{-γ}T((k+1)t,y) → κ(k+1)^{-γ} = σ(u^k)` uniformly in `y` (`Real.integral_rpow_mul_exp_neg_mul_Ioi`). So `ν_{t,y}(P)→σ(P)` uniformly, for every polynomial `P`.
2. `q` continuous on `[0,1]`: by Weierstrass `|q-P|≤η`, `|ν(q)-ν(P)| ≤ ην(1) ≤ η(κ+1)`, the same for `σ`. So uniform convergence.
3. `h(u) = u^{-1}1_{u ≥ 1/e}`. `ν_{t,y}(h) = t^γ∑_{x_i ≤ 1/t}a_i(y)`; `σ(h) = (κ/Γ(γ))∫_0^1u^{γ-1}du = κ/(γΓ(γ)) = κ/Γ(γ+1)`. For `δ` small let `h_δ^±` be continuous, `h_δ^- ≤ h ≤ h_δ^+ ≤ e`, equal to `h` if `|log u + 1| ≥ δ`: for instance `h^+(u) = max(u,e^{-1})^{-1}·ℓ(u)`, `ℓ` piecewise linear in `log u`. `σ(h_δ^+)-σ(h_δ^-) ≤ (κ/Γ(γ))e∫_{1-δ}^{1+δ}e^{-u}u^{γ-1}du → 0`.
Then `σ(h)-2η ≤ σ(h_δ^-)-η ≤ ν(h_δ^-) ≤ ν(h) ≤ ν(h_δ^+) ≤ σ(h_δ^+)+η ≤ σ(h)+2η` (`ν=ν_{t,y}`) for `t<t_0`, uniformly. Put `t=1/X`.
The sums over `i` are `tsum`s of nonnegative terms dominated by `C a_ie^{-tx_i}`, summable by `hsum`. First look for an existing Karamata/Hardy–Littlewood theorem in the store (`TauCeti/NumberTheory/LSeries/HigherPole`, `Mathlib` "Tauberian"), but it must be uniform in `y`: a version for sequences of measures would do (argue by contradiction with a sequence `(t_n,y_n)`).

## `exists_isLocalizer`
`η` = a smooth even bump, `≥0`, `>0` near `0`, supported in `[-1,1]`: `ContDiffBump (0:ℝ)` with `rIn=1/4`, `rOut=1/2` (even because it is a function of `‖x‖`). `Φ(x)=∫η(t)cos(tx)dt`. For `|x| ≤ 1`, `|t|≤1`: `cos(tx) ≥ cos 1>0`, so `Φ(x)>0`. `Φ` is (the real part of) the Fourier transform of a Schwartz function at `x/2π`: `HasCompactSupport.toSchwartzMap`-like, `SchwartzMap.fourierTransformCLM`; this gives smoothness and decay.

## `IsMultiplier.exists_fourier`
`G = H/Φ²` where `|x| ≤ 1` and `0` elsewhere. `G` is smooth: `Φ>0` on a neighbourhood `(-1-δ,1+δ)` of `[-1,1]` by continuity, `H=0` for `|x|≥1`. `G` is even with compact support. So `G` is Schwartz; `g(t) = (1/2π)∫G(x)cos(tx)dx` is, up to scaling, its Fourier transform: continuous with fast decay, and `G(x)=∫g(t)cos(tx)dt` by Fourier inversion (`SchwartzMap` inversion; the sine part vanishes because `G` is even). `H = Φ²G` for all `x` (for `|x|≥1` both are `0`).

## Added after the review (follow this where it differs from the text above)
**M13, `karamata_uniform`: garbled chain of inequalities.** Replace the line `σ(h)-2η ≤ ν(h_δ^-)-… ≤ ν(h)` by
`σ(h)-2η ≤ σ(h_δ^-)-η ≤ ν(h_δ^-) ≤ ν(h) ≤ ν(h_δ^+) ≤ σ(h_δ^+)+η ≤ σ(h)+2η`,
and define the functions: `h_δ^± = u^{-1}ℓ^±(u)`, `ℓ^-` continuous, `0` for `u ≤ e^{-1}`, `1` for `u ≥ e^{-1+δ}`; `ℓ^+` continuous, `0` for `u ≤ e^{-1-δ}`, `1` for `u ≥ e^{-1}`. The rest is right: `σ(u^k) = κ(k+1)^{-γ}`, `σ(h) = κ/Γ(γ+1)`, `e^{-tx} ≥ e^{-1} ⟺ x ≤ 1/t`.

## Implementation notes

In `karamata_uniform` the two continuous functions are `(max u e⁻²)⁻¹` times ramps that are linear
in `u` (not in `log u`); see `exists_kStep_approx` and `kSigma_sub_le`. The tail sum of
`exists_sum_weight_le` uses Mathlib's `sum_Ioo_inv_sq_le`.
