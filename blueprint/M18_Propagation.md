# M18 — `Manifold/Propagation.lean`
Depends on: M15, M14 (definitions).

1. `exists_smooth_approx`. Finite cover by charts `φ_k` centred at `p_k`: balls `B̄(φ_k(p_k),2r_k)` where the distance and the gradient are comparable (M15.6, M15.7), the sets `φ_k^{-1}(B(r_k))` cover `M`; `(χ_k)` a smooth partition of unity subordinate to them (`SmoothPartitionOfUnity.exists_isSubordinate`), `|∇χ_k|≤C`.
`f` is 1-Lipschitz, so `F_k=f∘φ_k^{-1}` is `C`-Lipschitz on `B̄(2r_k)`. Let `F̃_k` be a `C`-Lipschitz extension to `E` (`LipschitzOnWith.extend_real`), and `F_k^ε=F̃_k*η_ε` a mollification (`ContDiffBump.normed`, `ContDiffBump.dist_normed_convolution_le`): smooth, `C`-Lipschitz, so `|dF_k^ε|≤C`, `|F_k^ε-F̃_k|≤Cε`.
`ψ=∑_kχ_k·(F_k^ε∘φ_k)`. `|ψ-f|≤Cε`. `∇ψ=∑χ_k∇(F_k^ε∘φ_k)+∑∇χ_k·(F_k^ε∘φ_k-f)` as `∑∇χ_k=0`: `≤C+C·Cε`. Take `ε=min(1,δ/C)`. The constant does not depend on `f`, `δ`.
2. `energy_le`. `u(t)=∑_Fc_is_i(t)φ_i`, `s_i(t)=sin(tλ_i)/λ_i` (`t` if `λ_i=0`), `u_t=∑c_icos(tλ_i)φ_i`, `u_{tt}=Δu`. `𝓔(t)=∫θ(ψ-at)(u_t²+|∇u|²)`. Differentiate under the integral:
`𝓔' = -a∫θ'(ψ-at)(u_t²+|∇u|²)+2∫θ(ψ-at)(u_tΔu+⟨∇u,∇u_t⟩)`. Green: `∫(θu_t)Δu=-∫⟨∇(θu_t),∇u⟩=-∫θ⟨∇u_t,∇u⟩-∫θ'u_t⟨∇ψ,∇u⟩`. So `𝓔'=-∫θ'[a(u_t²+|∇u|²)+2u_t⟨∇ψ,∇u⟩] ≤ 0`, because `|2u_t⟨∇ψ,∇u⟩| ≤ a(u_t²+|∇u|²)` and `θ'≥0`. `u(0)=0`: `∇u=0`, `𝓔(0)=∫θ(ψ)(∑c_iφ_i)²`; drop `|∇u|²` at time `t`.
To avoid `|∇u|²` as a function of time and space one can expand it in the finite sum `∑c_ic_js_is_j⟨∇φ_i,∇φ_j⟩`.
3. `exists_hasPropagation`. `C` from 1; `c=C`. Let `C|t|<r`; by parity of the cosine `t≥0`. If `f=0` a.e. nothing to do; else let `A={f≠0}`, `ρ(x)=dist(x,A)` (`Metric.infDist`, 1-Lipschitz). `v≠0` implies `ρ≥r`. Let `δ=(r-Ct)/4`, `ψ₀` from 1 for `ρ`, `ψ=ψ₀-δ`: `ψ≤0` on `A`; `ψ ≥ r-2δ = Ct+2δ` where `v≠0`.
`θ(x)=Real.smoothTransition (x/δ)`: smooth, monotone, `0` for `x≤0`, `1` for `x≥δ`. `energy_le` with `c_i=coef f i`, `a=C`: `∫_{v≠0}(∑_Fc_icos(tλ_i)φ_i)² ≤ ∫θ(ψ)(∑_Fc_iφ_i)²`. The right side: `θ(ψ)f=0`, so it is `∫θ(ψ)(∑_Fc_iφ_i-f)² ≤ ‖∑_Fc_iφ_i-f‖²→0` along the finite sets `F` (completeness).
`∑_{i∈F}cos(tλ_i)c_i(f)c_i(v)=∫(∑_Fcos(tλ_i)c_iφ_i)v`, `|·| ≤ (∫_{v≠0}(∑_F…)²)^{1/2}‖v‖₂→0`. The series converges absolutely, so its sum is `0`.
(The best speed is 1; it is not needed.)

## Added after the review (follow this where it differs from the text above)
**M18, `exists_hasPropagation`: the case `f = 0`.** `Metric.infDist x ∅ = 0`, so the distance to `A = {f ≠ 0}` has no meaning if `A` is empty. Say: "if `A = ∅` then `f = 0` and all coefficients vanish; from now on `A ≠ ∅`". The definition of `HasPropagation` uses pointwise supports. This is a weaker requirement than essential supports, it is what the proof gives, and M14 can use it after changing `v` and `U_n^z` on null sets.

## Implementation notes

The mollification is Tau Ceti's `LipschitzWith.exists_contDiff_lipschitzWith_dist_lt`, applied with
error `min 1 δ`, and the constant is `C₀² + ∑D + 1`. The proof is cut into lemmas on the chart
balls, the local extensions, the gradient of the glued function, the derivative and the sign of the
energy, the cut-off function, the partial sums and the Young inequality with a weight.
