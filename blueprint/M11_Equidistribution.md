# M11 — `Equidistribution.lean` (Theorem 11 = Theorem 2)
Depends on: M09, M10. `σ = μ/μ(M)`, `μ_L = (1/k_L)∑δ_{z_{L,j}}`.

1. `fekete_balls`. The paper uses `𝒵_ε(L) = 𝒵([(1+ε)L])`; with the integer part only integer degrees would be reached, so we take `(1+ε)L`. Lower bound: by `theorem9` and `uniformlySeparated…`, `exists_count_lower` for `𝒵_ε`: for `R` large, `L` large, all `ξ`: `#(𝒵((1+ε)L)∩B(ξ,R/L)) ≥ (1-η')k_Lσ(B(ξ,R/L))`.
Put `L' = (1+ε)L`, `R' = (1+ε)R`: `B(ξ,R/L) = B(ξ,R'/L')`, `k_{L'}/k_L → (1+ε)^m` (`tendsto_finrank`): `#(𝒵(L')∩B(ξ,R'/L')) ≥ (1-η')(1+ε)^{-m}(1-η'')k_{L'}σ(B)`. Choose `ε`, `η'`. Upper bound: the same with `theorem10`; the hypothesis there needs Fekete points for `1-ε ≤ L < 1`: replace `𝒵(L)` for `L<1` by a set of Fekete points (`exists_isFekete`);
this does not change the statement for large `L`. Both hold for all large `R'`, so for a common one. `card = k_L` because `IsFekete` has a basis indexed by `Fin n`.
2. `tendsto_average_of_balls` (proof of the paper). `r = R/L`, `f_r(z) = (1/σ(B(z,r)))∫_{B(z,r)}f dσ`. `|μ_L(f)-σ(f)| ≤ 2‖f-f_r‖_∞+|(μ_L-σ)(f_r)|`, and `‖f-f_r‖_∞→0` by uniform continuity. Fubini, with `z∈B(w,r) ⟺ w∈B(z,r)`:
`(μ_L-σ)(f_r) = ∫f(w)[∫_{B(w,r)}σ(B(z,r))^{-1}d(μ_L-σ)(z)]dσ(w)`. By `hvol`, `|σ(B(w,r))/σ(B(z,r))-1| ≤ η` for `r` small, all `z`, `w` (29). So the bracket is at most `|μ_L(B(w,r))/σ(B(w,r))-1| + η(μ_L(B(w,r))/σ(B(w,r))+1) ≤ η+η(2+η)`, by `hball`, for this `R` and `L` large. So `limsup|μ_L(f)-σ(f)| ≤ C‖f‖_∞η` for every `η`.
(In the paper, (25) says that the quotient tends to 1 for `r_L = R/L`; this needs `R=R(L)→∞` slowly. With `R` fixed the quotient is within `η` of 1, which is enough.) Measurability of `z ↦ σ(B(z,r))`: lower semicontinuous; or `measurable_measure_prodMk_left` for the open set `{d(z,w)<r}`.
3. `theorem11`: 1 and 2.

## Implementation notes

The pointwise comparison of the two averages of `1 / σ(B(z, r))` is
`abs_sum_inv_sub_setIntegral_le`. The two bounds of `fekete_balls` are `eventually_le_card_fekete` and
`eventually_card_fekete_le`.
