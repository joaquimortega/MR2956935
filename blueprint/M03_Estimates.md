# M03 — `Estimates.lean`
Depends on: M02. `h : S.IsLocalized m`. Write `B(z,r)` for the open ball. The constant `ω` below is called `c₀` in Lean.

1. `exists_volume_le`: with `η = ω` in `volume_ball`, `μB(z,r) ≤ 2ω r^m` for `r < r₀`; for `r ≥ r₀`, `μB ≤ μ(M) ≤ μ(M) r₀^{-m} r^m`.
2. `exists_le_volume`: with `η = ω/2`, `μB(z,r) ≥ (ω/2) r^m` for `r < r₀`; for `r₀ ≤ r ≤ 1`, `μB(z,r) ≥ μB(z,r₀/2) ≥ (ω/2)(r₀/2)^m ≥ (ω/2)(r₀/2)^m r^m`. `measure_univ_pos` follows (`M` nonempty).
3. `exists_diag_bounds`: for `L ≥ L₀` from `weyl` with `η = κ/2`. For `1 ≤ L ≤ L₀`: `K_L(z,z) ≥ c₀ ≥ c₀ L₀^{-m} L^m` by `diag_pos`, and `K_L(z,z) ≤ K_{L₀}(z,z) ≤ (3κ/2) L₀^m ≤ (3κ/2)L₀^m L^m` (`K_mono`).
   `exists_le_kernel_diag`: `S.kernel β L z z ≥ K_{L/2}(z,z)` (`K_le_kernel`); for `L ≥ 2` use `exists_diag_bounds`, for `1 ≤ L ≤ 2` `diag_pos` and `L^m ≤ 2^m`.
4. `exists_finrank_bounds`: integrate 3 (`integral_K_diag`). `tendsto_finrank`: `|k_L - κ μ(M) L^m| ≤ η μ(M) L^m`.
5. `exists_integral_decay_le` (the "distribution function" computations of the paper, p. 2111 and p. 2131). Let `F(z) = L^m (1+Ld(z,w))^{-N}` and `ρ' = 1 + ρ`. The set `{Ld ≥ ρ}` is the union for `k ≥ 0` of
`{2^k ρ' ≤ 1 + Ld < 2^{k+1}ρ'}`; the `k`-th piece is contained in `B(w, 2^{k+1}ρ'/L)`, measure `≤ C(2^{k+1}ρ')^m L^{-m}`, and there `F ≤ L^m (2^kρ')^{-N}`. Sum: `C 2^m ρ'^{m-N} ∑_k 2^{-k(N-m)} ≤ C 2^{m+1} ρ'^{-(N-m)}`.
In Lean it is easier to bound the function: `F ≤ ∑_k L^m (2^kρ')^{-N} 1_{B(w,2^{k+1}ρ'/L)}` and use `integral_tsum`/`lintegral_tsum`; or induct with `Finset` sums, since `M` is bounded and only finitely many `k` matter.
6. `exists_sum_decay_le`. We may suppose `s ≤ 1` (smaller separation is weaker). The balls `B_j = B(x_j, s/(2L))` are disjoint. For `z ∈ B_j`: `1+Ld(z,w) ≤ 1 + Ld(x_j,w) + 1/2 ≤ (3/2)(1+Ld(x_j,w))`, so
`(1+Ld(x_j,w))^{-N} ≤ (3/2)^N (1+Ld(z,w))^{-N}`, and `μ(B_j) ≥ c(s/2L)^m`. Hence `∑_j ≤ C_s ∫_{∪B_j} L^m(1+Ld(z,w))^{-N}`, and if `d(x_j,w) ≥ ρ/L` then `d(z,w) ≥ (ρ-1/2)/L`; apply 5 with `max(ρ-1/2,0)`; `1+max(ρ-1/2,0) ≥ (1+ρ)/2`.
7. `exists_sum_offDiag_le`: the balls `B(x_j,1/L)` are disjoint as `R ≥ 2`; for `j ≠ k` they lie in `{Ld(z,x_k) ≥ R-1}`, and on them `1+Ld(z,x_k) ≤ 2(1+Ld(x_j,x_k))`. So the sum is `≤ C ∫_{Ld ≥ R-1} L^m(1+Ld)^{-N} ≤ C R^{-(N-m)}`. (This is the proof of the claim (6) in the paper. `1/L ≤ 1`, so the lower volume bound applies.)
8. `exists_card_ball_le`: `s ≤ 1`; disjoint balls `B(x_j,s/2L) ⊂ B(w,(R+1)/L)`: `#·c(s/2L)^m ≤ C((R+1)/L)^m`.
9. `exists_card_annulus_le`: `s ≤ 1`. The disjoint balls `B(x_j,s/2L)` with `R ≤ Ld(x_j,ξ) < R+t` lie in `B(ξ,(R+t+1)/L) ∖ B(ξ,(R-1)/L)` (if `R-1 ≤ 0` the second ball is empty). By `volume_ball` with `η = 1/R`, for `L` large (depending on `R`, `t`, not on `ξ`), the measure is at most
`L^{-m}[ω((R+t+1)^m - (R-1)^m) + (2/R)(R+t+1)^m] ≤ C_t R^{m-1} L^{-m}` (`(a^m-b^m) ≤ m(a-b)a^{m-1}`, `R+t+1 ≤ (2+t)R`). Divide by `c(s/2L)^m`.
10. `integral_sq_sum_le` (interpolation). Preferred: apply the Riesz–Thorin theorem of Tau Ceti (`TauCeti.MeasureTheory.Integral.RieszThorin`) to `v ↦ ∑_j a(·,j)v_j` between `ℓ¹→L¹` (norm `≤ B`) and `ℓ^∞→L^∞` (norm `≤ A`), as the paper does.
If the interface is not convenient, the elementary proof: `(∑_j a v_j)² ≤ (∑_j|a|)(∑_j|a|v_j²) ≤ A ∑_j|a|v_j²`, then integrate. The two proofs have the same hypotheses and the same constant. `0 ≤ A` is a hypothesis because `X` may be empty (this happens in Proposition 2).

## Implementation notes

The dyadic bound of item 5 is a finite sum of indicators. `integral_sq_sum_le` uses the elementary
Cauchy–Schwarz proof, not Riesz–Thorin. `continuous_decay_dist` and `finrank_E_pos` are shared with
the later files; the arithmetic of the annuli is `annulus_pow_le`.
