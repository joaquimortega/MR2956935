# M09 — `Density.lean` (Theorem 8 = Theorem 1)
Depends on: M08. Write `Λ = k_Lμ(A_L)/μ(M)`, `A_L = B(ξ,R/L)`, `#A = #(𝒵(L)∩A)`. "Eventually" is `∀ᶠR, ∀ᶠL, ∀ξ`.

1. `exists_count_lower`. `γ`, `t = t₀` from Lemma 3; `ε ∈ (0,1)` and `β`. `#A⁺ ≥ #{λ_j>γ} ≥ tr T-(tr T-tr T²)/(1-γ)` (M01). `#A⁺ ≤ #A+C₄R^{m-1}` (`exists_card_annulus_le`; Remark 7). `tr T ≥ ((1-ε)^m-η')Λ` (`trace_lower`); `tr T-tr T² ≤ C₁(1-(1-ε)^m)R^m+C₂R^{m-1}` (Proposition 3, `ρ=0`); `R^m ≤ Λ/c` (12). So
`#A/Λ ≥ (1-ε)^m-η'-C₁(1-(1-ε)^m)/(c(1-γ))-C_ε/(cR)`. `C₁`, `γ`, `c` do not depend on `ε`: choose `ε`, then `η'`, and then `R` large (in this order) so that the right side is `≥ 1-η`.
2. `exists_count_upper`. Fix `ρ>0` with `(1+ρ)^m ≤ 1+η/4`. Take `ε < ρ/(1+ρ)`, so `β_ε(1/(1+ρ)) = 1` and `δ = C` does not depend on `ε`. `#A ≤ #A⁻+C₄R^{m-1}` (`exists_card_annulus_le` for the radius `R-t`, `R ≥ 2t+1`). `#A⁻ ≤ #{λ_j≥δ} ≤ tr T+(tr T-tr T²)/δ` with `T = T_{L(1+ρ),A_L}` (M01). `trace_upper` and Proposition 3:
`#A/Λ ≤ (1+ρ)^m+η'+C₁(1+ρ)^m(1-(1-ε)^m)/(cδ)+C_ε/(cR)`. Choose `ρ`, `ε`, `η'`, `R` in this order.
3. `one_le_lowerDensity`. For `η>0`: eventually `densityQuotient ≥ ENNReal.ofReal (1-η)`: for `L` large `k_L>0`, `0<μ(A)<∞`, so `densityQuotient = ofReal(#A/Λ)`. So `⨅_ξ ≥ ofReal(1-η)`, `liminf_L ≥`, `liminf_R ≥` (`le_liminf_of_le` with `isCobounded` by default in a complete lattice). `η→0` (`ENNReal.le_of_forall_…` or `ge_of_tendsto`).
4. `theorem8_sampling`: `theorem5` and 3. `theorem8_interpolation`: `proposition1`, 2, and `limsup_le_of_le`.

## Implementation notes

As planned. The absorption of the error term `K R^{m-1}` is the shared lemma `mul_pow_pred_le`.
