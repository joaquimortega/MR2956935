# M19 — `Manifold/Volume.lean`, `Localized.lean`, `Main.lean`
Depends on: M15–M18, M03–M12.

1. `exists_volume_ball`. `c₀`= the volume of the unit ball of `EuclideanSpace ℝ (Fin m)`. Lower bound, uniform on compact sets: `IsCompact.exists_pos_exists_isOpen_superset_riemannianVolume_eball_lower_bound` (`VolumeDensity/SmallBalls`). Upper bound: the statement for a fixed centre is there; the version for `y` near `p` is proved as the lower one: for `C>1` there is `R>0` such that `exp_p` is `C`-bi-Lipschitz on `B(0,R)⊂T_pM` and its Jacobian is `≤C`
(`exists_isNormalDomain_ball_lipschitzOnWith_riemannianExp` and `eventually_riemannianJacobian_riemannianExp_bounds`). For `y=exp_p(w)`, `|w|<R/2`, `r` small, `B(y,r) ⊂ exp_p(B(w,Cr))` (`eball_subset_image_eball_of_norm_le_mul_norm_mfderiv` or the bounds of `LocalBallComparison`), so `vol B(y,r) ≤ C·c₀(Cr)^m`. Then a finite cover.
2. `exists_volume_annulus_le`. Let `D = diam M`, `m = dim`. By `expDomain_eq_univ_of_completeSpace` and `exists_riemannianExp_eq_and_norm_eq_dist` (`Geodesic/Minimizing`), every `x` is `exp_z(v)` with `|v| = d(z,x) ≤ D`.
*Local parametrization.* Near `z₀` take a smooth frame `e_i(z)` of `TM`, orthonormal at every point (Gram–Schmidt of the frame of the trivialization). `F(z,a) = exp_z(∑a_ie_i(z))` is smooth in `(z,a)` by `contMDiffOn_riemannianExp_tangentBundle`, and `|a| = |v|`.
*Compactness.* Cover `M` by finitely many compact `K_j`, each in the source of a chart `ψ_j`, on which the density in the chart is `≤ C`. For `z` in a compact neighbourhood of `z₀`, `|a| ≤ D` and `F(z,a) ∈ K_j`, the derivative in `a` of `ψ_j∘F(z,·)` is bounded: it is continuous on a compact set. Finitely many `z₀` suffice, so one constant works for all `z`.
*Volume.* `A = {a : r ≤ |a| < r+t, |a| ≤ D}` and `A_j = A ∩ F(z,·)^{-1}(K_j)`, a measurable set. `vol(F(z,A_j)) ≤ C|ψ_j(F(z,A_j))| ≤ C∫_{A_j}|det| ≤ C|A|` by Mathlib's `addHaar_image_le_lintegral_abs_det_fderiv`, which does **not** need injectivity (identify `EuclideanSpace ℝ (Fin m)` with `E` by a linear isomorphism). Sum over `j`.
`|A| ≤ c₀((r+t)^m-r^m) ≤ c₀mt(r+t)^{m-1}`. No distinction of cases on `r`, `t` is needed.
This result is only used to have Lemma 5 for all `L≥1`, `R>0`; the main theorems do not depend on it.
3. `isLocalized`: `volume_ball` (1), `weyl` (M17), `diag_pos` (M15), `kernel_decay`, `kernel_lipschitz` (M14 with `hasSupBound`, `hasLipschitzBound`, `exists_hasPropagation`, `complete`). `riemannianVolume` is positive on open sets and finite (instances in `VolumeDensity/Positivity`, `Total`).
4. `Main.lean`: take `S` from `exists_isLaplace`; `S.E = bandlimited I M` (`funext E_eq`); rewrite and apply the abstract theorem.

## Added after the review (follow this where it differs from the text above)
**M19.1, `exists_volume_ball`: a shorter route for both bounds.** Fix `C > 1` and `p`. `exists_isNormalDomain_ball_norm_mfderiv_bounds` gives `R`; then `IsLocalDiffeomorphOn.riemannianVolume_eball_bounds_of_norm_mfderiv` (`VolumeDensity/LocalBallComparison`), at the centre `w`, `‖w‖ < R/2`, gives for `Cr < R/2`
`vol B(exp_p w, r) ≤ C^m|B(w,Cr)|` and `|B(w,r/C)| ≤ C^m vol B(exp_p w, r)`,
that is `C^{-2m}c₀r^m ≤ vol B(y,r) ≤ C^{2m}c₀r^m` for every `y` near `p`. Its hypotheses on the norm of the differential match (`scratch/rv2_c.lean`; two side conditions left as `sorry`: the local diffeomorphism on the closed ball, contained in the normal domain, and the compactness of that ball). Convert with `riemannianVolume_eq_volume`, `Metric.eball_ofReal` and `measureReal_def`. The proof written in M19.1 is also correct.

## Implementation notes

The annuli are estimated in lemmas for the exponential map in the frame of the trivialization, a
uniform bound of the Haar measure of its images, and the part of an annulus in one compact ball.
`Localized.lean` and `Main.lean` are as above.
