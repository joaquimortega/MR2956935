# Quality pass (Tau Ceti filters)

Final pass (2026-12-22) on the finished formalization, with the criteria Q1–Q6 of the companion projects, in two parts: the general
part (`BeurlingLandau/*.lean`, blueprint M01–M14) and the manifold part (`Manifold/`, `Examples/`, M15–M21). `Defs`, `System`, `Coordinates`
and `Final` were not edited in it.

## Mechanical checks on the final tree
* `scripts/lbuild BeurlingLandau BLChallenge BLSolution`: success; the only warnings are the 13 intended `sorry`s of `BLChallenge`.
* `#lint in BeurlingLandau` (14 linters): 619 declarations plus 454 generated ones, no error.
* Axioms of all the 1073 constants of the project modules: `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py scaffold-final .`: only the approved changes listed in the script (redundant hypotheses removed from `trace_lower`,
  `trace_upper`, `exists_heat_error_le`, `IsInterpolating.lemma2`, `isVolume_iff`, and private lemmas replaced by shared ones).
* `workers/NatBinders.lean` on the comparator list: the only natural numbers are the number of points in `IsFekete` and the number of families in `FiniteUnionSeparated`.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `BeurlingLandau/`. 36 files, 15094 lines.
* `scripts/make_challenge.py` regenerates `BLChallenge.lean` with no change, and `scripts/CompareModules.lean` finds its 54 constants equal to those of the project.
* `scripts/KernelProfile.lean`: the 5778 constants of the project and of Tau Ceti on which the theorems depend are checked by the kernel in 72 s with all the bodies visible, none in more than 1.2 s. It was written because comparator ran out of memory (also with 18 GB):
  the proof term of `chartTest_nonneg` (`Manifold/HeatTest`) made the kernel compare two forms of a function by unfolding. The new proof unfolds the definitions explicitly.
* Not run: `linter.flexible`.

## Q1–Q6
* **Q1, library duplicates: changed.** Mathlib: `sum_Ioo_inv_sq_le`, `Set.ncard_le_ncard_sdiff_add_ncard`, several `ContMDiff` lemmas. Tau Ceti: `ContDiffOn.matrix_det`,
  `sq_integral_mul_le_integral_sq_mul_integral_sq`, `LipschitzWith.exists_contDiff_lipschitzWith_dist_lt`. Kept: the lemmas of `LinAlg` (Tau Ceti has related ones in `Analysis.Matrix.Eigenvalues.Inertia`,
  a module that was not compiled in the store). The search was by name and keyword.
* **Q2, project duplicates: changed.** One public copy of the continuity and integrability lemmas (`Basics`, `Estimates`), of the sums over colour classes (`PlancherelPolya`), of the Laplacian in divergence form,
  of finite sums of gradients and Laplacians and of the derivative under the integral (`Manifold/Chart`).
* **Q3, hypotheses and imports: changed.** Unused arguments (from `#lint`), redundant `classical`s and imports removed. It was not checked systematically whether hypotheses can be weakened.
* **Q4, proofs: changed.** No proof has more than 100 lines. `HeatTest` was split into `HeatModel` and `HeatTest`. No argument was replaced by another one.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included.
* **Q6, blueprint: changed.** M01–M21 end with "Implementation notes". The plans above them are the original ones and may name helpers that were not used.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib and Tau Ceti was only checked by name.

| Name | File | Statement |
|---|---|---|
| `karamata_uniform` | Karamata | Karamata's Tauberian theorem, uniform in a parameter |
| `finrank_le_card_eigenvalues_ge` | LinAlg | `⟨Av,v⟩ ≥ δ‖v‖²` on `V` gives `dim V ≤ #{λ ≥ δ}` |
| `card_eigenvalues_gt_le` | LinAlg | `⟨Av,v⟩ ≤ γ‖v‖²` on the zeros of `N` functionals gives `#{λ > γ} ≤ N` |
| `integral_sq_sum_le` | Estimates | Schur test: `∫(∑_j a(x,j)v_j)² ≤ AB ∑ v_j²` |
| `integrable_of_continuous_compact` | Basics | a continuous function on a compact space is integrable for a finite measure |
| `exists_colouring` | PlancherelPolya | a symmetric relation on `Fin n` with at most `N` neighbours has a colouring with `N+1` colours |
| `sum_sq_le_of_schur` (p) | Interpolation | `w = v + av`, rows and columns of `a` with `ℓ¹` norm at most `1/2`: `‖v‖² ≤ 4‖w‖²` |
| `exists_decay_schwartz_re` (p) | Multiplier | decay of the real part of a rescaled Schwartz function |
| `IsFekete.exists_lagrange` | Fekete | Fekete points have Lagrange functions bounded by `1` |
| `hasDerivAt_integral_of_compactSpace` | Manifold/Chart | derivative under the integral on a compact space |
| `mgradient_finsetSum`, `laplaceBeltrami_sum_mul` | Manifold/Chart | gradient and Laplacian of finite sums |
| `sum_fderiv_chartVolumeDensity_mul_chartInvGramMatrix` | Manifold/Chart | `∑ ∂_k(√g g^{kj} ∂_jF) = √g Δf` in a chart |
| `metricMatrix_eq`, `laplacian_eq`, `isVolume_iff` | Manifold/Bridge | Tau Ceti's metric matrix, Laplacian and volume in coordinates, with Mathlib only |
| `exists_mean_value` | Manifold/MeanValue | mean value inequality for subsolutions of the heat equation |
| `SpectralSystem.IsLaplace.exists_hasPropagation` | Manifold/Propagation | finite propagation speed for the wave equation |
| `exists_volume_ball`, `exists_volume_annulus_le` | Manifold/Volume | uniform volume of small balls and annuli |
| `exists_addHaar_image_prodMk_le` (p) | Manifold/Volume | uniform Haar measure bound for the images of a smooth family on a compact set |
