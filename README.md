# Formalization of Ortega-Cerdà and Pridhnani, *Beurling–Landau's density on compact manifolds* (2012)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, B. Pridhnani, *Beurling–Landau's density on compact manifolds*, J. Funct. Anal. **263** (2012), 2102–2140. [doi:10.1016/j.jfa.2012.07.004](https://doi.org/10.1016/j.jfa.2012.07.004). MR2956935.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `M` be a compact Riemannian manifold of dimension `m` and let `E_L` be the space spanned by the eigenfunctions of the Laplacian with eigenvalue `-λ²`, `λ ≤ L`. The paper studies the families of points `𝒵(L) ⊂ M` that are
sampling (Marcinkiewicz–Zygmund) or interpolating for `E_L`, with constants that do not depend on `L`. It proves necessary conditions in terms of densities of Beurling–Landau type, and that the Fekete points are equidistributed if `M` has
the product property `E_L · E_{εL} ⊂ E_{L(1+Cε)}`.

## What is proved

All the theorems, propositions and lemmas of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The results that the paper quotes (the local Weyl law, the decay of the smoothed kernels, Bernstein's inequality) are proved too.

| Paper | Lean | File |
|---|---|---|
| Theorem 1 (= 8): density conditions | `BL.Final.theorem1_sampling`, `BL.Final.theorem1_interpolation` | `Final.lean` |
| Theorem 2 (= 11): equidistribution of the Fekete points | `BL.Final.theorem2` | `Final.lean` |
| Theorems 3–7, Propositions 1, 2 | `BL.Final.theorem3`, …, `BL.Final.theorem7`, `BL.Final.proposition1`, `BL.Final.proposition2` | `Final.lean` |
| Theorems 9, 10 | `BL.Final.theorem9`, `BL.Final.theorem10` | `Final.lean` |
| Existence and uniqueness of the volume | `BL.Final.existsUnique_isVolume` | `Final.lean` |
| Lemmas 2–7, Proposition 3 | `BL.IsInterpolating.lemma2`, `BL.SpectralSystem.IsLocalized.lemma3`, …, `.lemma7`, `.proposition3` | `Interpolation.lean`, `Technical.lean`, `Concentration.lean` |
| Lemma 1, local Weyl law | `BL.SpectralSystem.IsLaplace.isLocalized` | `Manifold/Localized.lean` |
| Remarks 2, 3 | `BL.SpectralSystem.IsLocalized.remark2`, `.remark3` | `Remarks.lean` |
| Theorem 2 on spheres and flat tori | `BL.tendsto_average_isFeketeFamily_sphere`, `BL.tendsto_average_isFeketeFamily_flatTorus` | `Examples/Fekete.lean` |
| Section 5.3: spheres, real projective spaces, flat tori, products | `BL.isAdmissible_sphere`, `BL.isAdmissible_realProjectiveSpace`, `BL.isAdmissible_flatTorus`, `BL.IsAdmissible.prod` | `Examples/`, `Manifold/Admissible.lean` |

The lemmas, Proposition 3 and the remarks are stated for spectral systems with localized kernels, and `isLocalized` shows that a compact manifold gives such a system.

Not proved: the product property of the complex and quaternionic projective spaces and of the Klein bottle (Section 5.3; for the Klein bottle the paper only says that the computations are similar).

## Statements

- `M` is a compact connected manifold without boundary of dimension `m ≥ 1`, with a smooth Riemannian metric and its distance. The paper has `m ≥ 2`.
- The final statements are in [`BeurlingLandau/Final.lean`](BeurlingLandau/Final.lean). They use only definitions of Mathlib and of this project: the Laplacian `|g|^{-1/2}∑∂_i(|g|^{1/2}g^{ij}∂_j f)` and the volume `|g|^{1/2}dx` of p. 2102 are written in coordinates in [`BeurlingLandau/Coordinates.lean`](BeurlingLandau/Coordinates.lean). `BeurlingLandau/Manifold/Bridge.lean` compares them with `laplaceBeltrami` and `riemannianVolume` of Tau Ceti, which are used in the proofs and in `Manifold/Main.lean`.
- `BL.eigenspaces I M L` (equal to `BL.bandlimited I M L`) is `E_L`: the span of the smooth functions `u` with `Δu = -l²u`, `0 ≤ l ≤ L`. No basis is chosen.
- `L ≥ 1` is a real parameter. In Theorems 9 and 10 the families are `𝒵((1±ε)L)`, without integer part (NOTEBOOK A.4).
- The functions are real valued; `Remarks.lean` has the equivalence with complex values.
- The definitions of the paper are in [`BeurlingLandau/Defs.lean`](BeurlingLandau/Defs.lean) and [`BeurlingLandau/Manifold/Setup.lean`](BeurlingLandau/Manifold/Setup.lean).

## Repository

| Path | Content |
|---|---|
| `BeurlingLandau/` | the formalization. Layer A (`*.lean`): the arguments of the paper for a localized spectral system. Layer B (`Manifold/`): the kernel estimates and the local Weyl law on manifolds, and the theorems. `Examples/`: Section 5.3 |
| `BLChallenge.lean`, `BLSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and one detailed proof document per module |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2), final statements (rv3) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) accepts the 13 main theorems ("Your solution is okay!", one run with 12 GB). `BLChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.

- `lake build` gives no warning in `BeurlingLandau/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the constants of the project are `propext`, `Classical.choice` and `Quot.sound`.
- The formalization has 36 files and about 15100 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.2.0` (a private library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build BeurlingLandau
```
