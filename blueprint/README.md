# Blueprint
Paper: J. Ortega-Cerdà, B. Pridhnani, *Beurling–Landau's density on compact manifolds*, J. Funct. Anal. 263 (2012), 2102–2140.

The formalization has two layers.
* **Layer A** (M01–M12): the arguments of the paper, for a *localized spectral system* on a compact metric space with a measure (`BL.SpectralSystem.IsLocalized`): an orthonormal family with frequencies, for which the volume of small balls, the local Weyl law, and the kernel estimates of Lemma 1 hold.
* **Layer B** (M13–M20): these facts are proved for the Laplacian of a compact Riemannian manifold (the paper takes them from the literature: Hörmander, Sogge, Filbir–Mhaskar). There are no hypotheses from the literature.

| Doc | Lean files | Content | Depends on |
|---|---|---|---|
| — | `Defs`, `System` | definitions of the paper; spectral systems | — |
| M01 | `LinAlg` | eigenvalues of symmetric matrices | — |
| M02 | `Basics` | cut-off functions, kernels, transforms (Section 1) | System |
| M03 | `Estimates` | volumes, dimensions, sums over separated points, interpolation | M02 |
| M04 | `PlancherelPolya` | Bernstein, Theorem 3 | M03 |
| M05 | `Interpolation` | Lemma 2, Prop. 1, Thm. 4, Prop. 2 | M04 |
| M06 | `Sampling` | Theorems 5, 6, 7 | M04 |
| M07 | `Concentration` | concentration operators, Lemma 5, Prop. 3 | M01, M03 |
| M08 | `Technical` | Lemmas 6, 7, 3, 4 | M05, M06, M07 |
| M09 | `Density` | Theorem 8 | M08 |
| M10 | `Fekete` | Theorems 9, 10 | M05, M06 |
| M11 | `Equidistribution` | Theorem 11 | M09, M10 |
| M12 | `Remarks` | Remarks 2, 3; complex functions | M05, M06 |
| M13 | `Summation`, `Karamata`, `Multiplier` | one-variable analysis | System |
| M14 | `Kernel` | Lemma 1 from finite propagation speed | M02, M13 |
| M15 | `Manifold/Setup`, `Manifold/Chart` | eigenfunctions, charts, Bochner | M14 |
| M16 | `Manifold/Gaussian`, `Manifold/HeatModel`, `Manifold/HeatTest` | approximate heat kernels | M15 |
| M17 | `Manifold/MeanValue`, `Manifold/Weyl` | bounds on `E_L`, heat diagonal, Weyl law | M16, M13 |
| M18 | `Manifold/Propagation` | finite propagation speed | M15 |
| M19 | `Manifold/Volume`, `Localized`, `Main` | volumes; the theorems on manifolds | all |
| M20 | `Manifold/Admissible`, `Examples/*` | Section 5.3 | M15 |
| M21 | `Coordinates`, `Manifold/Bridge`, `Final` | the definitions of p. 2102 in coordinates; the final statements | M15, M19 |

Conventions: functions are real valued (`Remarks` has the equivalence with complex values); `L ≥ 1` is a real parameter; `L^{m}` with `m` the dimension; "for `L` large" is `∀ᶠ L in atTop`, uniformly in the centre `ξ` of the ball.
