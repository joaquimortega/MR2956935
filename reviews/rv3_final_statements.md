# MR2956935: review of the final statements (referee rv3)

Object: the 13 statements of `BeurlingLandau/Final.lean`, with `Coordinates.lean` and `Defs.lean`, at commit 668e7ed.
Source: `literature/2012JFABharti.pdf` (page numbers of the journal). Pen-and-paper checks, one Lean test (`scratch/rv3.lean`, Section 5).
`BLChallenge.lean` was compared by script: the text of `Defs` and `Coordinates` is included unchanged, and the 13 statements are identical.

**Verdict. There is no mathematical problem.** No statement is vacuous, weaker than the paper, or has a hypothesis that the paper lacks, except Theorem 10, where the extra degrees `1-ε ≤ L < 1` are needed for the family to be defined. Every deviation is a generalization or a repair. What remains is documentation (Section 4).

## 1. Definitions

| Lean | Paper | Verdict |
|---|---|---|
| `coordVector`, `metricMatrix`, `density` | p. 2102–2103 | faithful |
| `IsVolume` | `dV`, p. 2102 | faithful; determines the measure |
| `laplacian` | p. 2102 | faithful for smooth functions, the only ones used |
| `eigenspaces` | `E_L`, p. 2103 | faithful (real values) |
| `TriangularFamily` | p. 2106 | deviation justified: real `L`; no `m_L → ∞`; points may be repeated |
| `IsSubfamily`, `IsSeparated`, `UniformlySeparated` | Def. 1 | faithful |
| `FiniteUnionSeparated` | Theorem 3 | faithful: number of colours and constant independent of `L` |
| `IsDense` | Theorem 7 | faithful, with the strict inequality for the supremum |
| `PlancherelPolya` | (5), p. 2107 | faithful |
| `IsMZ` | Def. 2 | faithful; `m_L ≥ k_L` included; one `C` for all `L` |
| `IsInterpolating` | Def. 3 | faithful; `m_L ≤ k_L` included |
| `densityQuotient`, `upperDensity`, `lowerDensity` | Def. 4 | faithful; `sup`/`inf` for `max`/`min` (NOTEBOOK B.9) |
| Definitions 5, 6 | p. 2113–2114 | not needed for the 13 statements |
| `IsAdmissible` | Def. 7 | faithful |
| `IsFekete`, `IsFeketeFamily` | Def. 8 | faithful |

## 2. Theorems

| Lean | Paper | Verdict |
|---|---|---|
| `existsUnique_isVolume` | implicit | correct; holds also without connectedness |
| `theorem3` | Thm 3 | faithful |
| `proposition1` | Prop. 1 | faithful |
| `theorem4` | Thm 4 | faithful; `δ₀` depends on `Z`, not on `Z'` or `L` |
| `proposition2` | Prop. 2 | faithful, strong reading: `R₀` depends only on `M` |
| `theorem5` | Thm 5 | faithful |
| `theorem6` | Thm 6 | faithful; `ε₀` does not depend on the separation of `Z'` |
| `theorem7` | Thm 7 | faithful, with the explicit value `ε̃ = 2ε` |
| `theorem1_sampling`, `theorem1_interpolation` | Thm 1 = 8 | faithful |
| `theorem9` | Thm 9 | deviation justified: no integer part (A.4) |
| `theorem10` | Thm 10 | deviation justified: no integer part, `ε < 1`, `Z(L)` for `L ≥ 1-ε` (A.4, B.2) |
| `theorem2` | Thm 2 = 11 | faithful; limit over real `L` |

All have `m ≥ 1` instead of `m ≥ 2`: more general.

## 3. Points checked

**Coordinates.**
- *Indices and inverse.* The formula is `ρ⁻¹ ∑_{i,j} ∂_i(ρ (g⁻¹)_{ij} ∂_j f)`, with the matrix inverse, `ρ = √det g`. `|det g| = det g` because a Gram matrix is positive. The sign is that of the paper: `Δu = -l²u`; `-l ^ 2 * u x` is read `(-(l²)) * u x`.
- *Basis.* `finBasis ℝ E` is an arbitrary basis. A change of basis is a linear change of coordinates: the Laplacian does not change, and `det` of the change cancels between `density` and `addHaar` of the basis. `addHaar` gives measure 1 to the parallelepiped of the basis, so it is `dx`.
- *Junk values.* `I.Boundaryless` makes the target of the chart open in `E`. `IsVolume` evaluates `density` only on `extChartAt '' s`, inside the target. `laplacian` depends only on the germs at `extChartAt x x`, an interior point; there `density`, the inverse matrix and `f ∘ φ⁻¹` are smooth if `f` is. A non-differentiable `u` could give a false "eigenfunction" through `fderiv = 0`; the condition `ContMDiff ∞` excludes it.
- *Smoothness in `eigenspaces`.* No loss: the `φ_i` of the paper are smooth, and weak solutions of `Δu = -l²u` are smooth. The span of these `u` is the span of the `φ_i` with `λ_i ≤ L`. `E_L = 0` for `L < 0` and `E_L ⊇` constants for `L ≥ 0`, so `k_L ≥ 1`; `k_L < ∞`, so `finrank` is the dimension.
- *`letI/haveI`.* `E` has no measurable structure in the statements; the Borel one is put inside the definition. No second structure can interfere.
- *Uniqueness of the measure.* Countably many chart domains cover `M`, and `μ` is prescribed on all Borel subsets of each. This is `existsUnique_isVolume`.

**Manifold.** Compact, without boundary, `C^∞` metric. Hausdorff and second countable follow from compact and metric. Connectedness is implied by `MetricSpace M` with `IsRiemannianManifold I M`: the distance is finite and equals the infimum of the lengths of the `C¹` paths, so any two points are joined. Only `existsUnique_isVolume` does not have this hypothesis, and it is true without it. `Nonempty M` is harmless.

**Definitions 1–8.** All constants are chosen before `L`. The data `c` and the solutions `f_L` of Definition 3 are bounded uniformly in `L`, by constants that may depend on `c`, as in the paper. In Definition 4 the inner limit is in `L` with `R` fixed, the outer in `R`; both `limsup` for `D⁺`, both `liminf` for `D⁻`. The values are in `[0,∞]`, so no boundedness is assumed silently; for `R, L > 0` the ball has positive finite measure and no `0/0` occurs. Points are counted by index, that is with multiplicity, consistently in the sums and in the densities. In Definition 8 "for some basis" and "for every basis" are equivalent, because a change of basis multiplies all the determinants by the same nonzero constant; the type of the basis forces `m_L = k_L`. In Definition 7 `εL` can be smaller than `1`; `E_{εL}` has the obvious meaning.

**Real `L`.** The paper writes `L ≥ 1` and uses integer parts in Section 5. The real versions imply the integer ones: extend an M–Z family by `Z(⌈L⌉)`, an interpolating family by `Z(⌊L⌋)` (`k_L` is comparable, and asymptotic for the densities), a Fekete family by any Fekete points at the other `L`. For Theorem 9 and `N = [(1+ε)L]`, `L ≥ 2/ε`: apply it with `ε/2` at the degree `N/(1+ε/2) ≥ L`; the finitely many other `L` are trivial, since `N ≥ L`. For Theorem 10 with `N = [(1-ε)L] ≥ 1`: apply it at the degree `N/(1-ε) ≤ L`. So nothing is lost by dropping the integer part, and the counterexample of A.4 is right: on `𝕊²`, `dim E_{1.9} = 4` (`√2 ≤ 1.9 < √6`) and `Z(1)` has one point.

**Hypotheses that are not needed.** In `theorem6` the uniform separation of `Z'`, and in `theorem7` the condition `ε ≤ ε₀` (NOTEBOOK C.8). Both are in the paper and should stay.

**Theorem 7.** The paper says "`ε̃`-dense, and M–Z provided `ε̃ ≤ ε₀`" without a value of `ε̃`. A maximal `ε/L`-separated subfamily gives `ε̃ = 2ε`. The statement then contains "every `ε`-dense family with `ε ≤ ε₀/2` has a uniformly separated M–Z subfamily", so it is not empty.

**Theorem 2.** The average is divided by `Z.card L`, equal to `k_L` for `L ≥ 1`. The test functions are all real continuous `f`; the complex ones follow by linearity.

**The hypotheses can be satisfied**, for instance on `𝕊²` with the geodesic distance.
- M–Z: finite `ε/L`-dense sets exist by compactness; for `ε` small Theorem 7 gives M–Z families.
- Interpolating: maximal `R/L`-separated sets, `R` large (Proposition 2; for `R` large `m_L ≤ k_L` holds by volume and `k_L ≍ L²`).
- Fekete: `|det(b_i(x_j))|` is continuous on the compact `M^{k_L}`; the maximum is attained and is positive. This also covers `L ≥ 1-ε` in Theorem 10.
- Admissible: with `C = 1`. If `a(a+1) ≤ L²`, `b(b+1) ≤ ε²L²` then `ab ≤ εL²` and `(a+b)(a+b+1) = a(a+1)+b(b+1)+2ab ≤ L²(1+ε)²`.

## 4. Remarks, by severity (all are documentation)

1. **A reader of `BLChallenge.lean` does not see the conventions.** The module docstrings are not copied, and the docstrings of the theorems are only "Theorem 5." In particular nothing says why `M` is connected. *Fix:* write in the docstring of `theorem3` (the first with `IsRiemannianManifold`): "`M` is a compact Riemannian manifold without boundary, of dimension `m ≥ 1`; it is connected because the Riemannian distance is finite." In `theorem9` and `theorem10`: "The degrees are real, so there is no integer part. In Theorem 10 `Z(L)` is needed for `L ≥ 1-ε`." In `theorem7`: "The constant `ε̃` of the paper is `2ε`."
2. **Deviations that NOTEBOOK.md does not record.** (a) `m ≥ 1` instead of `m ≥ 2`; (b) real-valued functions, with the equivalence in `Remarks.lean` (both are only in the README); (c) repeated points are allowed and counted with multiplicity; (d) `ε̃ = 2ε` in Theorem 7; (e) `R₀` in Proposition 2 depends only on `M`; (f) the statements for real `L` imply those for integer `L`, with the argument of Section 3. *Fix:* a short list "Statements" in Section B.
3. **No example applies a theorem of `Final.lean`.** `isAdmissible_sphere` and `isAdmissible_flatTorus` are about `bandlimited` and do not mention the distance. On the sphere this matters: the distance that Mathlib gives to `Metric.sphere` is the chordal one, for which `IsRiemannianManifold` is false, so the theorems cannot be applied to it directly. *Fix:* add to `Examples/` a corollary such as the first test of `scratch/rv3.lean` (equidistribution of the Fekete points on the flat torus). For the sphere the geodesic distance has to be installed first, as in `test_general` there.
4. **Wrong pointer.** The header of `Defs.lean` refers to `BL.bandlimited`; the final statements use `BL.eigenspaces` of `Coordinates.lean`. *Fix:* cite both.

## 5. Lean test

`scratch/rv3.lean` compiles without errors (exit code 0). It contains:
- `theorem2` for the flat torus `ℝⁿ/ℤⁿ`, `n ≥ 1`, with Tau Ceti's instances: all the hypotheses on `M`, `IsVolume` and `IsAdmissible` hold together; only the Fekete family is assumed (it exists by Section 3).
- `test_general`: `theorem2` for any compact connected Hausdorff manifold with a smooth Riemannian metric and no distance given in advance; the geodesic distance is installed in the proof. So `MetricSpace` with `IsRiemannianManifold` does not restrict the manifolds of the paper.
- `test_general` applied to the round `𝕊²`.
- The axioms of `theorem1_sampling`, `theorem1_interpolation`, `theorem2`, `theorem7`, `existsUnique_isVolume`: `propext`, `Classical.choice`, `Quot.sound`. The other eight were not printed.
