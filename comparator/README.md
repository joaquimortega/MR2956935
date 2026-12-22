# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is
stated in `BLSolution` exactly as in `BLChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound`
and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../BLChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (copied from `BeurlingLandau/Defs.lean` and `BeurlingLandau/Coordinates.lean`) and the 13 statements of `BeurlingLandau/Final.lean` with `sorry`. Generated. |
| `../BLSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build BLChallenge
lake env lean --run scripts/CompareModules.lean BLChallenge BeurlingLandau.Defs BeurlingLandau.Coordinates BeurlingLandau.Final
scripts/run_comparator.sh
```

The last command runs all the theorems together. With parts, for example
`COMPARATOR_MEM=18G COMPARATOR_FREE=22 scripts/run_comparator.sh existsUnique_isVolume theorem1_sampling,theorem2`, it makes one run for each
part and joins the logs. The kernel check of one theorem on manifolds needs more than 12 GB, because all of them use the kernel
estimates and the local Weyl law.

The third command is a quick comparison of the constants. `lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only
needed when `.lake/packages` is a symlink to a directory outside the project.

**What is not in the list.** The Laplacian, the volume and `E_L` of the 13 statements are defined in coordinates with Mathlib only. The
examples (`BeurlingLandau/Examples/`: spheres, projective spaces, flat tori; `BL.IsAdmissible.prod`) use the Riemannian metrics of Tau
Ceti on these manifolds, whose definitions contain proofs, so they cannot be copied to a file that depends only on Mathlib. They are
checked by Lean with the rest of the project, and their axioms are listed by `#print axioms`.
