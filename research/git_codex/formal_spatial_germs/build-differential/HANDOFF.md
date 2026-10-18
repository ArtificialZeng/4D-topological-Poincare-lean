Actual regular-to-formal differential: authored normal-build PASS

`RegularDifferential.lean` is frozen at SHA256
`ff5fbb3b038d455ff3d1bc1f4e2fb1e9b162e5853b9052e00ca2c28db41d8820`.
Official Lean 4.35.0 run-08 compiled all 314 lines, exit 0, empty diagnostics.
The object is `objects/RegularDifferential.olean` (SHA256
`bce1afdcf184dddcc4d8111cb7cec4299eec59ca0f1f031220bad841499e59b9`).

The actual ambient adapter `LashofFormalSpatialGerms.ambientDifferential U g`
has fibre **M × M**. Its source explicitly requires the second physical point
to lie in U and the converted U × U point to lie in the original actual
derivative's produced source. `ambientDifferential_apply` retains both original
evaluations. No identification of τU with τM is used.

`regularDifferentialRepresentative` and `regularDifferential_agrees` descend
the actual `LashofRegularGerms.Germ` quotient through one uniform spatial W
and an actual open neighborhood of its whole section. The public quotient
map is `regularDifferential`; `regularDifferential_reparam` and
`regularDifferential_restrict` establish the parameter and spatial laws.
These use compact Hausdorff P and a metrizable original M. A compatible metric
is chosen only to prove paracompactness of each P × U, with its original topology.

The final actual simplicial map is

```lean
LashofFormalGermSSet.differential (E := E) M Q X :
  LashofRegularGermSSet.regular M Q X ⟶
    LashofFormalGermSSet.formal (E := E) M Q X
```

`LashofFormalGermSSet.differential_restriction hXK` proves the literal square
with the existing regular and formal spatial restrictions. No formal Kan,
fibration, equivalence, B, or S2 result is asserted here.

`public-axioms-01` also compiled a nonempty original real-space inclusion germ
and the literal ambient-pair identity for an inclusion on an arbitrary original
open domain. All 22 named public APIs and the calibration depend only on
`propext`, `Classical.choice`, `Quot.sound`. This is a terminal query, not a new
all-owned or inherited-library audit. Zero reference sources were rebuilt.

For downstream builds, read `environment.json` and prepend your own object
directory to its `LEAN_PATH`. Existing formal/regular caches are read-only;
selected actual dependency paths and hashes are in `RESULT.json`.
To reproduce the normal source build:

```sh
python3 /Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_spatial_germs/build-differential/compile.py RegularDifferential your-new-run-name
```

Earlier failed elaboration attempts are retained. Stable upstream sources
`FormalSpatialGerms.lean` and `RebaseRepresentative.lean` were not modified.
