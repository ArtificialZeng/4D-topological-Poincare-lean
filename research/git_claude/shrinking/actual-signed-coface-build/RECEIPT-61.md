# Compile and axiom receipt 61 — E2.2: disk moves are isotopies, also through an open planar chart

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 53–60. Generic tool for the E2 mapping-class step.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiMoveIsotopy.lean`, 384 lines, sha256
  `c95278da7ebc3ef6a14691ca9b0d4722fd86e7d80728fc960b482cad2ea6318d`. Imports the library `Homeomorph.Alexander`,
  `Homeomorph.PlanarExtension`, `PlanarJordan.CrosscutExtension` and `ActualBoundaryPsiPlanar`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2b.txt`).
- Owned audit (`AuditMoveIsotopy.lean.txt`): `AUDIT-MOVEISOTOPY owned declarations=52 nonstandard=0`
  (`audit-psi-e2b.txt`). Only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`/`admit`/`axiom` in the file.
- Controls (`ControlPsi-e2b.lean.txt`, `control-psi-e2b.txt`; exit 1). Both fail semantically:
  1. the Alexander isotopy claimed to be supported in the smaller disk `φ '' ball 0 (1/2)` (type mismatch with the
     proved support `φ '' ball 0 1`);
  2. the chart transport claimed to be the identity on the whole chart domain (the support side condition
     `κ x ∉ K` is not available).

## Proved

- **`exists_isotopy_supported_image_ball`**: a plane homeomorphism `e` that is the identity off `φ '' ball 0 1`
  (`φ` any plane homeomorphism) is the time-one map of an isotopy `H` from the identity, jointly continuous with its
  inverse, with every `H t` the identity off the same disk. This is the library `Homeomorph.alexander_trick`,
  conjugated by `φ`.
- **`exists_isotopy_of_eqOn_compl_inside`** (Jordan bridge): the same for a move that is the identity off the inside
  of a Jordan curve. It uses the library Jordan–Schoenflies homeomorphism. `image_inside_homeo` is a local copy, with
  the same proof, of the library lemma `Schoenflies.image_inside_homeomorph`; its module has no compiled object in this
  build.
- **`exists_supportedIsotopy_of_jordan`**: the closed Jordan disk is compact, and the isotopy is a `SupportedIsotopy`
  of it.
- **`SupportedIsotopy`** (compactly supported plane isotopy):
  - `mono`, and `comp` (pointwise composition, supported in the union);
  - `mapsTo` and `symm_mapsTo` (every superset of the support is preserved).
- **`chartIsotopy`**: the transport of a supported planar isotopy through an open chart `κ : V ≃ₜ W` (`V ⊆ X` open,
  support `K ⊆ W` compact, `X` Hausdorff). It is a homeomorphism of `X` at every time, and the identity off
  `κ⁻¹ K`.
  - `continuous_chartMove` and `continuous_chartMoveInv`: joint continuity in `(t, x)`.
  - `chartMove_eq_self`, `chartMoveInv_chartMove`, `chartMove_chartMoveInv`.

## Not claimed

No specific move of the window, no isotopy between the actual floor and ceiling face traces, no window map, no E2,
no ψ.
