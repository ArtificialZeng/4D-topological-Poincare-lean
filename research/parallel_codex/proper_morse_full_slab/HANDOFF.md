# Frozen full boundary-model attachment

AUTHOR FINAL PASS: official Lean4.35, fresh4 gate97530 DONE0/reaped. Root independent review86498 has also reported FINAL PASS. Four sources remain frozen; further work is in a different directory.

Source order and exact source-byte counts:

1. BoundaryModelCrossing.lean — 81 lines, 2 public, 2 private.
2. BoundarySquareCoordinates.lean — 191 lines, 9 public, 7 private.
3. BentModelRead.lean — 105 lines, 5 primary public plus generated `boundaryValue.congr_simp`, 2 private.
4. BoundaryHandleAttachment.lean — 118 lines, 6 public, 2 private.

The compiled census has **23** public declarations, not merely the parser's22. Every one was queried; all use only propext/Classical.choice/Quot.sound. All four complete fresh source logs are empty. Thirteen private declarations were compiled/read. Actual recursive closure6418 headers includingInit; 6414 old modules reused read-only; 113 accepted research cache modules; 56895 source/cache/config hashes unchanged. All paths and sidecars are in evidence/cache-provenance.json. No target development object fallback was eligible. The old reference/package closure was not rebuilt in this gate.

Namespace: `Poincare4D.ProperMorseFullSlab`.

Main producer:

`boundaryHalfHandleAttachment hk c ε r δ hε hδ hδr` is a genuine homeomorphism

`AdjunctionSpace (halfAttachingInclusion hk c ε r) (halfAttachingMap hk c ε r)`

`≃ₜ {p : MorseModel4 × Ici0 | boundaryValue hk c p ≤ c+r²/2}`.

The lower branch is the entire original `boundaryValue≤c−ε`. The new closed half-handle is the explicit physicalHalfHandle; its whole attaching face is its c−ε level set. Compactness and all cross-fiber requirements for the generic actual quotient realization are proved. The lower/cell branch formulas apply the same explicit `linearBoundaryModelCrossing` at every parameter. The whole lower branch is NOT falsely asserted fixed.

`boundaryValue hk c (x,t)=morseNormalForm hk c x+t` is the actual inward linear-normal model. Its full upper sublevel is the target: neither the rounded nor modified function is substituted. The only normal coordinate change is s≥0 ↔ t=s²/2, a Homeomorph, not a boundary Diffeomorph.

`boundaryModelCrossing` proves the preceding complete quadratic halfspace crossing from the existing reference entire-set homeomorphism, with two-way positive-coordinate preservation. No flow/attachment certificate is supplied.

`bentModelPoint_actual/value/lower_iff` preserve the complete old chart/core/normal/time parameters. `bentModelPoint_mem_round` proves a specified round half-handle CONTAINS this old bent normal cylinder. It does not identify the two whole domains. This distinction is essential for subsequent full marked replacement/localization.

Precise remaining actual-W task and existing complete reference consumers are in REMAINING_INPUT.md. The new model map is not identity outside a compact chart and cannot be pasted by identity. No complete original W slab crossing, properHC product or original theorem is asserted.
