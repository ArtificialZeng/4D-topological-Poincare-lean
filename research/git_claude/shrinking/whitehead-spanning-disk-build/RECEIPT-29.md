# Compile and axiom receipt 29 — WhiteheadPlacedFlat.lean (the placed disks are flat 2-cells)

- Source: `research/git_claude/shrinking/WhiteheadPlacedFlat.lean`, 337 lines, sha256
  `6d783bc3249e864b9308e25ba7d662b391e2b0a2a16a869d98587fd2a3e0e12a`. It has 25 theorems and the definitions
  `normalShrink`, `normalShrinkE`, `ballTube`, `rotSrcHomeo`, `placeDomain`, `splitAmbient`.
- This is my own proposal `ff9ac263` (after handoff 28); it was not dispatched. Import: frozen `WhiteheadLimitQuotient`
  (`e87e3f26`). It reuses `compress` (and its lemmas), `coordHomeo` and `compress_image_planeDisk` (`ChartPlaneFlat`
  / `WhiteheadSpanningDiskFlat`) read-only. No earlier file was edited.
- Compiler: official Lean 4.35.0, `leancheck-limit-quotient-path.sh`. Result: exit 0, empty output.
  - Repairs before success: the `WithLp.ofLp` coordinate API, which needed explicit `!₂` vector lemmas; a garbled
    subset argument; an implicit product point; the explicit name of the transport lemma.
- Control: a copy without the reparametrization's disk-fixing rewrite fails with an error and exit 1.
- Axioms (`AxCheckWPF.lean.txt`, output `axioms-run-29.txt`): 31 entries, each exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `admit` or `axiom`.
- Content:
  - `exists_thin_reparam`: for every open `V ⊆ ℝ⁴` containing the plane disk, an open embedding `τ` of ℝ⁴ with range
    in `V` that fixes the plane disk. It is `normalShrinkE c ∘ compress M`.
  - `IsFlatTwoCell.image_of_openOn`: flat 2-cells persist under maps that are continuous, injective and open on an
    open set containing the cell.
  - The parent placement: `rotChart_mem_ballTube` (normal radius `≤ 17/64 < 2`), `mapsTo_spatialParent_ballTube`,
    `isOpen_image_rotChart` and `isOpen_image_spatialParent` (`tubeChart` is open on its source), `injOn_parentLift`,
    `isOpen_image_parentLift` (product neighbourhoods), `continuousOn_parentLift_placeDomain`.
  - `isFlatTwoCell_placedDisk`.
  - `exists_outer_family_flat`: the prototype outer family, now with every placed disk a flat 2-cell, plus (1)–(4)
    for the components.
