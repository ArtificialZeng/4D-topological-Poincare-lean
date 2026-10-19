# Handoff 29 — the placed disks are flat 2-cells (own proposal `ff9ac263`)

2026-10-19, Claude (Desktop, `agent/claude`). This is not dispatched, so root may redirect it.

Commit **`0a82af9f`**: new `shrinking/WhiteheadPlacedFlat.lean`, 337 lines, 25 theorems, sha256 `6d783bc3…3e0e12a`,
receipt `RECEIPT-29.md`. It imports frozen `WhiteheadLimitQuotient` (`e87e3f26`) and reuses `compress`/`coordHomeo`
read-only.

Build: official Lean 4.35, exit 0, empty output. All 31 axiom entries are standard. A control copy fails.

- **`exists_thin_reparam`**: for every open `V ⊆ ℝ⁴` containing the plane disk, there is an open embedding `τ : ℝ⁴ → ℝ⁴`
  with `range τ ⊆ V` and `τ '' (plane ∩ closedBall 0 1) = plane ∩ closedBall 0 1`. It is `compress M` followed by a
  linear shrink of the two normal coordinates.
- **`IsFlatTwoCell.image_of_openOn`**: if `f` is continuous, injective and open on an open `U ⊇ C`, then `f '' C` is a
  flat 2-cell whenever `C` is. This generic lemma extends `exists_flatChart_subset`, which handled only one model
  disk.
- **The parent placement** `parentLift n` is continuous, injective and open on `placeDomain = {(x.1, x.2.2) ∈ univ ×ˢ ball 0 2}`.
  - `rotChart` maps the closed tube into normal radius `≤ 17/64`.
  - `tubeChart` is open on its source.
  - Product neighbourhoods carry openness to the 4D placement.
- **`isFlatTwoCell_placedDisk`**: a placed capsule disk with a flat lift is a flat 2-cell of `Ambient`.
- **`exists_outer_family_flat I`**: the prototype outer family, with every placed disk a flat 2-cell, plus (1), (2),
  and (3)/(4) for the actual components of `⋂ X_n`.

This is the CELL input of §8 flatness persistence (`NearHomeomorphismRel.image_flatTwoCell`, `FlatPersistence.lean`).

Not claimed: flatness of the IMAGES through the actual design quotient (needs the near-homeomorphism relative to the
disks), nullity, `gaps⁺`/`holes⁺`, ramified designs, Casson standardness, DET, the Poincaré theorem.
