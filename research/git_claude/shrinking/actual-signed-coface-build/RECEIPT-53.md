# Compile and axiom receipt 53 — the big slab map from a planar pants map (E1.3b)

- Same task. Builds on receipt 51 (`570d8f9cf`, tilted source slab) and receipt 52 (`5a2b04d1b`, flat target levels and
  their normalization).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSlabMap.lean`, 350 lines, sha256
  `a620ece183375a9b26cbc97a87bf6b70c66b239516321ca6a0b4cb91a90cfd7b`. It imports `ActualBoundaryPsiTargetNormal`.
- Official Lean 4.35.0 via `compile-small.sh`: exit 0, empty log (`compile-psi-e1g.txt`), so no errors and no warnings.
- Owned audit (`AuditSlabMap.lean.txt`, module `ActualBoundaryPsiSlabMap`): `AUDIT-SLABMAP owned declarations=56
  nonstandard=0` (`audit-psi-e1g.txt`). This count includes the structure's generated declarations and proof
  auxiliaries.
- Controls (`ControlPsi-e1g.lean.txt`, `control-psi-e1g.txt`; exit 1). Both fail semantically:
  1. The parent seam claimed at the conjugate normal angle `-θ`, with the same proof. It leaves
     `e^{iθ}·(1/8)·φ = (1/8)·φ·e^{-iθ}`, where `φ` is the library `surfacePhase` at the base.
  2. The hole-`I` seam claimed at the arc III meridian angle `vR θ`. It leaves
     `3/16 + 5π/4 - θ/4 = 3/16 - π/4 + θ/4`, i.e. `θ = 3π`, which lies outside the level range.

## Proved

- `levelNormal_mem_refPants`: the explicit normalization of receipt 52 maps each level pants
  `D(8) - (open 1/32-disks about ±holeI θ)` into the fixed reference pants `D(8) - (open 1/32-disks about ±1)`.
  - It uses `norm_levelNormal_le` (`‖q‖ ≤ 8` is preserved).
  - It also uses the rigidity of the normalization on the hole disks, together with its bijectivity.
- **The interface `PantsMap s rN`**: a map `refPants → kept page`, continuous and injective, with values in the kept
  page. Its prescribed values on the three circles are:
  - **outer circle** `‖q‖ = 8`: the library outside Seifert surface over `(3/8)·q`;
  - **hole `+1`**: `refHoleI z = 1 + 4·wtr·C(conj^{rN} z)` goes to the left kept band edge, at the loop angle `loopOf z`
    with `homeomorphCircle (loopOf z) = z/2`;
  - **hole `-1`**: `refHoleIII z` goes to the right kept band edge, at the same loop angle.
- **The big slab map** `slabPoint Λ θ q = lower (slabMap θ (Λ (levelNormal θ q)))`, into the small filled space at
  `ρ = smallRadius(tubeRadius)`, on `slabDomain` (`θ ∈ [1/4, 2π - 1/4]`, `q ∈ levelPants θ`):
  - `continuousOn_slabPoint`: it is jointly continuous.
  - `slabPoint_injOn`: it is injective, in level and point together. This uses `slabMap_injOn` (receipt 51), the
    injectivity of `Λ`, `levelNormal_bijective`, and the injectivity of the lower inclusion.
  - **`slabPoint_arcI` / `slabPoint_arcIII`** (exact coface seams): on the coface edge `‖z‖ = 2` of the flat level
    `θ`, the slab point over the target point `target s true rN (π - vL θ, z)`, resp. `(vR θ, z)`, IS
    `smallSourceCoface s` at the SAME parameter. This is the ψ coface equation along the slab boundary, with gauge
    `(true, rN)`.
  - **`slabPoint_outer`** (exact parent seam): on `‖q‖ = 8` the slab point IS `smallSourceOuter s (q, nr·e^{iθ})`. This
    is the ψ parent equation along the slab boundary.
    - It goes through `outerPage_not_mem_range`: the outer page point lies in the outer collar, so it is not a page
      chart point. The proof uses `tube_avoids_collar`, `2ρ ≤ rad < protected radius` and `collar_zero`.
    - The flow `parentAction_outside` then rotates its normal by `e^{iθ}`.
    - `sourceOuter_normal_surfacePhase` closes the normal equation.

## Not claimed

- **The existence of a `PantsMap`** (E1.3c: planar Schoenflies on the reference pants against the library planar
  model of the kept page). Every theorem here holds for an arbitrary `Λ`.
- **The gauge bit `rN`.** For a homeomorphism the three boundary identifications must be orientation-consistent, so I
  expect the interface to be satisfiable only for `rN = s`. Constructing `Λ` is what will confirm this.
- **E2 compatibility.** E2 may add fields to `PantsMap`, namely the pattern near the window levels `θ = 1/4` and
  `θ = 2π - 1/4`. Every theorem here uses only the fields above.
- The rest is open: the slab image and its membership in `radiusBoundary` (E1.4), E2, the gluing, ψ and CP3.
