# CL-W11-REFERENCE-HANDLE-MODEL — report

- **Lane.** Claude proof engineer, contract `f78a5fb17` (`coord/lead/tasks/CL-W11-REFERENCE-HANDLE-MODEL/TASK.md`).
  Worktree `claude-q`, branch `agent/claude-q`; only the exclusive new scope `research/git_claude/reference_23_pair_model/` was written.
- **Dependencies, read only.**
  - The dome absorption `b3fbaf045`.
  - The standard pair model `0611f9a70`, against its frozen Target `e2a29097a`.
  - The reference handle API `DifferentialGeometry/Topology/{Attachment,Handle}/Defs.lean`: `ClosedCell`, `CellBoundary`, `closedCellCenter`, `StandardHandle`, `attachingRegion`, `beltSphereInclusion`, `attachingSphereInclusion`.
- **Mathematical source.** These are the usual standard Morse handle definitions and the standard geometrically cancelling pair model, in the context of Freedman 1982 §10, Thm 10.3. The particular boxy coordinates are my own choice; the source does not spell them out.

## Frozen target

`source/ReferencePairModelTarget.lean` was frozen at `ac029303c` (`TARGET_FREEZE.sha256` `ae3fd738…`; it still matches). It contains:
- Target003, exit 0.
- Target001 and Target002, exit 1, kept. They fail on `beltSphere`/`attachingSphere` ambiguity between the opened `StandardPair` and `Handle` namespaces; the target now qualifies them as `StandardPair.`.

The targets `cp1Target`, `cp2Target` and `cp3Target` take no homeomorphism, boundary-matching or chart certificate as input.

## Proved (`source/ReferencePairModel.lean`)

### CP1 — `cp1Target_holds`

Two explicit homeomorphisms are built:
- `cylBall : cyl ≃ₜ ClosedCell 3`, where `cyl = [0,1] × D²` is the cocore factor of the boxy 2-handle.
- `coneBall : cone3 ≃ₜ ClosedCell 3`.

**Construction.**
- An affine centring into `E3 = EuclideanSpace ℝ (Fin 3)`:
  - `ιcyl (σ,v) = (v₀, v₁, 1/2 − σ)`;
  - `ιcone (a,t) = (a₀, a₁, t − 1/4)`.
- Then the radial rescaling `radialFwd γ x = (γ x / ‖x‖) • x`, with inverse `radialBwd γ y = (‖y‖ / γ y) • y`.
- The gauges:
  - `γcyl y = max (2|y₂|) √(y₀²+y₁²)`, with `½‖y‖ ≤ γcyl y ≤ 2‖y‖`;
  - `γcone y = max (−4y₂) (4/3 (√(y₀²+y₁²) + y₂))`, with `4/9‖y‖ ≤ γcone y ≤ 4‖y‖`.
- The generic section `Radial` holds for any normed space and any continuous, positively homogeneous gauge with these linear bounds. It proves:
  - `‖radialFwd γ x‖ = γ x`;
  - both inverse laws;
  - continuity, including at `0` by norm squeezing.

**Boundary.** On the centred cells the gauges are explicit:
- `γcyl (ιcyl x) = max (2|1/2 − σ|) ‖v‖`;
- `γcone (ιcone y) = max (1 − 4t) (4/3(‖a‖+t) − 1/3)`.

So the gauge is `≤ 1` exactly on the cell, and `= 1` exactly on the FULL literal boundary (`cylBoundary`, `cone3Boundary`). Both whole boundaries go onto the unit sphere (`cylBall_boundary`, `coneBall_boundary`).

**North pole.** The common incidence point lies on the positive third axis:
- the cylinder point `(0,0) ↦ (0,0,1/2)`;
- the cone apex `(0,1) ↦ (0,0,3/4)`.

Each has gauge 1, so each goes to `northPole = EuclideanSpace.single 2 1` (`cylBall_top`, `coneBall_apex`).

### CP2 — `cp2Target_holds`

**The charts.**
- `φ2 = ψ2.trans e2 : StandardHandle 2 3 ≃ₜ H2`. Here `ψ2 (x, b) = (x, cylBall.symm b)` normalizes the cocore factor, and `e2` is the proved model chart onto the SAME model subset `H2`.
- `φ3 = ψ3.trans e3 : StandardHandle 3 2 ≃ₜ H3`. Here `ψ3 (b, w) = (coneBall.symm b, w)`.

**Exact full images.** Each is proved by `image_coe_eq` from a pointwise membership iff, then the proved `attach2`/`attach3`:
- `φ2 '' attachingRegion 2 3 = H2 ∩ slab Base`;
- `φ3 '' attachingRegion 3 2 = H3 ∩ (slab Base ∪ H2)`;
- `φ2 '' range (beltSphereInclusion 2 3) = StandardPair.beltSphere`;
- `φ3 '' range (attachingSphereInclusion 3 2) = StandardPair.attachingSphere`;
- `φ2 '' range (attachingSphereInclusion 2 3) = {(((3/2)u, 0), 0) | ‖u‖ = 1}`, because `cylBall.symm (closedCellCenter 3) = (1/2, 0)`;
- `φ3 '' range (beltSphereInclusion 3 2) = {((0, (15/8)w), 1/4) | ‖w‖ = 1}`, because `coneBall.symm (closedCellCenter 3) = (0, 1/4)`.

**Incidence.**
- `φ2 (closedCellCenter 2, northPole) = incidencePoint`;
- `φ3 (northPole, closedCellCenter 2) = incidencePoint`;
- the reference belt sphere meets the reference attaching sphere in exactly `{incidencePoint}`, by the proved `incidence`.

### CP3 — `cp3Target_holds`

CP3 packages φ2 and φ3 with the proved `standardPair_product`. The result is a homeomorphism `h : slab Base ∪ H2 ∪ H3 ≃ₜ slab Base` that:
- preserves the base coordinate (rel vertical side);
- fixes the lower face `t = −1`;
- is the identity where `φstd = 0`;
- has `φstd` supported in `‖a‖, ‖c‖ < 2`.

It is stated together with the reference attaching regions and the single reference incidence.

## Receipts

| step | result |
|---|---|
| ReferencePairModelTarget-001/002 | exit 1, kept (namespace ambiguity) |
| ReferencePairModelTarget-003 | exit 0, frozen `ac029303c` |
| ReferencePairModel-001 | exit 0, empty log apart from `#print axioms`; source `130d7b04…`, olean `9acdda85…` |
| GateRPM-001 | exit 1, kept: the audit passed but the last example used unqualified `range` |
| GateRPM-002 | exit 0: `ReferencePairModel` 167 + `ReferencePairModelTarget` 16 = COUNT 183, all ⊆ {propext, Classical.choice, Quot.sound}; no owned axiom, unsafe, partial or implementedBy; five exact examples |

All builds ran with the official Lean 4.35.0 through `environment/build.py`, under the RSS/time watchdog. The final
results were developed in scratch first; scratch files are outside the scope and not receipts.

## Honest remaining scope (OPEN, not used here)

These are MODEL theorems. The model is not promoted to the actual W, and no product chart is assumed.

- **M1/M2.** Placing the actual belt and attaching spheres in a common regular level of W, with the actual corner chart.
- **M3.** The actual geometric realization transfer: the actual pair, rel lower cut and vertical side, onto this explicit model.

Producer (i) of the W11 next-producer list (boxy domain to reference handle) is now closed by CP1–CP3.
