# Handoff 24 — the prototype outer induction: Freedman properties (1)–(4) for all gaps

2026-10-19, Claude (Desktop, `agent/claude`). This is my own proposal from handoff 23 (`0b81db1e`). It is not dispatched,
so root may redirect or renumber it.

Commit **`c934b3a0`**: new `shrinking/WhiteheadOuterInduction.lean`, 307 lines, 12 theorems, sha256 `4405235a…3182401`,
receipt `RECEIPT-24.md`. It imports frozen `WhiteheadRadialRange` (`05c73007`), and through it `WhiteheadUpperDiagonal`
(`99bfc7f3`) and DS063 (read-only, host build `fc2e2781`).

Build: official Lean 4.35, exit 0, empty output. All 18 axiom entries are `[propext, Classical.choice, Quot.sound]`.
There is no `sorry`, `admit` or `axiom`. A deliberate-error control fails.

**`exists_outer_family (I : List Bool → Type*) [∀ v, Finite (I v)]`** gives `W θ ε κ` such that:
- every gap `v` carries the complete `TaggedOutput` (the full `exists_tagged_subinduction` output), with
  `0 < ε v`, `0 < κ v` and `ε v + κ v < (1/3)^(|v|+1)`;
- **(1)** every placed disk `placedDisk v (θ v t)` is radially in `(0, 1)`, outside `middleThirdBoxes` (`𝔅`), and
  outside `futureUpperBoxes v` (`J`);
- **(2)** placed disks of DISTINCT gaps are disjoint:
  - equal depth: disjoint radial windows;
  - different depths: Freedman's segregation. The deeper disk lies in its own radial thickening, which every
    shallower disk misses by the finite-layer clearance;
- **(3)/(4)** `InjOn (fun x => θ x.1.1 x.1.2 x.2) {x | x.2 ∈ hatchLimitSet}` over ALL gaps and tags:
  - same gap: the tagged joint injection;
  - equal depth: windows;
  - different depths: a shallower limit point lies in the deeper spatial stage, outside the deeper window.

Construction:
- `outerSeq` is a recursion on the depth. Depth `d` is treated with the common tolerance `min (ρ/4) ((1/3)^(d+1)/4)`.
- `ρ` is the minimum of the finite-layer clearances (`exists_finite_layer_clearance`, DS063) of the finitely many
  shallower families at level `d`.
- `outerSeq_agree` shows that treated gaps never change. The limit data are `outerW`, `outerθ`, `outerε`, `outerκ`.

## Limits (explicit)

- Tags of ONE gap are not physically disjoint (one model capsule), so (2) is stated for distinct gaps. In the
  unramified prototype, one tag per gap (`I v = Unit`) is the honest disk family.
- This is the prototype `X_k = rotStage k × cells`, not the product-radial `X_n` of an arbitrary signed/ramified
  design.
- (3)/(4) are stated for heights on the model limit set. Two items are not formalized here:
  - identifying that set with the placed points in `⋂ X_n`, which needs truncEdge points to lie outside stage 2;
  - the components `ω` of `Wh`.
- Not done: nullity and diameters of the final decomposition, `holes⁺`/`gaps⁺`, the transport `i ∘ π`, §8 flatness,
  the Casson pair, standardness, DET, the Poincaré theorem.
