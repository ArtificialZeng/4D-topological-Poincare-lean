# Compile and axiom receipt 37 — ActualSignedCoface.lean, actual child product chart (proper, locally flat disks)

- Source: `research/git_claude/shrinking/ActualSignedCoface.lean`, 578 lines, sha256 `8bd45d850c9c6351561760933b9040277a5586c7b4a7e5411dcc172b57b456bd`.
  This extends receipt 34 (`28b598df`); the frozen contract and CP0/CP1 are unchanged.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0. `compile-fiber.txt` holds six
  terminal queries, all `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `admit` or `axiom`.
- Control: `ControlCoface-fiberHyp.lean.txt` drops the base hypothesis `‖b‖ < outerRadius 0`. The compiler gives
  exit 1, and `sorryAx` appears (`control-fiber.txt`).

## Proved (the actual side of the framing question, items 1–2 of Codex's review §1)

- `isOpenEmbedding_childChart`: the actual child chart `x ↦ finitePair (childPoint x) = cap s 0 0 x` on the unglued
  region `{‖base‖ < outerRadius 0}` is an OPEN EMBEDDING into the parent handle. Every actual product disk over an
  inside base point is therefore a flat slice of one open product chart, boundary collar included.
- `cap_fiber_mem_boundary_iff` (properness): for `‖b‖ < outerRadius 0`, the fibre point `cap s 0 0 (b, w)` lies on
  the parent product boundary iff `‖w‖ = normalRadius`. So the open disk lies in the open 4-ball and the circle on S³.
- `cofaceParam_base_mem_unglued`: every coface circle with `‖z‖ < 2` is the boundary circle of such a disk, as
  Codex's `actualFiber_boundary` also states.

Not re-proved: Codex's closed-embedding and disjointness of the fibres. Not claimed: the classical linking/intersection
theorem, `lk = 0` as a formal statement, or nonexistence of the frozen CP2.
