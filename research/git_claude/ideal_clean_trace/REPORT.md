# Ideal design I1 + I3: the all-depth clean meridian trace (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Lead plan `integration coord/lead/LEAD_PLAN-20261110.md` §3.

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealCleanTrace_holds : idealCleanTraceTarget`.

## What it says

The ideal one-step chart is the accepted `stepChart` with the phase `rotH (childPhase sign k)` replaced by the
constant rotation `rotC idealShift`, `idealShift = 5π/8 + 3/16`. For every signed finitely branching tree, every
vertex `u` at relative depth `e` below a depth-`d` ancestor, and every angle `α ∈ [π/8, 15π/8]`:

1. the ideal tube of `u` meets the meridian disk at `α + idealShift` in exactly the meridian disks of `u` at the
   angles `β + idealShift`, `β ∈ anglesAt e α` (the angles reached by the two maps `5π/8 − α/4`, `9π/8 + α/4`);
2. each of them is carried onto a round disk by an explicit similarity `ζ ↦ c + relScale • U ζ`, `U` a real-linear
   isometry; different angles give disjoint disks;
3. `0 < relScale ≤ (7/8192)^e`; the tube map is injective on the frame, maps it into itself, and strictly inside
   below depth zero;
4. different vertices below the same ancestor have disjoint tubes;
5. each child meridian disk lies in the open parent meridian disk.

There is no eligibility hypothesis: every valence, every sign pattern, every depth. Both hatch angles of the
accepted chain are covered (`7π/8` and `15π/8`).

## Proof

- `IdealStep`: the explicit formula of the chart; the frame lies in its source; child `k` lies over the disk of
  radius `childC · 17/64` about `childA k = 2k/(n+1)`, so it is strictly inside the frame and different children are
  disjoint; on a meridian disk the chart is a similarity (`tubeChart_arcI`, `tubeChart_arcIII` at the arc parameter,
  the frame map as a rotation); the one-step slice is `slice_generic` at the generic angle `α`.
- `IdealCleanTrace`: the two branch maps preserve `[π/8, 15π/8]`; induction on the relative depth for the trace and
  for the similarity; two different good angles are different angles, and the tube map is injective on the frame.

## Receipts

| module | receipt | exit | log |
|---|---|---|---|
| IdealCleanTraceTarget (frozen, rev 2) | `-002` | 0 | empty |
| IdealStep | `-001` | 0 | empty |
| IdealCleanTrace | `-001` | 0 | empty |
| AuditIdealCleanTrace | `-001` | 0 | gate and axioms output only |

**The target was re-frozen once.** Rev 1 (`7b45162f2`, `TARGET_FREEZE.rev1.sha256`, receipt `-001`) defined
`anglesAt` by pattern matching. The audit's safety gate rejected the compiler-only auxiliary
`anglesAt._unsafe_rec` (probe 006). Rev 2 defines `anglesAt` by an explicit `Nat.rec` with the same two defining
equations, both `rfl`. Nothing else in the target changed. The proofs were written against rev 1 and recompiled
unchanged against rev 2.

**Audit.** 109 owned declarations (private and generated included) std3 and safe; the proof has exactly the frozen
type; 18 consumed names pinned to their modules; 15 consumption checks following auxiliary proofs (among them
`idealStep_slice` uses `slice_generic`, and `idealStep` uses the accepted `tubeChart`, `gaugeH`, `twistH`, `conjH`,
`affH`).

**Probes.** Runs 001–011 archived in `dev/probe-runs`, failures included: 002 (three ordinary errors in the first
draft of `IdealStep`), 004 (two in the first draft of `IdealCleanTrace`), 006 (the safety gate above), 010 (the
audit's consumption check did not follow the auxiliary proofs of a recursive theorem; fixed in 011).

Light per-leaf record; no independent review yet. It is due at the milestone that closes the ideal trace chain.

## Not claimed

- Any comparison of the ideal tubes with the standard or the actual tubes (lead plan I2).
- Heights, disks, the four-dimensional design, decompositions, shrinking, Casson standardness, DET, Poincaré.

The original theorem is INCOMPLETE.
