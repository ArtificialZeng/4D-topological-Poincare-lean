# Ideal design on branch-dependent trees: records (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. Specification: `SPEC.md` in this scope.

## P1 — the clean meridian trace for paths: PROVED

`idealPathTrace_holds : idealPathTraceTarget` (official Lean 4.35.0; axioms `propext`, `Classical.choice`,
`Quot.sound`). Target frozen in `9248cb537` before the proof.

A step is a valence, a port and that port's sign bit; a path is a list of steps, outermost first; `pathMap l` is the
composite of the ideal one-step charts. For every path `l` and `α ∈ [π/8, 15π/8]`:

- the tube `pathMap l '' stageT` meets the meridian disk at `α + idealShift` in exactly the meridian disks at
  `β + idealShift`, `β ∈ anglesFrom l.length α`;
- each is a round disk by a similarity of scale `pathScale l`, `0 < pathScale l ≤ (7/8192)^l.length`;
- different angles give disjoint disks; `pathMap l` is injective on the frame, maps it into itself, and strictly
  inside when `l ≠ []`;
- two steps with the same valence and different ports, after a common head, give disjoint tubes whatever follows;
- a longer path lies in the tube of each head, and its meridian disks lie in the open meridian disks of the head;
- `anglesFrom (e + e') α = ⋃ β ∈ anglesFrom e α, anglesFrom e' β`.

No tree is involved, so the statement applies when different Cantor branches carry different trees.

| module | receipt | exit | log |
|---|---|---|---|
| IdealPathTraceTarget (frozen) | `-001` | 0 | empty |
| IdealPathTrace | `-001` | 0 | empty |
| AuditIdealPathTrace | `-001` | 0 | gate and axioms output only |

Audit: 75 owned declarations std3 and safe; exact frozen type; nine consumed names pinned; ten consumption checks.
Probes 001–005 archived (002: a name clash with `stepScale_bounds` of `IdealCleanTrace`; 004: two unused audit
variables).

Light per-leaf record; no independent review yet. The original theorem is INCOMPLETE.

## P3 — the hatch pieces of a tube in the capsule plane: PROVED

`idealHatchPieces_holds : idealHatchPiecesTarget` (official Lean 4.35.0; std3). Target frozen in `ace6758be`.

For a tube whose last step has the sign bit `s`, and each hatch `h` of its accepted model capsule:

- the hatch point is `spanMap (hatchHomeo h z) = tubeChart ((c_h : Angle), z)`; in the tube's own ideal parameters
  it is `hatchPoint s h z`, on the meridian disk at `hatchGood h + idealShift` (`15π/8` low, `7π/8` high), with the
  same norm;
- a hatch point lies in `coreTube s r` (the tube of the relative path `r`, in the core frame) iff its coordinate lies
  in a hatch disk `hatchDisk s h r β`, `β ∈ anglesFrom r.length (hatchGood h)`;
- each such hatch disk is `closedBall c (2 · pathScale r)`, and the same centre gives the open disk;
- hatch disks of one path at different reached angles are disjoint; hatch disks of sibling paths are disjoint;
- a hatch disk of a longer path lies in the open disk of each head; the empty path gives the whole hatch.

| module | receipt | exit | log |
|---|---|---|---|
| IdealHatchPiecesTarget (frozen) | `-001` | 0 | empty |
| IdealHatchPieces | `-001` | 0 | empty |
| AuditIdealHatchPieces | `-001` | 0 | gate and axioms output only |

Audit: 29 owned declarations std3 and safe; exact frozen type; ten consumed names pinned; nine consumption checks.
Probes 006–009 archived (007: one membership pattern unpacked at the wrong level).

`environment/build.py`: the allow-list was extended for the P3 and P4b modules; nothing else changed.

Light per-leaf record; no independent review yet. The original theorem is INCOMPLETE.
