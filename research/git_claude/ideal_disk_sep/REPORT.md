# Ideal design: the separation of the hatch pieces of a disk (2026-11-10)

Claude (lead, LEAD-011), branch `agent/claude`. This scope closes finding 1 of the independent review of the §6
chain (`research/git_claude/ideal_disk_heights/REVIEW-P5-20261110.md`): the separation of the realized pieces of a
disk existed only inside the proof of `idealDiskHeights_holds`.

**Proved** (official Lean 4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`):
`idealDiskSep_holds : idealDiskSepTarget`. Target frozen in `f3b6bde9f` before the proof.

## Statement

`IsDiskSep e s R θ`: for every word `w` there is `δ > 0` such that two hatch points in the tube of one `r ∈ R w`,
with heights on the word `w` and less than `δ` apart, lie on the same hatch and in the same trace disk
`hatchDisk s h r β` (one reached angle `β`).

1. One disk: for every relative design `R` and tolerances `ε, κ > 0` there are `W`, `θ` with
   `IsDiskHeight e s R ε κ W θ` and `IsDiskSep e s R θ`.
2. All disks: for every path design `P` and positive tolerance `ρ` there are `ε, κ, W, θ` with
   `IsDiskFamily P ρ ε κ W θ` such that every disk `θ e p`, `p ∈ P e`, satisfies `IsDiskSep`.

Freedman 1982, p. 408 (II): the intersections of the disk with the stage are horizontal "with each component
assuming a distinct radial coordinate value"; p. 428: "`w`, `x`, `y` are not intersections since `d` and `S_n` have
distinct 4-coordinates there".

The earlier statements about disk families (`idealDiskDisjoint_holds`, `idealDiskHoles_holds`,
`idealDiskLimit_holds`, `idealWhDisks_holds`) are universal in the family, so they hold for the family of item 2.
The family of the capstone `idealDisks_holds` is a different choice and is not claimed to satisfy `IsDiskSep`.

## Proof

- `exists_isDiskHeight_sep`: the text of the proof of `idealDiskHeights_holds`, generated from that source, keeping
  two more outputs of the height engine `digitPieceMargin_holds`: the stage invariant (for `0 < ε_j`) and
  `4 ε_j ≤ |θ p − θ p'|` for points of two different realized pieces of depth `j`. By `exact_trace` both hatch points
  lie in realized pieces of depth `|w|` with the path `r` and the digits `w`; heights less than `4 ε_{|w|}` apart
  force the two labels to be equal, hence the hatch and the angle.
- `exists_isDiskFamily_sep`: the recursion of `idealDiskFamily_holds` with the definitions renamed (`stepDataS`,
  `diskDataS`, `tolOfS`), choosing each disk from the stronger one-disk statement. The clearances and tolerances
  (`clr`, `tolv`, `exists_tol`) are reused unchanged.

## Receipts

| Module | Official | Result |
|---|---|---|
| `IdealDiskSepTarget` | `-001` | exit 0 |
| `IdealDiskSep` | `-001` | exit 0, no warning |
| `AuditIdealDiskSep` | `-001` | exit 0: exact frozen type; 25 owned declarations, each safe and on the three standard axioms; pinned consumed names; consumption checks; axioms of the engine re-checked |

Probe runs (not evidence) `001`, `002` are kept in `dev/probe-runs/`; both passed.

Not claimed: Lemma 8.1, flatness of the images of the disks in the decomposition space, Steps 2–3, Theorem 8.1,
standardness, DET, Poincaré. The original theorem is INCOMPLETE.
