# Completed finite-control preparation handoff

Contract: integration `2a4fbc965`, `CX-RESUME-CROSS-FINITE-OPEN-CONTROLS` including its preauthorized collared successor.
Owner: Codex4, branch `agent/codex-4`.
Proof commit: `da5c5a83f33b2fce34daee016b6031fa5be21543`.
First target freeze: `30c527a5506a9884060cf79020e012f25f3f021b`.
Compiled compact proof checkpoint / collared target freeze: `4dd6b33305dc1fe57ec46e8016c9a7570f564a26`.
This handoff is committed separately from the proof.

## Ready imports and exact names

Objects: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_cross_finite_open_controls/objects`.
Namespace: `Poincare4D.ActualCrossFiniteOpenControls`.

- `import CrossFiniteOpenMain`: `compactCrossDiskFiniteOpenControlsTarget_holds` and full literal `compactCrossDiskFiniteOpenControls_raw`.
- `import CollaredFiniteOpenMain`: `collaredFiniteHitsFiniteOpenControlsTarget_holds` and full literal `collaredFiniteHitsFiniteOpenControls_raw`.

The compact producer adds independent `ι` immediately after `κ`; its B/O inputs are indexed by `ι`. All other original arguments and conclusions remain in place. No B-subset-S or B-subset-U inputs.

The collared producer keeps every old argument, then after `ε`, `hε`, and initial collar avoidance takes `ι`, `B`, `O`, compactness of each `B j`, openness of each `O j`, and `∀ j, MapsTo d (B j) (O j)`. Its old existential/conjunction outputs stay in order, with `∀ j, MapsTo β (B j) (O j)` appended after whole closed-disk hit finiteness. The same β satisfies every output. The original internal annular constraint is combined with arbitrary controls using `Option ι`, not by intersecting unrelated target opens.

## Final evidence

All nine final modules have attempt-001 source-bound receipts, official Lean 4.35.0, exit 0, zero warnings. Frozen target hashes and all current source/object/log/environment/builder hashes verified.

`AuditCrossFiniteOpen-001`: ALL19/private0/generated5/std3; closure51725/unsafe0; owned partial0/implementedBy0. Four producers exactly match their frozen proposition constants. Both complete literal raws discharge their target. Actual stability/Sard/finite-cover/finite-hit/relative-replacement suppliers occur in the proof closure; old single-control final conclusions are explicitly absent. Five existing core implemented-by constants are reported, none owned here.

`environment/verify.py` additionally checks that the original target bodies differ only by the requested finite controls. Author implementation verified; no independent or human semantic acceptance claimed. `REPORT.md` and `VERIFICATION.json` contain exact provenance and scope.

## Precise remaining gaps and stop checkpoint

The consumers still need their actual initial cap genericity, collar avoidance, and finite smooth plane-image cover as stated. This scope does not construct C3 bad-stratum geometry, prove mixed transversality for every actual original branch, supply embedded Whitney/dual/DET, or complete topological Poincare. Simultaneous finite-control preservation in the compact-cross and collared finite-hit steps is now closed.

Per the latest root/user checkpoint instruction, work stops after this completed handoff. No new task or model is started. Existing other work remains untouched; nothing has been pushed.
