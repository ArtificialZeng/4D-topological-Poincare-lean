# Finite compact-open controls for actual cross-disk preparation

Contract: integration `2a4fbc965`, task `CX-RESUME-CROSS-FINITE-OPEN-CONTROLS`.
Exclusive scope: `research/git_codex/actual_cross_finite_open_controls/`.
Status: both authorized producers proved and compiled; author implementation verification only. No independent review or human semantic acceptance is claimed.

## Exact results

Import `CrossFiniteOpenMain` for `Poincare4D.ActualCrossFiniteOpenControls.compactCrossDiskFiniteOpenControlsTarget_holds` and its literal `compactCrossDiskFiniteOpenControls_raw`.

For an arbitrary finite index `ι`, compact sets `B : ι → Set ℂ`, open sets `O : ι → Set X`, and initial `∀ j, MapsTo d (B j) (O j)`, the SAME final replacement `β` has every original compact-cross conclusion and `∀ j, MapsTo β (B j) (O j)`. There is no `B j ⊆ S` or `B j ⊆ U` input. The fixed-sheet index and control index are independent; either may be empty. All original smoothness, rank, interior, self-transversality, no-triples, protected A-to-S injectivity, `RelativeReplacement`, and finite actual compact plane-image hit conclusions remain unchanged.

Import `CollaredFiniteOpenMain` for `Poincare4D.ActualCrossFiniteOpenControls.collaredFiniteHitsFiniteOpenControlsTarget_holds` and its literal `collaredFiniteHitsFiniteOpenControls_raw`. This preserves every original whole closed-disk finite-hit and collar output, with the same `a` and `β`, and appends all finite controls. Its new `ι`, `B`, `O`, compactness, openness, and initial `MapsTo` inputs follow the original `ε`, positivity, and collar avoidance inputs.

The exact old/new target bodies are mechanically compared by `environment/verify.py`: only the explicitly requested finite-control substitutions/additions are accepted. Both raw consumers reproduce their full frozen target bodies, rather than merely displaying a named proposition.

## Actual proof

`CrossFiniteOpenStep` uses the original smooth finite master family. For each compact-open pair the existing actual joint-continuity lemma produces an eventual parameter constraint. `Filter.eventually_all` intersects this finite family before any parameter selection. The resulting parameter ball is intersected with the original boundary-clean and already attained mixed-transversality stability balls. The original finite Sard-choice theorem then selects one parameter satisfying all controls at once. There is no intersection of unrelated target opens.

`CrossFiniteOpenFamily` inducts over fixed sheets, preserving every control and all previously attained mixed-transversality statements at each step. It composes actual relative replacements on the original permitted set. `CrossFiniteOpenCore` uses the original compact-plane-to-sphere cover and actual mixed-coincidence finiteness; the conclusion concerns the original `e i '' K i` images.

`CollaredFiniteOpenCore` retains the original geometry:

- `a = min (ε/4) (1/4)`, `C = closedBall 0 (1-a)`, `U = ball 0 (1-a/2)`.
- The closed annulus `1-a ≤ ‖z‖ ≤ 1` maps into the open complement of the compact original opposing image.
- The control index `Option ι` assigns this annulus/complement pair to `none`, and each arbitrary user control to `some j`.
- The real new compact-cross producer supplies one `β`; `none` gives the original collar avoidance and `some j` gives every requested control. Actual compact-support replacement gives equality on `|‖z‖-1| < a/2`. The compact-core finite hits and annular avoidance give finite hits on the entire closed unit disk.

The proof-closure gate explicitly excludes both old single-control final producer conclusions. It requires real use of compact-open stability, finite fixed-sheet cover, generic master stability, boundary cleanliness, mixed stability, actual finite Sard choice, compact sphere cover, finite-hit bridge, and replacement equality outside support.

## Frozen targets and evidence

First target freeze: `30c527a5506a9884060cf79020e012f25f3f021b`.
First compiled proof checkpoint and collared successor freeze: `4dd6b33305dc1fe57ec46e8016c9a7570f564a26`.
The second proof was written only after its target was frozen.

Final receipts, all attempt 001, exit 0 and zero warnings:
`CrossFiniteOpenTarget`, `CrossFiniteOpenStep`, `CrossFiniteOpenFamily`, `CrossFiniteOpenCore`, `CrossFiniteOpenMain`, `CollaredFiniteOpenTarget`, `CollaredFiniteOpenCore`, `CollaredFiniteOpenMain`, `AuditCrossFiniteOpen`.

Audit: ALL19, private0, generated5; all owned declarations have only `propext`, `Classical.choice`, `Quot.sound`. Four producers have exactly their frozen types; both literal raws discharge their targets. Transitive closure51725, unsafe0; owned partial0 and implementedBy0. Five existing core implemented-by entries are reported in the transitive closure, not introduced by this scope.

Official Lean 4.35.0 and pinned mathlib, 8,000,000 heartbeat bound, 5 GiB RSS / 240-second watchdog. Every final receipt is tied to the current source, immutable source snapshot, object, log, builder, and environment hashes. `VERIFICATION.json` records eight bounded direct supplier source hashes. No dependency rebuild or library census was performed. No failed build attempts occurred.

## Remaining scope

These are actual preparation consumers for supplied smooth finite plane-image covers and original collar avoidance. They do not construct original C3 bad-stratum geometry, establish mixed-transversality with every original branch, prove Whitney/dual/DET, or complete the topological Poincare theorem. Those remain separate obligations. No other author scope was edited; no extra model or agent was dispatched; no push was performed.
