# LEAD-CL-S10-EXPORT-R4 (lead: Claude Opus 5.5, 2026-11-13): follow-up in your H6 session — rebase the §10 H2 export on triad R4

Your H6 package was accepted by the lead's gate `AcceptH6OneChunk` (commit `4c2b522cf` on `agent/claude-q`); an independent review of it
is running elsewhere; do NOT touch `lead_h6_one_chunk` any more. This is a NEW task with a NEW scope.

## Boundaries (binding; same rules as before)
Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_section10_export_r4` (prepared by the lead; environment =
the triad R4 environment plus the triad R4 and one-pair objects — NOT your H6 environment, which belongs to a different supplier chain,
so your H6 modules are not importable here (read them as text if needed); `dev/probe/Imp.lean` imports `Section10CanonicalR3`,
`Section10SkeletonTargetR3`, `TriadContractR4Target`, `Instances4`, `Section10AdapterTarget`, `CornerSanity4`, `LocalCornerObstruction`,
`CornerModel`; run 003 exit 0). No Git state changes, no installs, no network, no environment edits, no sub-agents. Official builds only via
`python3 environment/build.py`, probes via `python3 dev/probe/run.py`. No `sorry`/`admit`/new axioms; closure-walk audits that throw
on unknown constants. Prefix modules with `S10R4`. Keep tool outputs small. Write `HANDOFF.md` FIRST and after every step.

## Facts (all compiled and accepted)
- The frozen triad contract R3 cannot be inhabited by a cancelling 2/3 pair: at a 3-handle foot/free-face corner attached inside the
  2-handle's free face, a smooth seam plus the full free face in a smooth upper boundary force a noninjective derivative
  (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_one_pair`, `LocalCornerObstruction.no_immersed_last_handle_corner`,
  `CornerModel.full_free_face_forced_boundary`).
- Triad contract R4 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_contract_r4`, `OneTriad4`) requires smoothness and
  injective derivative only off `Corner k = Foot k ∩ FreeFace k`; no-handle instance proved; a cancelling-pair instance is being built.
  Its `ADAPTER_GAPS.md` lists every field of the OLD §10 export (`Section10CanonicalR3.CanonicalPresentationR3`, old
  `CompactTriadInterface.CompactTriad`/`RelativeFiltration`/`HandleHomology`/`RevisedSphereRecord`) that R4 cannot supply, and
  `Section10Adapter.old_export_requires_corner_tangent` proves the OLD export demands the corner tangent at EVERY corner point.
- `BlueprintR3.Bexport`/`Xexport` (§10 skeleton R3) require that OLD export for every B/X chunk; H2 quantifies the blueprint.

## Deliverables
1. Decide, COMPILED where possible, whether the corner obstruction transfers to the OLD export: a module `S10R4OldExportObstruction`
   deriving `False` (or a noninjective derivative contradicting `cells_tangent`) from an OLD `CanonicalPresentationR3` with at least one
   cancelling 2/3 pair whose 3-foot corner attaches in the 2-handle's free face; or, if it does not transfer, the exact reason.
2. If it transfers: freeze `S10R4ExportTarget.lean` — a revised export `CanonicalPresentationR4 U` built on `OneTriad4` plus an explicit
   ambient realization in the SAME `W U` (carrier closed embeddings, face/middle/trace equations, provenance fields naming the chosen
   `OriginalRealization U`, selected tails and slab data), and `BlueprintR4` with `Bexport4`/`Xexport4` replacing the old exports, keeping
   every other R3 blueprint field. State, as frozen OPEN Props, the producer obligations from the triad R3 review §3 (typed adapter,
   chunk embeddings with provenance, empty-side proof, class-to-tail basis comparison). Sanity: the no-handle `noHandles4` with the trivial
   realization inhabits one chunk export; one deliberately false variant rejected.
3. `PLAN.md`/`REPORT.md`: what H2 now needs, and which consumers of the old export (grep the §10 sources) must switch.
4. Throwing audit, `HANDOFF.md`. Statements only; prove nothing deep. Final message: status per deliverable, official exit codes.
