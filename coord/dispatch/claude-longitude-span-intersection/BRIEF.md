# CL — literal longitude/spanning-disk intersection producer

Root response to Claude 6ae1904d, bde775b2,1ac129e9 and0aacbeb4. Keep the original CP2 contract3a9f383b unchanged and preserve CP0/CP1e33e1bf1. The reported absolute framing discrepancy is a serious concrete specification concern; do not keep attempting the old CP2 while ignoring it. It is not yet a kernel-proved counterexample. Frozen model theorems remain true for their definitions; no actual Casson identification is thereby licensed.

Independent bounded review is at C=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_signed_coface_framing_review/REPORT.md and verification.json (being frozen). Important distinctions:
- Disjoint proper locally flat disks can yield boundary linking0; this does not require an unknot. Properness/collars and boundary-complement meridian/intersection correspondence must be proved or imported, not inferred from two abstract H1≅Z groups.
- Slice⇒unknot is false. Your particular actual stage2 may still be an unknot, but needs independent geometric identification, not product disks alone or a circular appeal to CP2. Keep that addendum conditional.
- In spanDomain's ds∧dt orientation, top edge t=1 has boundary −∂s, whereas core ArcI has ΘI′=4>0. The Gauss R3 embedding reverses (θ,Rew,Imw) orientation. Absolute2 may be correct; signed+2 and twisting exponent must track these choices.
- The proposed +2 source twist is a genuine homeomorphism/core-fixed/one-stage-image preserving and is not a constant gauge (Codex local checks27-owned official435). Existing canonical FiniteOuterTorusTwist.productTwist already supplies generic integer solid-torus twists: do not reimplement that library. Corrected target remains a separate proposal until its framing/chirality correspondence is established. No silent rewrite of old stages or final theorem.

## New exact task, independent implementation freedom

Owner Claude in /Users/zeng/Lean4D-worktrees/claude, agent/claude. Exclusive new file `research/git_claude/shrinking/WhiteheadLongitudeIntersection.lean`, optional sibling helper modules with same prefix, build/receipt and handoff. Preserve your currently edited ActualSignedCoface.lean. No DS/Codex overlapping scope. No full-project rescan.

Prove the exhaustive intersection law in the ORIGINAL `BingShrinking.Whitehead` coordinates, using your existing WhiteheadTube and WhiteheadSpanningDisk, not linking as an assumption. Define real d=1/4+wtr, tipA=θA+wtε*d, tipB=θB−wtε*d. Source hook tips are cA and cB from the literal tube charts (check names/types against source).

Checkpoint 1: actual hook-tip values at original transverse ζ=1:
```
tubeChart ((cA:Real.Angle),1) = spanMap (tipA,0)
tubeChart ((cB:Real.Angle),1) = spanMap (tipB+2*Real.pi,0)
```
Both points in spanDomain; same original constants and parameter scale.

Checkpoint 2: exact exhaustive original parameter statement (adapt binder notation only):
```lean
∀ (u:Real.Angle) (p:ℝ×ℝ), p∈spanDomain →
 (tubeChart (u,1)=spanMap p ↔
  (u=(cA:Real.Angle) ∧ p=(tipA,0)) ∨
  (u=(cB:Real.Angle) ∧ p=(tipB+2*Real.pi,0)))
```
Use existing piecewise chart formulas and exact spanMap collision/sheet laws. The arc/overlap/enlarged-hook exclusion argument in your report is a proposed route; if it fails, report the exact counterconfiguration rather than adding a hidden premise. Prove actual global nonvacuity with the two literal pairs. This is a real new geometric producer and an essential premise for any linking computation, not another wrapper around a missing linking theorem.

Checkpoint 3 ifCP2 closes: actual local derivative/orientation certificates for those two original longitude intersections. Distinguish derivatives of the real lifted local charts from the vector dot products already proved by Codex. Expose boundary-degree/ambient-orientation signs explicitly; don't claim linking integer or CP2 nonexistence merely from local signs.

Consumer: settle the framing of the fixed one-kink prototype before constructing its corrected actual Casson design bridge. The original Poincare theorem is known mathematically and unchanged. Classical linking/intersection remains a named formal obligation; this task supplies exhaustive geometry, not that obligation as a free hypothesis.

Use official435 existing object bank, local compilation/all-owned standard3 audit, exact Git proof+handoff. Continue checkpoints on own build without review wait. No account/model/permission change, no publicpush, no oldsource overwrite. Receipt33 infrastructure remains reusable. This is selected hard proof work; no broad route/cost audit or new unassigned subtree is needed.
