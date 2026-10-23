# CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION

Owner Claude-Q; NEW exclusive scope `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_positive_seam_reconstruction/`. Previous seam proof29618909f / handoff9efc1c34d is complete. Root alone writes `actual_finite_stage_mapping_cylinder/StageRay*.lean`; do not import its uncommitted StageRay drafts.

## Consumer and exact obligation

For ORIGINAL parent/child block rays at strictly positive times, prove that a ray hitting the WHOLE original solid-torus seam comes from its original rim, with the SAME time and all angular parameters. These inverse formulas are consumed by root's full finite-Stage positive-time injectivity: actual quotient intersection gives one seam parameter, these formulas recover both boundary bases and synchronize the two clocks. No replacement marking, abstract MC, presumed saturation, presumed reconstruction or success input.

Keep precisely the same n/sign/count/W/R/hscope/hr/hRW and `radialMark` from your committed `ParametricPortSeamTarget`. Freeze Target and exact Raw, then prove these FOUR clauses, all parameters quantified:

1. Parent, for every k, b : ActualGlobalPortRay.Cut sign, t : unitInterval and a : FiniteKinkPorts.OuterTorus (count k):
```
t ≠ 0 →
ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
  CoreFramedTubeBridge.explicitAttachMap sign count k a →
∃ c : FiniteKinkPorts.OuterTorus (count k),
  c ∈ FiniteCorrectedOuterMark.torusBoundary (count k) ∧
  b.val.val = CoreFramedTubeBridge.explicitAttachMap sign count k c ∧
  a = ActualParametricPortSeamNext.radialMark t c
```
2. Child original block ray, for every c/sign, b : ActualReembeddingContract.PositiveBoundary sign, t : unitInterval and a : FiniteKinkPorts.OuterTorus c:
```
t ≠ 0 → ActualKinkyBlockMappingCylinder.blockRay sign (b,t) =
  FiniteCorrectedOuterMark.correctedMark sign a →
∃ u : FiniteKinkPorts.OuterTorus c,
  u ∈ FiniteCorrectedOuterMark.torusBoundary c ∧
  b.val = FiniteCorrectedOuterMark.correctedMark sign u ∧
  a = ActualParametricPortSeamNext.radialMark t u
```
3. Child glued globalRay: same as (2), with b : ActualGlobalPortRay.Cut sign, every admissible W/R, globalRay instead of blockRay and b.val.val instead of b.val.
4. Radial uniqueness on positive time: for every c, u v : OuterTorus c, s t : unitInterval, hu : u∈torusBoundary c, hv : v∈torusBoundary c, hs : s≠0, ht : t≠0,
```
radialMark s u = radialMark t v → s = t ∧ u = v
```
The hypotheses in (1)-(3) describe actual point intersections; they do not assume any reconstructed point, normalized direction, nonzero normal, embedding/saturation or desired output. Produce those facts internally. Include height-independent zero-kink cases through normal quantification.

## Route and minimal sources

- Your29618909f original forward rim formulas, same `radialMark`, normal scaling lemma.
- Root committed1ffbb2aa8/fa183027d GlobalPortRayGeometry/GlobalPortRayCylinder/GlobalPortRelative, original global positive-time injectivity, globalRay_away, original allPortSpine.
- Original block MC positive-ray injectivity/away and canonical core/outerMark identification;50123c16d fibered corrected marking.
- For a with nonzero normal, normalize to norm normalRadius, clock ‖a.normal‖/normalRadius, use the forward formula then injectivity. At a.normal=0 the seam point belongs to original core/all-port spine, contradict positive-time away. Prove this from actual marks, not as a field. For (4) first compare normal norms to get s=t, then divide by the positive scalar. These are suggestions, change implementation as needed without changing the contract.
- Mathematical provenance: same original relative mapping-cylinder/ray normal coordinates used for Freedman1982 p379 and p389; this is the inverse geometric half of your already-validated radial formula.

ACK, freeze, actual Lean4.35 compilation, all-owned std3/safety/exact raw, proof commit then separate handoff. Reuse sealed supplier objects; no repeated whole-repository scans or dependency rebuild. Report any real invalid statement rather than weaken it. Full Stage MC, prescribed framing, infinite Casson/DET/product remain open. No push. Only read directly named dependencies; preserve all other WIP.
