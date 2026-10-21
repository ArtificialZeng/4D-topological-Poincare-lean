# Actual three-stage spine CP1: independent semantic milestone review

**Decision: PASS for the frozen CP1 facts; CONCRETE SPECIFICATION GAP for the stronger claim that these facts certify Freedman's original attachment mapping cylinders / C₁₋₂.** No theorem was found false, and no kernel defect is alleged. CP2 is active and unreviewed; preserve its writer and WIP. This is bounded source/receipt review, with no compilation, Git, model invocation or foreign writes.

## 1. Exact reviewed snapshot and kernel evidence

Author CP1 commits supplied by root: frozen `fc2b4231c`, proof `5c5c460f3`; later CP2 target `4edab1984`. Actual source bytes, not just commit labels, are pinned below. There is no author `REPORT.md` in the inspected scope at this snapshot.

Selected existing author receipts (all source-matching, exit 0, no warnings/errors):
- `build/ThreeStageMeridianTarget-002.json`;
- `build/ThreeStageMeridian-002.json` (empty log);
- `build/AuditThreeStageMeridian-002.json`.

The selected audit checks original declaration module origins, **65 owned producer declarations** in Target/Main including private/generated declarations, and rejects owned axioms/unsafe/partial/implementedBy. It prints `THREE_STAGE_MERIDIAN_CP1_ALL_OWNED_STD3_SAFETY_PASS`. The exact raw consumer is separately checked, and both `#print axioms cp1` and `#print axioms exact_raw_cp1` print only `propext`, `Classical.choice`, `Quot.sound`. Failed `*-001` logs are preserved and not accepted as evidence. No routine rebuild was performed.

## 2. Actual unfilled space: PASS

`threeStagePrefix T` is literally `⋃ d : Fin 3, ⋃ v : Vertex T d.val, range (InfiniteCorrected.blockIn T d.val v)`. These are depths 0/1/2 of original unfilled kink blocks. It is not `Windows.Window`, a capped filling, a chosen ball or a new model defined from the desired disk. Its topology is the actual subspace topology of the existing corrected infinite edge quotient.

Existing `InfiniteCorrected.homeomorph_block` and exact adjacent-block fibre laws support the comparisons used by the proof. Nothing in CP1 identifies the prefix with a ball or collapses its residual/cores to make a filling easy.

`coreImage` contains **the whole image** of the existing `FiniteKinkCore.coreDisk`, including all self-plumbing identifications and the closed boundary circle. `lowSpine` includes all depth-0 and depth-1 core images, plus every complete `attachCylinder` range. These definitions precede the proof and CP2 filling target. They are not selected to avoid a later filling.

## 3. Actual cylinder convention and verified facts: PASS, with a precise limit

For each `w : Vertex T 1`, `tubeCore T w` is the original explicit parent attaching map, at child's actual outer radius and normal zero. `attachTrack T w (t,z)` applies the **existing actual** `FiniteKinkRetraction.homotopyFun` to this original tube point. `attachCylinder` then uses the original parent `blockIn`.

**Time convention is 0 = CHILD/TOP (seam), 1 = PARENT/CORE bottom.** All source parameters are retained.

- `attachCylinder_zero`: at t=0, the corrected `Edge.seam`, `markingTwist_center` and `core_outerCircle` identify the track with the actual child's core boundary, pointwise. No old/raw framing is substituted.
- `attachTrack_one_mem` / `attachCylinder_one`: at t=1, actual SDR image lies in the original parent core image.
- `attachTrack_not_core`: every t<1 stays off that parent core.
- `attachTrack_not_boundary`: every t>0 stays off the parent's physical boundary.
- `attachCylinder_ne_child`: for every t>0, no track point lies in **any** depth-1 block. The proof uses the original adjacent-block coincidence theorem, which forces any such coincidence onto the parent physical boundary.
- `lowSpine_subset`: every constituent lies in depth 0 or 1, hence in the actual unfilled prefix.

The local track proofs correctly split original local/outside representatives. The straight-line local factors are positive for t<1; one minimum-norm coordinate moves strictly off the physical boundary for t>0. Quotient seam cases are handled explicitly. These proofs establish the stated exclusions, not joint injectivity.

## 4. Concrete missing qualification: MISSING / blocks the stronger Freedman-spine claim

Neither `cp1Target` nor `ThreeStageMeridian.lean` contains any of the following:

1. **Joint track injectivity before t=1.** For fixed w, distinct `(t,z)` with t<1 must remain distinct; fixed-time injectivity alone would not prevent different trajectories crossing at different times.
2. **Disjoint pre-bottom tracks for distinct w.** Initial parent tubes are disjoint, but that alone does not imply their SDR tracks are disjoint. Here all depth-1 vertices have the same depth-0 root parent (`width_zero=1`); there are no distinct-root-parent cases in CP1. A later all-depth version must also handle genuinely distinct parent blocks/seams.
3. **Exact endpoint-collapse fibres / mapping-cylinder quotient recognition.** The endpoint map to the actual core must be independently specified, and the cylinder plus parent core must be proved to have exactly the mapping-cylinder relation. Endpoint membership in a core is not this statement.

A minimal precise CP1b is to define the source `Σ w : Vertex T 1, I × ChildCircle T w` and its already defined evaluation C. Prove:

```lean
∀ w w' t t' z z', (t : ℝ) < 1 → (t' : ℝ) < 1 →
  attachCylinder T w (t,z) = attachCylinder T w' (t',z') →
  HEq (⟨w,(t,z)⟩ : Σ w, I × ChildCircle T w) ⟨w',(t',z')⟩
```

Equivalently use ordinary equality of the dependent-sum elements. Also prove that one-bottom/one-nonbottom coincidence is impossible (the current off-core law already supplies this after parent identification), and that two t=1 points are identified **exactly** by equality of the independently defined endpoint map

```lean
(w,z) ↦ attachTrack T w (1,z) : original parent core image.
```

Form the standard mapping cylinder of this map, adjoining the **entire original parent core**, not a free/replaced spine. Show its induced evaluation onto the union of parent core and attachment tracks is a homeomorphism; compact source/Hausdorff target plus exact fibres gives a direct construction. Existing finite core image compactness and original quotient embeddings are suppliers. Then attach the actual second-stage core images along the already proved t=0 seam, accounting for all their genuine immersed-core identifications.

The existing SDR formulas may make these additional statements true and provable. I have **not** found a counterexample; no formal negative result is claimed. The point is that absence of core/boundary/child contacts does not logically establish them. Thus “the track is a genuinely attached mapping cylinder” in the current docstrings is stronger than the proved frozen contract. Until CP1b or another faithful regular-neighborhood comparison is supplied, name it the **actual SDR-track spine**, not a verified realization of Freedman's C₁₋₂.

This need not interrupt algebraic work on the literal complement or discard valid CP1/CP2 code. Any resulting disk would be a real theorem about that literal complement. The additional qualification is required before identifying it with the paper's complement or using its purported mapping-cylinder topology downstream.

## 5. Regular point / whole meridian: PASS for the asserted avoidance

`meridianBase = 2i`; all port centres are real, so `meridianBase_dist` gives distance ≥2 from every port, while `portRadius = 1/4`. `outerRadius n = 4n+4 ≥4`, so the point lies strictly inside the outside base for every n, even n=0, and not on a local/outer seam. The actual outside product chart therefore supplies a regular point of the original zero-section core (this local-chart interpretation is source-level; CP1 does not separately state a smooth normal-atlas theorem).

`meridianRadius = normalRadius/2 = 1/16`, strictly between 0 and `normalRadius = 1/8`. Complex multiplication by the positive real scalar supplies the chosen normal orientation. For every point of the entire unit circle, its normal is nonzero and stays strictly inside the normal disk. The loop is not on a rim or self-plumbing seam.

`meridianPoint_mem` proves avoidance of:
- its own entire core, using nonzero normal plus no local-port coincidence;
- every other depth-1 core, using disjoint original regions;
- every depth-0 core and every SDR-track point, since these lie in a depth-0 block and a coincidence would force the meridian onto its child's outer torus, whose base norm is ≥4 rather than 2.

This argument is uniform in all signs and branch counts. It does not assume the meridian avoids a smaller output-chosen spine. Closed core-disk boundaries and both t endpoints are included in the set being avoided. There is no hidden omission of a normal rim that CP1 had to avoid: its meridian radius is genuinely strict.

## 6. Quantification / nonvacuity / CP2 boundary

`cp1 : ∀ T, ...` has **no** `NoTerminalVertices` or positivity premise. For a terminal tree with empty depth 1, the cylinder/meridian universal clauses are vacuous, but the low-spine inclusion is still real. This is appropriate to the definitions, not a false-vacuity proof of the original task. For any actual v at depth1, the claimed meridian avoidance is genuinely proved, including when that node has no children.

`NoTerminalVertices` occurs only in the separate **unproved CP2** `lemma41_meridian_filling_target`. In that target it ensures actual depth1 and depth2 successors via the original `children` bijections and positive kink counts; it is a genuine combinatorial CH hypothesis, not an impossible geometry certificate. CP1 does not prove a disk and does not consume any third-stage block to fill one.

The later `MeridianFillingTarget.lean` compiles its definitions only. Neither `lemma41_meridian_filling_target` nor `seamSlideTarget` is accepted as proved by this review. Active CP2 proof attempts/logs were not compiled, modified or accepted here. Parent should issue a CP1b qualification supplement while preserving the valid CP1 source and CP2 WIP.

Primary comparison: local Freedman1982 text, printed p.385 defines Cₐ₋ᵦ as cores **and mapping cylinders**; pp.387–388 Lemma4.1 and p.391 use the specified complement. A deformation retract alone is not that geometric identification. No assertion about raw candidate falsity, arbitrary Casson standardness, DET or Poincaré follows.

## 7. Source pins

- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_meridian/source/ThreeStageMeridianTarget.lean`: `6d13ae4b8bc491341de5378c1f7600981cfddd35a4970281f7942481551382d7`
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_meridian/source/ThreeStageMeridian.lean`: `3228870212b910e8b227fd96cc009578fd9770d798f8b06008c1db2e6c1032bb`
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_meridian/source/AuditThreeStageMeridian.lean`: `cc03bfa7fb17b3c00de9f9d8ba32eec3fbd93c2da2baec95269d4ffd5256ad88`
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_meridian/source/MeridianFillingTarget.lean`: `a184cb3145ba1bf809327aec8ade491cdf9251e4299d76c36970e43c2ea94d13`
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FiniteKinkRetraction.lean`: `e17cc794dfed862573bda8ea1e61b29ca7e204dec03dd8efcae65f9beef9ce34`
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/LocalPlumbingRetraction.lean`: `b0d1edd40adfccdd273abc1bb0a435e6d364997b055058e8e5c78915fe790b46`
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/FiniteKinkCoreRange.lean`: `8f8080743910656f198d17d0da909af2cdf359641e7ff611bb051be803f24f2c`
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockRelation.lean`: `17b4ec5c225f5b6c1726ea34637cece15de7587a078d02ff3a22eddff23c1555`
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`: `c193ad29becf7f8e5b9976b27db82086e5653db5fd7cf5ac55f31d8f0de875cf`
