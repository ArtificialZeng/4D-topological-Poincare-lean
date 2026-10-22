# CP1b milestone review: the three concrete spine gaps are closed

**Verdict: PASS_EXACT_CP1B.** Frozen old CP1 literal facts remain PASS; its main source now has corrected explanatory docstrings. The new CP1b proves the mathematical qualification missing from the earlier review: the actual SDR-track low spine is homeomorphic, piece by original piece, to the independently specified two-stage core/mapping-cylinder adjunction. No concrete defect found in these statements.

Reviewer is Codex `bottom_carrier_cover`, author of the earlier gap review, not author of CP1b. Author commits supplied by root: proof79a46b775, docstring rebuildc36e60cbb. No Git inspection or commit-blob attestation is claimed. This review reads selected current source bytes and actual source-matching author receipts; no recompilation or whole-library audit was performed. No author files changed. The author's new CylinderDescent/L2 work was neither read nor reviewed.

All names below use namespace `Poincare4D.ThreeStageMeridian`. Sources are under `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_meridian/source/`.

## Exact repair of the earlier three gaps

| Interface previously missing | Result | Actual evidence and independent reasoning |
|---|---|---|
| Joint injectivity in time AND boundary-circle parameter before bottom | **PASS** | `SpineFaithful.lean:308 track_injective`, `:410 attachCylinder_eq`, `:609 cp1b`. Equality of actual SDR points with t,t'<1 recovers t=t' and the original source point; original attaching-tube embedding then recovers circle parameter. Final result is equality in the dependent sum `Cylinders T`, across ALL depth-1 vertices. |
| Distinct-w cylinder interiors, including actual bottoms | **PASS** | `track_mem_block` :375, `explicitAttach_mem_block`, `explicitTrack_mem_block`, and `attachCylinder_eq`. Actual SDR preserves the original compact single-kink block for ALL t∈I. Distinct actual blocks are disjoint, hence w=w' even at bottom. This does not incorrectly assume same-cylinder endpoint injectivity. |
| Independently specified quotient/fibre recognition | **PASS** | `SpineFaithfulTarget.lean:60 spineIncl`, `:65 spineGlue`, `:73 SpineModel`; `SpineFaithful.lean:534 spine_normal_form`, `:579 spineEval_injective`, `:605 isClosedEmbedding_spineEval`, `:623 spineHomeomorph`. The quotient uses only endpoint-to-base identifications of a standard mapping-cylinder adjunction, not the kernel relation of spineEval. Injectivity is then PROVED, recognizing exactly those fibres. |

## The actual geometric input is proved, not a replacement certificate

`SpineFaithful.lean:44 coefficient_mul_face` proves the true boundary-face coefficient identity from the actual fixed radii portRadius=2*normalRadius and actual retraction coefficient C=2. On the two faces of the real closed cross, the norms of each actual straight-line SDR coordinate are `(1+t)*norm(x_i)-2*t*normalRadius`. The smaller coordinate norm is `(1-t)*normalRadius`, so comparing actual images first determines t; the common positive factors before t=1 then recover the original complex coordinates. `ambient_track_injective` at :106 carries this argument, with sign-independent norm transport.

The proof is not just injectivity at fixed times. `outside_track_injective` uses actual outside normal norm=normalRadius to recover t from the contracted normal. `patch_port` proves that a local track hitting a port started on a port. `local_meets_outside` then moves mixed representatives into the actual outside case; quotient induction in `track_injective` covers local/local, local/outside and outside/outside representatives. The exclusion of the OUTER TORUS is explicit in this lemma and is supplied for the actual generator attaching tubes by old CP1's `explicitAttach_ne_outerMark`; it is not silently omitted.

`track_mem_block` is proved by quotient induction on the actual single-plumbing block, using the same original local homotopy and outside normal contraction. It includes t=1. `attachCylinder_eq` then uses the original corrected quotient root embedding and `ArbitraryFinite.disjoint_blocks`. All depth-1 children have the unique depth-0 root parent (`rootVertex_unique`); no different-parent case is being lost at this depth. This does not purport to prove an all-depth separation result.

## Contacts, mapping-cylinder relation and topology

Time convention is unchanged: **t=0 is the child/top core boundary; t=1 is the parent/root core bottom**.

- `root_core_iff` :461 proves an actual cylinder point lies in rootCore iff t=1, using the real root node embedding and old off-core track theorem.
- `child_core_iff` :483 proves contact with a second-stage core iff that is the SAME child and t=0. It uses the original no-child-contact law for t>0 and actual distinct-node regions.
- `root_child_cores_disjoint` and `child_cores_disjoint` prove all base pieces' actual separation. Original full core IMAGES are used, including their genuine internal self-plumbing identifications; they are not replaced by smaller convenient disks.
- `SpineModel T` adjoins `Σ w,I×ChildCircle T w` to `rootCore T ⊔ Σ w,coreImage T 1 w`. The bottom glue is the independently specified ACTUAL endpoint map z↦attachCylinder(w,1,z); the top glue is the independently specified actual child core boundary map. Using actual endpoint maps to define a mapping cylinder is legitimate; no reference to spineEval, its equality kernel, a desired recognition or a chosen inverse appears in this quotient relation.
- `spine_normal_form` moves endpoint representatives to the base using ONLY the explicit adjunction generators. Every remaining representative has 0<t<1. `base_injective`, `base_cylinder_ne` and joint injectivity separate these normal forms. Thus the argument does not assume the eventual embedding as a source quotient definition.
- Exact same-cylinder bottom fibres need not be injective: two endpoint parameters coincide precisely through their common independently defined root-base point. Standard adjunction identification handles that case; spineEval_injective rules out any additional collisions. This closes the earlier endpoint-collapse-law issue even though the final target does not separately spell out an iff for every representative pair.
- `range_spineEval` :588 proves range EXACTLY old lowSpine, both inclusions via actual quotient representatives. Compactness of the finite cylinder/base source and Hausdorffness of the actual original corrected BlockUnion then give closed embedding. `spineHomeomorph_apply` and exact raw audit consumer retain the ORIGINAL maps on every cylinder and identity on each actual base core point.

## Nonvacuity and exact scope

The theorem is for EVERY actual LevelTree with arbitrary signed finite branching; no `NoTerminalVertices`, positive child count, desired standardness or successful filling assumption is added. Empty child families make only child/cylinder clauses vacuous; the actual root core and its evaluation remain. Whenever a child exists, the geometric conclusions are genuine for its whole boundary circle. All depth-1 vertex indexing is actual finite-width indexing; compactness is not assumed for an arbitrary infinite disjoint union.

This accepts the **precise two-stage spine model inside the existing corrected BlockUnion**, repairing all three specific issues in our earlier REPORT.md/REVIEW.json. The original raw-Casson/corrected-realization comparison gap is unchanged. There is no proof here of the meridian disk filling target, Lemma4.1, regular-neighbourhood recognition for every intended literature convention, full Casson standardness, DET, or the original Poincare theorem. Importing the already proved MeridianFilling leaf does not prove the disk target: the author gate explicitly rejects any owned declaration of that target type. New CylinderDescent is NOT_REVIEWED.

**Human-expert semantic identification with the entirety of Freedman's original C₁₋₂: NOT_REVIEWED.** The bounded model correspondence above is mathematically meaningful and proved; that separate literature-level certification is not inferred from kernel success.

## Actual existing kernel evidence (no rerun)

Selected current-source-bound receipts all exit0: `SpineFaithfulTarget-002`, `SpineFaithful-004`, `AuditSpineFaithful-002`. Current source/snapshot/log/object hashes match each selected receipt. Main004 log is empty. Audit002 reports all152 owned declarations across the six declared CP1/CP1b/old seam-leaf modules, rejects owned axioms/unsafe/partial/implementedBy/nonstandard transitive axioms, checks original declaration-module origins, and prints standard `[propext, Classical.choice, Quot.sound]` for cp1b and the exact raw spine consumer. New CP1b Target/Main contribute15/43 declarations to that total; the total is not misrepresented as152 newly proved CP1b lemmas. Exact raw joint-injectivity and all-piece spine consumers also pass. Earlier failures remain untouched.

The original CP1 Target and Audit bytes match the earlier review. ThreeStageMeridian main has ONLY explanatory docstring changes correcting the old mapping-cylinder overclaim; comparison with its Main002 source snapshot confirms all bytes outside block comments unchanged. Its current SHA is recorded separately. No old mathematical definition or proof was changed by that correction. Selected CP1b source hashes and receipt bindings are in CP1B-REVIEW.json.
