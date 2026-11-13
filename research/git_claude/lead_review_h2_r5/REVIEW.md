# REVIEW — §10 H2 export on triad R5.1 (LEAD-CL-REVIEW-H2-R5)

Reviewer: Claude (Opus 5.5), independent. 2026-11-13. Reviewed package: `research/git_claude/lead_h2_export_r5` (Fable 5.2, `da455c941`).
Frozen `source/H2R5Target.lean` sha256 `a247ee73e771890900a63fb7faab73e6…` (matches the prefix; its receipt `H2R5Target-001` is current).
**The original theorem is INCOMPLETE.** This review checks a design. It does not construct a chunk.

Labels: **COMPILED** means an official receipt in `build/` of this directory (`RevH2Port-001`, `RevH2Checks-001`, both exit 0, no `sorry`,
axioms only `propext, Classical.choice, Quot.sound`). **ARGUED** means a mathematical argument with no Lean proof. `T` means
`lead_h2_export_r5/source/H2R5Target.lean`, `L` means `…/H2R5Lemmas.lean`, and `F:n` means line n of `freedman1982.txt`.

## Verdicts

| # | Question | Verdict |
|---|---|---|
| 1 | Can an honest chunk with handles inhabit `PresentationExportR5`? Is "disjoint faces" harmless? | **PASS_WITH_SCOPE** |
| 2 | Is `classToTailTarget5` faithful, and genuinely weaker than R4? | **PASS** |
| 3 | Is `chunkMorseProvenanceTarget` a real tie to the same `R`, and is it enough for H3? | **PASS_WITH_SCOPE** |
| 4 | Which slab convention? | **Recommendation: carved slabs inside one fixed collar of ∂W, with push-off** (see §4). The author was right to leave it open. It must be decided before leaf A2. |
| 5 | Is `REINDEX.md` sound, and is it right to delete the two lemmas? | **PASS_WITH_SCOPE** (one omission, MINOR) |

**Overall: PASS_WITH_SCOPE.** I found no BLOCKER and no MAJOR. I looked for a field that no honest chunk can satisfy and found none, and
I compiled no derivation of `False`. Five changes are required below: three are MINOR, and one is the convention decision (R4).
The fifth (R5) is an open Prop that H3 will need; it does not have to be added to `H2TargetR5`.

## Checks I ran (COMPILED)

- `RevH2Port` (`source/RevH2Port.lean`): this imports the original `Section10ActionR3` (and through it `Section10PhasesR3`) next to the
  generated ports. It proves:
  - `ofPort (toPort T) = T` and `toPort (ofPort T) = T`, both by `rfl`. So `Section10SkeletonR3.RawMiddleR3 B` and
    `H2R5Port.RawMiddleR3 (coreOfR3 B)` match field for field.
  - `AugmentedNonsingularTargetR3 T ↔ H2R5Port.AugmentedNonsingularTargetR3 (toPort T)` by `Iff.rfl`.
  - `T.Bdescending i k = (toPort T).Bdescending i k` and the same for `Bascending`, both by `rfl`.
  - `(coreOfR3 B).BhandleTrace = B.BhandleTrace` by `rfl`.
- `RevH2Checks` (`source/RevH2Checks.lean`) proves:
  - `equivalence_always`: `Nonempty (CollarSlabEquivalence C C.imageTriad)` holds for every core.
  - `middle_in_core`: `Q.middle ⊆ C.canonical.carrier` holds for every `PresentationExportR5 Q`.
  - `provenance_nonvacuous`: if the B cores are all one fixed compact nonempty set, then `¬ chunkMorseProvenanceTarget B`.
  - The models: `triadModel` is `H⁴ × H¹`, and `nativeModel`, the model of `W U`, is `ℝ⁴ × H¹`.
- I also checked the author's 20 receipts. All have exit 0, and the latest receipt of each module matches the current source. No source
  contains `sorry`.

## Findings

### Q1. Inhabitation of the export — PASS_WITH_SCOPE

**Q1-a. I found no impossible field (ARGUED).** I went through `PresentationExportR5` (T:200–213) against the legacy `RelTriad`,
`Relative23` and `Blueprint` (`codex-4/…/lead_section10_skeleton/source/Section10Geometry.lean:99–181`). Here is how an honest chunk can
satisfy each field:

- **Core.** Take the chunk with its junction opened into a thin side and its ridges rounded. The ridges are along `Fr W_n ∩ V'` and the
  junctions along `V ∩ Fr W_{n(+1)}`. The core is a manifold with corners modelled on `H⁴ × H¹`, sitting in `W U`, which is modelled on
  `ℝ⁴ × H¹` (COMPILED models).
- **`SmoothRealizationR5` (T:191).** Restricting the identity of `W U` to the core is a smooth immersion at every point, corners included.
  A rounded face can leave `∂W` smoothly, as a flat-to-infinite-order graph does.
- **`push`.** `push` is a topological isotopy that sweeps the chamfer wedge. It need not be smooth. Its time-one map is a homeomorphism
  onto the cornered chunk.
- **`push_fixed`.** The handle cells are interior, or lie on the upper face away from the side. The chamfer is supported near the side, so
  `push_fixed` (T:115) costs nothing.
- **`Relative23.smooth`** is the legacy `SmoothFourPiece`. It asks only for some charts on `middle` that make the inclusion `ContMDiff`.
  It does not ask for an immersion. So the creased characteristic middle face can satisfy it. This is weak, but it is not false.
- **`B_boundary_zero`** follows from `incidence_eq` together with Spec 3 (F:3615–3619).
- **`side_chart_eq`** holds when the producer transports the triad's product coordinates.

The only refutations are the ones the author stated on purpose: `literalIdentity_false_*` (L:108–122) and
`chunkExportTarget5_false_of_meet` (L:243).

**Q1-b. "Disjoint faces" is harmless as the legacy contract now stands (ARGUED).**
- `faces_disjoint` (L:86) is a constraint on how the faces are *labelled*, not on the carrier. The producer can take `Z.carrier` to be
  Freedman's cornered chunk itself. Then `Z.lower` is `∂⁻` minus a thin strip at the junction, that strip is `Z.side ≃ edge × I`, and
  `Z.upper = ∂⁺`.
- The legacy `Blueprint` relates distinct triads only through carriers: `B_in` and `X_closed_carving`.
- Faces enter only through `Pi1Iso`. That is unchanged, because removing a boundary collar strip from `∂⁻` is a homotopy equivalence.
- Nothing in H3–H6 reads `Z.lower ∩ Z.upper`. H6 reads `z i` sides, and `z i` is not exported.

*Scope:* any future Spec 0 incidence statement must be written for the opened faces. Examples are `∂⁺B_i ⊆ ∂⁻X_i` and the slab–chunk
contacts. The side strips of `B_i` and `X_i` are chosen independently, and nothing makes them match.

**Q1-c. The collar/slab equivalence does not by itself tie the core to Freedman's chunk (COMPILED `equivalence_always`; ARGUED
consequence).**
- Every core is equivalent to its own image triad. So a producer may choose `raw.B i := C.imageTriad`, with `push` stationary.
- The legacy `Blueprint` leaves `z i` free, apart from `B_in` and `X_closed_carving`.
- So "chunk identity up to collar/slab" means "the legacy chunk is whatever the producer chose, up to collar". This answers review S1 as it
  was stated. It is not a statement that the chunk is `W_n \ W_{n+k} ∪ slabs`.
- The only ties to Freedman's chunks are `classToTailTarget5` and `ChunkTailProvenance`. `SPEC.md` §3, row "Chunk identity", should say so.
  This is MINOR and concerns documentation only.

**Q1-d. The legacy middle level is the core's middle level, not the chunk's (COMPILED `middle_in_core`; MINOR).**
- `middle_eq` (T:206) uses `final`, not the time-one map. So `Q.middle` lies in `range final`.
- Its boundary, where it meets the triad side, sits on the image of the side under `final`. That image is inside `Z`, at collar distance
  from `Z.side`. So the legacy middle level is not a full cross-section of `Z`.
- No current consumer needs that. But H6 product arguments and any Spec 0 statement about levels will.
- The fix is free, because `push_fixed` covers every marked tube:

  ```
  middle_eq : Q.middle = (fun x => equivalence.push (1,x)) '' (threeLayer.inclusion '' middleFaces.upper)
  ```

  The marks and the incidence do not change.

### Q2. `classToTailTarget5` — PASS

- **Faithful.** Spec 3 asks that "the handle basis of C₃ … represent a basis for H₃(W_i, ∂⁻W_i; Z)" (F:3620–3621). The construction puts
  B inside `Y⁺ = Y ∪ two slabs` "toward and away from ∞" (F:3651–3653), with `∂⁻B = ∂⁻Y⁺` (F:3670–3671).
  - The slab away from ∞ lies outside `W_n`. So B is not inside the tail, and the literal R4 map of pairs into `(tail, ∂⁻tail)` does not
    exist for Freedman's B.
  - The target instead asks for an enlarged pair `(T, D)` with `H₃(tail, ∂⁻tail) → H₃(T, D)` bijective, and equality of the two images
    (T:285–303). That is exactly "represents the basis" once the canonical identification is made.
  - It is relative to the lower face only, which is right.
  - `tailLower` (T:275) is the same subset as in `Blueprint.homology_basis`.
- **Weaker.** `classToTailTarget5_of_literal` (L:297) gives R4 ⇒ R5. That is COMPILED by the author, and I re-read the proof: `T = tail`,
  with `integralRelativeHomologyMap_id_of_mapsTo`. The converse fails exactly when the core leaves the tail, which is Freedman's case
  (ARGUED). So the R5 form is strictly weaker, and that is what is needed.
- **Not vacuous.**
  - Bijectivity on `H₃` forces the target group to be free of rank `Q.three`, with the basis vectors nonzero.
  - If `T = W U`, then `D` must still make the inclusion an excision isomorphism. A core lying in `D` has zero image.
  - So the handle classes must really reach the tail (ARGUED).
- **Not in risk.** `c.val = Pi.single (d k) 1 ∈ ker incidence` holds because B's incidence is zero (Spec 3).

### Q3. `chunkMorseProvenanceTarget` — PASS_WITH_SCOPE

- **Same `R`, real sandwich.** `ChunkTailProvenance` (T:307–318) together with `level_sandwich` (L:271) puts every B and X core between
  `R.inputs.level (O.provenance.lo (low i))` and the matching `hi` level of the same `R.function`, through the same `O`. This is COMPILED
  by the author, and I re-read it.
- **Not vacuous.** COMPILED `provenance_nonvacuous`: a blueprint whose B cores never move fails the target. The content is `low_unbounded`,
  that is, local finiteness at infinity. As the author notes, the upper bound alone is automatic by compactness.
- **Not a disguised conclusion.** Part (a), `ChunkMorse` (T:157–177), is producer data: the triad's own `regular.height` is Morse, with
  critical points exactly at the characteristic centres, indices 2 and 3, at the right levels. This is leaf B4. It is not an H3–H6 output.
- **Freedman's handles are not R's.** Freedman says to "give (Y⁺, ∂⁻Y⁺) a 2- & 3-handle body structure" (F:3663) and does the same for
  Q⁺ (F:3712). These are fresh handles. Stating them as handles of `R` would be false, and the author correctly does not.
- **Scope 1, the index link is loose.** `low i` is not tied to `raw.tailIndex i`. Chunk `i` could, in principle, sit far from the tail
  whose `H₃` it represents. `classToTailTarget5` partly compensates for this. I recommend replacing `inTailTarget5` (§4) by
  `low i ≤ tailIndex i ≤ high i`, which is the honest version under the carved convention (ARGUED).
- **Scope 2, not enough for H3 on its own (ARGUED).**
  - H3 works in the middle level, with spheres and towers in `N i 0 = Q.middle`. Through `middle_eq`, `Q.middle` is the *characteristic*
    middle face, which is creased.
  - `ChunkMorse` controls a different set: the regular level `{height = cuts 1}`.
  - Nothing relates the two, beyond the weak `SmoothFourPiece`. The author records this in REPORT §5.5.
  - H3 also needs the incidence to be the intersection number in that level (F:3680–3682). That is an R5.1 supplier fact, and it is not
    stated here.
  - H3 consumers see the R5 data only through `D.blueprint := blueprintMeaning` (a Prop existential). That is adequate, because H3 targets
    are Props.

### Q4. Slab convention — recommendation

**Text (F:3586–3592, 3649–3653, 3686–3693, 3727–3731).**
- "A slab will simply mean a product M⁴ × [0,1] (or [0,2]) where M⁴ is some compact submanifold of ∂W. Whether stuck on or carved out,
  these slabs are just relative collars along the boundary and do not change the diffeomorphism type of W."
- The slabs of Diagram 10.7 are "glued on V and V'", "toward and away from ∞".
- The slabs away from ∞ are "(V_p \ V_{p'}) × Interval".
- `S³_i = (∂⁻B_i \ ∂⁺Z_{i−1}) × [0,1]`.

So `M` is always a region of `V` or `V'` between two improved frontiers. "Toward/away from ∞" says where `M` lies along the end. It does
not describe a direction normal to `∂W`.

**Recommendation: carved convention with push-off.**
1. Fix once, from H1 data, a collar `c : ∂W × [0,2] → W U` of `V` and of `V'`.
2. Every slab is `c(M × [a,b])`, with `M = V_p \ V_{p'}` (or its `V'` analogue) a compact smooth piece and `[a,b] ⊆ [0,2]`.
3. When Freedman sticks a slab onto a face of an already-built piece, such as `S³_i` on `∂⁻B_i`, realize it by carving it from the collar
   and pushing the adjacent piece off along the collar coordinate. The push is the identity outside the collar. It is the same kind of map
   that `CollarSlabEquivalence` already records.
4. Slabs of Diagrams 10.7 and 10.8 (inside `Y⁺` and `Q⁺`) become part of the B and X cores. They are **not** legacy `Blueprint.slabs`. The
   legacy `slabs` are only the slabs `S¹…S⁷` of Diagram 10.6 (Spec 1 and 5).

**Reasons.**
- (i) `W U` and the tails are fixed by `O : H1Output R` (D8). Reparametrizing `W U` would move `O.ends` and break the same-`R` chain
  (`h1_h2_chain`). Carving keeps everything inside the fixed `W U`.
- (ii) Freedman explicitly allows carving: "whether stuck on or carved out" (F:3589).
- (iii) It makes the two at-risk Props decidable:
  - `slabFacesTarget5` becomes plausible. It is restricted to the 10.6 slabs, and a pushed-off neighbour meets a slab only in the pushed
    face or side.
  - `inTailTarget5` becomes **false** in general. The away-from-∞ slab of `Y⁺` lies in `W_{n'} \ W_n`, so B leaves `W_n`.
    `inTailTarget5` should be retired or restated as `low i ≤ tailIndex i ≤ high i`.
- (iv) Collar coordinates are product lines, which Spec 1 requires (F:3611).

### Q5. REINDEX — PASS_WITH_SCOPE

- **Sound (COMPILED for Phases and Action; ARGUED for the rest).**
  - `RevH2Port` shows that, at `coreOfR3 B`, the ported `RawMiddleR3` is the original field for field, with round trips by `rfl`. The
    ported `AugmentedNonsingularTargetR3`, `Bdescending` and `Bascending` are definitionally the originals.
  - `diff` of `Section10ActionR3`/`Section10SkeletonR3` against their ports shows only the binder token, the namespace and the stated
    deletions.
  - The other ten ports compile (author receipts, current). The generator reproduces them byte for byte (author claim, not re-run).
  - The one-token edit is sound because `BlueprintCore` exposes the same field names with the same types as `BlueprintR3`.
- **The deletions are justified.**
  - `characteristic_trace_nonemptyR3` cannot hold for an arbitrary core: `core_trace_is_free` gives a sibling with empty traces. The
    replacements `characteristic_trace_nonemptyR5` and `_core` keep the content at R5 cores.
  - `export_boundary_eqR3` is about the retired `PresentationExportR3`. Its deletion is cleanup, not a necessity: `Section10CanonicalR3`
    stays in the import closure, because the ports use `selectedTailR3`. No consumer uses it.
- **Omission (MINOR).** REINDEX §2/§3 lists `Section10SkeletonAuditR3.lean` lines 60 and 68–69, but not **line 103**, which is
  `#print axioms Poincare4D.Section10SkeletonR3.characteristic_trace_nonemptyR3`. Line 103 will fail to elaborate after the deletion.
  `lead_section10_skeleton/dev/probe/RegressionGuardsR3.lean:37` also uses the lemma (that file is a probe, not a source).

## Required changes

| ID | Severity | Change |
|---|---|---|
| R1 | MINOR | `REINDEX.md` §2/§3: add `Section10SkeletonAuditR3.lean:103`. Delete it, or re-point it to `H2R5.characteristic_trace_nonemptyR5`. Mention `RegressionGuardsR3.lean:37`. |
| R2 | MINOR | `middle_eq` (T:206): state it at the time-one map `push (1,·)`, so that `Q.middle` meets `Z.side`. Marks and incidence are unchanged, by `push_fixed`. If the frozen file stays as it is, record Q1-d in `SPEC.md` §5. |
| R3 | MINOR (docs) | `SPEC.md` §3 "Chunk identity": state that `CollarSlabEquivalence` is always inhabitable at `C.imageTriad` (Q1-c). The ties to Freedman's chunk are only `classToTailTarget5` and `ChunkTailProvenance`. |
| R4 | DECISION | Adopt the carved-with-push-off slab convention (§4). Restrict legacy `slabs` to the Diagram 10.6 slabs. Retire `inTailTarget5`, or restate it as `low i ≤ tailIndex i ≤ high i`. |
| R5 | SCOPE (for H3) | Add an open Prop to the DAG, outside `H2TargetR5`, relating the characteristic `middleUpper` to the regular level `{height = cuts 1}` rel the marks, and the incidence to intersection numbers there. H3 needs it; neither this export nor R5.1 states it. |
