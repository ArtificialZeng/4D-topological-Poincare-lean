# REVIEW_R2 — LEAD-CL-REVIEW-H3, re-review of revision 2 (reviewer: Claude Opus 5.5, 2026-11-13)

**Reviewed.** `lead_h3_design` revision 2 (`31331258f`):
- `SPEC_R2.md`, `REPORT.md`;
- `source/H3TargetR2.lean` (sha256 `00bddfb0…`; matches receipt `H3TargetR2-002`), `H3AssemblyR2.lean`, `H3SanityR2.lean`.

The R2 imports were probed first: run 010, exit 0.

**Labels.** COMPILED means proved in `source/RevH3CheckR2.lean` (official `build/RevH3CheckR2-001.json`, exit 0 on the first attempt, no
`sorry`, axioms `propext, Classical.choice, Quot.sound`). ARGUED means not machine-checked.

**File abbreviations.** `TR2` = `H3TargetR2.lean`, `AR2` = `H3AssemblyR2.lean`, `P/…` = `lead_h2_export_r5/source/…`.

## Verdicts

| # | Question | Verdict |
|---|---|---|
| 1 | R1–R8 resolved? Sign-flip and tower-on-sheet tricks retried | **MAJOR (narrower than round 1)**. R2, R6 and R8 are resolved. R3 and R4 are resolved on the H3 side, with gaps. R1 and R5 are only nominal: the flow is free. R7 is partial. Both tricks are rejected (COMPILED). |
| 2 | R7 parity question | **The author's reading is right.** I retract my round-1 Q3 item 3. The frozen `exchangedChainTarget` must be re-frozen: **MAJOR** |
| 3 | Towers off the sheets plus a shadow annulus: consistent with `WhitneyAttachment`? | **PASS_WITH_SCOPE** |
| 4 | Owner edits complete and consistent? | **MAJOR**: two contradictions and one missing export |
| **Overall** | | **MAJOR**. `h3_assemblyR2` and the R2 statements are a large improvement and may stay accepted for assembly. **F-FLOW, the re-freeze of `exchangedChainTarget` and the decisions of Q4 must come before `PackageR2` feeds H4/H5 or B1 is commissioned.** |

## Q1 — R1–R8

| Item | Status | Evidence |
|---|---|---|
| R2 signs | **RESOLVED** | See "R2 detail" below. |
| R3 disjointness | **MOSTLY**: towers, shadows and X towers are clean; residual gaps (R3′ below) | `towerOnSheet_rejected` (COMPILED) |
| R1 provenance | **NOMINAL** (F-FLOW) | `PackageR2.prov` stores `G0middle ∧ G0pass` (TR2:466) and `G0*` mention no nonsingularity: good. But see F-FLOW. |
| R4 K⁻ copies | **DONE on the H3 side** | `MinusThreads`, `XFlow.threadMinus`, `minusRequest`, `minus_attachment`, `minus_pushed`. Owner side: Q4. |
| R5 even `i` | **NOMINAL** (F-FLOW) | `evenConvention_zeroFlow` (COMPILED) |
| R6 | **RESOLVED** | `casson_support` (TR2:172), `slab_injective`, `m8_subset_m2`. Disjointness of `N¹` from `M²` is unstated; minor. |
| R7 | **PARTIAL** | Q2 |
| R8 citations | **RESOLVED** | I checked a1 F:3766–3767, d2 F:3875–3883 and e F:3898–3899 against the text. |

**R2 detail.**
- **Sign-flip trick: rejected.** Re-signing one hit by `-1` breaks `Agrees` for the same orientation data (`signFlip_rejected`, COMPILED).
- **What other orientation data can do (ARGUED).** I checked `IntersectionAmbient`, `ImmersedSurface`, `OrientedCharts`
  (`positive_transition`) and `intersectionSign`. The sign at each crossing is its homological local intersection number, given the
  orientations that the charts induce. The orientation data can therefore change only:
  - one connected sheet: a `D` sphere, or a main section, which is required to be preconnected;
  - one connected component of the regular set around the sheets.

  Every such change multiplies whole rows or columns by `-1`. Nonsingularity and "opposite signs" survive. `honest_block` pins every
  nonzero row and honest column, so the remaining freedom is harmless. The existence of a convention matching `honest_block` (leaf A0')
  correctly stays with H2.

**R3′ (required, ARGUED).** The following conditions are not stated, and they do not follow from the fields as frozen:
- the K⁺ copies `T.Bthread i j` are pairwise disjoint; so are the K⁻ copies `MinusThreads.thread i j`;
- the copies are disjoint from the HONEST ascending spheres of `X_i`. `honest_disjoint` (TR2:261) covers only the pushes of `K`;
- the pushed collars (`PushedCollar.collar`, the open Whitney collar in `M¹`) are disjoint from the D's, the X towers and the X shadows.

The simplest repair: put the shadow annuli into `plusCore`/`minusCore`, so that `on_main` and `X_off_A` cover them, and add the pairwise
disjointness. All of this would follow from a genuine gradient-like flow (F-FLOW).

**F-FLOW (MAJOR).** `H3aCertificateR2.flow : LocalMorseFlow R` is free certificate data (TR2:293). A `LocalMorseFlow` has an arbitrary
`field` and no relation between `field` and `height` (probe run 014).
- **COMPILED.** The stationary flow `zeroFlow` (zero field, identity map, `domain = univ`) is a `LocalMorseFlow`.
  `evenConvention_zeroFlow` shows it satisfies `EvenConvention` as soon as the faces of every `B_i`, `X_i` are disjoint.
- **Consequence (ARGUED).** `KFlow`/`XFlow` say only that `K` and the copies are images along SOME flow, with a time that depends on the
  point (`AlongFlow.time : C(X,ℝ)`). Freedman's "pushing via the associated gradient-like Morse flow … without meeting any singularity"
  (F:3822–3825) is what fixes the classes of the K components in `M¹`.
- **What breaks.** With a free flow the oriented matrix is not an invariant of the blueprint. Two targets quantify over EVERY phase with
  `G0middle` and so become unprovable, and probably false:
  - `H3bTargetR2` (TR2:473–474);
  - `ExchangedChain.Identified` (TR2:438–441).
- **Required.** `a.flow` must be THE flow that H2 exports: gradient-like for the chunk Morse functions, with zeros exactly at the critical
  points of `Bhandles`/`Xhandles`. `EvenConvention` must be stated on that flow. Alternatively, `G0middle` must contain a `GradientLike`
  predicate tying `field` to `height` and to the handles.

## Q2 — the R7 parity question

**Decision (ARGUED from the text): the author's reading is correct, and my round-1 Q3 item 3 was wrong.**

- **Chunk directions alternate.** F:3633–3639: for `n` odd, `∂⁻Y` lies on the `V′` side; for `n` even, `V` and `V′` are exchanged, and
  "the height function should be thought of as inverted in the case n even". F:3766–3767 extend this convention to `B_i` and `X_i`.
  The chunk handle structures alternate relative to ONE flow. This is what `dir` and `EvenConvention` encode. The author's sanity
  lemma `push_directions_agree` is consistent with it: K⁺_i and K⁻_{i+1} both reach `M¹_i` with the same sign of flow time.
- **The exchanged handles are 2-handles in chunk `i`'s direction.** F:3864–3866: "the 2-handles correspond to {·_{i+1}'s} turned
  upside-down". F:3889–3891: the `B_{i+1}` handles are "3-handles with respect to the inverted handle structure". F:3898: "upside
  down 3-handles in `B_{i+1}`". So in the direction of chunk `i`, the triad 3-handles of `B_{i+1}` are ordinary 2-handles. Their belt
  spheres, flowed into `M¹_i` past the other handles of `B_{i+1}` ("surgery on {a}", F:3821–3823), are the `K⁻_{i+1}` components.
- **So every column is a cellular incidence.** `D_k · A` is, in every column (honest, K⁺_i and K⁻_{i+1}), an ordinary cellular incidence
  `[X_i 3-cell : 2-cell]` of `W`'s handle complex in chunk `i`'s direction. That direction is Φ's for odd `i` and −Φ's for even `i`,
  so for even `i` the block is the transpose/dual of the Φ-direction complex. The six-dimensional manifold `Z̄_i` is not needed for the
  identification; only the flow-and-surgery lemma is.
- **Caveat.** All of this holds only for the genuine Morse flow (F-FLOW).

**What `exchangedChainTarget` must require.** As frozen (TR2:426–491), `plus`/`minus` are FREE blocks. `Identified ∧ Excision` then
says only "every `G0` phase has the same oriented matrix, and it is bijective". That is the conclusion again, and with F-FLOW it is
probably false. Re-freeze it as follows:
1. **A frozen cellular object.** A cellular chain complex of `(W,V)` in Φ-direction indices: cells are all handles of all `B_i`, `X_i`,
   with triad indices translated by `dir`. It is built from H2's exports plus the missing cross-chunk incidence (Diagram 10.6, already
   reported missing by H6). Its X blocks must agree with `Xhandles.boundary`, transposed for even `i`, under the orientation
   convention of A0′.
2. **Derived blocks.** `plus i` and `minus i` are DEFINED as blocks of that complex: `X_i` 3-cells against `B_i` 2-cells and against
   `B_{i+1}` triad 3-cells (2-cells in chunk `i`'s direction); transposed for even `i`. They are not fields.
3. **`Identified` as a lemma.** Per phase: intersection numbers are preserved by the genuine flow and by surgery along the
   non-meeting sheets. This needs F-FLOW fixed. It should be stated for the phase of the package, or for every `G0` phase once the flow
   is the H2 flow.
4. **`Excision` derived.** Siebenmann's excision (F:3866–3868) is proved at chain level from frozen hypotheses: acyclicity of `C(W,V)`
   plus the chunk-face homology facts (Spec #3, F:3633–3635: `H₃(W_n,∂W_n)` free and the only nonzero group; `homology_basis`,
   `classToTailTargetR21`). Global acyclicity alone does not give block acyclicity (ARGUED).

With that, B1 shrinks to: the cellular object (H2 plus Diagram 10.6), one flow lemma, and one algebraic excision lemma. That is much
smaller than a six-dimensional supplier, as the author suspected.

## Q3 — towers disjoint from the sheets, joined by a shadow annulus. PASS_WITH_SCOPE.

**Consistent with the bridge (ARGUED, from probe run 013):**
- `TowerIn.e` is a CLOSED embedding of the model `Stage Q 5`.
- `rootOpenIn` lands on the attaching region `sphere(outerRadius) × ball(normalRadius)`, which lies on the model's boundary. So a
  shadow can leave the tower at `s = 0` and stay off it for `s > 0` (`shadow_off_towers` is satisfiable).
- This is exactly the geometry of the bridge's `WhitneyAttachment`: root on the tower, loop on the sheets, shadow in between. The
  Whitney disk is `shadow ∪ first-stage core`. It is embedded with interior off the sheets by `shadow_injective`, `shadow_off_*` and
  `towers_off_sheets`.

**Scope.**
- **Leaf "collar shrink".** A Theorem 10.1 supplier that delivers Whitney towers whose first stage ends ON the sheets must be converted
  by removing a collar of the first-stage disk. This is a standard step (ARGUED), but it is a leaf and needs a statement.
- **Framing.** The comparison of the Whitney framing along the shadow (O-d2) is still open; the annulus carries it.
- **Duplicate attachments.** Battachment and minus_attachment put two shadows on the same sheet pair (see Q4a).

## Q4 — owner edits. MAJOR.

**(a) Two returned handles on one Whitney pair.**
- COMPILED (`two_returns_same_tower`): for a tower `j` of `B_{i+1}`, the K⁺ request (`J.BtargetFrame (i+1) j`) and the K⁻ request
  (`minusRequest i j`) return to the SAME tower in `N¹_{i+1}`. This is Freedman's F:3878–3881 too: both copies are slid back into
  `N¹_{i+1}`.
- The proposed H5 edit asks `Bcoordinate_action` to hold on BOTH returned charts. That prescribes two independent Whitney formulas for one
  Whitney pair. Both handles bound the same root circle, so their charts overlap. After either move the pair is gone. ARGUED: this is
  unsatisfiable in general.
- **A decision is needed before H4/H5 are edited.** ONE Whitney move per tower in `N¹`, with its effect on the other track defined as
  flow transport, not as a second formula. Freedman's ℓ is "an isotopy of descending 3-manifolds" (F:3886), which suggests the K⁻
  handle performs the move. The K⁺ track's role for the K⁺_{i+1} columns of `M¹_{i+1}` must be stated separately. Its consistency with
  a different K⁺ handle is not addressed by Freedman's text (ARGUED gap).
- `BsupportR2` itself (TR2:403–409) is fine as a support bound. `bsupportR2_of_port` is re-checked (COMPILED).

**(b) Casson in `Bmove`.**
- `BsupportR2` includes `casson.support`, so `Bmove` = Whitney motion ∘ Casson isotopy.
- But `Bcoordinate_action` (P/H2R5PortAction.lean:48–50) prescribes `Bmove` at ALL times on the returned charts, which are positioned
  relative to the POST-Casson sheets, and `casson_support` may meet them.
- The H5 edit must also say one of two things: either `Bmove` is the concatenation (Casson first, then Whitney) with the coordinate
  action stated on the Whitney part only, or the Casson support is disjoint from all returned tubes.

**(c) `EvenConvention` cannot be H2's while the flow is H3's data.** The author assigns `EvenConvention` to H2. But it is a statement
about `a.flow`, which H3a chooses freely (F-FLOW). Required H2 edit: export the global gradient-like flow of `W` (compatible with
`chunkMorseProvenanceTargetR21` on `W`, not on the canonical triad), with `EvenConvention` on it. Required H3 edit: `a.flow =` that flow.

**(d) The rest is complete and consistent.**
- Bridge K⁻ slots: H3 already carries them in `MinusThreads`/`minusRequest`, so the bridge only needs a K⁻ family in
  `RequestFamilyR3`/`H4TargetR3`.
- H4 returning `MinusReturned` (TR2:393–396).
- Oriented signs in H2's `MiddleLevelRegular` (for A0′).
- H6 needs no edit: `movedAscending` already moves the K⁻ columns by `Bmove (i+1)` (P/H2R5PortOneChunk.lean:146–151).

## Required changes

- **RR1 (F-FLOW).** Tie `a.flow` to an H2-exported gradient-like flow, or add `GradientLike` to `G0middle`. Restate `EvenConvention` on
  it (Q4c).
- **RR2 (Q2).** Re-freeze `exchangedChainTarget` with:
  - blocks derived from a frozen cellular complex of `(W,V)` in flow-direction indices, transposed for even `i`;
  - `Identified` as a flow lemma;
  - `Excision` derived from acyclicity plus the chunk-face homology hypotheses.
- **RR3 (R3′).** Add disjointness for the copies (pairwise, and off the honest A's) and for the pushed collars (off the D's, the X
  towers and the X shadows), or put the shadows into the K cores.
- **RR4 (Q4a, Q4b).** Decide the single Whitney move per tower and the transport to the other track. Fix the time parametrisation of
  the Casson part. Only then edit H4/H5.
- **RR5 (Q3).** Add a leaf "collar shrink" for the tower supplier.

## Evidence

- **Official build.** `source/RevH3CheckR2.lean` (`build/RevH3CheckR2-001`, exit 0). It contains `signFlip_rejected`,
  `towerOnSheet_rejected`, `zeroFlow`, `evenConvention_zeroFlow`, `two_returns_same_tower`, and the consumer examples (including the
  `BsupportR2` check).
- **Probes (not evidence).** Runs 010–023: R2 imports; `#print` of `IntersectionAmbient`, `ImmersedSurface`, `TransverseAt`,
  `intersectionSign`, `OrientedCharts`, `TowerIn`, `rootOpenIn`, `OpenAttachingRegion` and `LocalMorseFlow`; axioms.
- **Round 1.** `REVIEW.md` and `source/RevH3Check.lean` are unchanged. Its Q3 item 3 is retracted by Q2 above.
