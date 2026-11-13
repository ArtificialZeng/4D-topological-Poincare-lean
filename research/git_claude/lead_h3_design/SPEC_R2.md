# SPEC_R2 — §10 H3, revision 2: answer to review R1–R8 (LEAD-CL-H3-DESIGN)

The original theorem is INCOMPLETE. Design only. Revision 1 (`SPEC.md`, `source/H3Target.lean`) is kept; its Lean file is unchanged.
Revision 2 statements are in `source/H3TargetR2.lean` (`TR2`), lemmas in `source/H3AssemblyR2.lean` (`AR2`), sanity in `H3SanityR2.lean`.
`F:n` = line `n` of the current `freedman1982.txt`, checked with `grep -n`. Labels: **STATED** (a field or definition of `TR2`),
**PROVED** (a theorem of `AR2`/sanity, official build), **ARGUED** (not machine-checked), **OPEN**.

## 0. Corrected citations (R8)

| Step | Lines | Content |
|---|---|---|
| a1 | F:3766–3767 | Handle structures of `B_i`, `X_i` upside-down for even `i`. |
| a2 | F:3768–3773 | Middle level `N`; `N^{1/7}`; integral / group-ring intersections of `{d}`, `{a}` vanish. |
| a3 | F:3774–3777; Lemma 10.2 F:3783–3814 | Casson moves in `N^{1/7}`. |
| a4 | F:3777–3781 | `N¹`; Theorem 10.1 towers pairing all `d ∩ a`. |
| a5 | F:3821–3825 | `K`, `K⁺`, `K⁻`, pushes to `M¹_i`. |
| a6 | F:3826–3840 | `{A}`, `{D}` in `M¹`; main sections; general form of a component (F:3834–3840). |
| b | F:3841–3842, 3854–3873 | Nonsingularity; `W × I`; exchange F:3861–3866; excision F:3866–3868; correspondences F:3871–3873. |
| c | F:3843 | Handle passes. |
| d1 | F:3846–3853 | `M^{8/14}`, `M²`, towers `T'`, negligibility. |
| d2 | F:3875–3883 | Threading; slide back F:3878–3880; `T'` not moved F:3880; `T ⊂ K⁻_{i+1}` slid to `N¹_{i+1}` F:3881. |
| e | F:3884–3899 | Whitney tricks; exchange F:3889–3893; "these A's … are also moved" F:3898–3899. |

`SPEC.md` and `PROOF_DAG.md` were corrected in place (old text in `dev/`). The docstrings of the frozen `H3Target.lean` keep the old
numbers (about 5 too low); the file may not be edited.

## 1. R2 — signs tied to orientations

- **STATED.** `OrientedSheets M d a`: immersion data `ImmersedSurface M (d k)`, `ImmersedSurface M (a j)` in one `IntersectionAmbient`
  of the level, regular everywhere, every intersection `TransverseAt`. It has NO sign field. `OrientedSheets.sign` is
  `Thm51Rows34.R2.intersectionSign`; `OrientedSheets.signed` feeds the revision-1 `SheetPair`/`TowerCoverage`. `BSystemR2` uses it.
- **STATED.** `AugmentedOrientation F h`: one oriented ambient of `M²_i`, immersion data of every `D_k` and every `A_α` (regular on the
  main section, which is connected). `AugmentedOrientation.Agrees o q`: every recorded sign of the bridge's `SignedIntersectionsR2` is
  the oriented local intersection number. `G0pass`: the same for `PostPassConfiguration.sign` and the passed spheres
  (`HandlePassCertificateR2.passedD`, same ambient).
- **PROVED.** `AugmentedOrientation.agrees_unique` (signs are determined by the orientation data), `flip_rejected`, `resign_rejected`
  (the review's `sigResign` with one `-1` at a hit does not agree), `PackageR2.flip_rejected`, `Sanity.sign_flip_rejected_standard`.
- **PROVED, partial answer to "agrees with `honest_block`".** `honest_block_iff_entry`: the field `honest_block` is exactly "the signed
  count of `D_k ∩ A_j` is `Xhandles.boundary (single k) j`". Under `G0middle` the count is oriented. So `honest_block` is the one
  constraint that pins the orientation convention to `reindexedIncidenceR5`.
- **OPEN / limits.**
  - The orientation data are DATA of the certificate. They are not derived from an orientation of `W`, the Morse coorientation of the
    level and the export's cores (review sketch `Orientation Bc`). So the rejection is "for fixed orientation data".
  - ARGUED, not proved: other orientation data can only flip a whole connected sheet or a whole component of the ambient, which
    multiplies rows/columns by `-1` and keeps nonsingularity and "opposite signs". Proving it needs continuity of the determinant sign.
  - That an orientation convention satisfying `honest_block` EXISTS is not proved. It cannot be: H2's `MiddleLevelRegular.sign` is itself
    a free label. This is an H2-side leaf (A0').

## 2. R3 — disjointness

- **STATED** in `BSystemR2`: `towers_off_sheets` (no tower point on any `d` or `a`).
- **STATED** `CleanAttachment` (extends revision-1 `SheetAttachment`): shadow annulus injective for `t < 1`, off all sheets for `s < 1`,
  off all towers of the family for `s > 0`. Used for the B attachments and the `K⁻` attachments; `Bshadows_disjoint`,
  `minus_shadows_disjoint`.
- **STATED** in `XCertificateR2`: `copies_disjoint` (`K⁻` copies vs `K⁺` copies), `plus_off_D`, `minus_off_D` (copies vs the D's).
- **STATED** in `H3dCertificateR2`, on the bridge's unchanged `PostPassTowers`: `X_off_D`, `X_off_A` (every A carrier, so the K spines),
  `X_off_plus`, `X_off_minus`, `Xshadow_injective`, `Xshadow_off_sheets`, `Xshadow_off_towers`, `Xshadows_disjoint`, `Xshadow_off_copies`.
- **PROVED** rejections: `BSystemR2.tower_not_on_sheet`, `Sanity.tower_on_sheet_rejected`, `Sanity.shadow_on_sheet_rejected`.
- **Limit.** The bridge's `PostPassTowers`/`WhitneyAttachment` are not revised (not mine). The conditions sit beside them.
- **Assumption to check (ARGUED).** I read the tower image as disjoint from the sheets, joined to the Whitney loop by the shadow
  annulus. This follows the bridge's `WhitneyAttachment` (root circle on the tower, loop on the sheets).

## 3. R1 — the frozen provenance

- **STATED.** `G0middle T a` (a Prop, no slot) := `EvenConvention` ∧ `∀ i, KIsSurgery` ∧ `∀ i, Nonempty KFlow` ∧ `∀ i, Nonempty XFlow` ∧
  `∀ i, orient.Agrees`. `G0pass a N C c`. `PackageR2.prov : G0middle T a ∧ G0pass a N C c`. `H3TargetR2 := ∀ O B, Hypotheses B →
  Nonempty (PackageR2 B)`. The sub-targets `H3aTargetR2 … H3dTargetR2` have no slot parameter.
- **Where `K` comes from.**
  - `KSourceR2`: the surgered complexes `plusCore`, `minusCore` in `N¹_i`, homeomorphic to the bare `K.plus i`, `K.minus i`.
  - `KIsSurgery`: `plusCore ⊆ N¹_i`, off every `d`, contains every `a_j` outside the `d`-tubes, meets every tower; the component through
    `a_j` has label `j` (`plusIndex` is no longer a bare bijection); the main section of a component is its `a_j` part. Dually for minus.
  - `KFlow`: `K.plus i`/`K.minus i` are the flow images of the cores (`AlongFlow`: continuous time, segment in the flow domain),
    upward/downward in the own direction of `B_i`.
  - `XFlow`: `pushPlus`, `pushMinus` are the flow; `Bthread i j` is the flow image of tower `j` of `B_i` POINTWISE in the same
    parametrisation (review M3: not the push of another tower); likewise the `K⁻` copy.
- **Dropped.** Revision-1 `KSystem.thread_in_plus` (the four-dimensional tower copy inside the two-complex `K⁺`) was wrong in kind.
- **Constraint respected** (audit separation pins): `G0middle`, `G0pass` do not mention nonsingularity, pass normalizations or X towers.
- **Limits.** `KIsSurgery` is NECESSARY ONLY: the tubes along the `d`-arcs and the tower spines are not described (there is no spine
  object for `Stage Q 5` that I know of). There is one global flow `a.flow`; that it is the gradient-like flow of the chunk Morse
  functions of `chunkMorseProvenanceTargetR21` is not stated (`ChunkMorse` lives on the canonical triad, not on `W`).

## 4. R4 — the `K⁻` copies (D3 withdrawn)

- **STATED.** `MinusThreads.thread i j : TowerIn (M1 i) ((Bconstructed (i+1)).tree j) 5`; `XFlow.threadMinus` (it is the push of tower `j`
  of `B_{i+1}`); `copies_disjoint`, `X_off_minus`, `Xshadow_off_copies`.
- **STATED** in `H3dCertificateR2`: `minusRequest i j : ThreadingRequestR3 R (M1 i) (N (i+1) 7) tree`, `minus_source`, `minus_target`,
  `minus_flow`; `minus_attachment` (clean attachment of its target frame to the sheet pair of tower `j`); `minus_pushed`, `plus_pushed`
  (`PushedCollar`: the open collar of the attachment flows onto a collar ending on the root circle of the copy — the copy is attached
  to the pushed Whitney circle).
- **Coordination with H5.** `MinusReturned` (returned charts of the `K⁻` requests) and `BsupportR2`: `Bmove (i+1)` is supported in the
  `K⁺` tubes of chunk `i+1`, the `K⁻` tubes that reach `M¹_i`, and `casson.support`. PROVED `bsupportR2_of_port`: the port's
  `Bsupport` implies it, so adopting it only weakens H5's obligation. `WhitneyActionR3.delta` needs no change (it already moves the
  `K⁻_{i+1}` columns by `Bmove (i+1)`).
- **Not done (owners: bridge, H4, H5).** `RawMiddle`/`RequestFamily` have no `K⁻` slot; `H4TargetR3` does not return the `K⁻` charts;
  `WhitneyActionR3.Bsupport` and `Bcoordinate_action` are unchanged. H3 exports everything those revisions need.

## 5. R5 — even `i`

- **STATED.** `dir i = +1` for odd `i`, `-1` for even `i`. `EvenConvention Bc Φ` (in `G0middle`): a flow line from the lower to the upper
  face of `B_i` or `X_i` has time of sign `dir i`. All push directions are stated with `dir` (`KFlow`, `XFlow`).
- **PROVED.** `Sanity.dir_succ`, `Sanity.push_directions_agree`: the upward push out of `B_i` and the downward push out of `B_{i+1}` run
  the same way, toward `M¹_i`.
- **Reading.** `Bhandles i`, `Xhandles i` are taken to be the structures of the triad's own lower→upper direction, which for even `i`
  runs against the flow. With that reading `plusIndex ≃ two-handles`, `minusIndex ≃ three-handles` is right for every `i` (ARGUED).
  I did not prove that the H2 export has this property; `EvenConvention` is a hypothesis that H3a must discharge, and it belongs in
  H2 (it mentions only the blueprint and the flow).

## 6. R6

- `BSystemR2.casson_support ⊆ B_i ∪` its two `N`-slabs. STATED.
- `SlabLevelsR2.slab : Fin 5 → Fin slabCount` injective. STATED. (`slab_ne` PROVED.) This commits `eSlab = eSlab'`.
- `M8`: PROVED `m8_subset_m2` and `SlabLevelsR2.M8_in` (with `firstIn`: `M¹ ⊆ M⁸ ⊆ M²` inside the same union). The fraction `1/7`
  is still not expressible.
- Not stated: disjointness of the levels `N¹_i` and `M²_{i'}`. I could not decide whether they can meet in the side of a chunk.

## 7. R7 — `exchangedChainTarget`

- **STATED.** `ExchangedChain Bc`: blocks `plus i : Z^{three X_i} → Z^{two B_i}`, `minus i : Z^{three X_i} → Z^{three B_{i+1}}`,
  depending on the blueprint only. `boundary i = (Xhandles.boundary, plus, minus)`.
  - Q3(1), Q3(3): `Identified`: for EVERY phase with `G0middle` the oriented intersection matrix equals `boundary i`, column by column
    through `aIndexEquiv` (the certified K bijections). The `K⁻_{i+1}` columns equal the `minus` block. The matrix is therefore an
    invariant of the blueprint.
  - Q3(2): `Excision`: every `boundary i` is bijective.
  - `exchangedChainTarget B := ∃ Γ, Γ.Identified ∧ Γ.Excision`. PROVED `h3b_of_exchangedChain`.
- **NOT MET: condition Q3(2) as a derivation.** `Excision` is the conclusion of Siebenmann's argument, not a derivation from frozen
  data on `(W,V)`. No cellular complex of `(W,V)` or of `z_i` exists in the environment, and `plus`, `minus` are not tied to one. If no
  phase with `G0middle` exists, the target is vacuous. This remains leaf B1.
- **Question for the lead (ARGUED, undecided).** F:3889–3890 and F:3898 call the handles of `B_{i+1}` "3-handles with respect to the
  inverted handle structure". Under `EvenConvention` they are 2-handles in the flow direction, and the `K⁻_{i+1}` columns would then be
  ordinary cellular incidences of the X_i 3-handles. The review (Q3, item 3) says they are not. If the parity reading is right, B1
  reduces to the cellular complex of `(W,V)` in flow-direction indices plus an algebraic excision lemma. I did not act on this.

## 8. Unchanged from revision 1

`HandlePassCertificate` (extended, not changed), the bridge types, `Hypotheses`, the algebraic lemmas, revision-1 sanity.

## 9. Leaves added or changed by revision 2 (others as in `PROOF_DAG.md`)

| Leaf | Statement | Size | Existing objects | Weaker prover |
|---|---|---|---|---|
| A0 (was the slot) | Immersion data and oriented ambients of all sheets (`OrientedSheets`, `AugmentedOrientation`), `Agrees`. | L | `R34IntersectionDefs`; `SmoothFourPiece.charts` | No. |
| A0' | An orientation convention with `honest_block`; needs oriented signs in H2's `MiddleLevelRegular`. | M (H2) | `honest_block_iff_entry` | After H2 fixes signs: yes. |
| A0'' | Signs are determined up to flipping a connected sheet. | M | `OrientedCharts.positive_transition` | Yes (analysis). |
| A6' | `KIsSurgery`, `KFlow`, `XFlow`: construct the cores and the flow pushes. | L | `ThreadingContract.LocalMorseFlow`, `SameTrackTube` | No. |
| A9 | `EvenConvention` from the blueprint. | M (H2) | `CollarSlabEquivalence`, `ChunkMorse` | No: needs Diagram 10.6 incidence. |
| A10 | Disjointness fields (R3). | with A4/D2 | Theorem 10.1 supplier | With the supplier. |
| B1 | `exchangedChainTarget`, including the missing derivation of `Excision`. | XL | none | No. |
| D7 | `K⁻` requests, attachments, pushed collars. | L | `ThreadingRequestR3`, `PushedCollar` | No. |
| H5' | Adopt `BsupportR2`; return `MinusReturned`. | S–M (owners) | `bsupportR2_of_port` | Yes. |
