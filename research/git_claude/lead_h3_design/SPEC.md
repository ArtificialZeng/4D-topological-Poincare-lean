# SPEC — §10 H3 (LEAD-CL-H3-DESIGN)

> Revision 2 (R8): all `F:` line numbers in this file were re-checked against the current text file with `grep -n` and corrected. The revision-1 text is kept in `dev/`. Revision 2 statements are in `SPEC_R2.md`.

The original theorem is INCOMPLETE. This is a design: definitions, frozen statements, a proof DAG. Nothing geometric is proved.

Sources. `F:n` = line `n` of `freedman1982.txt` (pp. 447–451). Lean objects are the R5.1/R2.1 ports:
`H2R5.BlueprintR21` (H2 revision 2.1, supersedes `BlueprintR5`), `H2R5PortBridge.*` (request bridge re-indexed to `BlueprintCore`),
`H2R5Port.*` (skeleton R3 re-indexed), `H2R5PortH6.*` (H6). Labels: **STATED** = a field of `H3Target.lean`; **OPEN** = not statable with
existing objects, listed in `PROOF_DAG.md`; **FINDING** = defect or disguised conclusion in an existing record.

## 0. Reading of Freedman, in order

| Step | Lines | Content |
|---|---|---|
| a1 | F:3766–3767 | Handle structures of `B_i`, `X_i` are upside-down for even `i`. |
| a2 | F:3768–3773 | Middle level `N` of `B`; `B ∪ (1/7)S¹ ∪ (1/7)S²` has middle level `N^{1/7} ⊇ N`. Integral intersections of `{d}`, `{a}` vanish in `N`; over `Z[π₁]` in `N^{1/7}`. |
| a3 | F:3774–3777, 3783–3814 | Lemma 10.2 gives spherical duals; Lemma 10.1 gives Casson moves in `N^{1/7}` making `{d} ∪ {a}` π₁-negligible. |
| a4 | F:3777–3781 | Six more mini-slabs give `N¹`; Theorem 10.1 gives disjoint π₁-negligible Whitney towers `{T}` pairing all `d ∩ a`. |
| a5 | F:3821–3825 | `K = {d} ∪ {a} ∪ spines`, `K⁺ = K` surgered on `{d}` (pushed to `∂⁺B`), `K⁻ = K` surgered on `{a}` (pushed to `∂⁻B`); `K⁺_i ∪ K⁻_{i+1}` pushed to `M¹_i`, the middle level of `X_i` with one slab of index `i` and one of index `i+1` (superscripts illegible). |
| a6 | F:3826–3840 | In `M¹`: honest ascending spheres of `X_i`, disjoint from the components of `K⁺_i ∪ K⁻_{i+1}`; total collection `{A}`, π₁-negligible; `{D}` the descending spheres of `X_i`; components have main sections. |
| b | F:3841–3842, 3854–3873 | The pairing `{A} × {D}` in `M¹` is nonsingular over `Z`: cross with `I`, bend, apply the sixth improvement in dimension 6; `Z̄_i` is a `Z`-homology h-cobordism with 2- and 3-handles; its `C₃ → C₂` is the pairing, through natural bijections `{D̄} ↔ {D}`, `{Ā} ↔ {A}`. |
| c | F:3843 | Change `{D}` by handle passes so that the pairing is `δ`. |
| d1 | F:3846–3853 | In `M^{8/14}` the pairing is `δ` over `Z[π₁]`; in `M²` insert Whitney towers `T'` on all excess intersections; `{D} ∪ {A} ∪ {T'}` is π₁-negligible in `M²`. |
| d2 | F:3875–3883 | Thread a topological 2-handle through every tower: the `T ⊂ K⁺_i`, `T ⊂ K⁻_{i+1}` as they sit in `M¹_i`, and the `T'` in `M²_i`. Slide the handles back along gradient lines: `T'` is not moved, a `T ⊂ K⁺_i` goes to `N¹_i`, a `T ⊂ K⁻_{i+1}` to `N¹_{i+1}`. |

## 1. H3a — the B tower system and the augmented D/A system

**Skeleton says.** `RawMiddle` (bridge) / `RawMiddleR3`: eight nested smooth levels `N i 0..7` with `N i 0 = Bhandles.middle`, π₁-death at
each step; `M1 ⊆ M8`, `remaining 0..6` from `M8` to `M2`; `K : KFamilyR2` (two bare subsets per index, finite component types, main
sections); `Xsystem` (push maps of `K.plus i`, `K.minus (i+1)` into `M1 i`); `unverifiedCoefficients` (finite hits on main sections with
free `±1` labels); `Bconstructed` (a tower family in `N i 7`); `BthreadLevel`, `Bthread` (a second copy of each tower).

**Missing, now STATED** (`H3.BSystem`, `H3.KSystem`, `H3.XCertificate`, `H3.SlabLevels`, bundled in `H3.H3aCertificate`):
- Sheets after the Casson moves (a3): an ambient isotopy `casson` preserving `N i 1`, sheets `d = casson₁ ∘ (raw d)`, `a = raw a`, both inside
  `N i 1`. Design choice: only `d` moves (a finger of `d` is pushed through `a`); this keeps `a` equal to the raw spheres that H5 reads.
- Sheet intersections as preimage pairs, finite, signed `±1`, each a standard transverse point of `N i 7`; signed count zero is NOT a
  field (it follows from coverage; ARGUED, not proved here).
- Tower coverage (a4): every tower of `Bconstructed i` carries a `SheetPair` (two intersections of the same `d_k`, `a_j`, opposite signs,
  clean embedded arcs); `(tower, end) ↦ intersection` is a bijection onto ALL intersections. π₁-negligibility of sheets ∪ towers in `N i 7`.
- `K` provenance (a5): bijections `components(K⁺_i) ≃ two-handles of B_i`, `components(K⁻_i) ≃ three-handles of B_i`; the push maps are
  embeddings with pairwise disjoint images, disjoint from the honest ascending spheres; the pushed copy of every B tower lies in the image
  of `pushPlus` (`BthreadLevel i = M1 i`).
- Augmented system (a6): every hit is a standard transverse point of `M1 i`; the honest block of the coefficient map is the canonical
  incidence of `X_i` (`intersectionMap v (inl j) = Xhandles.boundary v j`); `⋃ A` and `⋃ D` are π₁-negligible in `M1 i`.
- Mini-slabs (a2, a4), NECESSARY ONLY (`SlabLevels`): `N i 7 ⊆ B_i ∪` two slabs of index `i`; `M1 i ⊆ X_i ∪` one slab of index `i` `∪` one
  of index `i+1`; `M2 i ⊆` the same `∪` one more slab of each index; `N i 7 ∩ B_i` and `M1 i ∩ X_i` are the legacy middle levels. The slab
  superscripts are not legible in the source text (probable reading `S¹,S²` / `S⁴_i,S³_{i+1}` / `S⁵_i,S⁵_{i+1}`), so the slab indices are
  DATA of the certificate; only the chunk index of each slab is committed.

**OPEN (not statable now).**
- O-a1. Lemma 10.2: classes `T_d, T_a ∈ H₂(N; Z)` dual to `{d}`, `{a}`. Needs `H₂` of a level and an intersection form. No object exists.
- O-a2. "Intersections zero over `Z[π₁]` in `N^{1/7}`". `Thm51Rows34.R2.groupRingPairing` is the right notion, but it needs
  `ImmersedSurface` data on the sheets, which no H2 export supplies.
- O-a3. `K⁺` is *the surgery of `K` on `{d}`* and the push is *the gradient flow*. Only consequences are stated (component bijections,
  embeddings, tower copies). The flow needs `chunkMorseProvenanceTargetR21` data in the slabs, which H2 does not give.
- O-a4. The levels `N i j`, `M1`, `M8`, `M2` are *the* middle levels of the unions with mini-slabs. Only containments are stated. The
  fractional slabs `(j/7)S` are not objects of the blueprint (`raw.slabs` has whole slabs only).
- O-a5. Orientation meaning of all signs (as in `MiddleLevelRegular`). The intended definition is `Thm51Rows34.R2.intersectionSign`.

**FINDINGS.**
- **F1 (Casson moves vs. H5).** `RawMiddleR3.Bdescending` is the RAW descending sphere, and `WhitneyActionR3` asks both
  `offB` (the moved raw sphere misses `a`) and `Bsupport` (the motion is supported in the returned tubes). The towers pair the
  post-Casson sheets. So `Bmove` must be (Whitney motion) ∘ (Casson isotopy), and the Casson isotopy is not supported in the tubes.
  `Bsupport ∧ offB` is satisfiable only if no Casson move is needed. H5 must either enlarge `Bsupport` by `casson.support` or state `offB`
  on `BSystem.d`. H3 exports `casson` so that either repair is possible.
- **F2 (two pushed copies).** Every B tower lies in `K⁺_i` (pushed to `M¹_i`) and in `K⁻_i` (pushed to `M¹_{i-1}`); F:3875–3881 threads
  both. `RawMiddle` has one `BthreadLevel i` and one `Bthread i j`. H3 certifies the `K⁺` copy only (`BthreadLevel i = M1 i`). The `K⁻`
  copy has no slot; H4/H5 owners must decide whether one handle per tower suffices.
- **F3 (upside-down).** a1 has no counterpart. `K.plus`/`K.minus` are not located relative to `B_i.upper`/`B_i.lower`. Not stated.

## 2. H3b — integral augmented nonsingularity

**Skeleton says.** `AugmentedNonsingularTargetR3 T := ∀ i, (unverifiedCoefficients i).Nonsingular` (bijectivity of the coefficient map
`Z^D → Z^A`). `ExchangedBoundaryIdentificationTargetR3`/`R21`: the map equals, after re-indexing, the boundary of a presentation
`PresentationExportR21 Qc` of an exchanged chunk.

**STATED.** `H3.AugmentedNonsingular T`; `H3.ExchangedComplex q` (finite free `C₃ → C₂`, bijective, re-indexed onto the coefficient map);
`H3.exchangedComplexTarget`; the honest-block identification (in H3a).

**FINDINGS.**
- **F4 (the exchanged presentation is five-dimensional).** `ExchangedBoundaryIdentificationTargetR21` quantifies over a SMOOTH
  presentation of an exchanged chunk inside `W U` (dimension 5). Freedman has a smooth exchanged chunk only in `W × I` (dimension 6,
  F:3855–3862); in dimension 5 the exchange is the topological conclusion of the whole section (F:3889–3893). As an input to H3b the R21
  target asks for more than the paper proves at this point. It must not be used as the H3b leaf.
- **F5 (conclusion in disguise).** With `boundary` a free field, "there is a bijective complex identified with the coefficient map" is
  EQUIVALENT to nonsingularity: `H3.exchangedComplex_iff` (proved). The record has content only when `boundary` is the cellular boundary
  of an actual object. No such object exists: the triad contract R5.1 is five-dimensional (`Corner5`), and `z_i = B_i ∪ X_i` has no export.
- **OPEN O-b1.** A six-dimensional triad contract (or a chain-level substitute: the cellular complex of the decomposition of
  `(W, V)` with its handle filtration, and Siebenmann's excision argument on it). This is the largest undetermined leaf of H3.
- **Count identity** (consequence, proved as `H3.count_identity`): nonsingularity and the K bijections force
  `three(X_i) = two(X_i) + two(B_i) + three(B_{i+1})`, the handle count of `Z̄_i` (F:3863–3866).

## 3. H3c — actual handle passes

**Skeleton says.** `PassNormalization T`: `basis` (a `Z`-linear automorphism), `matching : D ≃ A`, `delta` (coefficient map ∘ basis =
matching), `descending : D → C(S², M2 i)`, `embedded`. `PostPassConfiguration N`: finite sheet intersections of the passed `D` with the
augmented `A` as preimage pairs, signs, `on_main`, one `standard` positive intersection per matched pair, `coefficient_comparison`.

**FINDINGS.**
- **F6 (the algebra is free; the geometry is untied).** `basis`, `matching`, `delta` exist iff the coefficient map is bijective:
  `H3.passNormalForm_iff` (proved). So these three fields are H3b restated. Nothing ties `descending` to `basis`: any embedded spheres
  qualify. The only tie is `PostPassConfiguration.coefficient_comparison`, with unverified signs.
- **False variant** (rejected, `H3.not_passNormalForm_two`): a pass normal form for every integer matrix. H3c needs H3b.

**STATED** (`H3.HandlePassCertificate N C`): for every `i` a second handle presentation `passed i : Relative23 (X i)` of the SAME triad
with an R2.1 export (`PresentationExportR21`), the same middle level and ascending spheres, descending spheres equal to `N.descending`
(pointwise in `W U`), and canonical incidence `= Xhandles.boundary ∘ basis`; every post-pass sheet intersection is a standard transverse
point of `M2 i`. "Actual passes" is rendered as: the passed spheres are the attaching spheres of an actual exported handle structure of
the same chunk whose incidence is the changed basis.

**OPEN.** O-c1: the passes as a finite sequence of slides (an isotopy class statement). The export of the result is stated instead.
O-c2: after passes the descending 3-manifolds of `X_i` change; H6 reads only the passed spheres (`movedDescending`), so nothing else is exported.

## 4. H3d — post-pass X towers and framed requests

**Skeleton says.** `PostPassTowers N C`: tower family `XT i` in `M2 i`; a `WhitneyPair` per tower; a bijection (tower, end) ≃ excess
intersections; source and target frames with the same tower; a `WhitneyAttachment` (root loop, Whitney loop, shadow annulus) for the
target frame. `RequestFamily N C X`: B source/target frames, `Bmorse`, `Xmorse`.

**STATED** (`H3.H3dCertificate`): `X.sourceFrame = X.targetFrame` and equal Morse heights for X requests (d2: "the `T'` are not moved");
π₁-negligibility of `{D} ∪ {A} ∪ {T'}` in `M2 i` (d1); for every B tower an attachment of `J.BtargetFrame` to its `SheetPair` (the B-side
analogue of `WhitneyAttachment`, which the bridge has for X only).

**OPEN.** O-d1: the pairing is `δ` over `Z[π₁]` in `M^{8/14}` (needs O-a2). The record keeps `firstDeath : Pi1Zero (M1) (M8)` only.
O-d2: the Whitney-framing comparison of the collar frame with the sheet normals (already flagged in the bridge).
O-d3: `RelativeMorseData.flow` is the flow of the modified B/X Morse function (already flagged in the bridge).

## 5. Interfaces

- Input: `B : BlueprintR21 O` for `O : H1.H1Output R`; hypotheses `H3.Hypotheses B` = `classToTailTargetR21 ∧ chunkMorseProvenanceTargetR21 ∧
  middleLevelRegularTarget ∧ slabConventionR21`. No other class of input.
- Output: `H3.Package B` = `(T, N, C, X, J)` of the bridge types over `B.core`, with the four certificates and nonsingularity.
- Sub-targets: `H3aTarget … H3dTarget B G` for a slot `G : Provenance B.core`; `h3_assembly` (any `G`) and `h3TargetAt_iff` (some `G`).
- Consumers (all proved in `H3Assembly.lean`, as `Package.*`): `postPassTowerTarget N`, `requestFamilyTarget X`, `requestBridgeTarget J`, the skeleton
  `H3TargetR3` and `HandlePassTargetR3` for `T.withPostPass X` and `N.toLegacy X`, and the H6 port type
  `WhitneyActionR3 (N.toLegacy X) H M` on which `oneChunkExchangeTarget` is stated.
