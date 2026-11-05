# Same colevel relative H₂: corrected exact next contract

SOURCE SPECIFICATION ONLY. No Lean source was written, no compiler/model/network/Git operation was run, and no new theorem or independent compiler acceptance is claimed. Exclusive outputs are this report and SPEC.json. Root task f9ef94f2c83e5109aca921f1eab52b2047abfd7d. Every current primary-source/first-object hash and preserved receipt limitation is in SPEC.json.

## Concrete contract defect, confined to the proposed completeness claim

The proposed interior-only index set is too small for the **current** pair `(upperCarrier F A, transportedLowerCut F A a)` in the general current `StageWitness` interface. This is not a defect in Root's proved selected-interior read/native-zero equivalence: that consumer never assumed a complete basis.

Actual `CommonEndCutContract.lean:24–27` defines a bottom/top cell as `StandardHandle k (4-k) × unitInterval`. Actual `AllStrataCells.lean:48–52` defines its attaching face ONLY by `‖negative‖=1`, and `cellMap_lower_iff:82` proves this for the entire physical half-cell. The time-zero physical-end face is not part of the lower attachment. Therefore a same-value boundary index-two cell has pair `(D²×D²×I, S¹×D²×I)`, which retracts as a pair to `(D²,S¹)` and contributes an additional ℤ. It is not killed merely because its image touches the physical boundary. Neither `StageFacts` nor `ReadGeometry` excludes such cells. `refinedJointFamily` changes chart control, not g's critical values.

Minimal exact formal diagnostic leaf (not executed here): let `H=StandardHandle 2 2 × unitInterval` and `A_H={q:H | ‖q.1.1.val‖=1}`. The section is `s(q)=((q,0),0)`, retraction `r(q)=q.1.1`, and the physical pair homotopy is

`D(t,((x,y),τ))=((x,(1-t)•y),(1-t)τ)`.

It fixes the source core and preserves A_H at every time because x is unchanged. Thus the actual induced pair map of s on integral H₂ is bijective. With the genuine disk-boundary generator it is nonzero. This is a source-grounded mathematical diagnosis and a narrow future formal target, **not** an already Lean-constructed counterexample JointFamily.

Consequences: `InteriorTwo` empty does not imply current full-pair H₂=0 if a boundary index-two cell exists. `AllTwo` empty should imply H₂=0 only after actual finite excision plus all off-degree cell vanishing. No nonempty-index assumption should enter either proof.

## What is already actually supplied

* `TwoCoreRelativeReadTarget.lean:26–57` and `TwoCoreRelativeReadCore.lean`: the actual SAME original one-core pair read is bijective. This computes one disk-pair composite, not the entire carrier's relative group or a simultaneous basis.
* `SelectedCellCollapseTarget.lean:42–58` / `SelectedAdjunctionRead.lean:63–105`: the actual read discards the entire lower and every unselected cell. Its selected whole closed-cell formula is `closedDiskRead` of the negative disk coordinate. Other-index/half-cells are present in that discarded set.
* `CellularReadNormalizationTarget.lean:51–101`, `ActualMarkedSourceCore:28–89`, `ActualSameCoreRead:88–116`, `ActualCrossCellRead:20–97`: actual core maps land in the SAME upper, their entire boundary lands in the true transported lower, same-core composition is bijective, and different selected interior-two cores read zero. This is a split family, with completeness still missing. The physical rescaled cell is not identified with the old literal closedHandle carrier; only its normalized source read is compared.
* `CommonDeepPairTarget.lean:26–71` and `literalTransportEquiv` in `CellularReadNormalizationTarget:38–49`: literal lower and transported lower have genuine identity-ambient comparisons through the SAME deep cut. They are not setwise equal, and the old `actualLowerTransport` is only a homeomorphism of lower subspaces, not an ambient lower-preserving homeomorphism.
* `AllStrataAdjunction.lean:38–87`: the actual sigma cell map is injective; lower/face/cellCopy and the true finite physical-union homeomorphism are available. `ActualRelativeAllCellAttachment.lean:28–64` transports this SAME adjunction to the literal full upper, keeping all cells, ends and deep control. This is the exact geometric supplier for R1 below.

## Proposed definitions and THREE bounded raw obligations

The following are exact proposed dependent interfaces, to be formally elaborated/frozen later. Every helper is defined by the specified physical map; no successful basis/excision/primitive map is an outer input. No new Lean file or compiler claim is attached to these snippets. Full ordinary P/U/g/F context is specified in SPEC.json.

```lean
def cellDegree (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) : Index F c → ℕ
 | .inl p => F.interior.k p.val
 | .inr (.inl p) => F.bottom.k p.val
 | .inr (.inr p) => F.top.k p.val
abbrev AllTwo (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) := {j : Index F c // cellDegree F c j=2}
abbrev InteriorTwo (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) := {p : InteriorAt (g:=g) (u:=u) (v:=v) c // F.interior.k p.val=2}
def cellFace (j : Index F c) : Set (cellSpace F c j) := {q | onFace F c j q}
-- Construct, do not take as a success input:
cellIntoAdjunction (T : CutFamily F c ε) (j : Index F c) : C(cellSpace F c j,T.adjunction)
-- value q = T.cellCopy ⟨j,q⟩, continuous_adjunctionCell/continuous_sigmaMk.
cellIntoAdjunction_maps (T : CutFamily F c ε) (j : Index F c) :
 MapsTo (cellIntoAdjunction T j) (cellFace F c j) (range T.lowerCopy)
-- For q on face, use f=⟨⟨j,q⟩,hq⟩ and actual adjunction_coherence.
colevelCellSum (T : CutFamily F c ε) :
 (∀j : Index F c, integralRelativeHomology 2 (cellFace F c j)) →ₗ[ℤ]
   integralRelativeHomology 2 (range T.lowerCopy)
-- letI := indexFintype F c; its value is exactly
-- ∑j, integralRelativeHomologyMap 2 (cellIntoAdjunction T j) (cellIntoAdjunction_maps T j) (x j).
-- allCellCore2 j hj : C(ClosedCell 2,cellSpace F c j) is the canonical equality-cast source:
-- interior (q,0), bottom/top ((q,0),0); no chart/radius replacement.
-- allCellCore2_maps proves MapsTo ... sourceBoundary (cellFace F c j).

```

R1 is the first actual missing completeness producer. Its domain is the finite product of the TRUE local cell-pair H₂ groups, **all three strata**, and its map is the sum of the actual cell inclusion maps:

```lean
def colevelCellSumTarget : Prop :=
 ∀ (T : CutFamily F c ε) (_hg : Continuous g),
   Function.Bijective (colevelCellSum T)

```

A short source-correct construction DAG for R1 is:

1. Form `U_L` from all lower points and, in each source cell, `‖negative‖>1/2`. It is an actual open subset of the quotient, because its preimage is open in the lower summand and in every entire cell summand. Saturation at the complete attaching face must be checked.
2. Produce a continuous deformation `U_L→range lowerCopy` fixing EVERY old lower point. On a cell, move negative x radially to `x/‖x‖`; positive coordinates and inward time are unchanged. On the overlap norm=1 it is stationary, so quotient/product homotopy coherence must be proved rather than assumed.
3. The complements of the other cells and lower give pairwise disjoint genuine open cell interiors `U_j`. `U_L ∪ ⋃j U_j` covers the SAME adjunction. The current selected-two open chart is a reusable model; a general-index/half-cell version is still required.
4. Use `integralRelativeHomologyMap_bijective_of_absolute_and_subspace` to compare the SAME ambient pair `(adj,lower)` to `(adj,U_L)`. Then use genuine `integralRelativeOpenExcisionIso` on `U_L` and the open union of cell interiors.
5. Prove finite disjoint-open relative component splitting and identify it with the exact inclusion sum `colevelCellSum`; no abstract isomorphism may replace that equality. Singular simplices are connected, so each lands in one component; the existing `integralSingularChainRepr`/Finsupp chain basis gives a concrete route. This finite source coherence and collar/excision leaf are not supplied by the current full-upper homeomorphism alone.

`OpenExcision.lean:18–50` is an actual proved integral excision theorem, but explicitly requires TWO OPEN subsets covering X. Current `range lowerCopy` is closed; feeding it directly as an open excision premise is invalid. `RelativeMayerVietoris:798` glues classes with disjoint closed supports in complement pairs; it does not already provide this actual attachment collar and full-cell sum identity. No directly usable simultaneous-attachment homology theorem was found in the bounded Attachment/Homology sources inspected. This is a missing library/application lemma, not an open mathematical problem.

R2 evaluates every model cell pair and fixes the actual standard disk/source normalization:

```lean
def colevelLocalTwoModelsTarget : Prop :=
 (∃ μ : integralRelativeHomology 2 sourceBoundary,
    Function.Bijective (fun n : ℤ => n • μ) ∧ closedDiskRelativeRead μ=targetGenerator) ∧
 (∀j : Index F c,
   (cellDegree F c j≠2 → Subsingleton (integralRelativeHomology 2 (cellFace F c j))) ∧
   ∀hj : cellDegree F c j=2,
     Function.Bijective (integralRelativeHomologyMap 2
       (allCellCore2 F c j hj) (allCellCore2_maps F c j hj)))
-- closedDiskRelativeRead is the genuine pair-map of continuous closedDiskRead,
-- not a map chosen by its output. targetGenerator is fixed by the exact existing
-- targetSphereHomeomorph and integralCanonicalSphereClass (formula in report).

```

`targetGenerator` is explicitly

```lean
integralAbsoluteToRelative 2 targetPoint
  (integralSingularHomologyMap 2
    (⟨targetSphereHomeomorph.symm,
      targetSphereHomeomorph.symm.continuous⟩ :
      C(CoreSphere, OnePoint OpenCore)) integralCanonicalSphereClass)
```

The target absolute-to-relative map is bijective by the actual singleton contractibility. `closedDiskRelativeRead` must be defined by the actual continuous `closedDiskRead`, with the literal boundary→infinity proof, before proving its normalization. Existing source/target localizers and their proved bijectivity are available; only a function-level normalized bridge is needed, not another original physical read/IFT/tube proof.

Local model DAG: contract the positive disk; for half-cells contract inward time to 0 while preserving the negative boundary. This yields `(D^k,S^(k-1))`. Compare its boundary pair to the punctured Euclidean pair using the same radial-localization method. `integralEuclideanLocalZero_subsingleton` supplies dimensions k≥2 off degree 2; `integralLocalHomology_subsingleton_of_finrank_lt` handles k=0,1 in degree 2. For k=2 use the true local top group and the fixed normalized disk-map calibration. Thus k=0/1 and same-value k=3/4/5 are handled, with no index-all-two or distinct-values assumption. The half2 pair above is a literal special case, not a vanishing exception.

R3 is the terminal actual all-three-strata basis and interior coordinate reading on the SAME F/A/a/C:

```lean
def colevelTwoBasisTarget : Prop :=
 ∀ (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
   (C : ReadGeometry F A a),
 ∃ μ : integralRelativeHomology 2 sourceBoundary,
   Function.Bijective (fun n : ℤ => n • μ) ∧ closedDiskRelativeRead μ=targetGenerator ∧
 ∃ E : (AllTwo F c →₀ ℤ) ≃ₗ[ℤ]
     integralRelativeHomology 2 (transportedLowerCut F A a),
   (∀j : AllTwo F c,
      E (Finsupp.single j 1)=integralRelativeHomologyMap 2
        (allUpperCore2 F A a j) (allUpperCore2_maps F A a j) μ) ∧
   ∀ (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
     (h₂ : F.interior.k p.val=2) (x : AllTwo F c →₀ ℤ),
     integralRelativeHomologyMap 2
       (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
       (actualReadMapsTo F A a C p h₂) (E x)=
         x ⟨.inl p,h₂⟩ • targetGenerator
-- allUpperCore2 is literally a after cellCopy after allCellCore2;
-- at an interior j it is actualMarkedSourceCore.map, preserving all parameters.
-- E's forward map must be Finsupp.linearCombination ℤ of those exact core classes.

```

`allUpperCore2` is `a ∘ cellCopy ∘ allCellCore2`, with the complete original parameterization. For an interior index it agrees with `actualMarkedSourceCore.map`. The forward E map is exactly `Finsupp.linearCombination ℤ κ`, not an abstract chosen basis. R1/R2 supply completeness, then actual `integralRelativeHomologyHomeomorphIso` for a supplies transport. Existing same/cross read compositions plus the genuine closed-cell read formula give the dual interior coordinate. There are also boundary coordinates in E; interior reads kill them because they discard every unselected stratum. Linear-coordinate duality is not yet an identified singular relative cohomology basis or a Thom orientation theorem.

## If an INTERIOR-only basis is required: explicit new pair, not a silent substitution

Define, in SAME upper X,

```lean
physicalEnds := {y : upperCarrier F A |
  y.val ∈ range (bottom (U:Set P)) ∨ y.val ∈ range (top (U:Set P))}
endRelativeBase := transportedLowerCut F A a ∪ physicalEnds
```

There is a true natural map `j₂=integralRelativeHomologyMap 2 (ContinuousMap.id X)` induced by `L⊆L∪physicalEnds`. It is NOT assumed bijective. The half-cell attaching subset becomes `negative-boundary ∪ time-zero-face`; contraction of its time coordinate to zero kills the entire half-cell relative contribution. Interior cells remain disjoint from both physical ends by actual original chart separation.

Required compatibility: use the FULL `StageFacts` end-trace field (not ReadGeometry alone) plus `AllStrataEndTrace` time-zero iff laws to identify the preimage of the added physical-end subset in every source cell. Prove the actual interior selected read sends all these ends to infinity; then its induced relative map factors through j₂ and the read square commutes by `integralRelativeHomologyMap_comp`. Core boundary maps still land in L and hence in the new base. One can then rerun the same finite excision proof with augmented half-cell faces to obtain an interior-only basis of this DIFFERENT pair. Original triple/flow maps must preserve the added ends and their absolute-to-relative projections must be explicitly compared. Old common-deep isomorphisms do not identify this new group with the old one: j₂ kills the extra boundary classes. Alternatively, internally prove actual absence of boundary degree-two cells in the original application; current StageFacts does not supply that absence. Neither route may be externalized as an unproved success input.

## Actual original-three boundary → real matrix column

`ThreeCoreConnectingTarget:33–65` and retained `nativeThreeWorkingReadProperty:57–117` use the genuine transported lower `L₃`, true original K/hK, and `coreFundamentalClass`:

`z₃ = integralRelativeConnecting 2 L₃ (integralRelativeHomologyMap 3 K hK coreFundamentalClass)`.

For the actual adjacent stages let α=c₂+b₂/4, β=c₃−δ₃. The existing `Hlower₃.symm` maps L₃ to the LITERAL cut `{g≤β}`. The SAME-B `Sret.retract : SublevelSpace g β→SublevelSpace g α` then gives a literal continuous map `J : L₃→upperCarrier F A₂`. Its physical value is `Sret.retract(Hlower₃.symm x)`, not an identification of transported and literal lowers. A genuine full C₂ column is

`E₂.symm (integralAbsoluteToRelative 2 L₂ (integralSingularHomologyMap 2 J z₃))`.

Existing full same-B/read squares and absolute-to-relative naturality identify each INTERIOR row reading with the already proved selected native read class. The latter is now Root's classzero iff genuine nativecountzero dictionary, **not a proof of either zero**. Boundary rows/columns require their own analogous actual half-core dictionaries if the unchanged full pair is retained. Connecting maps at one colevel are not a global cellular differential until successive stages and the actual triple maps are made coherent. Acyclicity does not imply every entry zero; basis changes/handle slides and true unit/identity blocks are separate geometric/algebraic work.

## Uniform witness/sign boundary for a full matrix

Current `originalAdjacentStageClassReadTarget` places `∀p₂/p₃` BEFORE `∃W₂/W₃/B/R₂`. Pairwise existential witnesses cannot simply be called one matrix. Source inspection makes a genuine strengthening plausible, but it must be formally supplied:

* `OriginalAdjacentStageReadCore:39–55` proves `exists_stage_witness` independently of either selected point. Choose W₂/W₃ once from c₂/c₃/η before quantifying over points.
* In `RefinedAdjacentCountBandCore:104–109`, the actual Rband and B are produced from the interval α/β and the real adjacent-values exclusion. Their choice can be moved outside point quantifiers after proving α<β from actual A.small/cut_eq bounds; selected σ₂/σ₃ inequalities can then be proved for every point without rechoosing B.
* From SAME W₂, `stage_witness_chosen_read:63–70` yields `∀p₂∃R₂`; choose one row family `R₂(p₂)` once, independent of p₃. Better, establish the ChosenStageRead fields for the existing canonical actualUpperSelectedRead if using it. Produce one SAME-B strong retraction independent of rows; readβ(p₂) is then literally R₂(p₂) after that SAME retraction. The current read-extension existential interface also needs this coherent strengthening; it cannot be obtained by commuting arbitrary ∀/∃.
* A suitable strengthened conclusion has `∃W₂ W₃ Rband B Sret, ∃rowReads, ∀p₂ h₂, ChosenStageRead(...rowReads p₂ h₂) ∧ ∀p₃ h₃, nativeThreeWorkingReadProperty(...same witnesses...)`. Empty row/column families remain allowed, so never obtain stages/B by selecting a first row/column.
* Fix the actual ambient orientation before all pairs. Pairwise coefficients equal up to an arbitrary ± unit do NOT establish a single common matrix. Actual row/column orientation factors (and component factors if applicable), not arbitrary pair-dependent units, must be supplied. SAME fixed μ above provides one algebraic source normalization; it is not prescribed Whitney framing.

None of these uniform-stage/sign gaps retroactively weakens the existing pairwise Root zero equivalence, nor the fixed-F/A/a basis task. They are explicit next full-matrix interfaces.

## Provenance boundary and release

The relevant `docs/PROOF_DAG.md:119–120` confirms actual all-strata finite attachments, not a relative C₂ basis. Its older historical narratives do not supply the new completeness theorem. SPEC.json pins that document too. The current accepted source/core/target receipts are reused as evidence; no old provider is rebuilt. Older all-strata/common-end receipts lack historical object digests/driver hashes/immutable environment fields, listed individually. Installed integral library primary sources and inherited first objects are separately hashed, without claiming historical source-object equality or fresh library auditing.

Recommended first actual proof scope: **R1 actual_colevel_cell_pair_excision**, with the lower collar and exact inclusion-sum coherence frozen first. R2 can be a disjoint local-model author task; R3 is their actual fixed-stage consumer. Keep global role coefficient work with its current author. Algebraic normalization/handle slides, signed reserved-point and residual physical-point provenance, group-ring/working-level information, prescribed Whitney-frame zero, embedded Whitney/DET, infinite Casson shrinking, actual cancellation/same-W product and the original theorem remain outside this specification. No mathematical-open/impossibility claim is made.

Writer released; only REPORT.md/SPEC.json were created in this scope.
