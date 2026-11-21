import H3XC3Assemble
import H345LeavesR3

/-! T3 — H3a (A0–A8) and H3d (D1–D7) reduction to named leaves on ONE canonical witness
`T : RawMiddle C.blueprint.core` at the anchored realization `anchoredOriginalRealization seed`.
- H2 export leaves cited by exact name from `H345.R3` (`MiddleLeaf`, `SupportLeaf`, `OrbitsLeaf`,
  `IdentLeaf`, `ExportChecks`; `InitLeaf` and `PairsLeaf` are PROVED; `COMPARE` dropped in R3).
- Casson tower leaves cited by exact name from `lead_row34_contract_r3/LEAVES_R3.md` (no import):
  `lemma31MovesTarget`, `geometricDualNegligibleTarget`, `towerNeighbourhoodTarget`, `graftTarget`,
  `graftPi1Target`, `cleanCollarStrong`, `embeddedShadowStrong`, `collarCorrectionTarget`,
  `triangularStageTarget`, `addendumFiveTarget`, `addendumSevenTarget`.
- Downstream Theorem 5.1 (Row 10): `R10F.Corrected.Leaves`, `R10F.Corrected.row10Target_of_leaves`.
- D4 (`requestFamilyOfR5`) and D6 (`not_moved`, `same_height`) are PROVED.
- Main theorem: `h3Target_of_named_leaves` produces `PackageR3` with `p.T = T` and
  `H345.R2.CassonExtensionLeaf p` on ONE named canonical raw middle `T` (not `∃`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X.Reduction
open OriginalCountableMorseDecomposition Section10Skeleton
open H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H345 H3X.R5 H3X.Passes
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

/-! ## 1. Named H3a Leaves (A0–A8 + R5 seam) on ONE named `T : RawMiddle B.core` -/

/-- OPEN (A1 + R5 height constancy, F:3768–3778, 3825, 3846–3852). -/
structure H3aLevelsLeaf (B : BlueprintR21 O) (F : FlowExportR3 B) (T : RawMiddle B.core) where
  slabs : SlabLevelsR2 T
  N7_height : ℕ → ℝ
  M1_height : ℕ → ℝ
  M2_height : ℕ → ℝ
  N7_level : ∀ i (x : T.N i 7), F.flow.height x.val = N7_height i
  M1_level : ∀ i (x : T.M1 i), F.flow.height x.val = M1_height i
  M2_level : ∀ i (x : T.M2 i), F.flow.height x.val = M2_height i

/-- OPEN (A2 Lemma 10.2 + A3 Lemma 10.1 + A4 Theorem 10.1 / Rows 3–4 contract + A5 signs
+ T-shrink + R5 Casson N7 confinement, F:3771–3814). Waits for Rows 3–4 contract
(`lemma31MovesTarget`, `geometricDualNegligibleTarget`, `towerNeighbourhoodTarget`, `graftTarget`,
`graftPi1Target`, `cleanCollarStrong`, `triangularStageTarget`, `addendumFiveTarget`,
`addendumSevenTarget`). -/
structure H3aBSystemLeaf (B : BlueprintR21 O) (F : FlowExportR3 B) (T : RawMiddle B.core)
    (L : H3aLevelsLeaf B F T) where
  bsys : ∀ i, BSystemR2 T L.slabs i
  casson_N7_shell : ∀ i t, (bsys i).casson.map t '' (T.N i 7 \ T.N i 1) = T.N i 7 \ T.N i 1
  casson_N7_boundary : ∀ i t x,
    x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 7) \
        Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 1) →
    (bsys i).casson.map t x = x

/-- OPEN (A6 + A11, F:3821–3838): K surgery, flow pushes, minus threads, and disjointness. -/
structure H3aKSystemLeaf (B : BlueprintR21 O) (F : FlowExportR3 B) (T : RawMiddle B.core)
    (L : H3aLevelsLeaf B F T) (Bsys : H3aBSystemLeaf B F T L) where
  ksrc : ∀ i, KSourceR2 (Bsys.bsys i)
  minus : MinusThreads T
  xdisj : ∀ i, XDisjointR3 T minus i
  surgery : ∀ i, KIsSurgery (ksrc i)
  kflow : ∀ i, Nonempty (KFlow F.flow (ksrc i))
  xflow : ∀ i, Nonempty (XFlow F.flow T minus i)
  plusDirect : ∀ i, AlongFlow F.flow (fun x : (ksrc i).plusCore => x.val)
    (fun x => ((T.Xsystem i).pushPlus ((ksrc i).plusIso x)).val)
  minusDirect : ∀ i, AlongFlow F.flow (fun x : (ksrc (i+1)).minusCore => x.val)
    (fun x => ((T.Xsystem i).pushMinus ((ksrc (i+1)).minusIso x)).val)

/-- OPEN (A0 + A7 + A8, F:3826–3841): oriented augmented X system, honest block, negligibility. -/
structure H3aXSystemLeaf (B : BlueprintR21 O) (F : FlowExportR3 B) (T : RawMiddle B.core)
    (minus : MinusThreads T) where
  xsys : ∀ i, XCertificateR2 T minus i
  agrees : ∀ i, (xsys i).orient.Agrees (T.unverifiedCoefficients i)

/-- OPEN (A-R5-BFrames, F:3777–3781, 3875–3881): smooth B-tower frames, clean attachments,
pushed collars, minus requests, and `origD` collar avoidance. Waits for Rows 3–4 contract
(`cleanCollarStrong`, `embeddedShadowStrong`, `collarCorrectionTarget`) and feeds Row 10
(`R10F.Corrected.Leaves`). -/
structure H3aBTowerSeamLeaf (B : BlueprintR21 O) (F : FlowExportR3 B) (T : RawMiddle B.core)
    (a : H3aCertificateR3 T) where
  BsourceFrame : ∀ i j, ThreadingContract.ActualFramedTower R (T.BthreadLevel i) ((T.Bconstructed i).tree j)
  BtargetFrame : ∀ i j, ThreadingContract.ActualFramedTower R (T.N i 7) ((T.Bconstructed i).tree j)
  Bsource : ∀ i j, (BsourceFrame i j).framed.tower = T.Bthread i j
  Btarget : ∀ i j, (BtargetFrame i j).framed.tower = (T.Bconstructed i).tower j
  Bprotected : ∀ i (_j : Fin (T.Bconstructed i).count), Set (W U)
  Bradius : ∀ i (_j : Fin (T.Bconstructed i).count), ℝ
  Bradius_ok : ∀ i j, 0 < Bradius i j ∧ Bradius i j < GlobalSelfPlumbing.normalRadius
  Battachment : ∀ i j, CleanAttachment ((a.bsys i).cover.pair j) (BtargetFrame i j) (T.Bconstructed i)
  Bshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (Battachment i j).shadow) (range (Battachment i j').shadow)
  plus_pushed : ∀ i j, PushedCollar F.flow (Battachment i j).toSheetAttachment (T.Bthread i j)
  minusRequest : ∀ i (j : Fin (T.Bconstructed (i+1)).count),
    ThreadingRequestR3 R (T.M1 i) (T.N (i+1) 7) ((T.Bconstructed (i+1)).tree j)
  minus_source : ∀ i j, (minusRequest i j).sourceFrame.framed.tower = a.minus.thread i j
  minus_target : ∀ i j, (minusRequest i j).targetFrame.framed.tower = (T.Bconstructed (i+1)).tower j
  minus_attachment : ∀ i j, CleanAttachment ((a.bsys (i+1)).cover.pair j)
    (minusRequest i j).targetFrame (T.Bconstructed (i+1))
  minus_pushed : ∀ i j,
    PushedCollar F.flow (minus_attachment i j).toSheetAttachment (a.minus.thread i j)
  minus_shadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (minus_attachment i j).shadow) (range (minus_attachment i j').shadow)
  minus_flow : ∀ i j, (minusRequest i j).flow = F.flow
  origD_off_plus_collar : ∀ i j st k,
    ((plus_pushed i j).collar st).val ∉ Subtype.val '' range ((T.Xsystem i).descending k)
  origD_off_minus_collar : ∀ i j st k,
    ((minus_pushed i j).collar st).val ∉ Subtype.val '' range ((T.Xsystem i).descending k)

/-- Combined named H3a leaves on ONE fixed raw middle `T`. -/
structure H3aLeavesOn (B : BlueprintR21 O) (F : FlowExportR3 B) (T : RawMiddle B.core) where
  levels : H3aLevelsLeaf B F T
  bSystem : H3aBSystemLeaf B F T levels
  kSystem : H3aKSystemLeaf B F T levels bSystem
  xSystem : H3aXSystemLeaf B F T kSystem.minus
  bSeam : H3aBTowerSeamLeaf B F T
    ⟨levels.slabs, bSystem.bsys, kSystem.ksrc, kSystem.minus, xSystem.xsys, kSystem.xdisj⟩

/-- PROVED H3a assembly: named H3a leaves on `T` yield `CanonicalMiddleR5 B F` with `.T = T`. -/
def canonicalMiddle_of_h3a_leaves {B : BlueprintR21 O} {F : FlowExportR3 B}
    {T : RawMiddle B.core} (H : H3aLeavesOn B F T) : CanonicalMiddleR5 B F :=
  { T := T
    a := ⟨H.levels.slabs, H.bSystem.bsys, H.kSystem.ksrc, H.kSystem.minus,
          H.xSystem.xsys, H.kSystem.xdisj⟩
    prov := ⟨H.kSystem.surgery, H.kSystem.kflow, H.kSystem.xflow,
      fun i => ⟨⟨H.kSystem.plusDirect i, H.kSystem.minusDirect i⟩⟩, H.xSystem.agrees⟩
    N7_height := H.levels.N7_height, M1_height := H.levels.M1_height, M2_height := H.levels.M2_height
    N7_level := H.levels.N7_level, M1_level := H.levels.M1_level, M2_level := H.levels.M2_level
    BsourceFrame := H.bSeam.BsourceFrame, BtargetFrame := H.bSeam.BtargetFrame
    Bsource := H.bSeam.Bsource, Btarget := H.bSeam.Btarget
    Bprotected := H.bSeam.Bprotected, Bradius := H.bSeam.Bradius, Bradius_ok := H.bSeam.Bradius_ok
    Battachment := H.bSeam.Battachment, Bshadows_disjoint := H.bSeam.Bshadows_disjoint
    plus_pushed := H.bSeam.plus_pushed, minusRequest := H.bSeam.minusRequest
    minus_source := H.bSeam.minus_source, minus_target := H.bSeam.minus_target
    minus_attachment := H.bSeam.minus_attachment, minus_pushed := H.bSeam.minus_pushed
    minus_shadows_disjoint := H.bSeam.minus_shadows_disjoint, minus_flow := H.bSeam.minus_flow
    origD_off_plus_collar := H.bSeam.origD_off_plus_collar
    origD_off_minus_collar := H.bSeam.origD_off_minus_collar
    casson_N7_shell := H.bSystem.casson_N7_shell
    casson_N7_boundary := H.bSystem.casson_N7_boundary }

/-! ## 2. Named H3c & H3d Leaves (D6 PROVED: single `frame` ⇒ `not_moved` & `same_height`) -/

/-- Combined named C3 geometric residue leaves on `M` (C1, C2, C3-swap, C4 are PROVED). -/
structure H3cLeavesOn {B : BlueprintR21 O} {F : FlowExportR3 B} (M : CanonicalMiddleR5 B F) : Prop where
  lift : ∀ i, InitialTransverseLiftLeaf M i
  initNeg : ∀ i, InitialJointNegligibleLeaf M i
  signFlip : ∀ i, OneSignFlipStep M i
  slide : ∀ i, OneSlideStep M i

/-- OPEN (D1+D2+D3+D5+T-shrink, F:3846–3853, 3875–3876): post-pass X towers, ONE frame per tower
(D6 `not_moved` & `same_height` are PROVED by setting `sourceFrame := targetFrame := frame`),
and negligibility/disjointness. Waits for Rows 3–4 contract (same Theorem 10.1 supplier as A4). -/
structure H3dXTowerLeaf {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M) where
  XT : ∀ i, TowerFamily (M.T.M2 i)
  pair : ∀ i, Fin (XT i).count → WhitneyPair Ps.C i
  coverage : ∀ i, (Fin (XT i).count × Bool) ≃ {e : IntersectionEvent Ps.N i // Excess Ps.C e}
  coverage_eq : ∀ i j b, (coverage i (j, b)).val = (pair i j).event b
  frame : ∀ i j, ThreadingContract.ActualFramedTower R (M.T.M2 i) ((XT i).tree j)
  frame_tower : ∀ i j, (frame i j).framed.tower = (XT i).tower j
  attachment : ∀ i j, WhitneyAttachment (pair i j) (frame i j)
  Xprotected : ∀ i (_j : Fin (XT i).count), Set (W U)
  Xradius : ∀ i (_j : Fin (XT i).count), ℝ
  Xradius_ok : ∀ i j, 0 < Xradius i j ∧ Xradius i j < GlobalSelfPlumbing.normalRadius
  negligible : ∀ i, Pi1Negligible (X := M.T.M2 i)
    {x | (∃ k, x ∈ range (Ps.N.descending i k)) ∨ (∃ α, x ∈ range (ascending M.T i α)) ∨
      ∃ t, x ∈ range ((XT i).tower t).e}
  X_off_D : ∀ i t x k, ((XT i).tower t).e x ∉ range (Ps.N.descending i k)
  X_off_A : ∀ i t x α, ((XT i).tower t).e x ∉ range (ascending M.T i α)
  X_off_plus : ∀ i t j, Disjoint (Subtype.val '' range ((XT i).tower t).e)
    (Subtype.val '' range (M.T.Bthread i j).e)
  X_off_minus : ∀ i t j, Disjoint (Subtype.val '' range ((XT i).tower t).e)
    (Subtype.val '' range (M.a.minus.thread i j).e)
  Xshadow_injective : ∀ i j,
    Set.InjOn (attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1}
  Xshadow_off_sheets : ∀ i j (s t : unitInterval), s.val < 1 →
    (∀ k, (attachment i j).shadow (s, t) ∉ range (Ps.N.descending i k)) ∧
    ∀ α, (attachment i j).shadow (s, t) ∉ range (ascending M.T i α)
  Xshadow_off_towers : ∀ i j (s t : unitInterval), 0 < s.val →
    ∀ t', (attachment i j).shadow (s, t) ∉ range ((XT i).tower t').e
  Xshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (attachment i j).shadow) (range (attachment i j').shadow)
  Xshadow_off_copies : ∀ i j (s t : unitInterval),
    (∀ j', ((attachment i j).shadow (s, t)).val ∉ Subtype.val '' range (M.T.Bthread i j').e) ∧
    ∀ j', ((attachment i j).shadow (s, t)).val ∉ Subtype.val '' range (M.a.minus.thread i j').e

/-- OPEN (D7, F:3851–3853, 3878–3881): X towers and X shadows avoid both pushed B-tower collars. -/
structure H3dCollarCleanLeaf {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M) (Xt : H3dXTowerLeaf M Ps) : Prop where
  X_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range ((Xt.XT i).tower t).e
  X_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range ((Xt.XT i).tower t).e
  Xshadow_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (Xt.attachment i t).shadow
  Xshadow_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (Xt.attachment i t).shadow

/-- PROVED H3d assembly (D4 + D6 PROVED): sets `sourceFrame := targetFrame := Xt.frame`
so `not_moved` and `same_height` hold by `rfl`. -/
def canonicalTowers_of_h3d_leaves {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (Ps : CanonicalPassR5 M)
    (Xt : H3dXTowerLeaf M Ps) (hCol : H3dCollarCleanLeaf M Ps Xt) :
    CanonicalTowersR5 M Ps :=
  { X := ⟨Xt.XT, Xt.pair, Xt.coverage, Xt.coverage_eq, Xt.frame, Xt.frame,
          Xt.frame_tower, Xt.frame_tower, Xt.attachment⟩
    Xprotected := Xt.Xprotected, Xradius := Xt.Xradius, Xradius_ok := Xt.Xradius_ok
    not_moved := fun _ _ => rfl
    negligible := Xt.negligible, X_off_D := Xt.X_off_D, X_off_A := Xt.X_off_A
    X_off_plus := Xt.X_off_plus, X_off_minus := Xt.X_off_minus
    Xshadow_injective := Xt.Xshadow_injective, Xshadow_off_sheets := Xt.Xshadow_off_sheets
    Xshadow_off_towers := Xt.Xshadow_off_towers, Xshadows_disjoint := Xt.Xshadows_disjoint
    Xshadow_off_copies := Xt.Xshadow_off_copies
    X_off_plus_collar := hCol.X_off_plus_collar, X_off_minus_collar := hCol.X_off_minus_collar
    Xshadow_off_plus_collar := hCol.Xshadow_off_plus_collar
    Xshadow_off_minus_collar := hCol.Xshadow_off_minus_collar }

/-! ## 3. T3 MAIN THEOREM: ONE canonical witness on the anchored realization -/

/-- T3 MAIN THEOREM (`h3Target_of_named_leaves`): on ONE anchored realization
`anchoredOriginalRealization seed`, ONE H2 witness `C : H2Read O labels`, ONE H2 export
`J : H345.R3.ExportDraft C.blueprint` satisfying `ExportChecks J` (`MIDDLE`, `FLOW`, `SUPPORT`,
`ORBITS`, `IDENT`; `INIT` and `PAIRS` proved; `COMPARE` dropped), and ONE NAMED canonical raw
middle `T : RawMiddle C.blueprint.core` (not `∃`), the named H3a, H3c, and H3d leaves produce
the exact frozen `PackageR3` exposing `p.T = T` together with `H345.R2.CassonExtensionLeaf p`. -/
theorem h3Target_of_named_leaves {seed : OriginalRealization U} {labels : Diagram106Labels}
    (Oa : AnchoredOutput seed) (C : H2Read Oa labels)
    (J : H345.R3.ExportDraft C.blueprint) (hJ : H345.R3.ExportChecks J)
    (T : RawMiddle C.blueprint.core)
    (hA : H3aLeavesOn C.blueprint J.flow T)
    (hC : H3cLeavesOn (canonicalMiddle_of_h3a_leaves hA))
    (hD : ∀ Ps : CanonicalPassR5 (canonicalMiddle_of_h3a_leaves hA),
      ∃ Xt : H3dXTowerLeaf (canonicalMiddle_of_h3a_leaves hA) Ps,
        H3dCollarCleanLeaf (canonicalMiddle_of_h3a_leaves hA) Ps Xt) :
    ∃ p : PackageR3 C.blueprint J.flow,
      p.T = T ∧ H345.R2.CassonExtensionLeaf p := by
  let M := canonicalMiddle_of_h3a_leaves hA
  have hNS : AugmentedNonsingular M.T :=
    H345.R3.h3b_of_export C J hJ M.T M.a M.prov
  obtain ⟨Ps⟩ := canonicalPassR5_of_c3_leaves M hNS hC.lift hC.initNeg hC.signFlip hC.slide
  obtain ⟨Xt, hCol⟩ := hD Ps
  let D := canonicalTowers_of_h3d_leaves M Ps Xt hCol
  let p := packageR3_of_canonicalR5 M Ps D
  exact ⟨p, rfl, ⟨M.casson_N7_shell, M.casson_N7_boundary⟩⟩

/-- Compatibility corollary for `PackageR4` (when `JointExportR4` is supplied). -/
theorem h3TargetR4_of_named_leaves {seed : OriginalRealization U} {labels : Diagram106Labels}
    (Oa : AnchoredOutput seed) (C : H2Read Oa labels)
    (Q : JointExportR4 C.blueprint) (T : RawMiddle C.blueprint.core)
    (hA : H3aLeavesOn C.blueprint Q.flowExport T)
    (hC : H3cLeavesOn (canonicalMiddle_of_h3a_leaves hA))
    (hD : ∀ Ps : CanonicalPassR5 (canonicalMiddle_of_h3a_leaves hA),
      ∃ Xt : H3dXTowerLeaf (canonicalMiddle_of_h3a_leaves hA) Ps,
        H3dCollarCleanLeaf (canonicalMiddle_of_h3a_leaves hA) Ps Xt) :
    ∃ p : PackageR4 C.blueprint Q, p.toR3.T = T := by
  let M := canonicalMiddle_of_h3a_leaves hA
  have hNS : AugmentedNonsingular M.T := h3b_of_jointR4 Q M.T M.a M.prov
  obtain ⟨Ps⟩ := canonicalPassR5_of_c3_leaves M hNS hC.lift hC.initNeg hC.signFlip hC.slide
  obtain ⟨Xt, hCol⟩ := hD Ps
  exact ⟨packageR4_of_canonicalR5 Q M Ps (canonicalTowers_of_h3d_leaves M Ps Xt hCol), rfl⟩

end Poincare4D.H3X.Reduction
