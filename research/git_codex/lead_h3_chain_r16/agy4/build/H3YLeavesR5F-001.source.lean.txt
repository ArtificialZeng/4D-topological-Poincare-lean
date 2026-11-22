import H3YChecksR5F
import H3XReachableSlideWord
import H3XMiddleConnected

/-! # H3YLeavesR5F — Named open leaf groups for R5F (12 groups, reconciled in `LEAVES_H3_R5F.md`)
Defines the exact Lean types of the 12 named open H3 groups on one anchored `(I, T)`:
- Groups 1–5 (`H3aLevelsLeafR5F`, `H3aBSystemLeafR5F`, `H3aKSystemLeafR5F`,
  `H3aXSystemLeafR5F`, `H3aBTowerSeamLeafR5F`) + `H3cInitialGeometryLeafR5F`;
- Groups 6–9 (`H3cLeavesOnR5F`: `C3-Lift`, `C3-InitNeg`, `C3-SignFlip`, `C3-Slide`);
- Groups 10–12 (`H3dXTowerLeafR5F`, `H3dCollarCleanLeafR5F`, and the NEW Point 2 group
  `H3dWhitneyFramingLeafR5F`). -/
noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3Y

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H3X H345
open FiniteBranchingPlumbingTower Consumers ThreadingContract

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

/-- Group 1 (`H3aLevelsLeafR5F`): slabs, Point 1 normalized heights pinned to `cuts 1`
(forcing `H2CharacteristicHeightNorm`), and bare-middle connectedness. -/
structure H3aLevelsLeafR5F where
  slabs : SlabLevelsR2 T
  lower_connected : H2LowerConnectedLeaf I
  middle_connected : ∀ i, PathConnectedSpace (BareMiddleR5 I i)
  N7_height : ℕ → ℝ
  M_height : ℕ → ℝ
  N7_level : ∀ i (x : T.N i 7), I.draft.flow.flow.height x.val = N7_height i
  M2_level : ∀ i (x : T.M2 i), I.draft.flow.flow.height x.val = M_height i
  N7_height_eq : ∀ i, N7_height i = I.draft.flow.Boffset i +
    H3.dir i * I.draft.flow.Bscale i * (I.read.blueprint.Bexport i).canonical.triad.regular.cuts 1
  M_height_eq : ∀ i, M_height i = I.draft.flow.Xoffset i +
    H3.dir i * I.draft.flow.Xscale i * (I.read.blueprint.Xexport i).canonical.triad.regular.cuts 1

/-- Group 2 (`H3aBSystemLeafR5F`): B sheets, Lemma 10.1 Casson isotopy, tower coverage,
and Casson N7 shell/boundary extension. -/
structure H3aBSystemLeafR5F (L : H3aLevelsLeafR5F I T) where
  bsys : ∀ i, BSystemR2 T L.slabs i
  casson_N7_shell : ∀ i t, (bsys i).casson.map t '' (T.N i 7 \ T.N i 1) = T.N i 7 \ T.N i 1
  casson_N7_boundary : ∀ i t x,
    x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 7) \
        Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 1) →
    (bsys i).casson.map t x = x

/-- Group 3 (`H3aKSystemLeafR5F`): K surgery, flow pushes, minus threads, and direct flow. -/
structure H3aKSystemLeafR5F (L : H3aLevelsLeafR5F I T) (Bsys : H3aBSystemLeafR5F I T L) where
  ksrc : ∀ i, KSourceR2 (Bsys.bsys i)
  minus : MinusThreads T
  xdisj : ∀ i, XDisjointR3 T minus i
  surgery : ∀ i, KIsSurgery (ksrc i)
  kflow : ∀ i, Nonempty (KFlow I.draft.flow.flow (ksrc i))
  xflow : ∀ i, Nonempty (XFlow I.draft.flow.flow T minus i)
  plusDirect : ∀ i, AlongFlow I.draft.flow.flow (fun x : (ksrc i).plusCore => x.val)
    (fun x => ((T.Xsystem i).pushPlus ((ksrc i).plusIso x)).val)
  minusDirect : ∀ i, AlongFlow I.draft.flow.flow (fun x : (ksrc (i + 1)).minusCore => x.val)
    (fun x => ((T.Xsystem i).pushMinus ((ksrc (i + 1)).minusIso x)).val)

/-- Group 4 (`H3aXSystemLeafR5F`): oriented augmented X system and agreement with raw signs. -/
structure H3aXSystemLeafR5F (minus : MinusThreads T) where
  xsys : ∀ i, XCertificateR2 T minus i
  agrees : ∀ i, (xsys i).orient.Agrees (T.unverifiedCoefficients i)

/-- Group 5 (`H3aBTowerSeamLeafR5F`): smooth B-tower frames, Row 10 `TowerCollarInvariants`,
clean attachments, pushed collars, minus requests, and `origD` collar avoidance. -/
structure H3aBTowerSeamLeafR5F (a : H3aCertificateR3 T) where
  BsourceFrame : ∀ i j, ActualFramedTower (anchoredOriginalRealization seed)
    (T.BthreadLevel i) ((T.Bconstructed i).tree j)
  BtargetFrame : ∀ i j, ActualFramedTower (anchoredOriginalRealization seed)
    (T.N i 7) ((T.Bconstructed i).tree j)
  Bsource : ∀ i j, (BsourceFrame i j).framed.tower = T.Bthread i j
  Btarget : ∀ i j, (BtargetFrame i j).framed.tower = (T.Bconstructed i).tower j
  Bsource_collar : ∀ i j, TowerCollarInvariants (BsourceFrame i j)
  Btarget_collar : ∀ i j, TowerCollarInvariants (BtargetFrame i j)
  Bprotected : ∀ i (_j : Fin (T.Bconstructed i).count), Set (W U)
  Bradius : ∀ i (_j : Fin (T.Bconstructed i).count), ℝ
  Bradius_ok : ∀ i j, 0 < Bradius i j ∧ Bradius i j < GlobalSelfPlumbing.normalRadius
  Battachment : ∀ i j, CleanAttachment ((a.bsys i).cover.pair j) (BtargetFrame i j) (T.Bconstructed i)
  Bshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (Battachment i j).shadow) (range (Battachment i j').shadow)
  plus_pushed : ∀ i j, PushedCollar I.draft.flow.flow (Battachment i j).toSheetAttachment (T.Bthread i j)
  minusRequest : ∀ i (j : Fin (T.Bconstructed (i + 1)).count),
    ThreadingRequestR3 (anchoredOriginalRealization seed) (T.M1 i) (T.N (i + 1) 7)
      ((T.Bconstructed (i + 1)).tree j)
  minus_source : ∀ i j, (minusRequest i j).sourceFrame.framed.tower = a.minus.thread i j
  minus_target : ∀ i j, (minusRequest i j).targetFrame.framed.tower = (T.Bconstructed (i + 1)).tower j
  minusSource_collar : ∀ i j, TowerCollarInvariants (minusRequest i j).sourceFrame
  minusTarget_collar : ∀ i j, TowerCollarInvariants (minusRequest i j).targetFrame
  minus_attachment : ∀ i j, CleanAttachment ((a.bsys (i + 1)).cover.pair j)
    (minusRequest i j).targetFrame (T.Bconstructed (i + 1))
  minus_pushed : ∀ i j,
    PushedCollar I.draft.flow.flow (minus_attachment i j).toSheetAttachment (a.minus.thread i j)
  minus_shadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (minus_attachment i j).shadow) (range (minus_attachment i j').shadow)
  minus_flow : ∀ i j, (minusRequest i j).flow = I.draft.flow.flow
  origD_off_plus_collar : ∀ i j st k,
    ((plus_pushed i j).collar st).val ∉ Subtype.val '' range ((T.Xsystem i).descending k)
  origD_off_minus_collar : ∀ i j st k,
    ((minus_pushed i j).collar st).val ∉ Subtype.val '' range ((T.Xsystem i).descending k)

/-- Initial half of Groups 6 (`C3-Lift`) & 7 (`C3-InitNeg`) recorded in `CanonicalMiddleR5F`. -/
structure H3cInitialGeometryLeafR5F : Prop where
  initial_charts : ∀ i (k : Fin (I.read.blueprint.core.raw.Xhandles i).three) α
      (p : T.M1 i), p ∈ (T.unverifiedCoefficients i).hits k α →
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (Subtype.val '' (T.Xsystem i).ascendingCarrier α)
      (Subtype.val '' range ((T.Xsystem i).descending k)) p.val)
  bare_ascending_closed : ∀ i, IsClosed (bareAscendingR5 I T i)
  bare_ascending_complement_connected : ∀ i,
    PathConnectedSpace ((bareAscendingR5 I T i)ᶜ : Set (BareMiddleR5 I i))
  initial_negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x.val ∈ Subtype.val '' range ((T.Xsystem i).descending k)) ∨
         ∃ α, x ∈ range (ascending T i α)}

/-- Combined named H3a leaves (Groups 1–5 + initial C3 geometry) on ONE fixed `(I, T)`. -/
structure H3aLeavesOnR5F where
  levels : H3aLevelsLeafR5F I T
  bSystem : H3aBSystemLeafR5F I T levels
  kSystem : H3aKSystemLeafR5F I T levels bSystem
  xSystem : H3aXSystemLeafR5F I T kSystem.minus
  bSeam : H3aBTowerSeamLeafR5F I T
    ⟨levels.slabs, bSystem.bsys, kSystem.ksrc, kSystem.minus, xSystem.xsys, kSystem.xdisj⟩
  initGeom : H3cInitialGeometryLeafR5F I T

/-- Groups 6–9 (`C3-Lift`, `C3-InitNeg` final half, `C3-SignFlip`, `C3-Slide`) on `M`. -/
structure H3cLeavesOnR5F (M : CanonicalMiddleR5F I T) (ident : IdentOnR5 I T M.toMiddleAtR5) : Prop where
  steps : ∀ i, ReachableNativeStepLeaves M.toR5 i
  finalCharts : ∀ S : FinalSignedFamily M.toR5.a
    (passBasis_of_nonsingular (nonsingular_of_ident_on I T M.toMiddleAtR5 ident)),
    (∀ i, BeltsOffPushedCollars M.toR5 (S i).exported) → FinalTransverseChartLeaf S
  finalNegligible : ∀ S : FinalSignedFamily M.toR5.a
    (passBasis_of_nonsingular (nonsingular_of_ident_on I T M.toMiddleAtR5 ident)),
    (∀ i, BeltsOffPushedCollars M.toR5 (S i).exported) → FinalNegligibleLeaf (M := M.toR5) S

/-- Group 10 (`H3dXTowerLeafR5F`): post-pass X towers, ONE frame per tower (D6 `not_moved`
proved by `rfl`), Row 10 `Xsource_collar`, and negligibility/disjointness. -/
structure H3dXTowerLeafR5F (M : CanonicalMiddleR5F I T) (Ps : CanonicalPassR5F I T M) where
  XT : ∀ i, TowerFamily (T.M2 i)
  pair : ∀ i, Fin (XT i).count → WhitneyPair Ps.C i
  coverage : ∀ i, (Fin (XT i).count × Bool) ≃ {e : IntersectionEvent Ps.N i // Excess Ps.C e}
  coverage_eq : ∀ i j b, (coverage i (j, b)).val = (pair i j).event b
  frame : ∀ i j, ActualFramedTower (anchoredOriginalRealization seed) (T.M2 i) ((XT i).tree j)
  frame_tower : ∀ i j, (frame i j).framed.tower = (XT i).tower j
  Xsource_collar : ∀ i j, TowerCollarInvariants (frame i j)
  attachment : ∀ i j, WhitneyAttachment (pair i j) (frame i j)
  Xprotected : ∀ i (_j : Fin (XT i).count), Set (W U)
  Xradius : ∀ i (_j : Fin (XT i).count), ℝ
  Xradius_ok : ∀ i j, 0 < Xradius i j ∧ Xradius i j < GlobalSelfPlumbing.normalRadius
  negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range (Ps.N.descending i k)) ∨ (∃ α, x ∈ range (ascending T i α)) ∨
      ∃ t, x ∈ range ((XT i).tower t).e}
  X_off_D : ∀ i t x k, ((XT i).tower t).e x ∉ range (Ps.N.descending i k)
  X_off_A : ∀ i t x α, ((XT i).tower t).e x ∉ range (ascending T i α)
  X_off_plus : ∀ i t j, Disjoint (Subtype.val '' range ((XT i).tower t).e)
    (Subtype.val '' range (T.Bthread i j).e)
  X_off_minus : ∀ i t j, Disjoint (Subtype.val '' range ((XT i).tower t).e)
    (Subtype.val '' range (M.a.minus.thread i j).e)
  Xshadow_injective : ∀ i j,
    InjOn (attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1}
  Xshadow_off_sheets : ∀ i j (s t : unitInterval), s.val < 1 →
    (∀ k, (attachment i j).shadow (s, t) ∉ range (Ps.N.descending i k)) ∧
    ∀ α, (attachment i j).shadow (s, t) ∉ range (ascending T i α)
  Xshadow_off_towers : ∀ i j (s t : unitInterval), 0 < s.val →
    ∀ t', (attachment i j).shadow (s, t) ∉ range ((XT i).tower t').e
  Xshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (attachment i j).shadow) (range (attachment i j').shadow)
  Xshadow_off_copies : ∀ i j (s t : unitInterval),
    (∀ j', ((attachment i j).shadow (s, t)).val ∉ Subtype.val '' range (T.Bthread i j').e) ∧
    ∀ j', ((attachment i j).shadow (s, t)).val ∉ Subtype.val '' range (M.a.minus.thread i j').e

/-- Group 11 (`H3dCollarCleanLeafR5F`): X towers & shadows avoid both pushed B-tower collars. -/
structure H3dCollarCleanLeafR5F (M : CanonicalMiddleR5F I T) (Ps : CanonicalPassR5F I T M)
    (Xt : H3dXTowerLeafR5F I T M Ps) : Prop where
  X_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range ((Xt.XT i).tower t).e
  X_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range ((Xt.XT i).tower t).e
  Xshadow_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (Xt.attachment i t).shadow
  Xshadow_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (Xt.attachment i t).shadow

/-- Group 12 (`H3dWhitneyFramingLeafR5F`, NEW for Point 2, Freedman l. 3372–3379):
vanishing Whitney framing winding defect (`defect = 0`) on B-minus source, B-minus target,
and X towers. Feeds `H345.R4.H4WhitneyFramingLeaf` and Row 10 `R10F.R44.H4WhitneyFramingCert`. -/
structure H3dWhitneyFramingLeafR5F (M : CanonicalMiddleR5F I T) (Ps : CanonicalPassR5F I T M)
    (Xt : H3dXTowerLeafR5F I T M Ps) where
  minusSourceFraming : ∀ i j,
    TowerWhitneyFramingDatum (M.minusRequest i j).sourceFrame
      (M.minusRequest i j).radius (M.minusRequest i j).radius_ok
  minusTargetFraming : ∀ i j,
    PinnedWhitneyFramingDatum (M.minusRequest i j).targetFrame
      (M.minusRequest i j).radius (M.minusRequest i j).radius_ok
      (range ((M.a.bsys (i + 1)).d ((M.a.bsys (i + 1)).cover.pair j).k))
      (range ((M.a.bsys (i + 1)).a ((M.a.bsys (i + 1)).cover.pair j).j))
  Xframing : ∀ i j,
    PinnedWhitneyFramingDatum (Xt.frame i j) (Xt.Xradius i j) (Xt.Xradius_ok i j)
      (range (Ps.N.descending i (Xt.pair i j).k)) (range (ascending T i (Xt.pair i j).a))

end Poincare4D.H3Y
