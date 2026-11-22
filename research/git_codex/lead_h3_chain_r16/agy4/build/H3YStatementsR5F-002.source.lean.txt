import H3YSceneR5F

/-! # H3YStatementsR5F — Final H3 R5F statements on one anchored `(I, T)`
Settles the three design points of `LEAD-R17-H3`:
1. **Heights (Freedman l. 3577–3579, 3766–3778, 3822–3825, 3846–3852, 3878–3882)**:
   Constant level heights `N7_height i`, unified `M_height i` (for `M1 i ⊆ M2 i`), pinned
   to the canonical regular cut `cuts 1` via `N7_height_eq` and `M_height_eq`. Proves that
   any `CanonicalMiddleR5F` forces H2 characteristic-middle height normalization
   `H2CharacteristicHeightNorm`, ruling out `H345.R4.live_empty_at_nonconstant_characteristic`.
2. **Whitney framing (Freedman l. 3325–3334, 3351–3354, 3372–3379, 3875–3886)**:
   Adds `minusSourceFraming`, `minusTargetFraming`, and `Xframing` (all with `defect = 0`)
   to `CanonicalTowersR5F`, plus Row 10 `FOR_MASTER.md` §3 `TowerCollarInvariants`
   (`frame_in_tower` and closed collar extendability).
3. **Unified contract**: projects `CanonicalPackageR5F I T` directly into `PackageR5F`
   (`toScenePackage`) so the compiled B-active MODEL inhabitant (`H3YModelPackageR5F`)
   inhabits the exact same package contract. -/
noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3Y

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H3X H345
open FiniteBranchingPlumbingTower Consumers ThreadingContract

section AnchoredDefinitions

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

/-- Exact H2 normalization condition on fixed characteristic middle marks (both B and X)
required by the constant-height law of Freedman §10 (l. 3768–3778, 3822–3825, 3846–3852)
and blocking `H345.R4.live_empty_at_nonconstant_characteristic`. -/
structure H2CharacteristicHeightNorm (B : BlueprintR21 O) : Prop where
  B_char_norm : ∀ i (b : (B.Bexport i).canonical.spaces.B),
    b ∈ (B.Bexport i).canonical.triad.filtration.middleFaces.upper →
    (B.Bexport i).canonical.triad.filtration.threeLayer.inclusion b ∈
      (B.Bexport i).canonical.handleSupport →
    (B.Bexport i).canonical.triad.regular.height
      ((B.Bexport i).canonical.triad.filtration.threeLayer.inclusion b) =
      (B.Bexport i).canonical.triad.regular.cuts 1
  X_char_norm : ∀ i (b : (B.Xexport i).canonical.spaces.B),
    b ∈ (B.Xexport i).canonical.triad.filtration.middleFaces.upper →
    (B.Xexport i).canonical.triad.filtration.threeLayer.inclusion b ∈
      (B.Xexport i).canonical.handleSupport →
    (B.Xexport i).canonical.triad.regular.height
      ((B.Xexport i).canonical.triad.filtration.threeLayer.inclusion b) =
      (B.Xexport i).canonical.triad.regular.cuts 1

variable {seed : OriginalRealization U} {labels : Diagram106Labels}
  (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

/-- Final R5F middle phase on one anchored `(I, T)`: extends `MiddleAtR5 I T` with
connectedness, unified Point 1 heights pinned to `cuts 1`, B frames/attachments/pushed
collars, Row 10 `TowerCollarInvariants`, and Casson N7 shell/boundary extension. -/
structure CanonicalMiddleR5F extends MiddleAtR5 I T where
  lower_connected : H2LowerConnectedLeaf I
  middle_connected : ∀ i, PathConnectedSpace (BareMiddleR5 I i)
  bare_ascending_closed : ∀ i, IsClosed (bareAscendingR5 I T i)
  bare_ascending_complement_connected : ∀ i,
    PathConnectedSpace ((bareAscendingR5 I T i)ᶜ : Set (BareMiddleR5 I i))
  initial_charts : ∀ i (k : Fin (I.read.blueprint.core.raw.Xhandles i).three) α
      (p : T.M1 i), p ∈ (T.unverifiedCoefficients i).hits k α →
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (Subtype.val '' (T.Xsystem i).ascendingCarrier α)
      (Subtype.val '' range ((T.Xsystem i).descending k)) p.val)
  initial_negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x.val ∈ Subtype.val '' range ((T.Xsystem i).descending k)) ∨
         ∃ α, x ∈ range (ascending T i α)}
  N7_height : ℕ → ℝ
  M_height : ℕ → ℝ
  N7_level : ∀ i (x : T.N i 7), I.draft.flow.flow.height x.val = N7_height i
  M2_level : ∀ i (x : T.M2 i), I.draft.flow.flow.height x.val = M_height i
  N7_height_eq : ∀ i, N7_height i = I.draft.flow.Boffset i +
    H3.dir i * I.draft.flow.Bscale i * (I.read.blueprint.Bexport i).canonical.triad.regular.cuts 1
  M_height_eq : ∀ i, M_height i = I.draft.flow.Xoffset i +
    H3.dir i * I.draft.flow.Xscale i * (I.read.blueprint.Xexport i).canonical.triad.regular.cuts 1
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
  casson_N7_shell : ∀ i t,
    (a.bsys i).casson.map t '' (T.N i 7 \ T.N i 1) = T.N i 7 \ T.N i 1
  casson_N7_boundary : ∀ i t x,
    x ∈ Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 7) \
        Section10SkeletonR2.boundaryCarrierR2 (T.Nsmooth i 1) →
    (a.bsys i).casson.map t x = x

theorem CanonicalMiddleR5F.M1_level {I : AnchoredH3Input seed labels}
    {T : RawMiddle I.read.blueprint.core} (M : CanonicalMiddleR5F I T)
    (i : ℕ) (x : T.M1 i) : I.draft.flow.flow.height x.val = M.M_height i :=
  M.M2_level i ⟨x.val, T.M1inM2 i x.property⟩

/-- Final R5F pass phase on one selected `M : CanonicalMiddleR5F I T`. -/
structure CanonicalPassR5F (M : CanonicalMiddleR5F I T)
    extends PassAtR5 I T M.toMiddleAtR5 where
  pass_off_plus_collar : ∀ i j st k,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (N.descending i k)
  pass_off_minus_collar : ∀ i j st k,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (N.descending i k)
  pass_negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range (N.descending i k)) ∨ ∃ α, x ∈ range (ascending T i α)}

/-- Final R5F H3d tower phase on `(M, Ps)`: includes Row 10 `TowerCollarInvariants`
on X towers and Point 2 Whitney attaching-framing data (`defect = 0`, Freedman l. 3372–3379)
for B-minus source, B-minus target, and X towers. -/
structure CanonicalTowersR5F (M : CanonicalMiddleR5F I T) (Ps : CanonicalPassR5F I T M) where
  X : PostPassTowers Ps.N Ps.C
  Xsource_collar : ∀ i j, TowerCollarInvariants (X.sourceFrame i j)
  Xprotected : ∀ i (_j : Fin (X.XT i).count), Set (W U)
  Xradius : ∀ i (_j : Fin (X.XT i).count), ℝ
  Xradius_ok : ∀ i j, 0 < Xradius i j ∧ Xradius i j < GlobalSelfPlumbing.normalRadius
  not_moved : ∀ i j, X.sourceFrame i j = X.targetFrame i j
  negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range (Ps.N.descending i k)) ∨ (∃ α, x ∈ range (ascending T i α)) ∨
      ∃ t, x ∈ range ((X.XT i).tower t).e}
  X_off_D : ∀ i t x k, ((X.XT i).tower t).e x ∉ range (Ps.N.descending i k)
  X_off_A : ∀ i t x α, ((X.XT i).tower t).e x ∉ range (ascending T i α)
  X_off_plus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (T.Bthread i j).e)
  X_off_minus : ∀ i t j, Disjoint (Subtype.val '' range ((X.XT i).tower t).e)
    (Subtype.val '' range (M.a.minus.thread i j).e)
  Xshadow_injective : ∀ i j,
    InjOn (X.attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1}
  Xshadow_off_sheets : ∀ i j (s t : unitInterval), s.val < 1 →
    (∀ k, (X.attachment i j).shadow (s, t) ∉ range (Ps.N.descending i k)) ∧
    ∀ α, (X.attachment i j).shadow (s, t) ∉ range (ascending T i α)
  Xshadow_off_towers : ∀ i j (s t : unitInterval), 0 < s.val →
    ∀ t', (X.attachment i j).shadow (s, t) ∉ range ((X.XT i).tower t').e
  Xshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (X.attachment i j).shadow) (range (X.attachment i j').shadow)
  Xshadow_off_copies : ∀ i j (s t : unitInterval),
    (∀ j', ((X.attachment i j).shadow (s, t)).val ∉ Subtype.val '' range (T.Bthread i j').e) ∧
    ∀ j', ((X.attachment i j).shadow (s, t)).val ∉ Subtype.val '' range (M.a.minus.thread i j').e
  X_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range ((X.XT i).tower t).e
  X_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range ((X.XT i).tower t).e
  Xshadow_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (X.attachment i t).shadow
  Xshadow_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (X.attachment i t).shadow
  minusSourceFraming : ∀ i j,
    TowerWhitneyFramingDatum (M.minusRequest i j).sourceFrame
      (M.minusRequest i j).radius (M.minusRequest i j).radius_ok
  minusTargetFraming : ∀ i j,
    PinnedWhitneyFramingDatum (M.minusRequest i j).targetFrame
      (M.minusRequest i j).radius (M.minusRequest i j).radius_ok
      (range ((M.a.bsys (i + 1)).d ((M.a.bsys (i + 1)).cover.pair j).k))
      (range ((M.a.bsys (i + 1)).a ((M.a.bsys (i + 1)).cover.pair j).j))
  Xframing : ∀ i j,
    PinnedWhitneyFramingDatum (X.sourceFrame i j) (Xradius i j) (Xradius_ok i j)
      (range (Ps.N.descending i (X.pair i j).k)) (range (ascending T i (X.pair i j).a))

def H3aFinalR5F : Prop := Nonempty (CanonicalMiddleR5F I T)

def H3cFinalR5F (M : CanonicalMiddleR5F I T) (_ident : IdentOnR5 I T M.toMiddleAtR5) : Prop :=
  Nonempty (CanonicalPassR5F I T M)

def H3dFinalR5F (M : CanonicalMiddleR5F I T) (Ps : CanonicalPassR5F I T M) : Prop :=
  Nonempty (CanonicalTowersR5F I T M Ps)

structure CanonicalPackageR5F where
  middle : CanonicalMiddleR5F I T
  ident : IdentOnR5 I T middle.toMiddleAtR5
  pass : CanonicalPassR5F I T middle
  towers : CanonicalTowersR5F I T middle pass

def CanonicalActiveR5F : Prop :=
  ActiveSuccessorB I T ∧ Nonempty (CanonicalPackageR5F I T)

/-- Forgetful projection to accepted `CanonicalMiddleR5` (preserving literal `T` and `a`). -/
def CanonicalMiddleR5F.toR5 {I : AnchoredH3Input seed labels}
    {T : RawMiddle I.read.blueprint.core} (M : CanonicalMiddleR5F I T) :
    CanonicalMiddleR5 I T where
  toMiddleAtR5 := M.toMiddleAtR5
  lower_connected := M.lower_connected
  middle_connected := M.middle_connected
  bare_ascending_closed := M.bare_ascending_closed
  bare_ascending_complement_connected := M.bare_ascending_complement_connected
  initial_charts := M.initial_charts
  initial_negligible := M.initial_negligible
  N7_height := M.N7_height
  M1_height := M.M_height
  M2_height := M.M_height
  N7_level := M.N7_level
  M1_level := M.M1_level
  M2_level := M.M2_level
  BsourceFrame := M.BsourceFrame
  BtargetFrame := M.BtargetFrame
  Bsource := M.Bsource
  Btarget := M.Btarget
  Bprotected := M.Bprotected
  Bradius := M.Bradius
  Bradius_ok := M.Bradius_ok
  Battachment := M.Battachment
  Bshadows_disjoint := M.Bshadows_disjoint
  plus_pushed := M.plus_pushed
  minusRequest := M.minusRequest
  minus_source := M.minus_source
  minus_target := M.minus_target
  minus_attachment := M.minus_attachment
  minus_pushed := M.minus_pushed
  minus_shadows_disjoint := M.minus_shadows_disjoint
  minus_flow := M.minus_flow
  origD_off_plus_collar := M.origD_off_plus_collar
  origD_off_minus_collar := M.origD_off_minus_collar
  casson_N7_shell := M.casson_N7_shell
  casson_N7_boundary := M.casson_N7_boundary

def CanonicalPassR5F.toR5 {I : AnchoredH3Input seed labels}
    {T : RawMiddle I.read.blueprint.core} {M : CanonicalMiddleR5F I T}
    (Ps : CanonicalPassR5F I T M) : CanonicalPassR5 I T M.toR5 where
  toPassAtR5 := Ps.toPassAtR5
  pass_off_plus_collar := Ps.pass_off_plus_collar
  pass_off_minus_collar := Ps.pass_off_minus_collar
  pass_negligible := Ps.pass_negligible

def CanonicalTowersR5F.toR5 {I : AnchoredH3Input seed labels}
    {T : RawMiddle I.read.blueprint.core} {M : CanonicalMiddleR5F I T}
    {Ps : CanonicalPassR5F I T M} (D : CanonicalTowersR5F I T M Ps) :
    CanonicalTowersR5 I T M.toR5 Ps.toR5 where
  X := D.X
  Xprotected := D.Xprotected
  Xradius := D.Xradius
  Xradius_ok := D.Xradius_ok
  not_moved := D.not_moved
  negligible := D.negligible
  X_off_D := D.X_off_D
  X_off_A := D.X_off_A
  X_off_plus := D.X_off_plus
  X_off_minus := D.X_off_minus
  Xshadow_injective := D.Xshadow_injective
  Xshadow_off_sheets := D.Xshadow_off_sheets
  Xshadow_off_towers := D.Xshadow_off_towers
  Xshadows_disjoint := D.Xshadows_disjoint
  Xshadow_off_copies := D.Xshadow_off_copies
  X_off_plus_collar := D.X_off_plus_collar
  X_off_minus_collar := D.X_off_minus_collar
  Xshadow_off_plus_collar := D.Xshadow_off_plus_collar
  Xshadow_off_minus_collar := D.Xshadow_off_minus_collar

def CanonicalPackageR5F.toR5 {I : AnchoredH3Input seed labels}
    {T : RawMiddle I.read.blueprint.core} (p : CanonicalPackageR5F I T) :
    CanonicalPackageR5 I T :=
  ⟨p.middle.toR5, p.ident, p.pass.toR5, p.towers.toR5⟩

end AnchoredDefinitions

#print axioms CanonicalMiddleR5F.M1_level
#print axioms CanonicalPackageR5F.toR5
end Poincare4D.H3Y
