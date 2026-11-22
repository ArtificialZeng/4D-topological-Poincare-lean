import H3XStatementsR5

/-! Merged selected H3 contract for the master R4 migration. The accepted
R3-base statements are a projection of the richer selected geometric data. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5Port H2R5PortBridge H3 H345
open FiniteBranchingPlumbingTower Consumers ThreadingContract

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

/-- Connectedness exported for the exact lower face of the reordered H2 X body. -/
def H2LowerConnectedLeaf : Prop :=
  ∀ i, PathConnectedSpace ((I.read.blueprint.core.raw.X i).lower : Set (W U))

abbrev BareMiddleR5 (i : ℕ) := (I.read.blueprint.core.raw.Xhandles i).middle

def bareAscendingR5 (i : ℕ) : Set (BareMiddleR5 I i) :=
  {x | ∃ α, x.val ∈ Subtype.val '' range (ascending T i α)}

/-- The selected middle fixes the actual boundary levels and B seam before C is asked. -/
structure CanonicalMiddleR5 extends MiddleAtR5 I T where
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
  M1_height : ℕ → ℝ
  M2_height : ℕ → ℝ
  N7_level : ∀ i (x : T.N i 7), I.draft.flow.flow.height x.val = N7_height i
  M1_level : ∀ i (x : T.M1 i), I.draft.flow.flow.height x.val = M1_height i
  M2_level : ∀ i (x : T.M2 i), I.draft.flow.flow.height x.val = M2_height i
  BsourceFrame : ∀ i j, ThreadingContract.ActualFramedTower (anchoredOriginalRealization seed) (T.BthreadLevel i) ((T.Bconstructed i).tree j)
  BtargetFrame : ∀ i j, ThreadingContract.ActualFramedTower (anchoredOriginalRealization seed) (T.N i 7) ((T.Bconstructed i).tree j)
  Bsource : ∀ i j, (BsourceFrame i j).framed.tower = T.Bthread i j
  Btarget : ∀ i j, (BtargetFrame i j).framed.tower = (T.Bconstructed i).tower j
  Bprotected : ∀ i (_j : Fin (T.Bconstructed i).count), Set (W U)
  Bradius : ∀ i (_j : Fin (T.Bconstructed i).count), ℝ
  Bradius_ok : ∀ i j, 0 < Bradius i j ∧ Bradius i j < GlobalSelfPlumbing.normalRadius
  Battachment : ∀ i j, CleanAttachment ((a.bsys i).cover.pair j) (BtargetFrame i j) (T.Bconstructed i)
  Bshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (Battachment i j).shadow) (range (Battachment i j').shadow)
  plus_pushed : ∀ i j, PushedCollar I.draft.flow.flow (Battachment i j).toSheetAttachment (T.Bthread i j)
  minusRequest : ∀ i (j : Fin (T.Bconstructed (i+1)).count),
    ThreadingRequestR3 (anchoredOriginalRealization seed) (T.M1 i) (T.N (i+1) 7) ((T.Bconstructed (i+1)).tree j)
  minus_source : ∀ i j, (minusRequest i j).sourceFrame.framed.tower = a.minus.thread i j
  minus_target : ∀ i j, (minusRequest i j).targetFrame.framed.tower = (T.Bconstructed (i+1)).tower j
  minus_attachment : ∀ i j, CleanAttachment ((a.bsys (i+1)).cover.pair j)
    (minusRequest i j).targetFrame (T.Bconstructed (i+1))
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

structure CanonicalPassR5 (M : CanonicalMiddleR5 I T)
    extends PassAtR5 I T M.toMiddleAtR5 where
  pass_off_plus_collar : ∀ i j st k,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (N.descending i k)
  pass_off_minus_collar : ∀ i j st k,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (N.descending i k)
  pass_negligible : ∀ i, Pi1Negligible (X := T.M2 i)
    {x | (∃ k, x ∈ range (N.descending i k)) ∨ ∃ α, x ∈ range (ascending T i α)}

structure CanonicalTowersR5 (M : CanonicalMiddleR5 I T) (Ps : CanonicalPassR5 I T M) where
  X : PostPassTowers Ps.N Ps.C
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
    Set.InjOn (X.attachment i j).shadow {st : unitInterval × unitInterval | st.2.val < 1}
  Xshadow_off_sheets : ∀ i j (s t : unitInterval), s.val < 1 →
    (∀ k, (X.attachment i j).shadow (s,t) ∉ range (Ps.N.descending i k)) ∧
    ∀ α, (X.attachment i j).shadow (s,t) ∉ range (ascending T i α)
  Xshadow_off_towers : ∀ i j (s t : unitInterval), 0 < s.val →
    ∀ t', (X.attachment i j).shadow (s,t) ∉ range ((X.XT i).tower t').e
  Xshadows_disjoint : ∀ i j j', j ≠ j' →
    Disjoint (range (X.attachment i j).shadow) (range (X.attachment i j').shadow)
  Xshadow_off_copies : ∀ i j (s t : unitInterval),
    (∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (T.Bthread i j').e) ∧
    ∀ j', ((X.attachment i j).shadow (s,t)).val ∉ Subtype.val '' range (M.a.minus.thread i j').e
  X_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range ((X.XT i).tower t).e
  X_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range ((X.XT i).tower t).e
  Xshadow_off_plus_collar : ∀ i j st t,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (X.attachment i t).shadow
  Xshadow_off_minus_collar : ∀ i j st t,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (X.attachment i t).shadow


def H3aFinalR5 : Prop := Nonempty (CanonicalMiddleR5 I T)

def H3cFinalR5 (M : CanonicalMiddleR5 I T) (_ident : IdentOnR5 I T M.toMiddleAtR5) : Prop :=
  Nonempty (CanonicalPassR5 I T M)

def H3dFinalR5 (M : CanonicalMiddleR5 I T) (Ps : CanonicalPassR5 I T M) : Prop :=
  Nonempty (CanonicalTowersR5 I T M Ps)

structure CanonicalPackageR5 where
  middle : CanonicalMiddleR5 I T
  ident : IdentOnR5 I T middle.toMiddleAtR5
  pass : CanonicalPassR5 I T middle
  towers : CanonicalTowersR5 I T middle pass

def CanonicalActiveR5 : Prop :=
  ActiveSuccessorB I T ∧ Nonempty (CanonicalPackageR5 I T)

end Poincare4D.H3X
