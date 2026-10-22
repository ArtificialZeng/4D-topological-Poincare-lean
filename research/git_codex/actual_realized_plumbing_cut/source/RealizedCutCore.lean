import RealizedCutTarget
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRealizedPlumbingCut
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualDoublePointPlumbing ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPlumbingCollisionClassification
open ActualPlumbingCutPresentation DifferentialGeometry.Topology


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Select the cut radius inside the SAME H collision room before realizing it. -/
theorem actualRealizedCutTarget_holds : actualRealizedCutTarget := by
  intro X _ _ _ _ d S hS P G rmax hrmax
  obtain ⟨O,hO,hSO,hOG,R,hR,hRrho,hclass⟩ :=
    actualPlumbingCollisionTarget_holds X d S hS P G
  obtain ⟨a,r,ha,hr,hrr,hconf,hl,ho,hod,hld,h,hout,hloc,hfront⟩ :=
    actualOriginalCutPresentationTarget_holds X d S hS P G (min rmax R) (lt_min hrmax hR)
  have hrR : r<R := lt_of_lt_of_le (lt_of_lt_of_le hrr (min_le_left _ _)) (min_le_right _ _)
  have hD : CompactParameters S r ⊆ O ×ˢ ball (0:ℂ) R := by
    intro p hp
    exact ⟨hSO hp.1,lt_of_le_of_lt hp.2 (lt_trans (half_lt_self hr) hrR)⟩
  have hnormal : ∀ p : CompactParameters S r,p.val.2∈ball (0:ℂ) G.rho :=
    fun p => ball_subset_ball (le_of_lt hRrho) (hD p.property).2
  have hkernel : ∀ p q : CompactParameters S r,
      (prescribedPlumbingSetoid G r).r p q ↔ G.H p.val=G.H q.val := by
    intro p q
    constructor
    · intro he
      change Relation.EqvGen (fun p q : CompactParameters S r => originalPlumbingStep G p.val q.val) p q at he
      induction he with
      | rel a b hab => exact plumbing_step_equal G (hnormal a) (hnormal b) hab
      | refl a => rfl
      | symm a b hab ih => exact ih.symm
      | trans a b c hab hbc ih1 ih2 => exact ih1.trans ih2
    · intro he
      rcases (hclass p.val (hD p.property) q.val (hD q.property)).mp he with he | he | he
      · have heq : p=q := Subtype.ext he
        subst q
        exact Relation.EqvGen.refl p
      · exact Relation.EqvGen.rel p q he
      · exact Relation.EqvGen.symm q p (Relation.EqvGen.rel q p he)
  let e : PrescribedPlumbingQuotient G r → X :=
    Quotient.lift (fun p : CompactParameters S r => G.H p.val) (fun p q h => (hkernel p q).mp h)
  have hinj : Injective e := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q he
    exact Quotient.sound ((hkernel p q).mpr he)
  have hc : Continuous (fun p : CompactParameters S r => G.H p.val) := by
    apply G.smooth.continuousOn.comp_continuous continuous_subtype_val
    intro p
    exact ⟨hOG (hD p.property).1,hnormal p⟩
  have hce : Continuous e := hc.quotient_lift _
  letI : CompactSpace (CompactParameters S r) :=
    isCompact_iff_compactSpace.mp (hS.prod (isCompact_closedBall (0:ℂ) (r/2)))
  have hemb : IsClosedEmbedding e := hce.isClosedEmbedding hinj
  have hrmax' : r<rmax := lt_of_lt_of_le (lt_of_lt_of_le hrr (min_le_left _ _)) (min_le_left _ _)
  refine ⟨a,r,ha,hr,lt_min hrmax' (lt_of_lt_of_le hrr (min_le_right _ _)),
    hconf,hl,ho,hod,hld,⟨?_⟩⟩
  exact {
    cut := h
    realization := e
    realization_closed := hemb
    realization_mk := fun _ => rfl
    cut_closed := hemb.comp h.isClosedEmbedding
    outside := hout
    localCell := hloc
    frontier := fun p hp => by rw [hfront p hp]; rfl
    zero := fun p hp => by
      change G.H p.val = d p.val.1
      calc
        G.H p.val = G.H (p.val.1,0) := congrArg G.H (Prod.ext rfl hp)
        _ = d p.val.1 := G.zero p.val.1 (G.source_sub p.property.1)
  }
end Poincare4D.ActualRealizedPlumbingCut
