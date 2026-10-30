import StrictCutTarget
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutRadiusStrictBridge
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualDoublePointPlumbing ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPlumbingCollisionClassification
open ActualPlumbingCutPresentation DifferentialGeometry.Topology


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualRealizedPlumbingCut

/-- Choose the normal radius AFTER any genuine original source cut radius.
The explicit a/2 bound also handles an empty representative type. -/
theorem strict_confinement_at_radius
    {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
    (G : CompatiblePlumbingData d S P) (a : ℝ) (ha : CutRadius G a)
    (rmax : ℝ) (hrmax : 0<rmax) :
    ∃ r : ℝ, 0<r ∧ r<min rmax G.rho ∧ r/2<a ∧ Confined G a r := by
  obtain ⟨M,hM,hbound⟩ := finite_actual_operator_bound G
  let cap := min rmax G.rho
  have hcap : 0<cap := lt_min hrmax G.rho_pos
  let r := min (cap/2) (min (a/2) (a/(2*M)))
  have hr : 0<r := lt_min (half_pos hcap)
    (lt_min (half_pos ha.positive) (div_pos ha.positive (by positivity)))
  have hrr : r<cap := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hcap)
  have hra : r≤a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hhalf : r/2<a := by linarith [ha.positive]
  have hm : M*(r/2)<a/2 := by
    have hh : r≤a/(2*M) := (min_le_right _ _).trans (min_le_right _ _)
    have he := (le_div_iff₀ (show 0<2*M by positivity)).mp hh
    nlinarith [ha.positive]
  refine ⟨r,hr,hrr,hhalf,?_⟩
  intro i p q hpq
  have hh := quantitative_step_bound G i hr.le (hbound i).1 (hbound i).2 p q hpq
  exact ⟨hh.1.trans_lt hm,hh.2.trans_lt hm⟩

/-- Select the cut radius inside the SAME H collision room before realizing it. -/
theorem strictCutAtRadiusTarget_holds : strictCutAtRadiusTarget := by
  intro X _ _ _ _ d S hS P G a ha rmax hrmax
  obtain ⟨O,hO,hSO,hOG,R,hR,hRrho,hclass⟩ :=
    actualPlumbingCollisionTarget_holds X d S hS P G
  obtain ⟨r,hr,hrr,hhalf,hconf⟩ :=
    strict_confinement_at_radius G a ha (min rmax R) (lt_min hrmax hR)
  let h := actualCutHomeomorph G hS r ha hconf
  have hout := cut_to_global_outside G r ha
  have hloc := cut_to_global_local G r ha
  have hfront := cut_to_global_boundary G r ha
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
  refine ⟨r,hr,lt_min hrmax' (lt_of_lt_of_le hrr (min_le_right _ _)),hhalf,
    hconf,isClosedEmbedding_local_port G ha hconf,isClosedEmbedding_outside_port G ha,
    outside_ports_disjoint G ha,local_ports_disjoint G ha hconf,⟨?_⟩⟩
  exact {
    cut := h
    realization := e
    realization_closed := hemb
    realization_mk := fun _ => rfl
    cut_closed := hemb.comp h.isClosedEmbedding
    outside := hout
    localCell := hloc
    frontier := fun p hp => by
      have heq : h (adjunctionLower (i:=localPort G ha) (outsidePort G ha)
          (originalBoundaryOutside G ha p hp)) = Quotient.mk _ p := hfront p hp
      exact congrArg e heq
    zero := fun p hp => by
      change G.H p.val = d p.val.1
      calc
        G.H p.val = G.H (p.val.1,0) := congrArg G.H (Prod.ext rfl hp)
        _ = d p.val.1 := G.zero p.val.1 (G.source_sub p.property.1)
  }

/-- The original full realized cut now exports the missing strict radius. -/
theorem strictRealizedCutTarget_holds : strictRealizedCutTarget := by
  intro X _ _ _ _ d S hS P G rmax hrmax
  let a := G.delta/2
  have ha : CutRadius G a := ⟨half_pos G.delta_pos,half_lt_self G.delta_pos⟩
  obtain ⟨r,hr⟩ := strictCutAtRadiusTarget_holds X d S hS P G a ha rmax hrmax
  exact ⟨a,r,ha,hr⟩
end Poincare4D.ActualCutRadiusStrictBridge
