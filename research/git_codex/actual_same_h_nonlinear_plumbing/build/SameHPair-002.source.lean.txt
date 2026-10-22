import SameHBranchInverse

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameHNonlinearPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

open ActualPrescribedPlumbingNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- Collision classification from the actual normalized branches, with the
intermediate right-source condition retained. This is local to the SAME H. -/
theorem collision_from_branch_matches
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (i : P.representatives)
    (L : BranchJet Tn.H d i.val.val.1 (H0 (P.normal_form i)))
    (R : BranchJet Tn.H d i.val.val.2 (H1 (P.normal_form i)))
    (left right : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞)
    (hlc : MapsTo L.change.Lambda left.source (P.normal_form i).chart.target)
    (hrc : MapsTo (fun p=>((R.change.Lambda p).2,(R.change.Lambda p).1)) right.source
      (P.normal_form i).chart.target)
    (hl : ∀ p∈left.source,centeredH Tn.H i.val.val.1 (left p)=H0 (P.normal_form i) (L.change.Lambda p))
    (hr : ∀ p∈right.source,centeredH Tn.H i.val.val.2 (right p)=H1 (P.normal_form i) (R.change.Lambda p)) :
    ∀ p∈left.target,∀ q∈right.target,
      (centeredH Tn.H i.val.val.1 p=centeredH Tn.H i.val.val.2 q ↔
        plumbingTransition L.change R.change (left.symm p)∈right.source ∧
        q=conjugatedTransition left right L.change R.change p) := by
  intro p hp q hq
  let a := left.symm p
  let b := right.symm q
  have ha : a∈left.source := left.toPartialEquiv.map_target hp
  have hb : b∈right.source := right.toPartialEquiv.map_target hq
  have hap : left a=p := left.toPartialEquiv.right_inv hp
  have hbq : right b=q := right.toPartialEquiv.right_inv hq
  constructor
  · intro he
    have hmodel : H0 (P.normal_form i) (L.change.Lambda a)=
        H1 (P.normal_form i) (R.change.Lambda b) := by
      rw [←hl a ha,←hr b hb,hap,hbq]
      exact he
    have hcoord : L.change.Lambda a=(R.change.Lambda b).swap :=
      (P.normal_form i).chart.symm.toPartialEquiv.injOn (hlc ha) (hrc hb) hmodel
    have ht : plumbingTransition L.change R.change a=b := by
      change R.change.Lambda.symm ((L.change.Lambda a).swap)=b
      rw [hcoord,Prod.swap_swap,R.change.Lambda.symm_apply_apply]
    refine ⟨?_,?_⟩
    · change plumbingTransition L.change R.change a∈right.source
      rw [ht]
      exact hb
    · change q=right (plumbingTransition L.change R.change a)
      rw [ht]
      exact hbq.symm
  · rintro ⟨hm,he⟩
    have htransition : H0 (P.normal_form i) (L.change.Lambda a)=
        H1 (P.normal_form i) (R.change.Lambda (plumbingTransition L.change R.change a)) := by
      change (P.normal_form i).chart.symm (L.change.Lambda a)=
        (P.normal_form i).chart.symm ((R.change.Lambda
          (R.change.Lambda.symm ((L.change.Lambda a).swap))).swap)
      rw [R.change.Lambda.apply_symm_apply,Prod.swap_swap]
    calc
      centeredH Tn.H i.val.val.1 p=centeredH Tn.H i.val.val.1 (left a) := congrArg _ hap.symm
      _=H0 (P.normal_form i) (L.change.Lambda a) := hl a ha
      _=H1 (P.normal_form i) (R.change.Lambda (plumbingTransition L.change R.change a)) := htransition
      _=centeredH Tn.H i.val.val.2 (right (plumbingTransition L.change R.change a)) := (hr _ hm).symm
      _=centeredH Tn.H i.val.val.2 q := congrArg _ he.symm

/-- CP1/pointwise CP2: both nonlinear partial diffeomorphisms, jets of this
literal H and every required actual local field, on a positive pair room. -/
theorem same_h_pair_room (hd : ContMDiff IPlane JFour ∞ d)
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞ (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (i : P.representatives) (hxi : i.val.val.1∈interior S) (hyi : i.val.val.2∈interior S) :
    ∃ b : ℝ,0<b ∧ Nonempty (SameHPairNormalization Tn P i b b) := by
  let F := prescribedFreeImmersion hi hu Tn
  let C := P.normal_form i
  have hz : (0:ℂ)∈ball 0 C.radius := mem_ball_self C.radius_pos
  have hsL : d i.val.val.1∈C.chart.source := by simpa only [add_zero] using C.left_mem 0 hz
  have haL : C.chart (d i.val.val.1)=(0,0) := by simpa only [add_zero] using C.left_axis 0 hz
  obtain ⟨L⟩ := actual_branch_jet hd F i.val.val.1 hxi C.chart C.radius C.radius_pos
    C.left_mem C.left_axis C.left_inverse
  let c := swappedChart C.chart
  have hmR : ∀ a∈ball (0:ℂ) C.radius,d (i.val.val.2+a)∈c.source :=
    fun a ha=>mem_swappedChart_source C.chart (C.right_mem a ha)
  have haR : ∀ a∈ball (0:ℂ) C.radius,c (d (i.val.val.2+a))=(a,0) := by
    intro a ha
    change (C.chart (d (i.val.val.2+a))).swap=(a,0)
    rw [C.right_axis a ha]
    rfl
  have hsR : d i.val.val.2∈c.source := by simpa only [add_zero] using hmR 0 hz
  have haR0 : c (d i.val.val.2)=(0,0) := by simpa only [add_zero] using haR 0 hz
  obtain ⟨R⟩ := actual_branch_jet hd F i.val.val.2 hyi c C.radius C.radius_pos hmR haR C.right_inverse
  obtain ⟨left,bl,hbl,_hl0,hld,hla,hlj,hlroom,hlchart,hlmatch,hlemb⟩ :=
    normalize_given_branch F i.val.val.1 hxi C.chart C.radius C.radius_pos C.left_axis hsL haL L
  obtain ⟨right,br,hbr,_hr0,hrd,hra,hrj,hrroom,hrchart,hrmatch,hremb⟩ :=
    normalize_given_branch F i.val.val.2 hyi c C.radius C.radius_pos haR hsR haR0 R
  let b := min bl br
  have hb : 0<b := lt_min hbl hbr
  have hbl' : b≤bl := min_le_left _ _
  have hbr' : b≤br := min_le_right _ _
  have hrchart' : MapsTo (fun p=>((R.change.Lambda p).2,(R.change.Lambda p).1)) right.source C.chart.target := fun _ hp=>(hrchart hp).2
  have hlmatch' : ∀ p∈left.source,centeredH Tn.H i.val.val.1 (left p)=H0 C (L.change.Lambda p) := hlmatch
  have hrmatch' : ∀ p∈right.source,centeredH Tn.H i.val.val.2 (right p)=H1 C (R.change.Lambda p) := hrmatch
  refine ⟨b,hb,⟨{
    left_jet := L
    right_jet := R
    left := left
    right := right
    left_domain := fun p hp=>hld ⟨hp.1.trans_le hbl',hp.2.trans_le hbl'⟩
    right_domain := fun p hp=>hrd ⟨hp.1.trans_le hbr',hp.2.trans_le hbr'⟩
    left_axis := fun a ha=>hla a (ha.trans_le hbl')
    right_axis := fun a ha=>hra a (ha.trans_le hbr')
    left_center_jet := hlj
    right_center_jet := hrj
    left_room := ?_
    right_room := ?_
    left_chart := hlchart
    right_chart := hrchart'
    left_matches := hlmatch'
    right_matches := hrmatch'
    left_open_embedding := hlemb
    right_open_embedding := hremb
    actual_collision := collision_from_branch_matches Tn P i L R left right hlchart hrchart' hlmatch' hrmatch'
  }⟩⟩
  · intro p hp
    have hh := hlroom p hp
    exact ⟨⟨Tn.contains (interior_subset hh.1),hh.1⟩,hh.2⟩
  · intro p hp
    have hh := hrroom p hp
    exact ⟨⟨Tn.contains (interior_subset hh.1),hh.1⟩,hh.2⟩

end Poincare4D.ActualSameHNonlinearPlumbing
