import SelectedTriangularTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedTriangularNormalization
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

/-- Actual second-stage construction for the GIVEN first-stage endpoint K1.
The first-stage matching and separated rooms are intermediate supplied facts,
removed in the original-input main theorem. No new old-H/old-jet assertion. -/
theorem second_stage_for_given_endpoint
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    {δ ρ:ℝ} (hρ:0<ρ) (hρT:ρ<Tn.radius)
    (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (a b η:ℝ) (ha:0<a) (haδ:a≤δ) (hb:0<b) (hbρ:b≤ρ) (hη:0<η)
    (K:ℝ→Diff)
    (hfirst : ∀ k p,p∈branchCore η →
      Tn.H (K 1 (shift (branchCenter k) p))=
        branchMap P k ((selectedChange Tn P J k).Lambda p))
    (hdisj : Pairwise (fun k l:BranchLabel P=>Disjoint
      (shift (branchCenter k) '' branchRoom a b)
      (shift (branchCenter l) '' branchRoom a b))) :
    ∃ s ε:ℝ,0<s ∧ s≤a ∧ s≤b ∧ s≤η ∧ 0<ε ∧ ε<s ∧
    ∃ M : ∀ k:BranchLabel P,
      SourceNormalization (selectedChange Tn P J k) (branchRoom s s) ε,
    ∃ A : FiniteAssembly (fun k=>translated (branchCenter k) (M k))
      (fun k=>shift (branchCenter k) '' branchRoom s s)
      (fun k=>shift (branchCenter k) '' (M k).Q) S
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius),
    (∀ k t,t∈Icc (0:ℝ) 1 → ∀ p,p∈(M k).V →
      secondStageMap Tn K A.K t (shift (branchCenter k) p)=
        branchMap P k (triangularPath (selectedChange Tn P J k) t p)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn K A.K 1 (shift i.val.val.1 p)=
        H0 (P.normal_form i) (p.1,reflection (J i).left_jet.change p.2)) ∧
    (∀ i p,p∈branchCore ε →
      secondStageMap Tn K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) (p.1,reflection (J i).right_jet.change p.2)) ∧
    (∀ i p,p∈branchCore ε →
      (p.1,reflection (J i).left_jet.change p.2)∈(P.normal_form i).chart.target ∧
      (reflection (J i).right_jet.change p.2,p.1)∈(P.normal_form i).chart.target) ∧
    (∀ i p,p∈branchCore ε → ∀ q,q∈branchCore ε →
      (secondStageMap Tn K A.K 1 (shift i.val.val.1 p)=
        secondStageMap Tn K A.K 1 (shift i.val.val.2 q) ↔
          q=(reflection (J i).left_jet.change p.2,reflection (J i).right_jet.change p.1))) := by
  letI : Fintype P.representatives := P.representatives_finite.fintype
  let s := min a (min b η)/2
  have hs : 0<s := half_pos (lt_min ha (lt_min hb hη))
  have hsmall : s≤min a (min b η) := half_le_self (le_of_lt (lt_min ha (lt_min hb hη)))
  have hsa : s≤a := hsmall.trans (min_le_left _ _)
  have hsb : s≤b := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsη : s≤η := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsδ : s≤δ := hsa.trans haδ
  have hsρ : s≤ρ := hsb.trans hbρ
  have hR : IsOpen (branchRoom s s) := isOpen_ball.prod isOpen_ball
  have hR0 : (0:ℂ × ℂ)∈branchRoom s s := ⟨mem_ball_self hs,mem_ball_self hs⟩
  obtain ⟨r,hr,hM⟩ := finite_source_rooms (selectedChange Tn P J) (branchRoom s s) hR hR0
  let ε := min r (s/2)
  have hε : 0<ε := lt_min hr (half_pos hs)
  have hεs : ε<s := (min_le_right _ _).trans_lt (half_lt_self hs)
  let M := fun k:BranchLabel P=>(Classical.choice (hM k)).shrink (min_le_left r (s/2))
  have hroom : branchRoom s s⊆branchRoom a b :=
    prod_mono (ball_subset_ball hsa) (ball_subset_ball hsb)
  have hplace : ∀ k:BranchLabel P,shift (branchCenter k) '' branchRoom s s⊆
      (Tn.omega ×ˢ ball (0:ℂ) Tn.radius) ∩ (interior S ×ˢ (univ:Set ℂ)) := by
    rintro ⟨i,b⟩ p ⟨q,hq,rfl⟩
    have hq0 : (q.1,0)∈branchRoom δ ρ := ⟨hq.1.trans_le hsδ,mem_ball_self hρ⟩
    cases b
    · have hh := (J i).left_room (q.1,0) ((J i).left_domain hq0)
      rw [(J i).left_axis q.1 hq0.1] at hh
      exact ⟨⟨hh.1.1,(hq.2.trans_le hsρ).trans hρT⟩,⟨hh.1.2,mem_univ _⟩⟩
    · have hh := (J i).right_room (q.1,0) ((J i).right_domain hq0)
      rw [(J i).right_axis q.1 hq0.1] at hh
      exact ⟨⟨hh.1.1,(hq.2.trans_le hsρ).trans hρT⟩,⟨hh.1.2,mem_univ _⟩⟩
  have hdisj' : Pairwise (fun k l:BranchLabel P=>Disjoint
      (shift (branchCenter k) '' branchRoom s s) (shift (branchCenter l) '' branchRoom s s)) :=
    fun k l hkl=>(hdisj hkl).mono (image_mono hroom) (image_mono hroom)
  obtain ⟨A⟩ := finiteGermAssemblyTarget_holds (BranchLabel P)
    (fun k=>translated (branchCenter k) (M k))
    (fun k=>shift (branchCenter k) '' branchRoom s s)
    (fun k=>shift (branchCenter k) '' (M k).Q) S
    (Tn.omega ×ˢ ball (0:ℂ) Tn.radius)
    (fun k=>translated_smooth (branchCenter k) (M k))
    (fun k=>translated_initial (branchCenter k) (M k))
    (fun k=>(M k).compact_Q.image (shift_smooth (branchCenter k)).continuous)
    (fun k=>image_mono (M k).Q_sub) hplace hdisj'
    (fun k t p hp=>⟨(translated_outside (branchCenter k) (M k) t).1 hp,
      (translated_outside (branchCenter k) (M k) t).2 hp⟩)
    (fun k=>translated_axis (branchCenter k) (M k))
  have hpath : ∀ k t,t∈Icc (0:ℝ) 1 → ∀ p,p∈(M k).V →
      secondStageMap Tn K A.K t (shift (branchCenter k) p)=
        branchMap P k (triangularPath (selectedChange Tn P J k) t p) := by
    intro k t ht p hp
    have hpr := (M k).V_sub hp
    have himg := ((M k).preserves t).1 hpr
    have himgη : (M k).Psi t p∈branchCore η :=
      ⟨ball_subset_closedBall (ball_subset_ball hsη himg.1),
        ball_subset_closedBall (ball_subset_ball hsη himg.2)⟩
    change Tn.H (K 1 (A.K t (shift (branchCenter k) p)))=_
    rw [(A.room k t _ ⟨p,hpr,rfl⟩).1,translated_shift,hfirst k _ himgη,
      (M k).matching t ht p hp,ContinuousLinearEquiv.apply_symm_apply]
  have hleft : ∀ i p,p∈branchCore ε →
      secondStageMap Tn K A.K 1 (shift i.val.val.1 p)=
        H0 (P.normal_form i) (p.1,reflection (J i).left_jet.change p.2) := by
    intro i p hp
    have h := hpath (i,false) 1 ⟨by norm_num,le_rfl⟩ p ((M (i,false)).core_sub hp)
    change secondStageMap Tn K A.K 1 (shift i.val.val.1 p)=
      H0 (P.normal_form i) (triangularPath (J i).left_jet.change 1 p) at h
    exact h.trans (congrArg (H0 (P.normal_form i))
      (triangularPath_after_formula (J i).left_jet.change 1 le_rfl p.1 p.2))
  have hright : ∀ i p,p∈branchCore ε →
      secondStageMap Tn K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) (p.1,reflection (J i).right_jet.change p.2) := by
    intro i p hp
    have h := hpath (i,true) 1 ⟨by norm_num,le_rfl⟩ p ((M (i,true)).core_sub hp)
    change secondStageMap Tn K A.K 1 (shift i.val.val.2 p)=
      H1 (P.normal_form i) (triangularPath (J i).right_jet.change 1 p) at h
    exact h.trans (congrArg (H1 (P.normal_form i))
      (triangularPath_after_formula (J i).right_jet.change 1 le_rfl p.1 p.2))
  have hchart : ∀ i p,p∈branchCore ε →
      (p.1,reflection (J i).left_jet.change p.2)∈(P.normal_form i).chart.target ∧
      (reflection (J i).right_jet.change p.2,p.1)∈(P.normal_form i).chart.target := by
    intro i p hp
    have ht : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
    have hlp := ((M (i,false)).preserves 1).1 ((M (i,false)).V_sub ((M (i,false)).core_sub hp))
    have hrp := ((M (i,true)).preserves 1).1 ((M (i,true)).V_sub ((M (i,true)).core_sub hp))
    have hld := (J i).left_domain ⟨hlp.1.trans_le hsδ,hlp.2.trans_le hsρ⟩
    have hrd := (J i).right_domain ⟨hrp.1.trans_le hsδ,hrp.2.trans_le hsρ⟩
    have heL := (M (i,false)).matching 1 ht p ((M (i,false)).core_sub hp)
    have heR := (M (i,true)).matching 1 ht p ((M (i,true)).core_sub hp)
    change (M (i,false)).Psi 1 p=(J i).left_jet.change.Lambda.symm
      (triangularPath (J i).left_jet.change 1 p) at heL
    change (M (i,true)).Psi 1 p=(J i).right_jet.change.Lambda.symm
      (triangularPath (J i).right_jet.change 1 p) at heR
    have hcL := (J i).left_chart hld
    have hcR := (J i).right_chart hrd
    rw [heL,ContinuousLinearEquiv.apply_symm_apply,
      triangularPath_after_formula (J i).left_jet.change 1 le_rfl p.1 p.2] at hcL
    change (((J i).right_jet.change.Lambda ((M (i,true)).Psi 1 p)).2,
      ((J i).right_jet.change.Lambda ((M (i,true)).Psi 1 p)).1)∈_ at hcR
    rw [heR,ContinuousLinearEquiv.apply_symm_apply,
      triangularPath_after_formula (J i).right_jet.change 1 le_rfl p.1 p.2] at hcR
    exact ⟨hcL,hcR⟩
  refine ⟨s,ε,hs,hsa,hsb,hsη,hε,hεs,M,A,hpath,hleft,hright,hchart,?_⟩
  intro i p hp q hq
  rw [hleft i p hp,hright i q hq]
  constructor
  · intro he
    change (P.normal_form i).chart.symm (p.1,reflection (J i).left_jet.change p.2)=
      (P.normal_form i).chart.symm (reflection (J i).right_jet.change q.2,q.1) at he
    have heq := (P.normal_form i).chart.toPartialEquiv.symm.injOn
      (hchart i p hp).1 (hchart i q hq).2 he
    apply Prod.ext
    · exact (congrArg Prod.snd heq).symm
    · have hv := congrArg (fun v:ℂ × ℂ=>reflection (J i).right_jet.change v.1) heq
      simpa only [reflection_involution] using hv.symm
  · intro hqeq
    subst q
    change (P.normal_form i).chart.symm (p.1,reflection (J i).left_jet.change p.2)=
      (P.normal_form i).chart.symm
        (reflection (J i).right_jet.change (reflection (J i).right_jet.change p.1),
          reflection (J i).left_jet.change p.2)
    rw [reflection_involution]

end Poincare4D.ActualSelectedTriangularNormalization
#print axioms Poincare4D.ActualSelectedTriangularNormalization.second_stage_for_given_endpoint
