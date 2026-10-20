import SurgeryUnionHomeomorph
import JointChartBallInterior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts ActualRadialOuterCollarAgreement
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
  (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
  (hq : J.interior.k q=2)
variable {ρ : ℝ} (hρ : 0<ρ) (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
  {F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq) (safeSlab (indexTwoChart (J.interior.D q) hq) ρ) (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ)}
  (Φ : ActualRadialExteriorFlow F)

/-- Genuine original-J branch agreement on the ENTIRE open intersection.
The radial ODE theorem supplies this equality; it is not an input. -/
theorem joint_branches_agree (x : incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
    (hx : x.val∈incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (exteriorComplementHomeomorph hρ hρr Φ D₀ x).val=
      (localComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ⟨x.val,hx⟩).val := by
  have hcollar : x.val∈incomingOuterCollar (indexTwoChart (J.interior.D q) hq) ρ := by
    rw [←incoming_overlap_eq hρ hρr]
    exact ⟨x.property,hx⟩
  apply Subtype.ext
  rw [exteriorComplementHomeomorph_apply_val,localComplementHomeomorph_apply_val]
  exact joint_endpoint_eq_local_complement_on_outer_collar J q hq hρ hρr F Φ x.val hcollar

/-- Inverse compatibility follows from true norm preservation, forward
overlap agreement and injectivity of the actual exterior transport. -/
theorem joint_inverse_branches_agree (y : outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
    (hy : y.val∈outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((exteriorComplementHomeomorph hρ hρr Φ D₀).symm y).val=
      ((localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).symm ⟨y.val,hy⟩).val := by
  let z := (localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).symm ⟨y.val,hy⟩
  have hz : z.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
    (localComplement_exterior_iff hρ hρr z).mp (by
      dsimp [z]
      rw [Homeomorph.apply_symm_apply]
      exact y.property)
  have he : exteriorComplementHomeomorph hρ hρr Φ D₀ ⟨z.val,hz⟩=y := by
    apply Subtype.ext
    exact (joint_branches_agree D₀ J q hq hρ hρr Φ ⟨z.val,hz⟩ z.property).trans
      (congrArg (fun w : outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)=>w.val)
        ((localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).apply_symm_apply ⟨y.val,hy⟩))
  have hinv := congrArg (exteriorComplementHomeomorph hρ hρr Φ D₀).symm he
  rw [Homeomorph.symm_apply_apply] at hinv
  exact (congrArg (fun w : incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)=>w.val) hinv).symm

theorem joint_surgeryForward_local (x : incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ))
    (hx : x.val∈incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (surgeryForward hρ hρr Φ D₀ x).val=(localComplementHomeomorph (indexTwoChart (J.interior.D q) hq) ⟨x.val,hx⟩).val := by
  by_cases he : x.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
  · rw [surgeryForward_exterior hρ hρr Φ D₀ x he]
    exact joint_branches_agree D₀ J q hq hρ hρr Φ ⟨x.val,he⟩ hx
  · simp only [surgeryForward,dite_eq_right he]

theorem joint_surgeryBackward_local (y : outgoingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ))
    (hy : y.val∈outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (surgeryBackward hρ hρr Φ D₀ y).val=((localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).symm ⟨y.val,hy⟩).val := by
  by_cases he : y.val∈outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
  · rw [surgeryBackward_exterior hρ hρr Φ D₀ y he]
    exact joint_inverse_branches_agree D₀ J q hq hρ hρr Φ ⟨y.val,he⟩ hy
  · simp only [surgeryBackward,dite_eq_right he]

/-- Continuity is proved on the two genuine relatively open source regions. -/
theorem joint_surgeryForward_continuous : Continuous (surgeryForward hρ hρr Φ D₀) := by
  let S := incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ)
  let A : Set S := Subtype.val ⁻¹' incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
  let B : Set S := Subtype.val ⁻¹' incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
  have hA : IsOpen A := (isOpen_incomingExterior hρ hρr).preimage continuous_subtype_val
  have hB : IsOpen B := (isOpen_incomingLocal (indexTwoChart (J.interior.D q) hq)).preimage continuous_subtype_val
  have hcover : A∪B=univ := Set.eq_univ_of_forall (fun x=>x.property)
  have he : ContinuousOn (fun x : S=>(surgeryForward hρ hρr Φ D₀ x).val.val) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : A=>(surgeryForward hρ hρr Φ D₀ z.val).val.val)
    have hi : Continuous (fun z : A=>(⟨z.val.val,z.property⟩ : incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := continuous_subtype_val.comp (continuous_subtype_val.comp
      ((exteriorComplementHomeomorph hρ hρr Φ D₀).continuous.comp hi))
    have heq : (fun z : A=>(surgeryForward hρ hρr Φ D₀ z.val).val.val)=
        (fun z : A=>(exteriorComplementHomeomorph hρ hρr Φ D₀ ⟨z.val.val,z.property⟩).val.val) := by
      funext z
      exact congrArg Subtype.val (surgeryForward_exterior hρ hρr Φ D₀ z.val z.property)
    rw [heq]
    exact hc
  have hl : ContinuousOn (fun x : S=>(surgeryForward hρ hρr Φ D₀ x).val.val) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : B=>(surgeryForward hρ hρr Φ D₀ z.val).val.val)
    have hi : Continuous (fun z : B=>(⟨z.val.val,z.property⟩ : incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := continuous_subtype_val.comp (continuous_subtype_val.comp
      ((localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).continuous.comp hi))
    have heq : (fun z : B=>(surgeryForward hρ hρr Φ D₀ z.val).val.val)=
        (fun z : B=>(localComplementHomeomorph (indexTwoChart (J.interior.D q) hq) ⟨z.val.val,z.property⟩).val.val) := by
      funext z
      exact congrArg Subtype.val (joint_surgeryForward_local D₀ J q hq hρ hρr Φ z.val z.property)
    rw [heq]
    exact hc
  have hc : Continuous (fun x : S=>(surgeryForward hρ hρr Φ D₀ x).val.val) := by
    rw [←continuousOn_univ,←hcover]
    exact he.union_of_isOpen hl hA hB
  exact (hc.subtype_mk _).subtype_mk _

/-- Inverse continuity is proved on the two genuine target opens, using
the derived inverse agreement on all their overlap. -/
theorem joint_surgeryBackward_continuous : Continuous (surgeryBackward hρ hρr Φ D₀) := by
  let S := outgoingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ)
  let A : Set S := Subtype.val ⁻¹' outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
  let B : Set S := Subtype.val ⁻¹' outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
  have hA : IsOpen A := (isOpen_outgoingExterior hρ hρr).preimage continuous_subtype_val
  have hB : IsOpen B := (isOpen_outgoingLocal (indexTwoChart (J.interior.D q) hq)).preimage continuous_subtype_val
  have hcover : A∪B=univ := Set.eq_univ_of_forall (fun x=>x.property)
  have he : ContinuousOn (fun y : S=>(surgeryBackward hρ hρr Φ D₀ y).val.val) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : A=>(surgeryBackward hρ hρr Φ D₀ z.val).val.val)
    have hi : Continuous (fun z : A=>(⟨z.val.val,z.property⟩ : outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := continuous_subtype_val.comp (continuous_subtype_val.comp
      ((exteriorComplementHomeomorph hρ hρr Φ D₀).symm.continuous.comp hi))
    have heq : (fun z : A=>(surgeryBackward hρ hρr Φ D₀ z.val).val.val)=
        (fun z : A=>((exteriorComplementHomeomorph hρ hρr Φ D₀).symm ⟨z.val.val,z.property⟩).val.val) := by
      funext z
      exact congrArg Subtype.val (surgeryBackward_exterior hρ hρr Φ D₀ z.val z.property)
    rw [heq]
    exact hc
  have hl : ContinuousOn (fun y : S=>(surgeryBackward hρ hρr Φ D₀ y).val.val) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : B=>(surgeryBackward hρ hρr Φ D₀ z.val).val.val)
    have hi : Continuous (fun z : B=>(⟨z.val.val,z.property⟩ : outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := continuous_subtype_val.comp (continuous_subtype_val.comp
      ((localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).symm.continuous.comp hi))
    have heq : (fun z : B=>(surgeryBackward hρ hρr Φ D₀ z.val).val.val)=
        (fun z : B=>((localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).symm ⟨z.val.val,z.property⟩).val.val) := by
      funext z
      exact congrArg Subtype.val (joint_surgeryBackward_local D₀ J q hq hρ hρr Φ z.val z.property)
    rw [heq]
    exact hc
  have hc : Continuous (fun y : S=>(surgeryBackward hρ hρr Φ D₀ y).val.val) := by
    rw [←continuousOn_univ,←hcover]
    exact he.union_of_isOpen hl hA hB
  exact (hc.subtype_mk _).subtype_mk _

/-- Actual critical-surgery complement gluing on the literal union of the
two proved open regions, with the true inverse and no agreement input. -/
def jointSurgeryUnionHomeomorph :
    incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ) ≃ₜ outgoingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ) where
  toFun := surgeryForward hρ hρr Φ D₀
  invFun := surgeryBackward hρ hρr Φ D₀
  left_inv := surgeryBackward_forward hρ hρr Φ D₀
  right_inv := surgeryForward_backward hρ hρr Φ D₀
  continuous_toFun := joint_surgeryForward_continuous D₀ J q hq hρ hρr Φ
  continuous_invFun := joint_surgeryBackward_continuous D₀ J q hq hρ hρr Φ

theorem jointSurgeryUnionHomeomorph_apply_exterior (x : incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ))
    (hx : x.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val.val=
      Φ.flow x.val.val ((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-(g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))) :=
  congrArg Subtype.val (surgeryForward_exterior hρ hρr Φ D₀ x hx)

theorem jointSurgeryUnionHomeomorph_symm_apply_exterior (y : outgoingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ))
    (hy : y.val∈outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val=
      Φ.flow y.val.val (-((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-(g q.val-handleHeight (indexTwoChart (J.interior.D q) hq)))) :=
  congrArg Subtype.val (surgeryBackward_exterior hρ hρr Φ D₀ y hy)

theorem jointSurgeryUnionHomeomorph_apply_local (x : incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ))
    (hx : x.val∈incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val.val=
      (actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2) ⟨x.val,hx.1⟩).val.val :=
  congrArg Subtype.val (joint_surgeryForward_local D₀ J q hq hρ hρr Φ x hx)

theorem jointSurgeryUnionHomeomorph_symm_apply_local (y : outgoingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ))
    (hy : y.val∈outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val=
      ((actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2)).symm ⟨y.val,hy.1⟩).val.val :=
  congrArg Subtype.val (joint_surgeryBackward_local D₀ J q hq hρ hρr Φ y hy)

theorem jointSurgeryUnionHomeomorph_exterior_iff (x : incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ)) :
    (jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val∈outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ↔
      x.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
  surgeryForward_exterior_iff hρ hρr Φ D₀ x

/-- Both local regions are exact inverse images, so no unmatched extra
piece of either global branch can enter the opposite overlap. -/
theorem jointSurgeryUnionHomeomorph_local_iff (x : incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ)) :
    (jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val∈outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ↔
      x.val∈incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) := by
  constructor
  · intro hy
    have he := joint_surgeryBackward_local D₀ J q hq hρ hρr Φ
      (surgeryForward hρ hρr Φ D₀ x) hy
    rw [surgeryBackward_forward hρ hρr Φ D₀] at he
    rw [he]
    exact ((localComplementHomeomorph (indexTwoChart (J.interior.D q) hq)).symm
      ⟨(surgeryForward hρ hρr Φ D₀ x).val,hy⟩).property
  · intro hx
    change (surgeryForward hρ hρr Φ D₀ x).val∈outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
    rw [joint_surgeryForward_local D₀ J q hq hρ hρr Φ x hx]
    exact (localComplementHomeomorph (indexTwoChart (J.interior.D q) hq) ⟨x.val,hx⟩).property

theorem jointSurgeryUnionHomeomorph_overlap_iff (x : incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ)) :
    (jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val∈
        outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ∩ outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ↔
      x.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ∩ incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
  and_congr (jointSurgeryUnionHomeomorph_exterior_iff D₀ J q hq hρ hρr Φ x)
    (jointSurgeryUnionHomeomorph_local_iff D₀ J q hq hρ hρr Φ x)

/-- The glued map preserves BOTH original physical-end sets by iff.
On the local-only piece, the genuine rb ball misses those ends. -/
theorem jointSurgeryUnionHomeomorph_ends (x : incomingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ)) :
    ((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (bottom (U:Set P)) ↔
      x.val.val∈range (bottom (U:Set P))) ∧
    ((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (top (U:Set P)) ↔
      x.val.val∈range (top (U:Set P))) := by
  by_cases hx : x.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)
  · rw [jointSurgeryUnionHomeomorph_apply_exterior D₀ J q hq hρ hρr Φ x hx]
    exact Φ.ends x.val.val ((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-(g q.val-handleHeight (indexTwoChart (J.interior.D q) hq)))
  · have hy : (jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val∉
        outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
      mt (jointSurgeryUnionHomeomorph_exterior_iff D₀ J q hq hρ hρr Φ x).mp hx
    have hxb : x.val.val∈closedChartBall (indexTwoChart (J.interior.D q) hq) (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ) := by
      simpa only [incomingExterior,mem_ofPred_eq,not_not] using hx
    have hyb : (jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈
        closedChartBall (indexTwoChart (J.interior.D q) hq) (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ) := by
      simpa only [outgoingExterior,mem_ofPred_eq,not_not] using hy
    have hd := disjoint_left.mp (joint_closedChartBall_disjoint_ends J q hq hρ hρr)
    exact ⟨iff_of_false (fun h=>hd hyb (Or.inl h)) (fun h=>hd hxb (Or.inl h)),
      iff_of_false (fun h=>hd hyb (Or.inr h)) (fun h=>hd hxb (Or.inr h))⟩

theorem jointSurgeryUnionHomeomorph_symm_ends (y : outgoingUnion (Dq:=(indexTwoChart (J.interior.D q) hq)) (ρ:=ρ)) :
    (((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (bottom (U:Set P)) ↔
      y.val.val∈range (bottom (U:Set P))) ∧
    (((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (top (U:Set P)) ↔
      y.val.val∈range (top (U:Set P))) := by
  have he := jointSurgeryUnionHomeomorph_ends D₀ J q hq hρ hρr Φ
    ((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ).symm y)
  rw [Homeomorph.apply_symm_apply] at he
  exact ⟨he.1.symm,he.2.symm⟩

end Poincare4D.ActualGlobalCriticalSurgeryComplement
