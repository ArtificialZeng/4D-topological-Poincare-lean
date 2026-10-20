import SurgeryOpenRegions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualCriticalComplementInverse ActualSmoothMorseNormalProducts
open ActualRadialOuterCollarAgreement ActualCriticalSmoothComplementTransport
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F) (D₀ : OriginalMorseData U g f₀ f₁)

/-- Only literal subtype reassociation identifies the canonical endpoint
complement with the original attaching/belt levels; the upper equality uses
the proved `handleHeight=handleRadius^2`. -/
def exteriorComplementHomeomorph :
    incomingExterior Dq (ρ:=ρ) ≃ₜ outgoingExterior Dq (ρ:=ρ) := by
  let hi : incomingExterior Dq (ρ:=ρ) ≃ₜ
      originalLevelComplement Dq ρ (c-handleHeight Dq) :=
    { toFun := fun x=>⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x=>⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let ho : originalLevelComplement Dq ρ (c+handleHeight Dq/2) ≃ₜ
      outgoingExterior Dq (ρ:=ρ) :=
    { toFun := fun y=>⟨⟨y.val,by
        rw [←handleHeight_eq_radius_sq Dq]
        exact y.property.1⟩,y.property.2⟩
      invFun := fun y=>⟨y.val.val,by
        rw [handleHeight_eq_radius_sq Dq]
        exact y.val.property,y.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl
      continuous_toFun := by
        apply continuous_induced_rng.mpr
        apply continuous_induced_rng.mpr
        exact continuous_subtype_val
      continuous_invFun := by
        have hc : Continuous (fun y : outgoingExterior Dq (ρ:=ρ)=>y.val.val) :=
          continuous_subtype_val.comp continuous_subtype_val
        exact hc.subtype_mk (fun y=>⟨by
          rw [handleHeight_eq_radius_sq Dq]
          exact y.val.property,y.property⟩) }
  exact hi.trans ((protectedComplementHomeomorph Φ D₀ hρ hρr).trans ho)

@[simp] theorem exteriorComplementHomeomorph_apply_val (x : incomingExterior Dq (ρ:=ρ)) :
    (exteriorComplementHomeomorph hρ hρr Φ D₀ x).val.val=
      Φ.flow x.val.val ((c+handleHeight Dq/2)-(c-handleHeight Dq)) := rfl

@[simp] theorem exteriorComplementHomeomorph_symm_apply_val (y : outgoingExterior Dq (ρ:=ρ)) :
    ((exteriorComplementHomeomorph hρ hρr Φ D₀).symm y).val.val=
      Φ.flow y.val.val (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) := rfl

/-- The actual global branch on its open domain, and the actual local branch
on the remaining part of the literal union. -/
def surgeryForward (x : incomingUnion (Dq:=Dq) (ρ:=ρ)) : outgoingUnion (Dq:=Dq) (ρ:=ρ) :=
  if hx : x.val∈incomingExterior Dq (ρ:=ρ) then
    ⟨(exteriorComplementHomeomorph hρ hρr Φ D₀ ⟨x.val,hx⟩).val,
      Or.inl (exteriorComplementHomeomorph hρ hρr Φ D₀ ⟨x.val,hx⟩).property⟩
  else
    ⟨(localComplementHomeomorph Dq ⟨x.val,x.property.resolve_left hx⟩).val,
      Or.inr (localComplementHomeomorph Dq ⟨x.val,x.property.resolve_left hx⟩).property⟩

def surgeryBackward (y : outgoingUnion (Dq:=Dq) (ρ:=ρ)) : incomingUnion (Dq:=Dq) (ρ:=ρ) :=
  if hy : y.val∈outgoingExterior Dq (ρ:=ρ) then
    ⟨((exteriorComplementHomeomorph hρ hρr Φ D₀).symm ⟨y.val,hy⟩).val,
      Or.inl ((exteriorComplementHomeomorph hρ hρr Φ D₀).symm ⟨y.val,hy⟩).property⟩
  else
    ⟨((localComplementHomeomorph Dq).symm ⟨y.val,y.property.resolve_left hy⟩).val,
      Or.inr ((localComplementHomeomorph Dq).symm ⟨y.val,y.property.resolve_left hy⟩).property⟩

theorem surgeryForward_exterior (x : incomingUnion (Dq:=Dq) (ρ:=ρ))
    (hx : x.val∈incomingExterior Dq (ρ:=ρ)) :
    (surgeryForward hρ hρr Φ D₀ x).val=
      (exteriorComplementHomeomorph hρ hρr Φ D₀ ⟨x.val,hx⟩).val := by
  simp only [surgeryForward,dite_eq_left hx]

theorem surgeryBackward_exterior (y : outgoingUnion (Dq:=Dq) (ρ:=ρ))
    (hy : y.val∈outgoingExterior Dq (ρ:=ρ)) :
    (surgeryBackward hρ hρr Φ D₀ y).val=
      ((exteriorComplementHomeomorph hρ hρr Φ D₀).symm ⟨y.val,hy⟩).val := by
  simp only [surgeryBackward,dite_eq_left hy]

theorem surgeryBackward_forward (x : incomingUnion (Dq:=Dq) (ρ:=ρ)) :
    surgeryBackward hρ hρr Φ D₀ (surgeryForward hρ hρr Φ D₀ x)=x := by
  by_cases hx : x.val∈incomingExterior Dq (ρ:=ρ)
  · have hy : (surgeryForward hρ hρr Φ D₀ x).val∈outgoingExterior Dq (ρ:=ρ) := by
      rw [surgeryForward_exterior hρ hρr Φ D₀ x hx]
      exact (exteriorComplementHomeomorph hρ hρr Φ D₀ ⟨x.val,hx⟩).property
    apply Subtype.ext
    rw [surgeryBackward_exterior hρ hρr Φ D₀ _ hy]
    simp only [surgeryForward,dite_eq_left hx]
    exact congrArg (fun z : incomingExterior Dq (ρ:=ρ)=>z.val)
      ((exteriorComplementHomeomorph hρ hρr Φ D₀).symm_apply_apply ⟨x.val,hx⟩)
  · have hy : (surgeryForward hρ hρr Φ D₀ x).val∉outgoingExterior Dq (ρ:=ρ) := by
      simp only [surgeryForward,dite_eq_right hx]
      exact mt (localComplement_exterior_iff hρ hρr ⟨x.val,x.property.resolve_left hx⟩).mp hx
    apply Subtype.ext
    rw [surgeryBackward,dite_eq_right hy]
    simp only [surgeryForward,dite_eq_right hx]
    exact congrArg (fun z : incomingLocal Dq (ρ:=ρ)=>z.val)
      ((localComplementHomeomorph Dq).symm_apply_apply ⟨x.val,x.property.resolve_left hx⟩)

theorem surgeryForward_backward (y : outgoingUnion (Dq:=Dq) (ρ:=ρ)) :
    surgeryForward hρ hρr Φ D₀ (surgeryBackward hρ hρr Φ D₀ y)=y := by
  by_cases hy : y.val∈outgoingExterior Dq (ρ:=ρ)
  · have hx : (surgeryBackward hρ hρr Φ D₀ y).val∈incomingExterior Dq (ρ:=ρ) := by
      rw [surgeryBackward_exterior hρ hρr Φ D₀ y hy]
      exact ((exteriorComplementHomeomorph hρ hρr Φ D₀).symm ⟨y.val,hy⟩).property
    apply Subtype.ext
    rw [surgeryForward_exterior hρ hρr Φ D₀ _ hx]
    simp only [surgeryBackward,dite_eq_left hy]
    exact congrArg (fun z : outgoingExterior Dq (ρ:=ρ)=>z.val)
      ((exteriorComplementHomeomorph hρ hρr Φ D₀).apply_symm_apply ⟨y.val,hy⟩)
  · have hx : (surgeryBackward hρ hρr Φ D₀ y).val∉incomingExterior Dq (ρ:=ρ) := by
      simp only [surgeryBackward,dite_eq_right hy]
      have he := localComplement_exterior_iff hρ hρr
        ((localComplementHomeomorph Dq).symm ⟨y.val,y.property.resolve_left hy⟩)
      rw [Homeomorph.apply_symm_apply] at he
      exact mt he.mpr hy
    apply Subtype.ext
    rw [surgeryForward,dite_eq_right hx]
    simp only [surgeryBackward,dite_eq_right hy]
    exact congrArg (fun z : outgoingLocal Dq (ρ:=ρ)=>z.val)
      ((localComplementHomeomorph Dq).apply_symm_apply ⟨y.val,y.property.resolve_left hy⟩)

/-- The exterior branch is the existing canonical complement map on the
same physical points, after the literal endpoint subtype identification. -/
theorem exteriorComplementHomeomorph_eq_canonical_val (x : incomingExterior Dq (ρ:=ρ)) :
    (exteriorComplementHomeomorph hρ hρr Φ D₀ x).val.val=
      (canonicalComplementHomeomorph hρ hρr Φ D₀ ⟨x.val,x.property⟩).val.val := rfl

theorem exteriorComplementHomeomorph_ends (x : incomingExterior Dq (ρ:=ρ)) :
    ((exteriorComplementHomeomorph hρ hρr Φ D₀ x).val.val∈range (bottom (U:Set P)) ↔
      x.val.val∈range (bottom (U:Set P))) ∧
    ((exteriorComplementHomeomorph hρ hρr Φ D₀ x).val.val∈range (top (U:Set P)) ↔
      x.val.val∈range (top (U:Set P))) :=
  Φ.ends x.val.val ((c+handleHeight Dq/2)-(c-handleHeight Dq))

/-- The literal exterior regions correspond in BOTH directions under the
actual union maps, including local points on either side of the rb sphere. -/
theorem surgeryForward_exterior_iff (x : incomingUnion (Dq:=Dq) (ρ:=ρ)) :
    (surgeryForward hρ hρr Φ D₀ x).val∈outgoingExterior Dq (ρ:=ρ) ↔
      x.val∈incomingExterior Dq (ρ:=ρ) := by
  by_cases hx : x.val∈incomingExterior Dq (ρ:=ρ)
  · refine ⟨fun _=>hx,fun _=>?_⟩
    rw [surgeryForward_exterior hρ hρr Φ D₀ x hx]
    exact (exteriorComplementHomeomorph hρ hρr Φ D₀ ⟨x.val,hx⟩).property
  · refine ⟨fun hy=>?_,fun h=>False.elim (hx h)⟩
    simp only [surgeryForward,dite_eq_right hx] at hy
    exact False.elim (hx ((localComplement_exterior_iff hρ hρr
      ⟨x.val,x.property.resolve_left hx⟩).mp hy))

theorem surgeryBackward_exterior_iff (y : outgoingUnion (Dq:=Dq) (ρ:=ρ)) :
    (surgeryBackward hρ hρr Φ D₀ y).val∈incomingExterior Dq (ρ:=ρ) ↔
      y.val∈outgoingExterior Dq (ρ:=ρ) := by
  have he := surgeryForward_exterior_iff hρ hρr Φ D₀ (surgeryBackward hρ hρr Φ D₀ y)
  rw [surgeryForward_backward hρ hρr Φ D₀] at he
  exact he.symm

end Poincare4D.ActualGlobalCriticalSurgeryComplement
