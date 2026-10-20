import LiteralTubeComplementHomeomorph
import SameChartSmoothConjugation
import ActualFullLevelSmoothFactor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothLiteralCriticalComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ActualLiteralCriticalTubeComplements ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles
open OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ σ : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)

/-- Only the proved original height identity changes the upper-level proof. -/
def upperLevelToBelt (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
    FullLevel U g (c+handleHeight Dq/2) ≃ₜ BeltLevel Dq where
  toFun x := ⟨x.val,by rw [←handleHeight_eq_radius_sq Dq];exact x.property⟩
  invFun x := ⟨x.val,by rw [handleHeight_eq_radius_sq Dq];exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hc : Continuous (fun x : FullLevel U g (c+handleHeight Dq/2)=>x.val) := continuous_subtype_val
    exact hc.subtype_mk (fun x=>by rw [←handleHeight_eq_radius_sq Dq];exact x.property)
  continuous_invFun := by
    have hc : Continuous (fun y : BeltLevel Dq=>y.val) := continuous_subtype_val
    exact hc.subtype_mk (fun y=>by rw [handleHeight_eq_radius_sq Dq];exact y.property)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
@[simp] theorem upperLevelToBelt_val (x : FullLevel U g (c+handleHeight Dq/2)) :
    (upperLevelToBelt Dq x).val=x.val := rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
@[simp] theorem upperLevelToBelt_symm_val (y : BeltLevel Dq) :
    ((upperLevelToBelt Dq).symm y).val=y.val := rfl

/-- The original outgoing local complement as an inherited open subset
of the SAME canonical upper full level c+h/2. -/
def outgoingActualUpperOpen : Opens (FullLevel U g (c+handleHeight Dq/2)) :=
  ⟨upperLevelToBelt Dq ⁻¹' outgoingActualRegion Dq σ,
    (isOpen_outgoingActualRegion Dq σ).preimage (upperLevelToBelt Dq).continuous⟩

def outgoingActualUpperToLocal : outgoingActualUpperOpen Dq (σ:=σ) ≃ₜ outgoingActualOpen Dq σ :=
  (upperLevelToBelt Dq).subtype (fun _=>Iff.rfl)

def canonicalActualLocalHomeomorph : incomingActualOpen Dq σ ≃ₜ outgoingActualUpperOpen Dq (σ:=σ) :=
  (actualMorseComplementHomeomorph Dq σ).trans (outgoingActualUpperToLocal Dq (σ:=σ)).symm

variable {Dq} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)

/-- Literal closed attaching-tube complement, inherited as an OPEN subset
of the actual original lower full level. -/
def incomingLiteralOpen : Opens (FullLevel U g (c-handleHeight Dq)) :=
  ⟨incomingTubeComplement Dq (ρ:=ρ),(isClosed_closedAttachingTubeImage hρ hρr).isOpen_compl⟩

/-- The target is on c+h/2, with the original belt-tube complement pulled
back only by the point-preserving height-proof identity. -/
def outgoingLiteralOpen : Opens (FullLevel U g (c+handleHeight Dq/2)) :=
  ⟨upperLevelToBelt Dq ⁻¹' outgoingTubeComplement Dq (ρ:=ρ),
    (isClosed_closedBeltTubeImage hρ hρr).isOpen_compl.preimage (upperLevelToBelt Dq).continuous⟩

def outgoingOpenToLiteral : outgoingLiteralOpen hρ hρr ≃ₜ outgoingTubeComplement Dq (ρ:=ρ) :=
  (upperLevelToBelt Dq).subtype (fun _=>Iff.rfl)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
@[simp] theorem outgoingOpenToLiteral_val (y : outgoingLiteralOpen hρ hρr) :
    (outgoingOpenToLiteral hρ hρr y).val.val=y.val.val := rfl

section LocalAmbient
variable {EA HA A : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [TopologicalSpace HA] [TopologicalSpace A] [ChartedSpace HA A]
  {IA : ModelWithCorners ℝ EA HA}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Actual forward radial/sqrt calculus composed with the ORIGINAL smooth
chart and inverse. The only map premise is the ambient smooth inclusion j. -/
theorem actualLocalForward_ambient_smooth
    (j : A → incomingActualRegion Dq σ)
    (hj : ContMDiff IA nativeModel ∞ (fun x=>(j x).val.val)) :
    ContMDiff IA nativeModel ∞
      (fun x=>(actualMorseComplementHomeomorph Dq σ (j x)).val.val) := by
  have hj5 := (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mpr hj
  have hs := sameChart_conjugate_smooth Dq (forward (handleHeight Dq))
    (fun _ hp=>forward_mem (attachingHeight_pos Dq) hp)
    (fun _ hp=>contDiffAt_forward (attachingHeight_pos Dq) hp)
    (fun _ hp=>hp.2.2) (fun _ hp=>hp.2.2)
    (fun x=>(j x).val.val) hj5 (fun x=>(j x).property)
  simpa only [actualMorseComplementHomeomorph_apply_val] using
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp hs

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The actual inverse has its own genuine positive sqrt argument and
nonzero directions on the original outgoing region. -/
theorem actualLocalBackward_ambient_smooth
    (j : A → outgoingActualRegion Dq σ)
    (hj : ContMDiff IA nativeModel ∞ (fun x=>(j x).val.val)) :
    ContMDiff IA nativeModel ∞
      (fun x=>((actualMorseComplementHomeomorph Dq σ).symm (j x)).val.val) := by
  have hj5 := (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mpr hj
  have hs := sameChart_conjugate_smooth Dq (backward (handleHeight Dq))
    (fun _ hp=>backward_mem (attachingHeight_pos Dq) hp)
    (fun _ hp=>contDiffAt_backward (attachingHeight_pos Dq) hp)
    (fun _ hp=>hp.2.2) (fun _ hp=>hp.2.2)
    (fun x=>(j x).val.val) hj5 (fun x=>(j x).property)
  simpa only [actualMorseComplementHomeomorph_symm_apply_val] using
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp hs
end LocalAmbient

variable {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
  (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
  (hq : J.interior.k q=2)
variable (hρ : 0<ρ) (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
  {F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq)
    (safeSlab (indexTwoChart (J.interior.D q) hq) ρ)
    (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ)}
  (Φ : ActualRadialExteriorFlow F)

/-- The existing actual literal complement map on inherited original FULL
endpoint opens. This changes only the outgoing level equality proof. -/
def canonicalLiteralHomeomorph : incomingLiteralOpen hρ hρr ≃ₜ outgoingLiteralOpen hρ hρr :=
  (literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ).trans
    (outgoingOpenToLiteral hρ hρr).symm

theorem canonicalLiteralHomeomorph_apply_exterior (x : incomingLiteralOpen hρ hρr)
    (hx : x.val.val∉closedChartBall (indexTwoChart (J.interior.D q) hq)
      (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ)) :
    (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val.val=
      Φ.flow x.val.val ((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-
        (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))) :=
  literalTubeComplementHomeomorph_apply_exterior D₀ J q hq hρ hρr Φ x hx

theorem canonicalLiteralHomeomorph_symm_apply_exterior (y : outgoingLiteralOpen hρ hρr)
    (hy : y.val.val∉closedChartBall (indexTwoChart (J.interior.D q) hq)
      (barrierRadius (indexTwoChart (J.interior.D q) hq) ρ)) :
    ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val=
      Φ.flow y.val.val (-((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-
        (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq)))) :=
  literalTubeComplementHomeomorph_symm_apply_exterior D₀ J q hq hρ hρr Φ
    (outgoingOpenToLiteral hρ hρr y) hy

theorem canonicalLiteralHomeomorph_apply_local (x : incomingLiteralOpen hρ hρr)
    (hx : x.val∈incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val.val=
      (actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2)
        ⟨x.val,hx.1⟩).val.val :=
  literalTubeComplementHomeomorph_apply_local D₀ J q hq hρ hρr Φ x hx

theorem canonicalLiteralHomeomorph_symm_apply_local (y : outgoingLiteralOpen hρ hρr)
    (hy : upperLevelToBelt (indexTwoChart (J.interior.D q) hq) y.val∈
      outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val=
      ((actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2)).symm
        ⟨upperLevelToBelt (indexTwoChart (J.interior.D q) hq) y.val,hy.1⟩).val.val :=
  literalTubeComplementHomeomorph_symm_apply_local D₀ J q hq hρ hρr Φ
    (outgoingOpenToLiteral hρ hρr y) hy

theorem canonicalLiteralHomeomorph_ends (x : incomingLiteralOpen hρ hρr) :
    ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (bottom (U:Set P)) ↔
      x.val.val∈range (bottom (U:Set P))) ∧
    ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (top (U:Set P)) ↔
      x.val.val∈range (top (U:Set P))) :=
  literalTubeComplementHomeomorph_ends D₀ J q hq hρ hρr Φ x

theorem canonicalLiteralHomeomorph_symm_ends (y : outgoingLiteralOpen hρ hρr) :
    (((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (bottom (U:Set P)) ↔
      y.val.val∈range (bottom (U:Set P))) ∧
    (((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (top (U:Set P)) ↔
      y.val.val∈range (top (U:Set P))) :=
  literalTubeComplementHomeomorph_symm_ends D₀ J q hq hρ hρr Φ (outgoingOpenToLiteral hρ hρr y)

end Poincare4D.ActualSmoothLiteralCriticalComplement
