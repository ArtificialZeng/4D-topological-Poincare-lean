import ClosedTubeImages
import JointSurgeryUnionHomeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualLiteralCriticalTubeComplements
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles
open OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)

/-- The actual original point and inherited topology are unchanged. -/
def incomingLiteralToUnion : incomingTubeComplement Dq (ρ:=ρ) ≃ₜ incomingUnion (Dq:=Dq) (ρ:=ρ) :=
  (Homeomorph.setCongr (incomingUnion_eq_tubeComplement hρ hρr)).symm

def outgoingLiteralToUnion : outgoingTubeComplement Dq (ρ:=ρ) ≃ₜ outgoingUnion (Dq:=Dq) (ρ:=ρ) :=
  (Homeomorph.setCongr (outgoingUnion_eq_tubeComplement hρ hρr)).symm

@[simp] theorem incomingLiteralToUnion_val (x : incomingTubeComplement Dq (ρ:=ρ)) :
    (incomingLiteralToUnion hρ hρr x).val=x.val := rfl

@[simp] theorem outgoingLiteralToUnion_val (y : outgoingTubeComplement Dq (ρ:=ρ)) :
    (outgoingLiteralToUnion hρ hρr y).val=y.val := rfl

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped
variable {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
  (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
  (hq : J.interior.k q=2)

variable (hρ : 0<ρ) (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
  {F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq)
    (safeSlab (indexTwoChart (J.interior.D q) hq) ρ)
    (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ)}
  (Φ : ActualRadialExteriorFlow F)

/-- The actual surgery-complement homeomorphism between the ENTIRE original
levels with the literal CLOSED original attaching/belt sub-tubes removed.
Only the proved exact-set identifications transport the actual union map. -/
def literalTubeComplementHomeomorph :
    incomingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ≃ₜ
      outgoingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
  (incomingLiteralToUnion hρ hρr).trans
    ((jointSurgeryUnionHomeomorph D₀ J q hq hρ hρr Φ).trans
      (outgoingLiteralToUnion hρ hρr).symm)

theorem literalTubeComplementHomeomorph_apply_exterior
    (x : incomingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
    (hx : x.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ x).val.val=
      Φ.flow x.val.val ((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-
        (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))) :=
  jointSurgeryUnionHomeomorph_apply_exterior D₀ J q hq hρ hρr Φ
    (incomingLiteralToUnion hρ hρr x) hx

theorem literalTubeComplementHomeomorph_symm_apply_exterior
    (y : outgoingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
    (hy : y.val∈outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val=
      Φ.flow y.val.val (-((g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)-
        (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq)))) :=
  jointSurgeryUnionHomeomorph_symm_apply_exterior D₀ J q hq hρ hρr Φ
    (outgoingLiteralToUnion hρ hρr y) hy

theorem literalTubeComplementHomeomorph_apply_local
    (x : incomingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
    (hx : x.val∈incomingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ x).val.val=
      (actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2)
        ⟨x.val,hx.1⟩).val.val :=
  jointSurgeryUnionHomeomorph_apply_local D₀ J q hq hρ hρr Φ
    (incomingLiteralToUnion hρ hρr x) hx

theorem literalTubeComplementHomeomorph_symm_apply_local
    (y : outgoingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
    (hy : y.val∈outgoingLocal (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val=
      ((actualMorseComplementHomeomorph (indexTwoChart (J.interior.D q) hq) (ρ/2)).symm
        ⟨y.val,hy.1⟩).val.val :=
  jointSurgeryUnionHomeomorph_symm_apply_local D₀ J q hq hρ hρr Φ
    (outgoingLiteralToUnion hρ hρr y) hy

theorem literalTubeComplementHomeomorph_ends
    (x : incomingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (bottom (U:Set P)) ↔
      x.val.val∈range (bottom (U:Set P))) ∧
    ((literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (top (U:Set P)) ↔
      x.val.val∈range (top (U:Set P))) :=
  jointSurgeryUnionHomeomorph_ends D₀ J q hq hρ hρr Φ (incomingLiteralToUnion hρ hρr x)

theorem literalTubeComplementHomeomorph_symm_ends
    (y : outgoingTubeComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (((literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (bottom (U:Set P)) ↔
      y.val.val∈range (bottom (U:Set P))) ∧
    (((literalTubeComplementHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (top (U:Set P)) ↔
      y.val.val∈range (top (U:Set P))) :=
  jointSurgeryUnionHomeomorph_symm_ends D₀ J q hq hρ hρr Φ (outgoingLiteralToUnion hρ hρr y)

end Poincare4D.ActualLiteralCriticalTubeComplements
