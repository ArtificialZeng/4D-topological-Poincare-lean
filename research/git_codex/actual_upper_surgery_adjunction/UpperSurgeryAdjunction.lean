import ClosedBeltBlock

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUpperSurgeryAdjunction
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualSmoothMorseNormalProducts ActualRadialExteriorPatch
open ActualLiteralCriticalTubeComplements ActualSmoothLiteralCriticalComplement
open ActualCriticalClosedTubeSeam ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles
open OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)

/-- The ORIGINAL incoming (tau*u,v) attaching map, including the whole seam. -/
def attachingBoundaryMap (w : SurgerySeam) : incomingSeamComplement Dq (ρ:=ρ) :=
  attachingSeamPoint hρ hρr w.1 w.2

theorem continuous_attachingBoundaryMap : Continuous (attachingBoundaryMap hρ hρr) := by
  have hp : Continuous (fun w : SurgerySeam=>attachingSeamParameter hρ hρr w.1 w.2) := by
    unfold attachingSeamParameter
    fun_prop
  exact ((continuous_subtype_val.comp (continuous_attachingTubeMapToSet Dq)).comp hp).subtype_mk _

/-- Genuine quotient of the unchanged closed belt block and incoming closed
complement. Only original pairs (gamma*v,u) ~ (tau*u,v) are imposed. -/
abbrev surgeryAdjunction :=
  AdjunctionSpace (beltBoundaryInclusion Dq (ρ:=ρ)) (attachingBoundaryMap hρ hρr)

abbrev incomingCopy := adjunctionLower (i:=beltBoundaryInclusion Dq (ρ:=ρ))
  (attachingBoundaryMap hρ hρr)
abbrev beltBlockCopy := adjunctionCell (beltBoundaryInclusion Dq (ρ:=ρ))
  (attachingBoundaryMap hρ hρr)

theorem surgeryAdjunction_seam (w : SurgerySeam) :
    beltBlockCopy hρ hρr (beltBoundaryInclusion Dq w)=
      incomingCopy hρ hρr (attachingBoundaryMap hρ hρr w) :=
  adjunction_coherence (beltBoundaryInclusion Dq) (attachingBoundaryMap hρ hρr) w

theorem surgeryAdjunction_isQuotientMap :
    IsQuotientMap (adjunctionMk (beltBoundaryInclusion Dq (ρ:=ρ)) (attachingBoundaryMap hρ hρr)) :=
  isQuotientMap_adjunctionMk (beltBoundaryInclusion Dq) (attachingBoundaryMap hρ hρr)

def wholeUpperUnionHomeomorph :
    (outgoingSeamComplement Dq (ρ:=ρ) ∪ range (closedBeltBlockMap hρ hρr) : Set _) ≃ₜ
      FullLevel U g (c+handleHeight Dq/2) :=
  (Homeomorph.setCongr (wholeUpper_cover hρ hρr)).trans (Homeomorph.Set.univ _)

variable [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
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

/-- Lower seam transported by the SAME actual closed-complement map. -/
def upperBoundaryMap (w : SurgerySeam) :
    outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
  closedSeamHomeomorph D₀ J q hq hρ hρr Φ (attachingBoundaryMap hρ hρr w)

theorem upperBoundaryMap_eq_original (w : SurgerySeam) :
    (upperBoundaryMap D₀ J q hq hρ hρr Φ w).val=
      closedBeltBlockMap hρ hρr (beltBoundaryInclusion (indexTwoChart (J.interior.D q) hq) w) :=
  congrArg Subtype.val (closedSeamHomeomorph_seam D₀ J q hq hρ hρr Φ w.1 w.2)

/-- The old union API applies only after actual compactness, injectivity,
boundary-only intersection and closedness have all been proved. -/
def upperBoundaryUnionHomeomorph :
    AdjunctionSpace (beltBoundaryInclusion (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
      (upperBoundaryMap D₀ J q hq hρ hρr Φ) ≃ₜ
        (outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ∪
          range (closedBeltBlockMap hρ hρr) : Set _) :=
  adjunctionHomeomorphUnionImage (beltBoundaryInclusion (indexTwoChart (J.interior.D q) hq))
    (upperBoundaryMap D₀ J q hq hρ hρr Φ) (closedBeltBlockMap hρ hρr)
    (upperBoundaryMap_eq_original D₀ J q hq hρ hρr Φ)
    (closedBeltBlockMap_injective hρ hρr) (continuous_closedBeltBlockMap hρ hρr)
    (closedBeltBlockMap_meets_complement hρ hρr)
    (isClosed_outgoingSeamComplement (indexTwoChart (J.interior.D q) hq))

/-- Actual upper-level surgery adjunction homeomorphism onto the ENTIRE
original upper full level. The source is the original incoming quotient. -/
def upperSurgeryHomeomorph : surgeryAdjunction hρ hρr ≃ₜ
    FullLevel U g (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2) :=
  (adjunctionHomeoOfLowerEquiv (beltBoundaryInclusion (indexTwoChart (J.interior.D q) hq))
    (attachingBoundaryMap hρ hρr) (closedSeamHomeomorph D₀ J q hq hρ hρr Φ)).symm.trans
      ((upperBoundaryUnionHomeomorph D₀ J q hq hρ hρr Φ).trans (wholeUpperUnionHomeomorph hρ hρr))

/-- Every incoming point evaluates by the SAME actual closed seam map. -/
theorem upperSurgeryHomeomorph_incoming
    (x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ (incomingCopy hρ hρr x)=
      (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val := by
  change (upperBoundaryUnionHomeomorph D₀ J q hq hρ hρr Φ
    (adjunctionLower (upperBoundaryMap D₀ J q hq hρ hρr Φ)
      (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x))).val=_
  exact congrArg Subtype.val (adjunctionHomeomorphUnionImage_lower
    (beltBoundaryInclusion (indexTwoChart (J.interior.D q) hq))
    (upperBoundaryMap D₀ J q hq hρ hρr Φ) (closedBeltBlockMap hρ hρr)
    (upperBoundaryMap_eq_original D₀ J q hq hρ hρr Φ)
    (closedBeltBlockMap_injective hρ hρr) (continuous_closedBeltBlockMap hρ hρr)
    (closedBeltBlockMap_meets_complement hρ hρr)
    (isClosed_outgoingSeamComplement (indexTwoChart (J.interior.D q) hq))
    (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x))

@[simp] theorem upperSurgeryHomeomorph_block
    (w : ClosedBeltBlock (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ (beltBlockCopy hρ hρr w)=
      closedBeltBlockMap hρ hρr w := rfl

theorem actual_incoming_range : range (fun x : incomingSeamComplement
      (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)=>
        (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val)=
    outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).property
  · intro hy
    exact ⟨(closedSeamHomeomorph D₀ J q hq hρ hρr Φ).symm ⟨y,hy⟩,
      congrArg Subtype.val ((closedSeamHomeomorph D₀ J q hq hρ hρr Φ).apply_symm_apply ⟨y,hy⟩)⟩

theorem actual_wholeUpper_range_pair :
    range (fun x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)=>
        (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val) ∪
      range (closedBeltBlockMap hρ hρr)=univ := by
  rw [actual_incoming_range D₀ J q hq hρ hρr Φ]
  exact wholeUpper_cover hρ hρr

/-- The actual cross-piece fibers are exactly the original seam pairs.
No extra boundary or interior identifications occur. -/
theorem actual_cross_fiber_iff
    (x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ))
    (b : ClosedBeltBlock (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val=closedBeltBlockMap hρ hρr b ↔
      ∃w : SurgerySeam,x=attachingBoundaryMap hρ hρr w ∧
        b=beltBoundaryInclusion (indexTwoChart (J.interior.D q) hq) w := by
  constructor
  · intro he
    have hb : closedBeltBlockMap hρ hρr b∈
        outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) := by
      rw [←he]
      exact (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).property
    obtain ⟨w,hw⟩ := closedBeltBlockMap_meets_complement hρ hρr b hb
    refine ⟨w,?_,hw.symm⟩
    apply (closedSeamHomeomorph D₀ J q hq hρ hρr Φ).injective
    apply Subtype.ext
    exact he.trans ((congrArg (closedBeltBlockMap hρ hρr) hw.symm).trans
      (upperBoundaryMap_eq_original D₀ J q hq hρ hρr Φ w).symm)
  · rintro ⟨w,rfl,rfl⟩
    exact upperBoundaryMap_eq_original D₀ J q hq hρ hρr Φ w

include D₀ Φ in
theorem surgeryAdjunction_t2Space : T2Space (surgeryAdjunction hρ hρr) :=
  (upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ).isEmbedding.t2Space

end Poincare4D.ActualUpperSurgeryAdjunction
