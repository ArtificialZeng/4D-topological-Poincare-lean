import SeamTubeGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalClosedTubeSeam
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ActualLiteralCriticalTubeComplements ActualSmoothLiteralCriticalComplement
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles
open OriginalSmoothSphereTubes ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g} (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)

/-- Point-preserving inclusion into the SAME old literal complement. -/
def incomingSeamInLiteral : incomingSeamComplement Dq (ρ:=ρ) ≃ₜ
    {x : incomingLiteralOpen hρ hρr // x.val∈incomingSeamComplement Dq (ρ:=ρ)} where
  toFun x := ⟨⟨x.val,incomingSeam_subset_literal hρ hρr x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def outgoingSeamInLiteral : outgoingSeamComplement Dq (ρ:=ρ) ≃ₜ
    {y : outgoingLiteralOpen hρ hρr // y.val∈outgoingSeamComplement Dq (ρ:=ρ)} where
  toFun y := ⟨⟨y.val,outgoingSeam_subset_literal hρ hρr y.property⟩,y.property⟩
  invFun y := ⟨y.val.val,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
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

theorem canonicalLiteral_exterior_iff (x : incomingLiteralOpen hρ hρr) :
    upperLevelToBelt (indexTwoChart (J.interior.D q) hq)
      (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val∈
        outgoingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ↔
      x.val∈incomingExterior (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
  jointSurgeryUnionHomeomorph_exterior_iff D₀ J q hq hρ hρr Φ (incomingLiteralToUnion hρ hρr x)

/-- Membership in the actual larger OPEN tubes corresponds for EVERY
point of the old complement. Exterior points avoid both larger tubes;
local points satisfy the exact normal-coordinate cutoff equation. -/
theorem canonicalLiteral_openTube_iff (x : incomingLiteralOpen hρ hρr) :
    x.val∈openAttachingTubeImage (indexTwoChart (J.interior.D q) hq) (seamRadius ρ) ↔
      upperLevelToBelt (indexTwoChart (J.interior.D q) hq)
        (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val∈
          openBeltTubeImage (indexTwoChart (J.interior.D q) hq)
            (seamBeltRadius (indexTwoChart (J.interior.D q) hq) ρ) := by
  let Dq := indexTwoChart (J.interior.D q) hq
  have hcover : x.val∈incomingUnion (Dq:=Dq) (ρ:=ρ) := by
    rw [incomingUnion_eq_tubeComplement hρ hρr]
    exact x.property
  rcases hcover with hx|hx
  · have hy := (canonicalLiteral_exterior_iff D₀ J q hq hρ hρr Φ x).mpr hx
    have hs : x.val∉openAttachingTubeImage Dq (seamRadius ρ) := by
      rintro ⟨w,hw,he⟩
      change ‖w.1.val‖<seamRadius ρ at hw
      exact hx (closedSeamAttaching_subset_barrier hρ hρr x.val ⟨w,hw.le,he⟩)
    have ht : upperLevelToBelt Dq (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val∉
        openBeltTubeImage Dq (seamBeltRadius Dq ρ) := by
      rintro ⟨w,hw,he⟩
      change ‖w.1.val‖<seamBeltRadius Dq ρ at hw
      exact hy (closedSeamBelt_subset_barrier hρ hρr _ ⟨w,hw.le,he⟩)
    exact iff_of_false hs ht
  · have he : upperLevelToBelt Dq (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val=
        (actualMorseComplementHomeomorph Dq (ρ/2) ⟨x.val,hx.1⟩).val := by
      apply Subtype.ext
      exact canonicalLiteralHomeomorph_apply_local D₀ J q hq hρ hρr Φ x hx
    rw [he]
    exact local_openTube_iff hρ hρr ⟨x.val,hx.1⟩

theorem canonicalLiteral_closedComplement_iff (x : incomingLiteralOpen hρ hρr) :
    x.val∈incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ↔
      (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val∈
        outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
  not_congr (canonicalLiteral_openTube_iff D₀ J q hq hρ hρr Φ x)

/-- Restriction of the SAME actual literal map by the exact proved cutoff
equivalence. Ordinary Homeomorph.subtype supplies continuity and inverse.
Both whole parameter boundaries are retained. -/
def closedSeamHomeomorph :
    incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) ≃ₜ
      outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ) :=
  (incomingSeamInLiteral hρ hρr).trans
    (((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).subtype
      (canonicalLiteral_closedComplement_iff D₀ J q hq hρ hρr Φ)).trans
        (outgoingSeamInLiteral hρ hρr).symm)

@[simp] theorem closedSeamHomeomorph_apply_val
    (x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val=
      (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ
        ⟨x.val,incomingSeam_subset_literal hρ hρr x.property⟩).val := rfl

@[simp] theorem closedSeamHomeomorph_symm_apply_val
    (y : outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((closedSeamHomeomorph D₀ J q hq hρ hρr Φ).symm y).val=
      ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm
        ⟨y.val,outgoingSeam_subset_literal hρ hρr y.property⟩).val := rfl

/-- Exact original unit-parameter seam formula, derived from the actual
radial/sqrt expression and the original tube formulas. -/
theorem canonicalLiteral_seam (u : CellBoundary 3) (v : CellBoundary 2) :
    (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ
      ⟨(attachingSeamPoint hρ hρr u v).val,
        incomingSeam_subset_literal hρ hρr (attachingSeamPoint hρ hρr u v).property⟩).val.val=
      (beltTubeMap (indexTwoChart (J.interior.D q) hq) (beltSeamParameter hρ hρr u v)).val := by
  let Dq := indexTwoChart (J.interior.D q) hq
  rw [canonicalLiteralHomeomorph_apply_local D₀ J q hq hρ hρr Φ _
    (attachingSeamPoint_local hρ hρr u v),actualMorseComplementHomeomorph_apply_val]
  change Dq.χ (splitRecombine two_le_five (forward (handleHeight Dq)
    (splitCoordinates two_le_five (Dq.χ.symm (Dq.χ
      (attachingModelPoint two_le_five (attachingNormalScale Dq)
        ((seamRadius ρ) • u.val) v))))))=
      Dq.χ (beltModelPoint two_le_five (handleRadius Dq) ((seamBeltRadius Dq ρ) • v.val) u)
  have hsrc : attachingModelPoint two_le_five (attachingNormalScale Dq)
      ((seamRadius ρ) • u.val) v∈Dq.χ.source :=
    attachingModelPoint_mem_source Dq (attachingSeamParameter hρ hρr u v)
  rw [Dq.χ.left_inv hsrc,model_forward_seam hρ hρr u v]

/-- The actual restricted homeomorphism identifies the WHOLE seam with
the original parameter swap (tau*u,v) ↦ (gamma*v,u). -/
theorem closedSeamHomeomorph_seam (u : CellBoundary 3) (v : CellBoundary 2) :
    closedSeamHomeomorph D₀ J q hq hρ hρr Φ (attachingSeamPoint hρ hρr u v)=
      beltSeamPoint hρ hρr u v := by
  apply Subtype.ext
  apply Subtype.ext
  exact canonicalLiteral_seam D₀ J q hq hρ hρr Φ u v

theorem closedSeamHomeomorph_symm_seam (u : CellBoundary 3) (v : CellBoundary 2) :
    (closedSeamHomeomorph D₀ J q hq hρ hρr Φ).symm (beltSeamPoint hρ hρr u v)=
      attachingSeamPoint hρ hρr u v := by
  rw [←closedSeamHomeomorph_seam D₀ J q hq hρ hρr Φ u v,Homeomorph.symm_apply_apply]

theorem closedSeamHomeomorph_ends
    (x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    ((closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (bottom (U:Set P)) ↔
      x.val.val∈range (bottom (U:Set P))) ∧
    ((closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val.val∈range (top (U:Set P)) ↔
      x.val.val∈range (top (U:Set P))) :=
  canonicalLiteralHomeomorph_ends D₀ J q hq hρ hρr Φ
    ⟨x.val,incomingSeam_subset_literal hρ hρr x.property⟩

theorem closedSeamHomeomorph_symm_ends
    (y : outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    (((closedSeamHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (bottom (U:Set P)) ↔
      y.val.val∈range (bottom (U:Set P))) ∧
    (((closedSeamHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val∈range (top (U:Set P)) ↔
      y.val.val∈range (top (U:Set P))) :=
  canonicalLiteralHomeomorph_symm_ends D₀ J q hq hρ hρr Φ
    ⟨y.val,outgoingSeam_subset_literal hρ hρr y.property⟩

variable
  (lo : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
    (f₁:=fun x:U=>g (top (U:Set P) x)) (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq)))
  (up : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
    (f₁:=fun x:U=>g (top (U:Set P) x)) (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2))

/-- The restriction is exactly the canonical59 diffeomorphism at every
retained point, in its actual inherited endpoint atlases. -/
theorem closedSeamHomeomorph_eq_canonicalDiffeomorph
    (x : incomingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    (closedSeamHomeomorph D₀ J q hq hρ hρr Φ x).val=
      (canonicalLiteralDiffeomorph D₀ J q hq hρ hρr Φ lo up
        ⟨x.val,incomingSeam_subset_literal hρ hρr x.property⟩).val := rfl

theorem closedSeamHomeomorph_symm_eq_canonicalDiffeomorph
    (y : outgoingSeamComplement (indexTwoChart (J.interior.D q) hq) (ρ:=ρ)) :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    ((closedSeamHomeomorph D₀ J q hq hρ hρr Φ).symm y).val=
      ((canonicalLiteralDiffeomorph D₀ J q hq hρ hρr Φ lo up).symm
        ⟨y.val,outgoingSeam_subset_literal hρ hρr y.property⟩).val := rfl

end Poincare4D.ActualCriticalClosedTubeSeam
