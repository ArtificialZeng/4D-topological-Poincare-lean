import Poincare4D.BoundaryTubeMarking

/-! The actual protected attaching map is a homotopy equivalence onto the
whole parent homotopy type. The proof contracts its actual normal disk and
uses the already proved actual central generator equivalence. It does not
infer a homotopy-pushout theorem for the ordinary attachment. -/

noncomputable section

namespace Poincare4D.AttachingMarkHomotopy

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryTubeMarking

def projection : C(OuterTorus, loopCircle) :=
  ⟨fun p => circleCoordinate p.1, circleCoordinate.continuous.comp continuous_fst⟩

def sectionCircle : C(loopCircle, OuterTorus) :=
  ⟨fun z => (circleCoordinate.symm z, GlobalPlumbingCore.normalZero),
    circleCoordinate.symm.continuous.prodMk continuous_const⟩

def normalContraction : (sectionCircle.comp projection).Homotopy (ContinuousMap.id OuterTorus) where
  toFun p := (p.2.1, ⟨(p.1 : ℝ) • (p.2.2 : Plane), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    calc
      (p.1 : ℝ)*‖(p.2.2 : Plane)‖ ≤ 1*‖(p.2.2 : Plane)‖ :=
        mul_le_mul_of_nonneg_right p.1.2.2 (norm_nonneg _)
      _ ≤ normalRadius := by simpa using mem_closedBall_zero_iff.mp p.2.2.2)⟩)
  continuous_toFun := by
    apply Continuous.prodMk (continuous_fst.comp continuous_snd)
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  map_zero_left p := by
    apply Prod.ext
    · change p.1 = circleCoordinate.symm (circleCoordinate p.1)
      rw [Homeomorph.symm_apply_apply]
    · apply Subtype.ext
      exact zero_smul ℝ (p.2 : Plane)
  map_one_left p := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      exact one_smul ℝ (p.2 : Plane)

def projectionHomotopyEquiv : OuterTorus ≃ₕ loopCircle where
  toFun := projection
  invFun := sectionCircle
  left_inv := ⟨normalContraction⟩
  right_inv := by
    have he : projection.comp sectionCircle = ContinuousMap.id loopCircle := by
      ext z
      change circleCoordinate (circleCoordinate.symm z) = z
      rw [Homeomorph.apply_symm_apply]
    rw [he]

theorem attachMap_sectionCircle (negative : Bool) :
    (attachMapContinuous negative).comp sectionCircle = BoundaryPeriodicGenerator.spaceCircle negative := by
  ext z
  exact attachMap_core negative (circleCoordinate.symm z) |>.trans
    (congrArg (BoundaryPeriodicGenerator.spaceCircle negative) (circleCoordinate.apply_symm_apply z))

theorem attachingMap_homotopic (negative : Bool) :
    (attachMapContinuous negative).Homotopic
      ((BoundaryPeriodicGenerator.spaceCircle negative).comp projection) := by
  have h := (ContinuousMap.Homotopic.refl (attachMapContinuous negative)).comp
    (⟨normalContraction⟩ : (sectionCircle.comp projection).Homotopic (ContinuousMap.id OuterTorus))
  rw [← ContinuousMap.comp_assoc, attachMap_sectionCircle] at h
  simpa only [ContinuousMap.comp_id] using h.symm

/-- Its forward map is exactly the actual protected attaching map. -/
def attachingHomotopyEquiv (negative : Bool) : OuterTorus ≃ₕ Space negative := by
  let e := projectionHomotopyEquiv.trans (BoundaryPeriodicGenerator.coreCircleHomotopyEquiv negative)
  have h : (attachMapContinuous negative).Homotopic e.toFun := attachingMap_homotopic negative
  exact {
    toFun := attachMapContinuous negative
    invFun := e.invFun
    left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
    right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv }

theorem attachingHomotopyEquiv_apply (negative : Bool) (p : OuterTorus) :
    attachingHomotopyEquiv negative p = attachMap negative p := rfl

end Poincare4D.AttachingMarkHomotopy
