import Poincare4D.GlobalPlumbingCircleCoordinate
import Poincare4D.GlobalPlumbingBoundaryLoop

/-!
The actual constructed boundary loop generates the homotopy type of the
entire compact plumbing space. Its explicit circle coordinate traverses one
reversed period with pauses. This is proved by actual path formulas and
endpoint-fixed reparametrization homotopies, not a generator data field.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingBoundaryGenerator

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GlobalPlumbingCircleCoordinate

def boundaryCircle (negative : Bool) : C(loopCircle, Space negative) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(BoundarySpace negative, Space negative)).comp
    (GlobalPlumbingBoundaryLoop.circleLoop negative)

theorem coordinate_localPath (negative : Bool) (t : I) :
    coordinate negative (GlobalPlumbingBoundaryLoop.localBoundaryPath negative t) = 0 :=
  coordinate_local negative _

def outsideCoordinatePath : Path (0 : loopCircle) 0 :=
  standardLoop.reparam intervalParameter intervalParameter.continuous
    intervalParameter_zero intervalParameter_one

theorem coordinate_outsidePath (negative : Bool) (t : I) :
    coordinate negative (GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative t) =
      outsideCoordinatePath t := by
  change coordinate negative (outsideInclusion negative
    (GlobalPlumbingBoundaryLoop.outsideBoundaryPoint t)) = _
  rw [coordinate_outside]
  apply congrArg (fun s : I => ((s : ℝ) : loopCircle))
  change Set.projIcc 0 1 zero_le_one
    ((1 - portRadius - (GlobalPlumbingBoundaryLoop.outsideBasePath t).re) /
      (2 * (1 - portRadius))) =
    Set.projIcc 0 1 zero_le_one
      ((1 - portRadius - (AffineMap.lineMap (1 : Plane) (-1) (t : ℝ)).re) /
        (2 * (1 - portRadius)))
  congr 1
  simp [GlobalPlumbingBoundaryLoop.outsideBasePath,
    GlobalPlumbingBoundaryLoop.imaginary, AffineMap.lineMap_apply_module]
  ring

theorem coordinate_boundaryCircle_eq (negative : Bool) :
    (coordinate negative).comp (boundaryCircle negative) =
      pathToCircle ((Path.refl (0 : loopCircle)).trans outsideCoordinatePath.symm) := by
  ext z
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
  change coordinate negative (GlobalPlumbingBoundaryLoop.circleLoop negative
    ((t : ℝ) : loopCircle)) = _
  rw [GlobalPlumbingBoundaryLoop.circleLoop_interval, pathToCircle_coe]
  change coordinate negative ((GlobalPlumbingBoundaryLoop.localBoundaryPath negative).trans
    (GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative).symm t) = _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact coordinate_localPath negative _
  · exact coordinate_outsidePath negative _

theorem standardLoop_symm_circle :
    pathToCircle standardLoop.symm = (Homeomorph.neg loopCircle).toHomotopyEquiv.toFun := by
  ext z
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
  rw [pathToCircle_coe]
  change (((1 - (t : ℝ)) : ℝ) : loopCircle) = -((t : ℝ) : loopCircle)
  rw [AddCircle.coe_sub]
  simp only [AddCircle.coe_period, zero_sub]

theorem coordinate_boundaryCircle_homotopic (negative : Bool) :
    ((coordinate negative).comp (boundaryCircle negative)).Homotopic
      (Homeomorph.neg loopCircle).toHomotopyEquiv.toFun := by
  rw [coordinate_boundaryCircle_eq]
  have h₁ := pathToCircle_homotopic
    (Path.Homotopic.refl_trans outsideCoordinatePath.symm)
  have h₂ := pathToCircle_homotopic
    (⟨(Path.Homotopy.reparam standardLoop intervalParameter intervalParameter.continuous
      intervalParameter_zero intervalParameter_one).symm₂.symm⟩ :
      outsideCoordinatePath.symm.Homotopic standardLoop.symm)
  rw [standardLoop_symm_circle] at h₂
  exact h₁.trans h₂

private def equivOfHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) : X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
  right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv

/-- The forward map is precisely the actual embedded boundary candidate
followed by its actual inclusion into the compact plumbing quotient. -/
def boundaryCircleHomotopyEquiv (negative : Bool) : loopCircle ≃ₕ Space negative := by
  let q := GlobalPlumbingCircleCoordinate.homotopyEquivCircle negative
  let beta := equivOfHomotopic (Homeomorph.neg loopCircle).toHomotopyEquiv
    ((coordinate negative).comp (boundaryCircle negative))
    (coordinate_boundaryCircle_homotopic negative)
  let e := beta.trans q.symm
  have he : e.toFun.Homotopic (boundaryCircle negative) := by
    change (q.invFun.comp (q.toFun.comp (boundaryCircle negative))).Homotopic _
    have h := q.left_inv.comp (ContinuousMap.Homotopic.refl (boundaryCircle negative))
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using h
  exact equivOfHomotopic e (boundaryCircle negative) he.symm

theorem boundaryCircleHomotopyEquiv_apply (negative : Bool) (z : loopCircle) :
    boundaryCircleHomotopyEquiv negative z = boundaryCircle negative z := rfl

/-- Filling the actual boundary circle makes a map of the entire actual
compact plumbing space nullhomotopic. No generation hypothesis is assumed. -/
theorem nullhomotopic_of_boundaryCircle_comp {Y : Type*} [TopologicalSpace Y]
    (negative : Bool) (F : C(Space negative, Y))
    (h : (F.comp (boundaryCircle negative)).Nullhomotopic) : F.Nullhomotopic := by
  let e := boundaryCircleHomotopyEquiv negative
  obtain ⟨y, hy⟩ := h.comp_left e.invFun
  refine ⟨y, ?_⟩
  have hF := (ContinuousMap.Homotopic.refl F).comp e.right_inv
  have hid : F.comp (ContinuousMap.id (Space negative)) = F := by ext; rfl
  rw [hid] at hF
  have he : e.toFun = boundaryCircle negative := rfl
  rw [he] at hF
  exact hF.symm.trans (by simpa only [ContinuousMap.comp_assoc] using hy)

end Poincare4D.GlobalPlumbingBoundaryGenerator
