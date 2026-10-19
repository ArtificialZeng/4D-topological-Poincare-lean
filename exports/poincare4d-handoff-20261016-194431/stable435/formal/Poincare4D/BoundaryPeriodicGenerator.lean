import Poincare4D.BoundaryPeriodicFamily
import Poincare4D.GlobalPlumbingBoundaryGenerator

/-! The center circle of the actual periodic transverse family generates
the homotopy type of the entire actual compact plumbing space. Generation
is derived from the explicit global circle coordinate and actual formulas. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicGenerator

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GlobalPlumbingCircleCoordinate

def spaceCircle (negative : Bool) : C(loopCircle, Space negative) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(BoundarySpace negative, Space negative)).comp
    (BoundaryPeriodicFamily.coreCircle negative)

def parameter : C(I, I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one
      ((1 - portRadius - (1 - 2 * BoundaryPeriodicOutside.smoothstep t)) /
        (2 * (1 - portRadius))), by
    unfold BoundaryPeriodicOutside.smoothstep
    fun_prop⟩

theorem parameter_zero : parameter 0 = 0 := by
  apply (Set.projIcc_eq_left (by norm_num : (0 : ℝ) < 1)).mpr
  norm_num [BoundaryPeriodicOutside.smoothstep, portRadius]

theorem parameter_one : parameter 1 = 1 := by
  apply (Set.projIcc_eq_right (by norm_num : (0 : ℝ) < 1)).mpr
  norm_num [BoundaryPeriodicOutside.smoothstep, portRadius]

def outsideCoordinatePath : Path (0 : loopCircle) 0 :=
  standardLoop.reparam parameter parameter.continuous parameter_zero parameter_one

theorem coordinate_localFamily (negative : Bool) (t : I) (q : BoundaryPeriodicFamily.Transverse) :
    coordinate negative (BoundaryPeriodicFamily.localFamily negative (t, q)) = 0 :=
  coordinate_local negative _

theorem coordinate_outsideFamily (negative : Bool) (t : I) :
    coordinate negative
        (BoundaryPeriodicFamily.outsideFamily negative (t, BoundaryPeriodicFamily.zeroTransverse)) =
      outsideCoordinatePath t := by
  change coordinate negative (outsideInclusion negative
    (BoundaryPeriodicFamily.outsidePoint negative t BoundaryPeriodicFamily.zeroTransverse)) = _
  rw [coordinate_outside]
  apply congrArg (fun s : I => ((s : ℝ) : loopCircle))
  change Set.projIcc 0 1 zero_le_one
    ((1 - portRadius - (BoundaryPeriodicOutside.gamma (t : ℝ) 0).re) /
      (2 * (1 - portRadius))) = _
  rw [BoundaryPeriodicOutside.gamma_core_re]
  rfl

theorem coordinate_spaceCircle_eq (negative : Bool) :
    (coordinate negative).comp (spaceCircle negative) =
      pathToCircle ((Path.refl (0 : loopCircle)).trans outsideCoordinatePath.symm) := by
  ext z
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
  change coordinate negative (BoundaryPeriodicFamily.periodicFamily negative
    (((t : ℝ) : loopCircle), BoundaryPeriodicFamily.zeroTransverse)) = _
  rw [BoundaryPeriodicFamily.periodicFamily_interval, pathToCircle_coe]
  simp only [ParametricCirclePasting.closedPath, Path.trans_apply]
  split_ifs
  · exact coordinate_localFamily negative _ _
  · exact coordinate_outsideFamily negative _

theorem coordinate_spaceCircle_homotopic (negative : Bool) :
    ((coordinate negative).comp (spaceCircle negative)).Homotopic
      (Homeomorph.neg loopCircle).toHomotopyEquiv.toFun := by
  rw [coordinate_spaceCircle_eq]
  have h₁ := pathToCircle_homotopic
    (Path.Homotopic.refl_trans outsideCoordinatePath.symm)
  have h₂ := pathToCircle_homotopic
    (⟨(Path.Homotopy.reparam standardLoop parameter parameter.continuous
      parameter_zero parameter_one).symm₂.symm⟩ :
      outsideCoordinatePath.symm.Homotopic standardLoop.symm)
  rw [GlobalPlumbingBoundaryGenerator.standardLoop_symm_circle] at h₂
  exact h₁.trans h₂

private def equivOfHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) : X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
  right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv

/-- The forward map is the actual center circle followed by its actual
inclusion into the compact plumbing space. -/
def coreCircleHomotopyEquiv (negative : Bool) : loopCircle ≃ₕ Space negative := by
  let q := GlobalPlumbingCircleCoordinate.homotopyEquivCircle negative
  let beta := equivOfHomotopic (Homeomorph.neg loopCircle).toHomotopyEquiv
    ((coordinate negative).comp (spaceCircle negative))
    (coordinate_spaceCircle_homotopic negative)
  let e := beta.trans q.symm
  have he : e.toFun.Homotopic (spaceCircle negative) := by
    change (q.invFun.comp (q.toFun.comp (spaceCircle negative))).Homotopic _
    have h := q.left_inv.comp (ContinuousMap.Homotopic.refl (spaceCircle negative))
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using h
  exact equivOfHomotopic e (spaceCircle negative) he.symm

theorem coreCircleHomotopyEquiv_apply (negative : Bool) (z : loopCircle) :
    coreCircleHomotopyEquiv negative z = spaceCircle negative z := rfl

theorem nullhomotopic_of_coreCircle_comp {Y : Type*} [TopologicalSpace Y]
    (negative : Bool) (F : C(Space negative, Y))
    (h : (F.comp (spaceCircle negative)).Nullhomotopic) : F.Nullhomotopic := by
  let e := coreCircleHomotopyEquiv negative
  obtain ⟨y, hy⟩ := h.comp_left e.invFun
  refine ⟨y, ?_⟩
  have hF := (ContinuousMap.Homotopic.refl F).comp e.right_inv
  have hid : F.comp (ContinuousMap.id (Space negative)) = F := by ext; rfl
  rw [hid] at hF
  have he : e.toFun = spaceCircle negative := rfl
  rw [he] at hF
  exact hF.symm.trans (by simpa only [ContinuousMap.comp_assoc] using hy)

end Poincare4D.BoundaryPeriodicGenerator
