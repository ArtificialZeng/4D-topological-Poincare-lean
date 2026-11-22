import A9YSeamRead
import A9XActualCore3
import A9XGeneratorRead3
import SSRimCharts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology Filter

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)
open SmoothStageLead (SeamIndex eArg argNear)
open A9X

/-- Real phase lift `τ(z)` of `z : Plane` around base phase `τ₀`. -/
def seamPhaseLift (τ₀ : ℝ) (z : Plane) : ℝ :=
  argNear (2 * Real.pi * τ₀) z / (2 * Real.pi)

theorem circleCoord_symm_eq (n : ℕ) (τ : ℝ) :
    ((FiniteOuterCoordinates.circleCoordinate n).symm (τ : loopCircle)).val =
      FiniteKinkPorts.outerRadius n • eArg τ := by
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]
  simp [eArg]

theorem seamPhaseLift_at_circle (r τ₀ : ℝ) (hr : 0 < r) :
    (r • eArg τ₀) * (Circle.exp (-(2 * Real.pi * τ₀)) : ℂ) ∈ Complex.slitPlane ∧
      seamPhaseLift τ₀ (r • eArg τ₀) = τ₀ := by
  have hz : r • eArg τ₀ = SSRimCharts.polar r (2 * Real.pi * τ₀) := by
    simp [SSRimCharts.polar, eArg, Complex.real_smul]
  rw [hz]
  refine ⟨?_, ?_⟩
  · rw [SSRimCharts.polar_rotate, sub_self]
    exact SSRimCharts.polar_mem_slitPlane hr (by simp [Real.pi_pos])
  · unfold seamPhaseLift
    rw [SSRimCharts.polar_argNear hr (by simp [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]

theorem seamPhaseLift_continuousAt (r τ₀ : ℝ) (hr : 0 < r) :
    ContinuousAt (seamPhaseLift τ₀) (r • eArg τ₀) := by
  have h1 : ContinuousAt (fun z : Plane => z * (Circle.exp (-(2 * Real.pi * τ₀)) : ℂ)) (r • eArg τ₀) := by
    fun_prop
  have h2 : ContinuousAt (fun z : Plane => Complex.arg (z * (Circle.exp (-(2 * Real.pi * τ₀)) : ℂ)))
      (r • eArg τ₀) :=
    (Complex.continuousAt_arg (seamPhaseLift_at_circle r τ₀ hr).1).comp
      (f := fun z : Plane => z * (Circle.exp (-(2 * Real.pi * τ₀)) : ℂ)) h1
  unfold seamPhaseLift argNear
  exact (continuousAt_const.add h2).div_const _

theorem seamPhaseLift_reconstruct (τ₀ : ℝ) (z : Plane) :
    ‖z‖ • eArg (seamPhaseLift τ₀ z) = z := by
  have h := SSRimCharts.polar_reconstruct (2 * Real.pi * τ₀) z
  unfold SSRimCharts.polar at h
  have harg : 2 * Real.pi * seamPhaseLift τ₀ z = argNear (2 * Real.pi * τ₀) z := by
    unfold seamPhaseLift; field_simp [Real.pi_ne_zero]
  simpa only [eArg, harg, Complex.real_smul] using h

/-- At `‖z‖ = outerRadius`, the seam's `childMark` at zero normal equals `actualExtendedCore`. -/
theorem actualCore_eq_childMark {Q : LevelTree} (w : Vertex Q 2)
    (τ : ℝ) (z : Plane) (hz : z = FiniteKinkPorts.outerRadius (Q.kinkCount 2 w) • eArg τ) :
    let a := Q.children 1 w
    let s : SeamIndex Q 2 := ⟨1, by decide, w⟩
    ∀ m : FiniteKinkPorts.OuterTorus s.count,
      m.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (τ : loopCircle) →
      (m.2 : ℂ) = 0 →
      s.childMark m = (actualExtendedCore Q a z).val := by
  intro a s m hm1 hm2
  have hwa : (Q.children 1).symm a = w := (Q.children 1).symm_apply_apply w
  have hcount : childCount Q 1 a = s.count := by
    change Q.kinkCount 2 ((Q.children 1).symm a) = Q.kinkCount 2 w; rw [hwa]
  have hm2' : m.2 = GlobalPlumbingCore.normalZero := Subtype.ext hm2
  have hmark : m = (m.1, GlobalPlumbingCore.normalZero) := Prod.ext rfl hm2'
  have hz_eq : z = (m.1 : ℂ) := by rw [hm1, circleCoord_symm_eq, hz]
  have hr : 0 < FiniteKinkPorts.outerRadius (childCount Q 1 a) := FiniteKinkPorts.outerRadius_pos _
  have hnorm : ‖z‖ = FiniteKinkPorts.outerRadius (childCount Q 1 a) := by
    rw [hz_eq, hcount]; exact mem_sphere_zero_iff_norm.mp m.1.property
  let x : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨z, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hcyl : (actualExtendedCore Q a z).val = extendedCoreCylinderStage Q a (x, 1) := by
    have h1 := corePlaneMapStage_cylinder hr (extendedCoreDiskStage Q a)
      (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) ⟨z, hnorm.ge⟩
    rwa [coreExteriorCoordinates_boundary hr x] at h1
  rw [hcyl, SSLeafCarrier.childMark_eq_parentMark Q 2 s m]
  change blockIn Q 2 1 one_le_two a.1
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 a.1) (fun _ => s.count) a.2 m) =
    blockIn Q 2 1 one_le_two a.1 (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (x, 1))
  congr 1
  rw [← r2_spines_eq, connecting_track Q 2 (1 : Fin 2) a x 1, unitInterval.symm_one,
    FiniteKinkRetraction.homotopyFun_zero]
  change CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 a.1) (fun _ => s.count) a.2 m =
    CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 a.1) (fun k => childCount Q 1 ⟨a.1, k⟩) a.2
      (x, GlobalPlumbingCore.normalZero)
  rw [hmark]
  change ExplicitFiniteGeneratorTubes.tube (Q.sign 1 a.1) a.2
      (FiniteOuterCoordinates.torusCoordinates s.count _ _ (m.1, GlobalPlumbingCore.normalZero)) =
    ExplicitFiniteGeneratorTubes.tube (Q.sign 1 a.1) a.2
      (FiniteOuterCoordinates.torusCoordinates (childCount Q 1 a) _ _ (x, GlobalPlumbingCore.normalZero))
  congr 1
  have htor : ∀ (n1 n2 : ℕ) (_ : n1 = n2) (y1 : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n1))
      (y2 : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n2)), (y1 : ℂ) = (y2 : ℂ) →
      FiniteOuterCoordinates.torusCoordinates n1 (ExplicitFiniteGeneratorTubes.radius (Q.sign 1 a.1) a.2)
        (ExplicitFiniteGeneratorTubes.radius_pos _ _) (y1, GlobalPlumbingCore.normalZero) =
      FiniteOuterCoordinates.torusCoordinates n2 (ExplicitFiniteGeneratorTubes.radius (Q.sign 1 a.1) a.2)
        (ExplicitFiniteGeneratorTubes.radius_pos _ _) (y2, GlobalPlumbingCore.normalZero) := by
    rintro n1 _ rfl y1 y2 hy
    rw [Subtype.ext hy]
  exact htor s.count (childCount Q 1 a) hcount.symm m.1 x hz_eq.symm

/-- Inside the child disk (`‖z‖ ≤ outerRadius`), an outside point `(z, 0)` equals `actualExtendedCore`. -/
theorem actualCore_eq_childOutside {Q : LevelTree} (w : Vertex Q 2)
    (z : Plane) (hz : ‖z‖ ≤ FiniteKinkPorts.outerRadius (Q.kinkCount 2 w))
    (o : FiniteKinkPorts.Outside (Q.kinkCount 2 w)) (ho : ((o.1 : ℂ), (o.2 : ℂ)) = (z, 0)) :
    let a := Q.children 1 w
    blockIn Q 2 2 le_rfl w (FiniteKinkPlumbing.outsideInclusion (Q.sign 2 w) o) =
      (actualExtendedCore Q a z).val := by
  intro a
  have hwa : (Q.children 1).symm a = w := (Q.children 1).symm_apply_apply w
  have hcount : childCount Q 1 a = Q.kinkCount 2 w := by
    change Q.kinkCount 2 ((Q.children 1).symm a) = _; rw [hwa]
  have hz' : ‖z‖ ≤ FiniteKinkPorts.outerRadius (childCount Q 1 a) := hcount.symm ▸ hz
  have hdisk := corePlaneMapStage_disk (FiniteKinkPorts.outerRadius_pos (childCount Q 1 a))
    (extendedCoreDiskStage Q a) (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a)
    ⟨z, mem_closedBall_zero_iff.mpr hz'⟩
  change _ = (actualExtendedCore Q a z).val
  rw [show (actualExtendedCore Q a z).val = extendedCoreDiskStage Q a ⟨z, mem_closedBall_zero_iff.mpr hz'⟩ from hdisk]
  have ho1 : (o.1 : ℂ) = z := congrArg Prod.fst ho
  have ho2 : o.2 = GlobalPlumbingCore.normalZero := Subtype.ext (congrArg Prod.snd ho)
  have hout : FiniteKinkPlumbing.outsideInclusion (Q.sign 2 w) o =
      FiniteKinkCore.coreDisk (Q.sign 2 w) ⟨z, mem_closedBall_zero_iff.mpr hz⟩ := by
    let y : FiniteKinkCore.outerPiece (Q.kinkCount 2 w) :=
      ⟨⟨z, mem_closedBall_zero_iff.mpr hz⟩, ho1 ▸ o.1.2⟩
    rw [FiniteKinkCore.core_on_outerPiece (Q.sign 2 w) y]
    congr 1
    exact Prod.ext (Subtype.ext ho1) ho2
  rw [hout]; unfold extendedCoreDiskStage
  have hcore : ∀ (v : Vertex Q 2) (_ : v = w)
      (p1 : FiniteKinkCore.SourceDisk (Q.kinkCount 2 v))
      (p2 : FiniteKinkCore.SourceDisk (Q.kinkCount 2 w)), (p1 : ℂ) = (p2 : ℂ) →
      blockIn Q 2 2 le_rfl w (FiniteKinkCore.coreDisk (Q.sign 2 w) p2) =
      blockIn Q 2 2 le_rfl v (FiniteKinkCore.coreDisk (Q.sign 2 v) p1) := by
    rintro v rfl p1 p2 hp; rw [Subtype.ext hp]
  exact hcore ((Q.children 1).symm a) hwa _ _ rfl

end Poincare4D.A9Y
