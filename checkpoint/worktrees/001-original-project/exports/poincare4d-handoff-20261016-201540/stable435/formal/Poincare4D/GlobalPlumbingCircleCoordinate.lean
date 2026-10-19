import Poincare4D.GlobalPlumbingCircle
import DifferentialGeometry.Topology.LoopSpace.Rotation

/-!
An explicit circle coordinate on the actual compact plumbing quotient.
The clamped real-part parameter collapses each entire source hole to its
endpoint. Consequently the coordinate is constant on the entire local
plumbing patch, which permits an actual boundary-generator calculation.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingCircleCoordinate

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingCoreCircle

def parameter : C(SourceDisk, I) :=
  ⟨fun x => Set.projIcc 0 1 zero_le_one
      ((1 - portRadius - (x : Plane).re) / (2 * (1 - portRadius))), by fun_prop⟩

theorem parameter_hole (b : Bool) (z : SmallDisk) :
    parameter (sourceHolePoint b z) = if b then 1 else 0 := by
  have hn : ‖(z : Plane)‖ ≤ portRadius := mem_closedBall_zero_iff.mp z.2
  have hr := abs_le.mp ((Complex.abs_re_le_norm (z : Plane)).trans hn)
  cases b
  · apply (Set.projIcc_eq_left (by norm_num : (0 : ℝ) < 1)).mpr
    change (1 - portRadius - (GlobalSelfPlumbing.center false + (z : Plane)).re) /
      (2 * (1 - portRadius)) ≤ 0
    norm_num [GlobalSelfPlumbing.center, portRadius, div_eq_mul_inv] at hn hr ⊢
    linarith
  · apply (Set.projIcc_eq_right (by norm_num : (0 : ℝ) < 1)).mpr
    change 1 ≤ (1 - portRadius - (GlobalSelfPlumbing.center true + (z : Plane)).re) /
      (2 * (1 - portRadius))
    norm_num [GlobalSelfPlumbing.center, portRadius, div_eq_mul_inv] at hn hr ⊢
    linarith

theorem parameter_center (b : Bool) :
    parameter (sourceCenter b) = if b then 1 else 0 := by
  let z : SmallDisk := ⟨0, by norm_num⟩
  have he : sourceHolePoint b z = sourceCenter b := by
    apply Subtype.ext
    exact add_zero _
  rw [← he]
  exact parameter_hole b z

def sourceCircle : C(SourceDisk, loopCircle) :=
  ⟨fun x => ((parameter x : ℝ) : loopCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtype_val.comp parameter.continuous)⟩

theorem sourceCircle_hole (b : Bool) (z : SmallDisk) :
    sourceCircle (sourceHolePoint b z) = 0 := by
  change ((parameter (sourceHolePoint b z) : ℝ) : loopCircle) = 0
  rw [parameter_hole]
  cases b <;> simp

private def representative (negative : Bool) (p : CoreImage negative) : SourceDisk := p.2.choose

private theorem representative_spec (negative : Bool) (p : CoreImage negative) :
    coreImageMap negative (representative negative p) = p := Subtype.ext p.2.choose_spec

private theorem sourceCircle_fiber (negative : Bool) (x y : SourceDisk)
    (h : coreImageMap negative x = coreImageMap negative y) : sourceCircle x = sourceCircle y := by
  rcases (core_eq_iff negative x y).mp (congrArg Subtype.val h) with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · change ((parameter (sourceCenter false) : ℝ) : loopCircle) =
      ((parameter (sourceCenter true) : ℝ) : loopCircle)
    rw [parameter_center, parameter_center]
    exact (AddCircle.coe_period (1 : ℝ)).symm
  · change ((parameter (sourceCenter true) : ℝ) : loopCircle) =
      ((parameter (sourceCenter false) : ℝ) : loopCircle)
    rw [parameter_center, parameter_center]
    exact AddCircle.coe_period (1 : ℝ)

def coreCoordinate (negative : Bool) : C(CoreImage negative, loopCircle) :=
  ⟨fun p => sourceCircle (representative negative p), by
    have hq : IsQuotientMap (coreImageMap negative) :=
      IsQuotientMap.of_surjective_continuous (pinchData negative).surjective
        (coreImageMap negative).continuous
    apply hq.continuous_iff.mpr
    have heq : (fun x => sourceCircle (representative negative (coreImageMap negative x))) =
        sourceCircle := funext fun x => sourceCircle_fiber negative _ _
          (representative_spec negative (coreImageMap negative x))
    change Continuous (fun x => sourceCircle (representative negative (coreImageMap negative x)))
    rw [heq]
    exact sourceCircle.continuous⟩

theorem coreCoordinate_core (negative : Bool) (x : SourceDisk) :
    coreCoordinate negative (coreImageMap negative x) = sourceCircle x :=
  sourceCircle_fiber negative _ _ (representative_spec negative (coreImageMap negative x))

def coreProjection (negative : Bool) : C(Space negative, CoreImage negative) :=
  ⟨fun p => ⟨GlobalPlumbingRetraction.homotopyFun negative (1, p), by
    change GlobalPlumbingRetraction.homotopyFun negative (1, p) ∈ range (core negative)
    rw [range_core]
    exact GlobalPlumbingRetraction.homotopyFun_one_mem_core negative p⟩,
    ((GlobalPlumbingRetraction.homotopyFun_continuous negative).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem coreProjection_core (negative : Bool) (x : SourceDisk) :
    coreProjection negative (core negative x) = coreImageMap negative x :=
  Subtype.ext (GlobalPlumbingRetraction.homotopyFun_actualCore negative 1 x)

def coordinate (negative : Bool) : C(Space negative, loopCircle) :=
  (coreCoordinate negative).comp (coreProjection negative)

theorem coordinate_core (negative : Bool) (x : SourceDisk) :
    coordinate negative (core negative x) = sourceCircle x := by
  change coreCoordinate negative (coreProjection negative (core negative x)) = _
  rw [coreProjection_core, coreCoordinate_core]

theorem coordinate_localAxis (negative b : Bool) (z : SmallDisk) :
    coordinate negative (localInclusion negative (localAxis negative b z)) = 0 := by
  have hx := sourceHolePoint_mem_hole b z
  have he := core_on_holePiece negative b ⟨sourceHolePoint b z, hx⟩
  have hz : holeCoordinate b ⟨sourceHolePoint b z, hx⟩ = z := by
    apply Subtype.ext
    simp [holeCoordinate, sourceHolePoint]
  change core negative (sourceHolePoint b z) = localInclusion negative
    (localAxis negative b (holeCoordinate b ⟨sourceHolePoint b z, hx⟩)) at he
  rw [hz] at he
  rw [← he, coordinate_core, sourceCircle_hole]

theorem coordinate_local (negative : Bool) (p : LocalPatch negative) :
    coordinate negative (localInclusion negative p) = 0 := by
  let q := GlobalPlumbingRetraction.localHomotopy negative (1, p)
  have hq : q ∈ localAxes negative := GlobalPlumbingRetraction.localHomotopy_one_mem_axes negative p
  obtain ⟨b, z, hz⟩ := (localAxes_iff negative q).mp hq
  have hP : coreProjection negative (localInclusion negative p) =
      coreProjection negative (localInclusion negative (localAxis negative b z)) := by
    apply Subtype.ext
    change GlobalPlumbingRetraction.homotopyFun negative (1, localInclusion negative p) =
      GlobalPlumbingRetraction.homotopyFun negative
        (1, localInclusion negative (localAxis negative b z))
    rw [GlobalPlumbingRetraction.homotopyFun_local,
      GlobalPlumbingRetraction.homotopyFun_local, hz]
    exact congrArg (localInclusion negative)
      (GlobalPlumbingRetraction.localHomotopy_fixed negative 1 q hq).symm
  change coreCoordinate negative (coreProjection negative (localInclusion negative p)) = 0
  rw [hP]
  exact coordinate_localAxis negative b z

theorem coordinate_outside (negative : Bool) (p : Outside) :
    coordinate negative (outsideInclusion negative p) =
      sourceCircle ⟨(p.1 : Plane), p.1.2.1⟩ := by
  let x : SourceDisk := ⟨(p.1 : Plane), p.1.2.1⟩
  have hx : x ∈ outerPiece := p.1.2
  have hcore : core negative x = outsideInclusion negative (p.1, normalZero) :=
    core_on_outerPiece negative ⟨x, hx⟩
  have hP : coreProjection negative (outsideInclusion negative p) = coreImageMap negative x := by
    apply Subtype.ext
    change GlobalPlumbingRetraction.homotopyFun negative (1, outsideInclusion negative p) =
      core negative x
    rw [GlobalPlumbingRetraction.homotopyFun_outside, hcore]
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [GlobalPlumbingRetraction.outsideHomotopy,
        GlobalPlumbingRetraction.normalContraction, normalZero]
  change coreCoordinate negative (coreProjection negative (outsideInclusion negative p)) = _
  rw [hP, coreCoordinate_core]

def intervalParameter : C(I, I) :=
  parameter.comp (pinchData false).connector.toContinuousMap

theorem intervalParameter_zero : intervalParameter 0 = 0 := by
  change parameter ((pinchData false).connector 0) = 0
  rw [(pinchData false).connector.source]
  exact parameter_center false

theorem intervalParameter_one : intervalParameter 1 = 1 := by
  change parameter ((pinchData false).connector 1) = 1
  rw [(pinchData false).connector.target]
  exact parameter_center true

def standardLoop : Path (0 : loopCircle) 0 where
  toFun t := ((t : ℝ) : loopCircle)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := rfl
  target' := AddCircle.coe_period (1 : ℝ)

theorem coordinate_markedCircle_interval (negative : Bool) (t : I) :
    coordinate negative (GlobalPlumbingCircle.markedCircle negative ((t : ℝ) : loopCircle)) =
      ((intervalParameter t : ℝ) : loopCircle) := by
  change coordinate negative ((pinchData negative).circleLoop ((t : ℝ) : loopCircle)) = _
  rw [(pinchData negative).circleLoop_interval]
  change coordinate negative (core negative ((pinchData negative).connector t)) = _
  rw [coordinate_core]
  rfl

theorem coordinate_markedCircle_homotopic (negative : Bool) :
    ((coordinate negative).comp (GlobalPlumbingCircle.markedCircle negative)).Homotopic
      (ContinuousMap.id loopCircle) := by
  have hstd : pathToCircle standardLoop = ContinuousMap.id loopCircle := by
    ext z
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
    rw [pathToCircle_coe]
    rfl
  have hreparam : pathToCircle (standardLoop.reparam intervalParameter intervalParameter.continuous
      intervalParameter_zero intervalParameter_one) =
      (coordinate negative).comp (GlobalPlumbingCircle.markedCircle negative) := by
    ext z
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
    rw [pathToCircle_coe]
    exact (coordinate_markedCircle_interval negative t).symm
  have h := pathToCircle_homotopic
    (⟨Path.Homotopy.reparam standardLoop intervalParameter intervalParameter.continuous
      intervalParameter_zero intervalParameter_one⟩ :
      standardLoop.Homotopic (standardLoop.reparam intervalParameter intervalParameter.continuous
        intervalParameter_zero intervalParameter_one))
  rw [hstd, hreparam] at h
  exact h.symm

/-- The explicit circle coordinate itself is a homotopy equivalence, with
the already constructed actual marked circle as its inverse. -/
def homotopyEquivCircle (negative : Bool) : Space negative ≃ₕ loopCircle := by
  let e := GlobalPlumbingCircle.homotopyEquivCircle negative
  let r := coordinate negative
  have hrj : (r.comp e.invFun).Homotopic (ContinuousMap.id loopCircle) :=
    coordinate_markedCircle_homotopic negative
  have hr : r.Homotopic e.toFun := by
    have h₁ := (ContinuousMap.Homotopic.refl r).comp e.left_inv
    have h₂ := hrj.comp (ContinuousMap.Homotopic.refl e.toFun)
    exact h₁.symm.trans (by simpa only [ContinuousMap.comp_assoc,
      ContinuousMap.comp_id, ContinuousMap.id_comp] using h₂)
  exact {
    toFun := r
    invFun := e.invFun
    left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp hr).trans e.left_inv
    right_inv := hrj
  }

end Poincare4D.GlobalPlumbingCircleCoordinate
