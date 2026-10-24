import PositiveCylinderOutside
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualFullLocalArcFormula
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane ICoord JFour)

def leftBound (s : Bool) : ℝ := if s then Real.pi/2 else 0
def rightBound (s : Bool) : ℝ := if s then 3*Real.pi/2 else 0
def leftAngle : ℝ := Real.pi/2
def rightAngle (s : Bool) : ℝ := if s then 3*Real.pi/2 else Real.pi/2

def pieceCondition (s : Bool) (p : Fin 3) (τ : ℝ) : Prop :=
  if p=0 then arcLongitudinal s τ ≤ leftBound s else
  if p=1 then arcLongitudinal s τ ∈ Icc (leftBound s) (rightBound s)
  else rightBound s ≤ arcLongitudinal s τ

def piecePort (p : Fin 3) : Bool := decide (p=2)

def piecePhysical (s : Bool) (p : Fin 3) (z : ℂ) : Ambient :=
  let a := (1-z.re)/8
  let L := arcLongitudinal s z.im
  if p=0 then ((a+(1+z.re)*(leftBound s-L)) • (Circle.exp leftAngle : ℂ),
    a • (Circle.exp leftAngle : ℂ)) else
  if p=1 then (a • (Circle.exp (if s then L else leftAngle) : ℂ),
    a • (Circle.exp (if s then L else leftAngle) : ℂ)) else
  (a • (Circle.exp (rightAngle s) : ℂ),
    (a+(1+z.re)*(L-rightBound s)) • (Circle.exp (rightAngle s) : ℂ))

theorem longitudinal_smooth (s : Bool) : ContDiff ℝ ∞ (fun z : ℂ => arcLongitudinal s z.im) := by
  simp only [arcLongitudinal_eq]
  exact ((contDiff_const.mul Complex.imCLM.contDiff).mul contDiff_const).add contDiff_const

theorem phase_smooth (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (Circle.exp (f z) : ℂ)) := by
  simp only [Circle.coe_exp]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

theorem piecePhysical_smooth (s : Bool) (p : Fin 3) : ContDiff ℝ ∞ (piecePhysical s p) := by
  have ha : ContDiff ℝ ∞ (fun z : ℂ => (1-z.re)/8) :=
    (contDiff_const.sub Complex.reCLM.contDiff).div_const _
  have hL := longitudinal_smooth s
  have ht : ContDiff ℝ ∞ (fun z : ℂ => 1+z.re) := contDiff_const.add Complex.reCLM.contDiff
  fin_cases p
  · exact ((ha.add (ht.mul (contDiff_const.sub hL))).smul contDiff_const).prodMk (ha.smul contDiff_const)
  · have hphase : ContDiff ℝ ∞ (fun z : ℂ => (Circle.exp (if s then arcLongitudinal s z.im else leftAngle) : ℂ)) := by
      cases s
      · change ContDiff ℝ ∞ (fun _ : ℂ => (Circle.exp leftAngle : ℂ))
        exact contDiff_const
      · exact phase_smooth _ (longitudinal_smooth true)
    exact (ha.smul hphase).prodMk (ha.smul hphase)
  · exact (ha.smul contDiff_const).prodMk ((ha.add (ht.mul (hL.sub contDiff_const))).smul contDiff_const)

/-- The three closed phase pieces exhaust BOTH actual longitudinal arcs. -/
theorem exists_piece (s : Bool) (τ : ℝ) : ∃ p : Fin 3, pieceCondition s p τ := by
  by_cases h0 : arcLongitudinal s τ ≤ leftBound s
  · exact ⟨0,h0⟩
  by_cases h1 : arcLongitudinal s τ ≤ rightBound s
  · exact ⟨1,⟨(not_le.mp h0).le,h1⟩⟩
  · exact ⟨2,(not_le.mp h1).le⟩

/-- Exact original phase formula; no radial window restriction. -/
theorem piece_formula (s : Bool) (p : Fin 3) (z : ℂ) (hp : pieceCondition s p z.im) :
    (((1-z.re)/8+(1+z.re)*max (arcCoordinates s z.im).1 0) •
        (Circle.exp (arcCoordinates s z.im).2.1 : ℂ),
      ((1-z.re)/8+(1+z.re)*max (-(arcCoordinates s z.im).1) 0) •
        (Circle.exp (arcCoordinates s z.im).2.2 : ℂ)) = piecePhysical s p z := by
  fin_cases p <;> cases s
  · change arcLongitudinal false z.im ≤ 0 at hp
    simp only [arcCoordinates,localCoordinates_false_axis]
    simp [piecePhysical,leftBound,leftAngle,max_eq_left (by linarith : 0 ≤ -arcLongitudinal false z.im),
      max_eq_right hp]
  · change arcLongitudinal true z.im ≤ Real.pi/2 at hp
    rw [arcCoordinates,localCoordinates_true_left hp]
    rw [max_eq_left (by linarith : 0 ≤ Real.pi/2-arcLongitudinal true z.im),
      max_eq_right (by linarith : -(Real.pi/2-arcLongitudinal true z.im) ≤ 0)]
    simp [piecePhysical,leftBound,leftAngle]
  · change arcLongitudinal false z.im ∈ Icc 0 0 at hp
    have he : arcLongitudinal false z.im = 0 := le_antisymm hp.2 hp.1
    simp [arcCoordinates,localCoordinates_false_axis,piecePhysical,he,leftAngle]
  · change arcLongitudinal true z.im ∈ Icc (Real.pi/2) (3*Real.pi/2) at hp
    rw [arcCoordinates,localCoordinates_true_middle hp.1 hp.2]
    simp [piecePhysical]
  · change 0 ≤ arcLongitudinal false z.im at hp
    simp only [arcCoordinates,localCoordinates_false_axis]
    simp [piecePhysical,rightBound,rightAngle,max_eq_right (by linarith : -arcLongitudinal false z.im ≤ 0),
      max_eq_left hp]
  · change 3*Real.pi/2 ≤ arcLongitudinal true z.im at hp
    rw [arcCoordinates,localCoordinates_true_right hp]
    rw [max_eq_right (by linarith : 3*Real.pi/2-arcLongitudinal true z.im ≤ 0),
      max_eq_left (by linarith : 0 ≤ -(3*Real.pi/2-arcLongitudinal true z.im))]
    simp only [piecePhysical,Fin.isValue,↓reduceIte,rightBound,rightAngle,mul_zero,add_zero]
    congr 2; ring

def pieceCoord (T : LevelTree) (w : Vertex T 2) (p : Fin 3) (z : ℂ) : Ambient :=
  let s := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  portMap (T.sign 1 (T.children 1 w).1) ((T.children 1 w).2,piecePort p) (piecePhysical s p z) +
    (center ((T.children 1 w).2,piecePort p),0)

theorem pieceCoord_smooth (T : LevelTree) (w : Vertex T 2) (p : Fin 3) :
    ContDiff ℝ ∞ (pieceCoord T w p) :=
  ((portMap _ _).contDiff.comp (piecePhysical_smooth _ _)).add contDiff_const

end Poincare4D.ActualPositiveTimeCylinderCover
