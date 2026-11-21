import A9XRightArmGerm5
import A9XPositiveLeftFlow5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology Metric
open scoped ContDiff Manifold
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

def positiveCenterU : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

theorem positiveCenterU_pos : 0 < positiveCenterU.val := by norm_num [positiveCenterU]

def positiveCenterRaw (l : ℝ) : FourSpace :=
  (((1/16 : ℝ)+(3/2)*max (-l) 0) • Complex.I,
   ((1/16 : ℝ)+(3/2)*max l 0) • Complex.I)

theorem positiveCenterRead_first (l : ℝ) :
    (positiveCenterRaw l).1.im = 1/16 + (3/2)*max (-l) 0 := by
  simp [positiveCenterRaw]

theorem positiveCenterRaw_strict (l : ℝ) (hl : |l| < 1/64) :
    unscaleGenerator (positiveCenterRaw l) ∈ strictStrip := by
  have ha : -(1/64) < l ∧ l < 1/64 := abs_lt.mp hl
  have hb (s : ℝ) (hs : s < 1/64) :
      0 < (1/16 : ℝ)+(3/2)*max s 0 ∧ (1/16 : ℝ)+(3/2)*max s 0 < normalRadius := by
    have h₁ : 0 ≤ max s 0 := le_max_right _ _
    have h₂ : max s 0 < 1/64 := max_lt hs (by norm_num)
    norm_num [normalRadius]
    constructor <;> linarith
  obtain ⟨h₁,h₁'⟩ := hb (-l) (by linarith [ha.1])
  obtain ⟨h₂,h₂'⟩ := hb l ha.2
  have hnorm (s : ℝ) (hs : 0 < s) : ‖s • Complex.I‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,Complex.norm_I,mul_one]
  have hv₁ : ‖(positiveCenterRaw l).1‖ = 1/16 + (3/2)*max (-l) 0 := hnorm _ h₁
  have hv₂ : ‖(positiveCenterRaw l).2‖ = 1/16 + (3/2)*max l 0 := hnorm _ h₂
  apply unscaleGenerator_strict
  · rwa [hv₁]
  · rw [hv₂]
    exact h₂'.trans (by norm_num [normalRadius,portRadius])
  · exact norm_pos_iff.mp (hv₁.symm ▸ h₁)
  · exact norm_pos_iff.mp (hv₂.symm ▸ h₂)

theorem positiveCenterLong_mem (l : ℝ) (hl : |l| < 1/64) :
    l ∈ Icc (leftParameter false) (rightParameter false) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
  change -gap ≤ l ∧ l ≤ gap
  norm_num [gap,normalRadius,portRadius]
  constructor <;> linarith

def positiveCenterMark {Q : LevelTree} (a : PortIndex Q 1) (l : ℝ) (hl : |l| < 1/64) :
    BendMarkSphere a :=
  (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
    (generatorLocalPhase (generatorTimeAt false l (positiveCenterLong_mem l hl)))

def positiveCenterSource {Q : LevelTree} (a : PortIndex Q 1) (l : ℝ) : Plane :=
  rightArmSource a (positiveCenterU.val,l)

theorem positiveCenterSource_smoothAt_zero {Q : LevelTree} (a : PortIndex Q 1) :
    ContDiffAt ℝ ∞ (positiveCenterSource a) 0 := by
  let F : ℝ → ℝ × ℝ := fun l => (positiveCenterU.val,l)
  have hF : ContDiffAt ℝ ∞ F 0 := (contDiff_const.prodMk contDiff_id).contDiffAt
  exact (rightArmSource_regular a (F 0) positiveCenterU_pos).1.comp 0 hF

theorem positiveCenterSource_read {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = false) (l : ℝ) (hl : |l| < 1/64) :
    positiveCenterSource a l = bendSourcePoint (positiveCenterMark a l hl) positiveCenterU := by
  let t := generatorTimeAt false l (positiveCenterLong_mem l hl)
  let u := positiveCenterU
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  simp only [positiveCenterSource,rightArmSource,hs,polarCoreSource,bendSourcePoint,positiveCenterMark]
  change (r / u.val) • (Circle.exp (Real.pi / rightArmWidth false *
    (rightArmOffset false-leftParameter false)+(Real.pi/rightArmWidth false)*l) : ℂ) =
    u.val⁻¹ • ((FiniteOuterCoordinates.circleCoordinate _).symm ((↑(t.val/2 : ℝ)) : loopCircle)).val
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk,smul_smul,div_eq_inv_mul]
  have he : Real.pi / rightArmWidth false * (rightArmOffset false-leftParameter false) +
      (Real.pi/rightArmWidth false)*l = 2*Real.pi / 1 * (t.val/2) := by
    change Real.pi / rightArmWidth false * (0-leftParameter false) +
      (Real.pi/rightArmWidth false)*l =
        2*Real.pi / 1 * (((l-leftParameter false)/rightArmWidth false)/2)
    ring
  rw [he]

theorem positiveCenterRaw_read {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = false) (l : ℝ) (hl : |l| < 1/64) :
    (actualExtendedCore Q a (positiveCenterSource a l)).val =
      strictStageRead a ⟨unscaleGenerator (positiveCenterRaw l),positiveCenterRaw_strict l hl⟩ := by
  let u := positiveCenterU
  let t := generatorTimeAt false l (positiveCenterLong_mem l hl)
  let m := positiveCenterMark a l hl
  let hR := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  let z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨bendSourcePoint m u,bendSourcePoint_mem_exterior m u positiveCenterU_pos⟩
  rw [positiveCenterSource_read a hs l hl]
  have hd := corePlaneMapStage_cylinder hR (extendedCoreDiskStage Q a)
    (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) z
  rw [bendSourcePoint_coordinates m u positiveCenterU_pos] at hd
  refine hd.trans (generator_stage_native a t u _ ?_)
  change stripScaling (unscaleGenerator (positiveCenterRaw l)) = generatorLocalFlowCoords (Q.sign 1 a.1 a.2) t u
  rw [stripScaling_unscaleGenerator,hs]
  rcases le_or_gt l 0 with he | he
  · rw [positiveFirstArm_flow l he (positiveCenterLong_mem l hl),circleExp_halfPi]
    simp [positiveCenterRaw,u,positiveCenterU,normalRadius,max_eq_left (neg_nonneg.mpr he),max_eq_right he]
    constructor <;> ring
  · rw [positiveSecondArm_flow l he.le (positiveCenterLong_mem l hl),circleExp_halfPi]
    simp [positiveCenterRaw,u,positiveCenterU,normalRadius,max_eq_left he.le,max_eq_right (neg_nonpos.mpr he.le)]
    constructor <;> ring

end Poincare4D.A9X
