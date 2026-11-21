import A9XContactGerm5
import A9XPolarSource4
import A9XPositiveIncidence3

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

def rightArmOffset (b : Bool) : ℝ := if b then 3*Real.pi/2 else 0

def rightArmPhase (b : Bool) : S1 :=
  Circle.exp (if b then 3*Real.pi/2 else Real.pi/2)

def rightArmLongitudinal (b : Bool) (s : ℝ) := rightArmOffset b + s

def rightArmRaw (b : Bool) (q : ℝ × ℝ) : FourSpace :=
  ((q.1*normalRadius) • (rightArmPhase b : ℂ),
   (q.1*normalRadius+(2-q.1)*q.2) • (rightArmPhase b : ℂ))

private theorem rightArmLong_mem (b : Bool) {s : ℝ} (hs : s ∈ Ioo 0 gap) :
    rightArmLongitudinal b s ∈ Icc (leftParameter b) (rightParameter b) := by
  have h := BoundaryPeriodicLocal.gap_pos
  cases b
  · change -gap ≤ 0+s ∧ 0+s ≤ gap
    constructor <;> linarith [hs.1,hs.2]
  · change Real.pi/2-gap ≤ 3*Real.pi/2+s ∧ 3*Real.pi/2+s ≤ 3*Real.pi/2+gap
    constructor <;> linarith [hs.1,hs.2,Real.pi_pos]

def rightArmWidth (b : Bool) : ℝ := rightParameter b - leftParameter b

def rightArmSource {Q : LevelTree} (a : PortIndex Q 1) (q : ℝ × ℝ) : Plane :=
  let b := Q.sign 1 a.1 a.2
  polarCoreSource (FiniteKinkPorts.outerRadius (childCount Q 1 a))
    (Real.pi / rightArmWidth b * (rightArmOffset b-leftParameter b))
    (Real.pi / rightArmWidth b) q

theorem rightArmSource_regular {Q : LevelTree} (a : PortIndex Q 1) (q : ℝ × ℝ)
    (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (rightArmSource a) q ∧
      Function.Bijective (fderiv ℝ (rightArmSource a) q) :=
  polarCoreSource_regular _ _ _ (FiniteKinkPorts.outerRadius_pos _)
    (div_ne_zero Real.pi_ne_zero (sub_pos.mpr (generatorParameter_width _)).ne') q hq

private theorem rightArmSource_read {Q : LevelTree} (a : PortIndex Q 1)
    (u : unitInterval) {s : ℝ} (hs : s ∈ Ioo 0 gap) :
    let b := Q.sign 1 a.1 a.2
    let t := generatorTimeAt b (rightArmLongitudinal b s) (rightArmLong_mem b hs)
    let w := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t)
    rightArmSource a (u.val,s) = bendSourcePoint w u := by
  let b := Q.sign 1 a.1 a.2
  let t := generatorTimeAt b (rightArmLongitudinal b s) (rightArmLong_mem b hs)
  change rightArmSource a (u.val,s) = u.val⁻¹ •
    ((FiniteOuterCoordinates.circleCoordinate _).symm ((↑(t.val/2 : ℝ)) : loopCircle)).val
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk,smul_smul]
  change (_ / u.val) • (Circle.exp (Real.pi / rightArmWidth b *
    (rightArmOffset b-leftParameter b) + (Real.pi / rightArmWidth b)*s) : ℂ) = _
  rw [div_eq_inv_mul]
  have he : Real.pi / rightArmWidth b * (rightArmOffset b-leftParameter b) +
      (Real.pi/rightArmWidth b)*s = 2*Real.pi / 1 * (t.val/2) := by
    change _ = 2*Real.pi / 1 * (((rightArmOffset b+s-leftParameter b)/rightArmWidth b)/2)
    ring
  rw [he]

theorem rightArmRaw_strict (b : Bool) (q : ℝ × ℝ) (hu : q.1 ∈ Ioo 0 1)
    (hs : 0 < q.2) (hmax : q.1*normalRadius+(2-q.1)*q.2 < portRadius) :
    unscaleGenerator (rightArmRaw b q) ∈ strictStrip := by
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  have h₁ : 0 < q.1*normalRadius := mul_pos hu.1 hn
  have h₂ : 0 < q.1*normalRadius+(2-q.1)*q.2 :=
    add_pos h₁ (mul_pos (by linarith [hu.2]) hs)
  have hphase : ‖(rightArmPhase b : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (rightArmPhase b).property
  have he₁ : ‖(rightArmRaw b q).1‖ = q.1*normalRadius := by
    change ‖(q.1*normalRadius) • (rightArmPhase b : ℂ)‖ = _
    rw [norm_smul,Real.norm_of_nonneg h₁.le,hphase,mul_one]
  have he₂ : ‖(rightArmRaw b q).2‖ = q.1*normalRadius+(2-q.1)*q.2 := by
    change ‖(q.1*normalRadius+(2-q.1)*q.2) • (rightArmPhase b : ℂ)‖ = _
    rw [norm_smul,Real.norm_of_nonneg h₂.le,hphase,mul_one]
  apply unscaleGenerator_strict
  · rw [he₁]; exact mul_lt_of_lt_one_left hn hu.2
  · rwa [he₂]
  · exact norm_pos_iff.mp (he₁.symm ▸ h₁)
  · exact norm_pos_iff.mp (he₂.symm ▸ h₂)

theorem literalRightArm_read {Q : LevelTree} (a : PortIndex Q 1) (q : ℝ × ℝ)
    (hu : q.1 ∈ Ioo 0 1) (hs : q.2 ∈ Ioo 0 gap)
    (hx : unscaleGenerator (rightArmRaw (Q.sign 1 a.1 a.2) q) ∈ strictStrip) :
    (actualExtendedCore Q a (rightArmSource a q)).val =
      strictStageRead a ⟨_,hx⟩ := by
  let b := Q.sign 1 a.1 a.2
  let u : unitInterval := ⟨q.1,hu.1.le,hu.2.le⟩
  let t := generatorTimeAt b (rightArmLongitudinal b q.2) (rightArmLong_mem b hs)
  let w := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t)
  rw [show rightArmSource a q = bendSourcePoint w u from
    (Prod.eta q) ▸ rightArmSource_read a u hs]
  let hR := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  let z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨bendSourcePoint w u,bendSourcePoint_mem_exterior w u hu.1⟩
  have hd := corePlaneMapStage_cylinder hR (extendedCoreDiskStage Q a)
    (extendedCoreCylinderStage Q a) (extendedCore_boundary_agrees Q a) z
  rw [bendSourcePoint_coordinates w u hu.1] at hd
  refine hd.trans (generator_stage_native a t u ⟨_,hx⟩ ?_)
  change stripScaling (unscaleGenerator (rightArmRaw b q)) = generatorLocalFlowCoords b t u
  rw [stripScaling_unscaleGenerator]
  simp only [t]
  cases hb : b
  · rw [positiveSecondArm_flow _ (by change 0 ≤ 0+q.2; linarith [hs.1]) (rightArmLong_mem false hs)]
    simp [rightArmRaw,rightArmLongitudinal,rightArmOffset,rightArmPhase,u]
  · rw [negativeRight_flow _ (by change 3*Real.pi/2 ≤ 3*Real.pi/2+q.2; linarith [hs.1])
      (rightArmLong_mem true hs)]
    simp [rightArmRaw,rightArmLongitudinal,rightArmOffset,rightArmPhase,u]

def rightArmContactParam : ℝ × ℝ := (3/4,3/40)

theorem rightArmContact_actual {Q : LevelTree} (a : PortIndex Q 1) :
    let e := rightArmPhase (Q.sign 1 a.1 a.2)
    joinedCore a (rightArmSource a rightArmContactParam) =
      A9A.inwardTorus Q Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds a (e,e) := by
  let b := Q.sign 1 a.1 a.2
  let q := rightArmContactParam
  let e := rightArmPhase b
  have hu : q.1 ∈ Ioo 0 1 := by norm_num [q,rightArmContactParam]
  have hs : q.2 ∈ Ioo 0 gap := by norm_num [q,rightArmContactParam,gap,normalRadius,portRadius]
  have hx := rightArmRaw_strict b q hu hs.1 (by norm_num [q,rightArmContactParam,normalRadius,portRadius])
  apply (joinTrack_torus_incidence_iff a _ _ 1 (rightArmSource a q) (e,e)).mpr
  apply Subtype.ext
  rw [literalRightArm_read a q hu hs hx]
  have he : unscaleGenerator (rightArmRaw b q) =
      ((Row34R3.witnessedRadius : ℝ) • (e : ℂ),(e : ℂ)) := by
    apply Prod.ext <;>
      simp [unscaleGenerator,rightArmRaw,q,rightArmContactParam,normalRadius,
        Row34R3.witnessedRadius,e] <;> norm_num <;> ring
  change (row3InwardStripMap Q a ⟨_,_⟩).val =
    (row3InwardStripMap Q a ⟨_,_⟩).val
  exact congrArg (fun z => (row3InwardStripMap Q a z).val) (Subtype.ext he)

end Poincare4D.A9X
