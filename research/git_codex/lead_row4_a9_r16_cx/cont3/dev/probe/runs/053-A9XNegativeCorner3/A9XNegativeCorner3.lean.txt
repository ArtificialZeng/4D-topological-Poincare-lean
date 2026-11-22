import A9XNegativeModel3
import A9XGeneratorNative3
import A9XCylinderContact3

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)
open BoundaryPeriodicLocal (leftParameter rightParameter)
open GlobalSelfPlumbing (normalRadius)

private def halfTime : unitInterval := ⟨1/2,by norm_num,by norm_num⟩

private def angleTimeAffine : ℝ ≃ₜ ℝ where
  toFun l := (l - leftParameter true) / (rightParameter true - leftParameter true) / 2
  invFun s := 2 * s * (rightParameter true - leftParameter true) + leftParameter true
  left_inv l := by
    have hn := (sub_pos.mpr (generatorParameter_width true)).ne'
    dsimp only
    field_simp
    ring
  right_inv s := by
    have hn := (sub_pos.mpr (generatorParameter_width true)).ne'
    dsimp only
    field_simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def negativeCylinderParams (Q : LevelTree) (a : PortIndex Q 1) :
    Set (coreCylinderDomain Q a) :=
  ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm ''
    (((↑) : ℝ → loopCircle) '' (angleTimeAffine '' negativeAngleBand))) ×ˢ negativeTimeBand

private theorem negativeCylinderParams_open (Q : LevelTree) (a : PortIndex Q 1) :
    IsOpen (negativeCylinderParams Q a) := by
  have ho : IsOpenMap ((↑) : ℝ → loopCircle) := QuotientAddGroup.isOpenMap_coe
  have ht : IsOpen negativeTimeBand :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  exact ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.isOpenMap _
    (ho _ (angleTimeAffine.isOpenMap _ isOpen_Ioo))).prod ht

private def negativeCylinderParam (Q : LevelTree) (a : PortIndex Q 1)
    (l : ℝ) (hl : l ∈ negativeAngleBand) (u : unitInterval) : coreCylinderDomain Q a :=
  ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
    (generatorLocalPhase (generatorTimeAt true l (negativeAngle_mem_local hl))),u)

private theorem negativeCylinderParam_mem (Q : LevelTree) (a : PortIndex Q 1)
    (l : ℝ) (hl : l ∈ negativeAngleBand) (u : unitInterval) (hu : u ∈ negativeTimeBand) :
    negativeCylinderParam Q a l hl u ∈ negativeCylinderParams Q a :=
  ⟨⟨_,⟨angleTimeAffine l,⟨l,hl,rfl⟩,rfl⟩,rfl⟩,hu⟩

private theorem negativeCylinderParam_of_mem (Q : LevelTree) (a : PortIndex Q 1)
    {p : coreCylinderDomain Q a} (hp : p ∈ negativeCylinderParams Q a) :
    ∃ (l : ℝ) (hl : l ∈ negativeAngleBand), p = negativeCylinderParam Q a l hl p.2 ∧
      p.2 ∈ negativeTimeBand := by
  rcases hp with ⟨⟨z,⟨s,⟨l,hl,hs⟩,hz⟩,he⟩,ht⟩
  subst s
  subst z
  exact ⟨l,hl,Prod.ext he.symm rfl,ht⟩

def coreRawRead {Q : LevelTree} (a : PortIndex Q 1) (y : Stage Q 2) : FourSpace :=
  stripScaling ((strictNativeChart a).symm y.val)

theorem coreRawRead_native {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) :
    coreRawRead a (strictStageRead a x) = stripScaling x.val := by
  change stripScaling ((strictNativeChart a).symm (strictNative a x)) = _
  rw [strictNativeChart_inverse]

private theorem negativeCylinder_native {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (l : ℝ) (hl : l ∈ negativeAngleBand)
    (u : unitInterval) (hu : u ∈ negativeTimeBand) :
    ∃ x : strictStrip, extendedCoreCylinderStage Q a (negativeCylinderParam Q a l hl u) =
      strictStageRead a x ∧
      coreRawRead a (strictStageRead a x) =
        generatorLocalFlowCoords true (generatorTimeAt true l (negativeAngle_mem_local hl)) u := by
  let t := generatorTimeAt true l (negativeAngle_mem_local hl)
  let v := generatorLocalFlowCoords true t u
  have hv := negativeFlow_window l hl u hu
  let x : strictStrip := ⟨unscaleGenerator v,unscaleGenerator_strict _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1⟩
  have hx : stripScaling x.val = v := stripScaling_unscaleGenerator v
  refine ⟨x,generator_stage_native a t u x (by rw [hs]; exact hx),?_⟩
  rw [coreRawRead_native]
  exact hx

/-- At a negative generator bend, the actual exact core image has a raw
coordinate corner at a retained point strictly inside a native block chart. -/
theorem negativeExtendedCore_raw_corner {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) :
    ∃ (y : Complement Q) (x : strictStrip) (V : Set (Stage Q 2)),
      y.val = strictStageRead a x ∧ y.val ∈ extendedCoreSet Q a ∧
      IsOpen V ∧ y.val ∈ V ∧
      (coreRawRead a y.val).1.re = 0 ∧ (coreRawRead a y.val).2.re = 0 ∧
      (coreRawRead a y.val).1.im - (coreRawRead a y.val).2.im = 0 ∧
      ∀ z ∈ extendedCoreSet Q a, z ∈ V →
        (coreRawRead a z).1.re ≤ 0 ∧ (coreRawRead a z).2.re ≤ 0 ∧
        0 ≤ (coreRawRead a z).1.im - (coreRawRead a z).2.im := by
  have hl : Real.pi/2 ∈ negativeAngleBand := ⟨by linarith,by linarith⟩
  have hu : halfTime ∈ negativeTimeBand := ⟨by norm_num [halfTime],by norm_num [halfTime]⟩
  let p := negativeCylinderParam Q a (Real.pi/2) hl halfTime
  have hp₀ : (0 : ℝ) < p.2.val := by change (0 : ℝ) < 1/2; norm_num
  have hp₁ : p.2.val < 1 := by change (1/2 : ℝ) < 1; norm_num
  let y : Complement Q := ⟨extendedCoreCylinderStage Q a p,
    extendedCoreCylinderStage_off Q a p.1 p.2 hp₀⟩
  have hy : y.val ∈ extendedCoreSet Q a := by
    rw [extendedCoreCarrier_eq]
    exact ⟨Or.inr (mem_range_self p),y.property⟩
  obtain ⟨x,hx,hcoord⟩ := negativeCylinder_native a hs _ hl halfTime hu
  obtain ⟨V,hVo,hVp,hV⟩ := extendedCore_window Q a hp₀ hp₁ (negativeCylinderParams_open Q a)
    (negativeCylinderParam_mem Q a _ hl halfTime hu)
  have he : coreRawRead a y.val = ((halfTime.val * normalRadius) • Complex.I,
      (halfTime.val * normalRadius) • Complex.I) := by
    change coreRawRead a (extendedCoreCylinderStage Q a p) = _
    rw [hx,hcoord,negativeFlow_center]
  refine ⟨y,x,V,hx,hy,hVo,hVp,?_,?_,?_,?_⟩
  · rw [he]; simp
  · rw [he]; simp
  · rw [he]; simp
  · intro z hz hV'
    obtain ⟨q,hq,hzq⟩ := hV _ hz hV'
    obtain ⟨l,hl,hparam,hu'⟩ := negativeCylinderParam_of_mem Q a hq
    obtain ⟨w,hw,hread⟩ := negativeCylinder_native a hs l hl q.2 hu'
    rw [hparam,hw] at hzq
    rw [← hzq,hread]
    have hv := negativeFlow_window l hl q.2 hu'
    exact hv.2.2.2.2

end Poincare4D.A9X
