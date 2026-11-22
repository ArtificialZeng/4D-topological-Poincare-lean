import A9XJoinFlow5
import A9XOrdinaryBounds5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap)
open FiniteKinkPorts (center)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

abbrev OrdinaryMotionDomain {Q : LevelTree} (a : PortIndex Q 1) :=
  unitInterval × unitInterval × OrdinaryJoinParameter (Q.sign 1 a.1 a.2)

def ordinaryMotionPoint {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    closedPortSource (ordinaryPort a j) :=
  ⟨ordinaryJoinRaw (ordinaryPort a j) (Q.sign 1 a.1 a.2) m.val u.val s.val,
    ordinaryJoinRaw_closedPort _ _ m u (ordinaryParameter_bound s)⟩

def ordinaryJoinMotion {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) :
    C(OrdinaryMotionDomain a,Stage Q 2) := by
  have h : Continuous (fun p : OrdinaryMotionDomain a => (p.1.val,p.2.1.val,p.2.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact (stageClosedPort a j).comp ⟨fun p => ordinaryMotionPoint a j p.1 p.2.1 p.2.2,
    ((ordinaryJoinRaw_continuous (ordinaryPort a j) _).comp h).subtype_mk _⟩

theorem ordinaryJoinMotion_fixed {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2))
    (h : joinTaperWidth (Q.sign 1 a.1 a.2) u.val ≤ |s.val|) :
    ordinaryJoinMotion a j (m,u,s) = ordinaryJoinMotion a j (0,u,s) :=
  congrArg (stageClosedPort a j) (Subtype.ext (ordinaryJoinRaw_fixed _ _ m.val u.val s.val h))

theorem ordinaryJoinMotion_interior {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2))
    (hu : 0 < u.val) :
    ordinaryJoinMotion a j (m,u,s) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  apply stageClosedPort_off_lower
  · have h := ordinaryJoinRaw_base_dist (ordinaryPort a j) _ m u (ordinaryParameter_bound s)
    intro he
    change (ordinaryJoinRaw (ordinaryPort a j) (Q.sign 1 a.1 a.2) m.val u.val s.val).1 =
      center (ordinaryPort a j) at he
    rw [he,dist_self] at h
    norm_num at h
  · change (u.val*normalRadius) • Complex.I ≠ 0
    exact smul_ne_zero (mul_pos hu (by norm_num [normalRadius])).ne' Complex.I_ne_zero

private theorem ordinaryRaw_local {n : ℕ} (a : FiniteKinkPorts.Label n) (b : Bool)
    (t s : ℝ) (hs : s ≤ 0) :
    ordinaryJoinRaw a b 0 t s =
      (center a + joinArmHeight b t s • Complex.I,(t*normalRadius) • Complex.I) := by
  simp [ordinaryJoinRaw,joinHingeMove_zero,max_eq_right hs,joinHorizontal,joinLongitudinal,
    joinArmHeight_eq]

private theorem joinMotion_local_read {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) (hs : s.val ≤ 0) :
    ordinaryJoinMotion a j (0,u,s) =
      extendedCoreCylinderStage Q a (ordinaryJoinMark a j s,u) := by
  let b := Q.sign 1 a.1 a.2
  let p := ordinaryMotionPoint a j 0 u s
  let k := joinArmHeight b u.val s.val
  let t := joinLocalTime j s hs
  have hval : p.val = (center (ordinaryPort a j) + k • Complex.I,
      (u.val*normalRadius) • Complex.I) := ordinaryRaw_local _ b u.val s.val hs
  have hk₀ : 0 ≤ k := by
    unfold k joinArmHeight
    exact add_nonneg (mul_nonneg u.property.1 (by norm_num [normalRadius]))
      (mul_nonneg (by linarith [u.property.2]) (joinLocalEta_mem s hs).1)
  have hk₁ : k ≤ portRadius := by
    unfold k
    rw [joinArmHeight_eq]
    have h := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith [u.property.2] : 0 ≤ 2-u.val)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (joinGeneratorWidth_pos b).le)) hs
    rw [mul_assoc] at h
    linarith
  have hp : dist p.val.1 (center (ordinaryPort a j)) ≤ portRadius := by
    rw [hval,dist_eq_norm,add_sub_cancel_left,norm_smul,Complex.norm_I,mul_one,Real.norm_of_nonneg hk₀]
    exact hk₁
  have hmark : ordinaryJoinMark a j s = (localCylinderPortParam a t u).1 := by
    change (FiniteOuterCoordinates.circleCoordinate _).symm (ordinaryJoinPhase j s.val) = _
    rw [ordinaryJoinPhase_local j s hs]
  have hc : ThreeStageSmoothAtlas.patchCoord (Q.sign 1 a.1) (ordinaryPort a j) p.val =
      generatorLocalFlowCoords b t u := by
    rw [hval,joinLocalFlow_coords j s hs u]
    unfold ThreeStageSmoothAtlas.patchCoord ThreeStageSmoothAtlas.portMap
    simp only [ordinaryPort,add_sub_cancel_left]
    cases j
    · rfl
    · have htwist (v : ℝ) : KinkyPlumbing.planeTwist b (v • Complex.I) =
          if b then v • (-Complex.I) else v • Complex.I := by
        cases b
        · rfl
        · change Complex.conjCLE (v • Complex.I) = _
          rw [map_smul,Complex.conjCLE_apply,Complex.conj_I]
          rfl
      change (KinkyPlumbing.planeTwist b ((u.val*normalRadius) • Complex.I),
        KinkyPlumbing.planeTwist b (k • Complex.I)) = _
      rw [htwist,htwist]
      split <;> rfl
  change stageClosedPort a j p = _
  rw [hmark]
  change (blockIn Q 2 1 one_le_two a.1) (closedPortMap (Q.sign 1 a.1) _ p) = _
  rw [closedPortMap_local _ _ p hp]
  exact rawCoreStage_generator a t u ⟨_,ThreeStageSmoothAtlas.patchCoord_mem_le _ _ p.property.2 hp⟩ hc

private theorem ordinary_port_center {Q : LevelTree} (a : PortIndex Q 1) (j : Bool) :
    center (ordinaryPort a j) =
      FiniteKinkGeneratorTubes.blockCenter a.2 + (if j then (-1 : ℂ) else 1) := by
  rw [← FiniteKinkGeneratorTubes.center_formula]
  cases j <;> simp [GlobalSelfPlumbing.center]

private theorem joinMotion_outside_coords {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) (hs : 0 < s.val) :
    (ordinaryMotionPoint a j 0 u s).val = generatorOutsideRaw a (joinOutsideTime j s hs) u := by
  rw [generatorOutsideRaw_read _ _ _ (outsideGamma_core_norm _)]
  change ordinaryJoinRaw (ordinaryPort a j) _ 0 u.val s.val = _
  unfold ordinaryJoinRaw
  rw [joinHingeMove_zero,max_eq_left hs.le,ordinary_port_center]
  simp only [joinLongitudinal,sub_self,mul_zero,add_zero]
  apply Prod.ext
  · apply Complex.ext
    · cases j <;> simp only [joinOutsideTime,Bool.false_eq_true,ite_false,ite_true,
        Complex.add_re,Complex.one_re,Complex.neg_re,Complex.ofReal_re,Complex.smul_re,
        Complex.I_re,smul_eq_mul,mul_zero,add_zero,BoundaryPeriodicOutside.gamma_core_re,
        BoundaryPeriodicOutside.smoothstep,joinHorizontal] <;> ring
    · cases j <;> simp only [joinOutsideTime,Bool.false_eq_true,ite_false,ite_true,
        Complex.add_im,Complex.one_im,Complex.neg_im,Complex.ofReal_im,Complex.smul_im,
        Complex.I_im,smul_eq_mul,mul_one,add_zero,BoundaryPeriodicOutside.gamma_core_im] <;> ring
  · rfl

private theorem joinMotion_outside_read {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) (hs : 0 < s.val) :
    ordinaryJoinMotion a j (0,u,s) =
      extendedCoreCylinderStage Q a (ordinaryJoinMark a j s,u) := by
  let p := ordinaryMotionPoint a j 0 u s
  let t := joinOutsideTime j s hs
  have he : p.val = generatorOutsideRaw a t u := joinMotion_outside_coords a j u s hs
  have hp : portRadius ≤ dist p.val.1 (center (ordinaryPort a j)) := by
    have h := Complex.abs_im_le_norm (p.val.1-center (ordinaryPort a j))
    have hz : (center (ordinaryPort a j)).im = 0 := by simp [FiniteKinkPorts.center]
    rw [Complex.sub_im,hz,sub_zero] at h
    have hh : portRadius ≤ p.val.1.im := by
      change portRadius ≤ (ordinaryJoinRaw _ _ 0 u.val s.val).1.im
      rw [ordinaryJoinRaw_im,joinHingeMove_zero,max_eq_left hs.le,joinLongitudinal,sub_self,mul_zero,add_zero]
      have h := (ordinaryParameter_bound s).trans (joinBandWidth_bounds (Q.sign 1 a.1 a.2)).2.1
      rw [abs_of_pos hs] at h
      have he := mul_nonneg hs.le (show 0 ≤ 1-2*s.val by linarith)
      norm_num [portRadius] at *
      nlinarith
    rw [dist_eq_norm]
    exact hh.trans ((le_abs_self _).trans h)
  have hmark : ordinaryJoinMark a j s =
      (FiniteOuterCoordinates.circleCoordinate _).symm (generatorOutsidePhase t) := by
    change (FiniteOuterCoordinates.circleCoordinate _).symm (ordinaryJoinPhase j s.val) = _
    rw [ordinaryJoinPhase_outside j s hs]
  change (blockIn Q 2 1 one_le_two a.1) (closedPortMap _ _ p) = _
  rw [closedPortMap_outside _ _ p hp,hmark]
  change _ = (blockIn Q 2 1 one_le_two a.1)
    (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a
      ((FiniteOuterCoordinates.circleCoordinate _).symm (generatorOutsidePhase t),u))
  have hgen := congrArg (blockIn Q 2 1 one_le_two a.1)
    (connecting_outsideGenerator Q a t u (joinOutsideTime_lt_one j s hs))
  refine Eq.trans ?_ hgen.symm
  rw [CassonDesignRealization.ArbitraryFinite.block_outside,BlockSpineConstruction.homotopy_outsideRun]
  apply congrArg (blockIn Q 2 1 one_le_two a.1)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 a.1))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem ordinaryJoinMotion_literal {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    ordinaryJoinMotion a j (0,u,s) =
      extendedCoreCylinderStage Q a (ordinaryJoinMark a j s,u) := by
  rcases le_or_gt s.val 0 with hs | hs
  · exact joinMotion_local_read a j u s hs
  · exact joinMotion_outside_read a j u s hs

end Poincare4D.A9X
