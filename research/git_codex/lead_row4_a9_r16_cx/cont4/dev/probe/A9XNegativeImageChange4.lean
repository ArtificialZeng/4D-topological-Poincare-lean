import A9XCornerDisarmed4
import A9XNegativeBendChart4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.style.haveILetI false
open Set Topology Metric
open scoped Manifold
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private theorem literal_core_at_pivot {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : LeftBendParameter) (hs : s.val = 0) :
    strictRawCoreRead a leftTerminalRaw (u.val,0) =
      extendedCoreCylinderStage Q a (leftBendMark a s,u) := by
  have hx : unscaleGenerator (leftTerminalRaw (u.val,s.val)) ∈ strictStrip :=
    leftBendRaw_strict 1 u hu₀ hu₁ (by rw [hs,abs_zero]; exact (bendWidth_bounds u).1)
  have h := (negativeRoundedCore_left_read a hb u hu₀ s hx).symm.trans
    (negativeRoundedCore_pivot a hb u hu₀ s hs)
  rwa [hs] at h

private theorem literal_left_window_nonneg {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) :
    ∃ V : Set (Stage Q 2), IsOpen V ∧
      strictRawCoreRead a leftTerminalRaw (1/2,0) ∈ V ∧
      ∀ z ∈ extendedCoreSet Q a, z ∈ V →
        0 ≤ (coreRawRead a z).1.im - (coreRawRead a z).2.im := by
  let u : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  let s : LeftBendParameter := ⟨0,by constructor <;> norm_num⟩
  have hs : s.val = 0 := rfl
  have hu₀ : 0 < u.val := by norm_num [u]
  have hu₁ : u.val < 1 := by norm_num [u]
  let U := leftBendOpenMark a ×ˢ negativeTimeBand
  have hU : IsOpen U := (leftBendOpenMark_open a).prod
    ((isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const))
  have hp : (leftBendMark a s,u) ∈ U := by
    refine ⟨⟨0,⟨by norm_num,by norm_num⟩,rfl⟩,?_⟩
    exact ⟨by norm_num [u],by norm_num [u]⟩
  obtain ⟨V,hV,hVo,hLoc⟩ := extendedCore_window Q a
    (p := (leftBendMark a s,u)) hu₀ hu₁ hU hp
  have hpV : strictRawCoreRead a leftTerminalRaw (1/2,0) ∈ V :=
    literal_core_at_pivot a hb u hu₀ hu₁ s hs ▸ hVo
  refine ⟨V,hV,hpV,?_⟩
  intro z hz hzV
  obtain ⟨⟨v,t⟩,hq,hzq⟩ := hLoc z hz hzV
  obtain ⟨x,hx,hmark⟩ := hq.1
  have ht : t ∈ negativeTimeBand := hq.2
  let x' : LeftBendParameter := ⟨x,hx.1.le,hx.2.le⟩
  change leftBendMark a x' = v at hmark
  subst v
  let l := Real.pi/2+x
  have hl : l ∈ negativeAngleBand := by
    change Real.pi/2-1/64 < Real.pi/2+x ∧ Real.pi/2+x < Real.pi/2+1/64
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let F := generatorLocalFlowCoords true (generatorTimeAt true l (negativeAngle_mem_local hl)) t
  have hF := negativeFlow_window l hl t ht
  let w : strictStrip := ⟨unscaleGenerator F,unscaleGenerator_strict F hF.1 hF.2.1
    hF.2.2.1 hF.2.2.2.1⟩
  rw [← hzq,← leftBendLocalMotion_literal a hb]
  have hread : leftBendLocalMotion a (0,t,x') = strictStageRead a w := by
    let p : ClosedCoreCross := ⟨leftBendRaw 0 t.val x,
      leftBendRaw_closedCross 0 t (leftBendParameter_bound x')⟩
    change rawCoreStage a p = _
    have he : p.val = F :=
      (leftBendRaw_literal x (leftBendParameter_bound x') t).choose_spec
    have hp : unscaleGenerator p.val ∈ strictStrip := he.symm ▸ w.property
    rw [rawCoreStage_strict a p hp]
    exact congrArg (strictStageRead a) (Subtype.ext (congrArg unscaleGenerator he))
  rw [hread,coreRawRead_native]
  change 0 ≤ (stripScaling (unscaleGenerator F)).1.im - (stripScaling (unscaleGenerator F)).2.im
  rw [stripScaling_unscaleGenerator]
  exact hF.2.2.2.2.2.2

/-- The exact-image premise of the old negative obstruction fails for
the terminal core on the very same port and in the old corner window. -/
theorem negativeRoundedCore_has_new_point {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (hb : Q.sign 1 a.1 a.2 = true) :
    ∃ z : Plane, (negativeRoundedCore a hb z).val ∉ extendedCoreSet Q a := by
  letI := S.charts
  obtain ⟨V,hV,hpV,hbound⟩ := literal_left_window_nonneg a hb
  let u : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have hu₀ : 0 < u.val := by norm_num [u]
  have hu₁ : u.val < 1 := by norm_num [u]
  have hw := bendWidth_pos ⟨hu₀,hu₁⟩
  have hc := (leftBend_stage_regular S a u hu₀ hu₁ 0 (by simpa using hw.le)).1.continuousAt
  have hassoc : ContinuousAt (fun s : ℝ => (u.val,s)) 0 := by fun_prop
  have hnear : {s | strictRawCoreRead a leftTerminalRaw (u.val,s) ∈ V} ∈ 𝓝 (0 : ℝ) :=
    (hc.comp hassoc).preimage_mem_nhds (hV.mem_nhds hpV)
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp hnear
  let s := min (δ/2) (bendWidth u.val/2)
  have hs₀ : 0 < s := lt_min (by linarith) (by linarith)
  have hs₁ : s < bendWidth u.val := (min_le_right _ _).trans_lt (by linarith)
  have hs₂ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hs₃ : |s| ≤ bendWidth u.val := (abs_of_pos hs₀).symm ▸ hs₁.le
  let x : LeftBendParameter := ⟨s,abs_le.mp
    (hs₃.trans (by linarith [(bendWidth_bounds u).2.1,u.property.2]))⟩
  have hx : unscaleGenerator (leftTerminalRaw (u.val,s)) ∈ strictStrip :=
    leftBendRaw_strict 1 u hu₀ hu₁ hs₃
  let z := bendSourcePoint (leftBendMark a x) u
  have hz : (negativeRoundedCore a hb z).val = strictRawCoreRead a leftTerminalRaw (u.val,s) :=
    negativeRoundedCore_left_read a hb u hu₀ x hx
  have hzV : (negativeRoundedCore a hb z).val ∈ V := by
    rw [hz]
    exact hδV (mem_ball_zero_iff.mpr (by simpa [Real.norm_eq_abs,abs_of_pos hs₀] using hs₂))
  refine ⟨z,fun h => ?_⟩
  have hzN := hbound _ h hzV
  rw [hz,strictRawCoreRead,dite_eq_left hx,coreRawRead_native,stripScaling_unscaleGenerator] at hzN
  exact (leftTerminalRaw_corner_inequality_reversed u hs₀ hs₁).not_ge hzN

end Poincare4D.A9X
