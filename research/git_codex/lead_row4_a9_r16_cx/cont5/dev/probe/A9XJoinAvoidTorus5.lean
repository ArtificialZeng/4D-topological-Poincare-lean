import A9XJoinMotion5
import A9XNegativeTorusPreserved4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (center)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem inwardTorus_raw_read {Q : LevelTree} (a : PortIndex Q 1) (r : ℝ)
    (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    ∃ v : ClosedCoreCross, (A9A.inwardTorus Q r hr a p).val = rawCoreStage a v ∧
      ‖v.val.1‖ = r*normalRadius ∧ ‖v.val.2‖ = ThreeStageMeridian.faceRadius := by
  let y : FourSpace := ((r*normalRadius) • (p.1 : ℂ),ThreeStageMeridian.faceRadius • (p.2 : ℂ))
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  have hf : 0 < ThreeStageMeridian.faceRadius := by
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  have h₁ : ‖y.1‖ = r*normalRadius := by
    dsimp only [y]
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hr.1.le hn.le),
      mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
  have h₂ : ‖y.2‖ = ThreeStageMeridian.faceRadius := by
    dsimp only [y]
    rw [norm_smul,Real.norm_of_nonneg hf.le,mem_sphere_zero_iff_norm.mp p.2.property,mul_one]
  have hlt₁ : ‖y.1‖ < normalRadius := by rw [h₁]; exact mul_lt_of_lt_one_left hn hr.2
  have hlt₂ : ‖y.2‖ < portRadius := by
    rw [h₂]
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  let v : ClosedCoreCross := ⟨y,Or.inr ⟨hlt₁.le,hlt₂.le⟩⟩
  have hstrict : unscaleGenerator y ∈ strictStrip := unscaleGenerator_strict y hlt₁ hlt₂
    (norm_pos_iff.mp (h₁.symm ▸ mul_pos hr.1 hn)) (norm_pos_iff.mp (h₂.symm ▸ hf))
  refine ⟨v,?_,h₁,h₂⟩
  rw [rawCoreStage_strict a v hstrict]
  have hex : unscaleGenerator y = (r • (p.1 : ℂ),(p.2 : ℂ)) := by
    apply Prod.ext
    · change (8 : ℝ) • ((r*normalRadius) • (p.1 : ℂ)) = _
      rw [smul_smul,show (8 : ℝ)*(r*normalRadius) = r by norm_num [normalRadius]; ring]
    · change (16/3 : ℝ) • (ThreeStageMeridian.faceRadius • (p.2 : ℂ)) = _
      rw [smul_smul,show (16/3 : ℝ)*ThreeStageMeridian.faceRadius = 1 by
        norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius],one_smul]
  change (row3InwardStripMap Q a ⟨(r • (p.1 : ℂ),(p.2 : ℂ)),_⟩).val =
    (row3InwardStripMap Q a ⟨unscaleGenerator y,_⟩).val
  exact congrArg (fun z => (row3InwardStripMap Q a z).val) (Subtype.ext hex.symm)

/-- The entire closed ordinary window lies outside the torus wall on
either arm. This statement also covers the initial member of the track. -/
theorem stageClosedPort_ne_inwardTorus {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1)
    (z : closedPortSource (ordinaryPort a j))
    (hz : 7/32 ≤ dist z.val.1 (center (ordinaryPort a j))) :
    stageClosedPort a j z ≠ (A9A.inwardTorus Q r hr a p).val := by
  obtain ⟨v,hv,h₁,h₂⟩ := inwardTorus_raw_read a r hr p
  let sign := Q.sign 1 a.1
  let q := ((BlockSpineConstruction.localCoordinates (sign a.2)).symm v)
  have hq : KinkyPlumbing.closedRealization (sign a.2) (by norm_num : normalRadius ≤ portRadius) q = v.val :=
    congrArg Subtype.val ((BlockSpineConstruction.localCoordinates (sign a.2)).apply_symm_apply v)
  have hL : ‖v.val.1‖ < 7/32 := by
    have h := mul_lt_mul_of_pos_right hr.2 (by norm_num [normalRadius] : 0 < normalRadius)
    rw [h₁]
    norm_num [normalRadius] at *
    linarith
  have hR : ‖v.val.2‖ < 7/32 := by
    rw [h₂]
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  intro ht
  rw [hv] at ht
  change blockIn Q 2 1 one_le_two a.1 (closedPortMap sign (ordinaryPort a j) z) =
    blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion sign a.2 q) at ht
  have he := (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1) ht
  rcases le_or_gt (dist z.val.1 (center (ordinaryPort a j))) portRadius with hi | ho
  · rw [closedPortMap_local _ _ _ hi] at he
    have hq' := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign a.2).injective he
    have hu : ThreeStageSmoothAtlas.patchCoord sign (ordinaryPort a j) z.val = v.val := by
      rw [← hq,← hq']
      let w : ClosedCoreCross :=
        ⟨ThreeStageSmoothAtlas.patchCoord sign (ordinaryPort a j) z.val,
          ThreeStageSmoothAtlas.patchCoord_mem_le sign (ordinaryPort a j) z.property.2 hi⟩
      exact (ThreeStageSmoothAtlas.realization_symm sign a.2 w).symm
    unfold ThreeStageSmoothAtlas.patchCoord ThreeStageSmoothAtlas.portMap at hu
    rw [dist_eq_norm] at hz
    cases j
    · have h := congrArg (fun x : FourSpace => ‖x.1‖) hu
      change ‖z.val.1-center (ordinaryPort a false)‖ = ‖v.val.1‖ at h
      exact hL.not_ge (h ▸ hz)
    · have h := congrArg (fun x : FourSpace => ‖x.2‖) hu
      change ‖KinkyPlumbing.planeTwist (sign a.2) (z.val.1-center (ordinaryPort a true))‖ = ‖v.val.2‖ at h
      rw [KinkyPlumbing.norm_planeTwist] at h
      exact hR.not_ge (h ▸ hz)
  · rw [closedPortMap_outside _ _ _ ho.le] at he
    apply ThreeStageSmoothAtlas.cell_ne_lower sign a.2 q _ _ (closedPortOutside z ho.le) he.symm
    · rw [hq]
      exact hL.trans (by norm_num [portRadius])
    · rw [hq]
      exact hR.trans (by norm_num [portRadius])

theorem ordinaryJoinMotion_ne_inwardTorus {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1)
    (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    ordinaryJoinMotion a j (m,u,s) ≠ (A9A.inwardTorus Q r hr a p).val :=
  stageClosedPort_ne_inwardTorus a j r hr p (ordinaryMotionPoint a j m u s)
    (ordinaryJoinRaw_base_dist _ _ m u (ordinaryParameter_bound s))

end Poincare4D.A9X
