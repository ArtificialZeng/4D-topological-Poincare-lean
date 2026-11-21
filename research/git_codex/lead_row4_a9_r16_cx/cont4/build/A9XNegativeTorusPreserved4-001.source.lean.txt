import A9XNegativeTrackLocality4
import A9AGlobalWindows
import A9XNegativeCorner3

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Topology Metric
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem inwardTorus_raw_snd_norm {Q : LevelTree} (a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    ‖(coreRawRead a (A9A.inwardTorus Q r hr a p).val).2‖ = ThreeStageMeridian.faceRadius := by
  let x : strictStrip := ⟨(r • (p.1 : ℂ),(p.2 : ℂ)),by
    have h₁ := mem_sphere_zero_iff_norm.mp p.1.property
    have h₂ := mem_sphere_zero_iff_norm.mp p.2.property
    change ‖r • (p.1 : ℂ)‖ < 1 ∧ ‖(p.2 : ℂ)‖ < 4/3 ∧
      r • (p.1 : ℂ) ≠ 0 ∧ (p.2 : ℂ) ≠ 0
    rw [norm_smul,Real.norm_of_nonneg hr.1.le,h₁,mul_one,h₂]
    exact ⟨hr.2,by norm_num,smul_ne_zero hr.1.ne' (Circle.coe_ne_zero p.1),
      Circle.coe_ne_zero p.2⟩⟩
  change ‖(coreRawRead a (strictStageRead a x)).2‖ = _
  rw [coreRawRead_native]
  change ‖ThreeStageMeridian.faceRadius • (p.2 : ℂ)‖ = _
  rw [norm_smul,mem_sphere_zero_iff_norm.mp p.2.property,mul_one,Real.norm_of_nonneg]
  norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,GlobalSelfPlumbing.portRadius]

/-- The entire proper motion preserves every original parameter-level
incidence with the inward torus of this port. -/
theorem negativeCoreTrack_torus_incidence_iff {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (r : ℝ) (hr : 0 < r ∧ r < 1)
    (m : unitInterval) (z : Plane) (p : S1 × S1) :
    negativeCoreTrack a hs (m,z) = A9A.inwardTorus Q r hr a p ↔
      actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p := by
  obtain h | ⟨x,y,hx,hy,hxN,hyN⟩ := negativeCoreTrack_fixed_or_inner a hs m z
  · rw [h]
  · have htor := inwardTorus_raw_snd_norm a r hr p
    have hN : normalRadius < ThreeStageMeridian.faceRadius := by
      norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,GlobalSelfPlumbing.portRadius]
    constructor
    · intro h
      have he : (A9A.inwardTorus Q r hr a p).val = strictStageRead a x := h ▸ hx
      rw [he,coreRawRead_native] at htor
      exact (hN.not_ge (htor ▸ hxN.le)).elim
    · intro h
      have he : (A9A.inwardTorus Q r hr a p).val = strictStageRead a y := h ▸ hy
      rw [he,coreRawRead_native] at htor
      exact (hN.not_ge (htor ▸ hyN.le)).elim

end Poincare4D.A9X
