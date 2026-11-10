import IdealHatchPiecesTarget
import IdealPathTrace
import WhiteheadSpanningDiskTubeHatch

/-!
# Ideal design P3: the hatch pieces of a tube in the capsule plane (proof)

`idealHatchPieces_holds : idealHatchPiecesTarget`.

* The hatch point: `spanMap_hatchLow_apply`, `spanMap_hatchHigh_apply`. Undoing the twist and the gauge gives
  `hatchPoint s h z = (−c_h, C_s (u⁻¹ z))` with `u = angleH c_h ^ 2`, and `−c_h = hatchGood h + idealShift` as
  angles (two full turns in both cases).
* The trace: `tubeChart` is injective on its source, so a hatch point lies in `coreTube s r` iff `hatchPoint` lies
  in the tube of `r`; then the path trace `pathMap_slice` at the good angle `hatchGood h`.
* Roundness: `pathMap_meridian` gives the similarity `ζ ↦ c₀ + ρ • U ζ`, and `z ↦ C_s (u⁻¹ z)` is a linear isometry.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT cA cB cA_eq cB_eq spanMap hatchHomeo hatchHomeoA
  hatchHomeoB hatchHomeoA_apply hatchHomeoB_apply spanMap_hatchLow_apply spanMap_hatchHigh_apply
  mem_tubeChart_source wtR pi_gt')
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH angleH)

/-! ### The hatch point -/

theorem hatchGood_mem (h : Bool) : hatchGood h ∈ goodAngles := by
  have hπ := pi_gt'
  cases h
  · simp only [hatchGood, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by linarith, le_rfl⟩
  · simp only [hatchGood, ↓reduceIte]
    exact ⟨by linarith, by linarith⟩

theorem spanMap_hatchHomeo (h : Bool) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    spanMap (hatchHomeo h z) = tubeChart (((hatchPar h : ℝ) : Real.Angle), z) := by
  cases h
  · show spanMap (hatchHomeoA z) = tubeChart (((cA : ℝ) : Real.Angle), z)
    rw [hatchHomeoA_apply]
    exact spanMap_hatchLow_apply hz
  · show spanMap (hatchHomeoB z) = tubeChart (((cB : ℝ) : Real.Angle), z)
    rw [hatchHomeoB_apply]
    exact spanMap_hatchHigh_apply hz

/-- The linear isometry `z ↦ C_s (u⁻¹ z)` of the hatch coordinate, `u = angleH c_h ^ 2`. -/
def hatchIso (s h : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  (rotation ((angleH ((hatchPar h : ℝ) : Real.Angle) ^ 2)⁻¹)).trans (cLIE s)

theorem neg_hatchPar (h : Bool) :
    -(((hatchPar h : ℝ)) : Real.Angle) = ((hatchGood h + idealShift : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_neg, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  cases h
  · exact ⟨-2, by simp only [hatchPar, hatchGood, idealShift, Bool.false_eq_true, ↓reduceIte, cA_eq]; push_cast; ring⟩
  · exact ⟨-2, by simp only [hatchPar, hatchGood, idealShift, ↓reduceIte, cB_eq]; push_cast; ring⟩

theorem hatchPoint_eq (s h : Bool) (z : ℂ) :
    hatchPoint s h z = (((hatchGood h + idealShift : ℝ) : Real.Angle), hatchIso s h z) := by
  have e : hatchPoint s h z = (-(((hatchPar h : ℝ)) : Real.Angle),
      cIf s ((((angleH ((hatchPar h : ℝ) : Real.Angle) ^ 2)⁻¹ : Circle) : ℂ) * z)) := rfl
  rw [e, neg_hatchPar]
  refine Prod.ext rfl ?_
  show cIf s _ = hatchIso s h z
  unfold hatchIso
  rw [LinearIsometryEquiv.trans_apply, rotation_apply, cLIE_apply]

theorem norm_hatchPoint (s h : Bool) (z : ℂ) : ‖(hatchPoint s h z).2‖ = ‖z‖ := by
  rw [hatchPoint_eq]
  exact LinearIsometryEquiv.norm_map _ z

/-- The twist and the gauge carry `hatchPoint` back to the tube parameter. -/
theorem twist_gauge_hatchPoint (s h : Bool) (z : ℂ) :
    twistH (gaugeH s (hatchPoint s h z)) = (((hatchPar h : ℝ) : Real.Angle), z) := by
  unfold hatchPoint
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-! ### The trace -/

theorem hatch_mem_coreTube_iff (s h : Bool) (r : List Step) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    spanMap (hatchHomeo h z) ∈ coreTube s r ↔ hatchPoint s h z ∈ pathMap r '' stageT := by
  rw [spanMap_hatchHomeo h hz]
  have hsrc : ∀ y : Real.Angle × ℂ, ‖y.2‖ ≤ 2 → y ∈ tubeChart.source := fun y hy =>
    mem_tubeChart_source (lt_of_le_of_lt hy (by unfold wtR; norm_num))
  constructor
  · rintro ⟨y, ⟨x', ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    have hxS : x ∈ stageT := by
      obtain ⟨w, hw, rfl⟩ := hx
      exact pathMap_mapsTo r hw
    have hxn : ‖(twistH (gaugeH s x)).2‖ ≤ 2 := by
      rw [norm_twist_gauge]; exact mem_closedBall_zero_iff.1 hxS.2
    have e := tubeChart.injOn (hsrc _ hxn) (hsrc (((hatchPar h : ℝ) : Real.Angle), z) hz) hy
    have e' : x = hatchPoint s h z := by
      unfold hatchPoint
      rw [← e, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    rw [← e']; exact hx
  · intro hmem
    exact ⟨_, ⟨_, ⟨_, hmem, rfl⟩, rfl⟩, by rw [twist_gauge_hatchPoint]⟩

theorem hatch_trace (s h : Bool) (r : List Step) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    spanMap (hatchHomeo h z) ∈ coreTube s r ↔
      ∃ β ∈ anglesFrom r.length (hatchGood h), z ∈ hatchDisk s h r β := by
  rw [hatch_mem_coreTube_iff s h r hz]
  have hang : (hatchPoint s h z).1 = ((hatchGood h + idealShift : ℝ) : Real.Angle) := by rw [hatchPoint_eq]
  constructor
  · intro hmem
    have h2 : hatchPoint s h z ∈ pathMap r '' stageT ∩
        {x | x.1 = ((hatchGood h + idealShift : ℝ) : Real.Angle)} := ⟨hmem, hang⟩
    rw [pathMap_slice r (hatchGood_mem h)] at h2
    simp only [mem_iUnion] at h2
    obtain ⟨β, hβ, h3⟩ := h2
    exact ⟨β, hβ, h3⟩
  · rintro ⟨β, hβ, h3⟩
    exact image_mono (meridian_subset_stageT β) h3

/-! ### Round disks -/

/-- A similarity carries the closed disk of radius `2` onto a closed disk. -/
theorem sim_mem_iff (c₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (U : ℂ ≃ₗᵢ[ℝ] ℂ) (w : ℂ) :
    (∃ ζ : ℂ, ‖ζ‖ ≤ 2 ∧ c₀ + ρ • U ζ = w) ↔ dist w c₀ ≤ 2 * ρ := by
  rw [dist_eq_norm]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, LinearIsometryEquiv.norm_map]
    nlinarith
  · intro hw
    refine ⟨U.symm (ρ⁻¹ • (w - c₀)), ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le,
        inv_mul_le_iff₀ hρ]
      linarith
    · rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

theorem sim_mem_iff_lt (c₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (U : ℂ ≃ₗᵢ[ℝ] ℂ) (w : ℂ) :
    (∃ ζ : ℂ, ‖ζ‖ < 2 ∧ c₀ + ρ • U ζ = w) ↔ dist w c₀ < 2 * ρ := by
  rw [dist_eq_norm]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, LinearIsometryEquiv.norm_map]
    nlinarith
  · intro hw
    refine ⟨U.symm (ρ⁻¹ • (w - c₀)), ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le,
        inv_mul_lt_iff₀ hρ]
      linarith
    · rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

theorem hatchDisk_round (s h : Bool) (r : List Step) {β : ℝ} (hβ : β ∈ anglesFrom r.length (hatchGood h)) :
    ∃ c : ℂ, hatchDisk s h r β = closedBall c (2 * pathScale r) ∧
      hatchOpenDisk s h r β = ball c (2 * pathScale r) := by
  obtain ⟨c₀, U, hU⟩ := pathMap_meridian r (hatchGood_mem h) β hβ
  have hρ := (pathScale_bounds r).1
  refine ⟨(hatchIso s h).symm c₀, ?_, ?_⟩
  · ext z
    rw [mem_closedBall]
    have hd : dist z ((hatchIso s h).symm c₀) = dist (hatchIso s h z) c₀ := by
      rw [← (hatchIso s h).dist_map, LinearIsometryEquiv.apply_symm_apply]
    rw [hd, ← sim_mem_iff c₀ hρ U]
    show hatchPoint s h z ∈ pathMap r '' meridian β ↔ _
    rw [hatchPoint_eq]
    constructor
    · rintro ⟨⟨θ, ζ⟩, ⟨hθ, hζ⟩, he⟩
      rw [mem_singleton_iff] at hθ
      subst hθ
      rw [hU ζ] at he
      exact ⟨ζ, mem_closedBall_zero_iff.1 hζ, congrArg Prod.snd he⟩
    · rintro ⟨ζ, hζ, he⟩
      refine ⟨(((β + idealShift : ℝ) : Real.Angle), ζ), ⟨rfl, mem_closedBall_zero_iff.2 hζ⟩, ?_⟩
      rw [hU ζ, he]
  · ext z
    rw [mem_ball]
    have hd : dist z ((hatchIso s h).symm c₀) = dist (hatchIso s h z) c₀ := by
      rw [← (hatchIso s h).dist_map, LinearIsometryEquiv.apply_symm_apply]
    rw [hd, ← sim_mem_iff_lt c₀ hρ U]
    show hatchPoint s h z ∈ pathMap r '' openMeridian β ↔ _
    rw [hatchPoint_eq]
    constructor
    · rintro ⟨⟨θ, ζ⟩, ⟨hθ, hζ⟩, he⟩
      rw [mem_singleton_iff] at hθ
      subst hθ
      rw [hU ζ] at he
      exact ⟨ζ, mem_ball_zero_iff.1 hζ, congrArg Prod.snd he⟩
    · rintro ⟨ζ, hζ, he⟩
      refine ⟨(((β + idealShift : ℝ) : Real.Angle), ζ), ⟨rfl, mem_ball_zero_iff.2 hζ⟩, ?_⟩
      rw [hU ζ, he]

theorem hatchDisk_nil (s h : Bool) : hatchDisk s h [] (hatchGood h) = closedBall (0 : ℂ) 2 := by
  ext z
  show hatchPoint s h z ∈ pathMap [] '' meridian (hatchGood h) ↔ _
  rw [pathMap_nil, image_id, mem_closedBall_zero_iff, hatchPoint_eq]
  constructor
  · rintro ⟨-, hn⟩
    have := mem_closedBall_zero_iff.1 hn
    rwa [LinearIsometryEquiv.norm_map] at this
  · intro hn
    exact ⟨rfl, mem_closedBall_zero_iff.2 (by rw [LinearIsometryEquiv.norm_map]; exact hn)⟩

/-- **The hatch pieces of a tube** (frozen `idealHatchPiecesTarget`). -/
theorem idealHatchPieces_holds : idealHatchPiecesTarget := by
  intro s h
  refine ⟨hatchGood_mem h, fun z hz => spanMap_hatchHomeo h hz,
    fun z => ⟨by rw [hatchPoint_eq], norm_hatchPoint s h z⟩, fun r z hz => hatch_trace s h r hz,
    fun r β hβ => hatchDisk_round s h r hβ, ?_, ?_, ?_, hatchDisk_nil s h⟩
  · intro r β hβ β' hβ' hne
    rw [Set.disjoint_left]
    intro z hz hz'
    exact Set.disjoint_left.1 (pathMap_disjoint r (hatchGood_mem h) hβ hβ' hne) hz hz'
  · intro q st st' r r' γ γ' hn hk
    rw [Set.disjoint_left]
    intro z hz hz'
    exact Set.disjoint_left.1 (pathMap_siblings q r r' hn hk)
      (image_mono (meridian_subset_stageT γ) hz) (image_mono (meridian_subset_stageT γ') hz')
  · intro q r hr β hβ γ hγ z hz
    exact pathMap_nest q hr (anglesFrom_subset _ (hatchGood_mem h) hβ) hγ hz

end Poincare4D.IdealDesign
