import A9XRightArmGerm5
import A9XRadialCriterion5
import A9XJoinSource5
import A9XStrictCoreRank4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem rightArmRaw_regular (b : Bool) (q : ℝ × ℝ) (hq : q.1 < 1) :
    ContDiffAt ℝ ∞ (rightArmRaw b) q ∧ Function.Injective (fderiv ℝ (rightArmRaw b) q) := by
  let d : ℂ := (rightArmPhase b : ℂ)
  let M : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let L : (ℝ × ℝ) →L[ℝ] FourSpace := M.prodMap M
  have he : rightArmRaw b = L ∘ coreContactRadii := rfl
  have hs : ContDiff ℝ ∞ coreContactRadii := by
    unfold coreContactRadii
    fun_prop
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    exact (smul_eq_zero.mp (show t • d = 0 from ht)).resolve_right (Circle.coe_ne_zero _)
  rw [he]
  refine ⟨L.contDiff.contDiffAt.comp q hs.contDiffAt,?_⟩
  rw [(L.hasFDerivAt.comp q (coreContactRadii_regular q hq).1).fderiv]
  have hiL : Function.Injective L := fun _ _ h =>
    Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))
  exact hiL.comp (coreContactRadii_regular q hq).2.1

/-- The exact native formula for the terminal core on an open
neighbourhood of the actual transverse meeting, on either sign. -/
theorem joinedRightArm_native_germ {Q : LevelTree} (a : PortIndex Q 1) :
    ∀ᶠ q in 𝓝 rightArmContactParam, ∃ hx : unscaleGenerator (rightArmRaw (Q.sign 1 a.1 a.2) q) ∈ strictStrip,
      (joinedCore a (rightArmSource a q)).val = strictStageRead a ⟨_,hx⟩ := by
  let b := Q.sign 1 a.1 a.2
  let q := rightArmContactParam
  let e := rightArmPhase b
  let z := rightArmSource a q
  have hu : q.1 ∈ Ioo (0:ℝ) 1 := by norm_num [q,rightArmContactParam]
  have hs : q.2 ∈ Ioo (0:ℝ) gap := by norm_num [q,rightArmContactParam,gap,normalRadius,portRadius]
  have hv : q.1 * normalRadius + (2-q.1)*q.2 < portRadius := by
    norm_num [q,rightArmContactParam,normalRadius,portRadius]
  have hnear₀ := continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hu)
  have hnear₁ := continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
  have hcont : Continuous (fun q : ℝ × ℝ => q.1*normalRadius+(2-q.1)*q.2) := by fun_prop
  have hnear₂ := hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hv)
  have htrack := joinedCore_eq_literal_near_contact a _ _ (e,e) z (rightArmContact_actual a)
  have hsource := (rightArmSource_regular a q hu.1).1.continuousAt
  have hnear₃ := htrack.comp_tendsto hsource
  filter_upwards [hnear₀,hnear₁,hnear₂,hnear₃] with p hp₀ hp₁ hp₂ he
  have hx := rightArmRaw_strict b p hp₀ hp₁.1 hp₂
  refine ⟨hx,?_⟩
  exact (congrArg Subtype.val he).trans (literalRightArm_read a p hp₀ hp₁ hx)

theorem joinedCore_regular_at_contact {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) :
    letI := S.charts
    let z := rightArmSource a rightArmContactParam
    let g := fun q : Plane => (joinedCore a q).val
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ g z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) g z) := by
  letI := S.charts
  let p := rightArmContactParam
  let Φ := rightArmSource a
  let g := fun q : Plane => (joinedCore a q).val
  let F := rightArmRaw (Q.sign 1 a.1 a.2)
  let G := strictRawCoreRead a F
  have hp : p.1 ∈ Ioo (0 : ℝ) 1 := by norm_num [p,rightArmContactParam]
  obtain ⟨hΦ,hD⟩ := rightArmSource_regular a p hp.1
  have he : g ∘ Φ =ᶠ[𝓝 p] G := by
    filter_upwards [joinedRightArm_native_germ a] with q h
    obtain ⟨hq,heq⟩ := h
    change (joinedCore a (rightArmSource a q)).val = strictRawCoreRead a F q
    rw [heq,strictRawCoreRead,dite_eq_left hq]
  have hp' := (joinedRightArm_native_germ a).self_of_nhds
  obtain ⟨hp',_⟩ := hp'
  obtain ⟨hF,hr⟩ := rightArmRaw_regular (Q.sign 1 a.1 a.2) p hp.2
  exact regular_of_plane_source_read S g Φ G p hΦ hD he
    (strictRawCoreRead_regular S a F p hp' hF hr)

theorem joinedRightArm_radii_germ {Q : LevelTree} (a : PortIndex Q 1) :
    (fun q => let v := coreRawRead a (joinedCore a (rightArmSource a q)).val
      (‖v.1‖,‖v.2‖)) =ᶠ[𝓝 rightArmContactParam] coreContactRadii := by
  have hu : rightArmContactParam.1 ∈ Ioo (0 : ℝ) 1 := by norm_num [rightArmContactParam]
  have hs : 0 < rightArmContactParam.2 := by norm_num [rightArmContactParam]
  filter_upwards [joinedRightArm_native_germ a,
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hu),
    continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs)] with q h hq hs
  obtain ⟨hx,he⟩ := h
  have hq' : q.1 ∈ Ioo (0:ℝ) 1 := hq
  have hs' : 0 < q.2 := hs
  dsimp only
  rw [he,coreRawRead_native]
  change (‖(stripScaling (unscaleGenerator (rightArmRaw (Q.sign 1 a.1 a.2) q))).1‖,
    ‖(stripScaling (unscaleGenerator (rightArmRaw (Q.sign 1 a.1 a.2) q))).2‖) = _
  rw [stripScaling_unscaleGenerator]
  have hn : 0 ≤ normalRadius := by norm_num [normalRadius]
  have h₁ := mul_nonneg hq'.1.le hn
  have h₂ := add_nonneg h₁ (mul_nonneg (show 0 ≤ 2-q.1 by linarith [hq'.2]) hs'.le)
  have hr : ‖(rightArmPhase (Q.sign 1 a.1 a.2) : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (rightArmPhase (Q.sign 1 a.1 a.2)).property
  unfold rightArmRaw coreContactRadii
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h₁,Real.norm_of_nonneg h₂,hr,mul_one,mul_one]

end Poincare4D.A9X
