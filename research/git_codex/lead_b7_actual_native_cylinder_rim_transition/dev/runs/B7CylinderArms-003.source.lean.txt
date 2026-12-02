import B7CylinderTransition

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open ThreeStageSmoothAtlas (blockSrc blockMap diskPoint diskChart diskChart_diskPoint portMap patchCoord)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7OuterCollar (CylinderCoords cylinderPoint)
open BlockSpineConstruction (localCoordinates localRun)
open SSRimCharts (rimChart polar_reconstruct polar)

variable {Q : LevelTree}

theorem armForward_inverse {θ : ℝ} {q : Ambient} (h₁ : q.1 ≠ 0) (ht : height q ≠ 2)
    (hR : 0 < recoverRadius (height q) ‖q.1‖) :
    armForward (armInverse θ q) = q := by
  let t := height q
  let R := recoverRadius t ‖q.1‖
  have hw : 0 < ‖q.1‖ := norm_pos_iff.mpr h₁
  have hnorm : ‖(R / ‖q.1‖) • q.1‖ = R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hw),div_mul_cancel₀ _ hw.ne']
  refine Prod.ext ?_ ?_
  · change armFactor t ‖(R / ‖q.1‖) • q.1‖ • ((R / ‖q.1‖) • q.1) = q.1
    rw [hnorm,smul_smul]
    have hcoef : armFactor t R * (R / ‖q.1‖) = 1 := by
      rw [← mul_div_assoc,div_eq_iff hw.ne',one_mul]
      unfold armFactor
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hR.ne']
      have he : R * (2-t) = ‖q.1‖ + 2*(1-t)*N :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr ht.symm)
      linear_combination he
    rw [hcoef,one_smul]
  · change polar ((‖q.2‖ / N)*N) (argNear θ q.2) = q.2
    rw [div_mul_cancel₀ _ N_pos.ne',polar_reconstruct]

private theorem armInverseConditions {θ : ℝ} {v : CylinderCoords} (hv : v ∈ armRoom θ) :
    armForward v ∈ inverseRoom θ ∧ (armForward v).1 ≠ 0 ∧ height (armForward v) ≠ 2 :=
  ⟨positive_polar_slit (mul_pos hv.1.2 N_pos) hv.1.1,
    smul_ne_zero hv.2.2.2.ne' (norm_pos_iff.mp hv.2.1),
    (armForward_height hv.1.2).symm ▸ hv.2.2.1.ne⟩

theorem arm_eventual_right_inverse {θ : ℝ} {v : CylinderCoords} (hv : v ∈ armRoom θ) :
    armForward ∘ armInverse θ =ᶠ[𝓝 (armForward v)] id := by
  let q := armForward v
  obtain ⟨hs,h₁,h₂⟩ := armInverseConditions hv
  have ht := (height_smoothAt (inverseRoom_nonzero hs)).continuousAt
  have hr : ContinuousAt (fun z : Ambient => recoverRadius (height z) ‖z.1‖) q :=
    (continuous_fst.continuousAt.norm.add
      ((continuousAt_const.sub ht).const_mul 2 |>.mul continuousAt_const)).div
      (continuousAt_const.sub ht) (sub_ne_zero.mpr h₂.symm)
  have hR : 0 < recoverRadius (height q) ‖q.1‖ := by
    rw [show height q = v.2 from armForward_height hv.1.2]
    apply div_pos ?_ (sub_pos.mpr hv.2.2.1)
    have he : ‖q.1‖ = armFactor v.2 ‖v.1.2‖ * ‖v.1.2‖ := by
      change ‖armFactor v.2 ‖v.1.2‖ • v.1.2‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hv.2.2.2]
    rw [he,armFactor,add_mul,mul_assoc,div_mul_cancel₀ _ hv.2.1.ne']
    convert mul_pos hv.2.1 (sub_pos.mpr hv.2.2.1) using 1; ring
  filter_upwards [continuousAt_const.eventually_lt hr hR,
    continuous_fst.continuousAt.eventually_ne h₁,
    ht.eventually_ne h₂] with z hz hza hzt
  exact armForward_inverse hza hzt hz

def armOrient (s : Bool) : Ambient ≃L[ℝ] Ambient :=
  if s then ContinuousLinearEquiv.prodComm ℝ ℂ ℂ else ContinuousLinearEquiv.refl ℝ Ambient

def armToCarrier (a : FiniteKinkPorts.Label (Kinks Q)) (q : Ambient) : Ambient :=
  portMap (RootSign Q) a (armOrient a.2 q) + (FiniteKinkPorts.center a,0)

def carrierToArm (a : FiniteKinkPorts.Label (Kinks Q)) (q : Ambient) : Ambient :=
  (armOrient a.2).symm (patchCoord (RootSign Q) a q)

theorem armToCarrier_contDiff (a : FiniteKinkPorts.Label (Kinks Q)) :
    ContDiff ℝ ∞ (armToCarrier a) :=
  (((portMap (RootSign Q) a).contDiff).comp (armOrient a.2).contDiff).add contDiff_const

theorem carrierToArm_contDiff (a : FiniteKinkPorts.Label (Kinks Q)) :
    ContDiff ℝ ∞ (carrierToArm a) :=
  (armOrient a.2).symm.contDiff.comp ((portMap (RootSign Q) a).contDiff.comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))

theorem carrierToArm_armToCarrier (a : FiniteKinkPorts.Label (Kinks Q)) (q : Ambient) :
    carrierToArm a (armToCarrier a q) = q := by
  unfold carrierToArm armToCarrier patchCoord
  simp only [Prod.fst_add,add_sub_cancel_right,Prod.snd_add,add_zero]
  rw [show ((portMap (RootSign Q) a ((armOrient a.2) q)).1,
      (portMap (RootSign Q) a ((armOrient a.2) q)).2) =
      portMap (RootSign Q) a ((armOrient a.2) q) from rfl,
    ThreeStageSmoothAtlas.portMap_portMap,ContinuousLinearEquiv.symm_apply_apply]

theorem armToCarrier_carrierToArm (a : FiniteKinkPorts.Label (Kinks Q)) (q : Ambient) :
    armToCarrier a (carrierToArm a q) = q := by
  unfold armToCarrier carrierToArm
  rw [ContinuousLinearEquiv.apply_symm_apply,ThreeStageSmoothAtlas.diskPoint_patchCoord]

def armCarrierForward (a : FiniteKinkPorts.Label (Kinks Q)) : CylinderCoords → Ambient :=
  armToCarrier a ∘ armForward

def armCarrierInverse (a : FiniteKinkPorts.Label (Kinks Q)) (θ : ℝ) : Ambient → CylinderCoords :=
  armInverse θ ∘ carrierToArm a

theorem arm_transition (a : FiniteKinkPorts.Label (Kinks Q)) (k : RootPort Q) (τ θ α₀ : ℝ)
    (v : CylinderCoords) (hv : v ∈ armRoom α₀) (hb : armCarrierForward a v ∈ blockSrc (some a))
    (hr : carrierPoint (some a) ⟨armCarrierForward a v,hb⟩ ∈ (rimChart (collar Q k) τ θ).source) :
    LocalRead (toRim (some a) k τ θ (armCarrierForward a))
      (fromRim (some a) k τ θ (armCarrierInverse a α₀)) v := by
  have hu : carrierToArm a (armCarrierForward a v) = armForward v := carrierToArm_armToCarrier a _
  obtain ⟨hs,h₁,h₂⟩ := armInverseConditions hv
  apply transition_on_carrier (some a) k τ θ (armCarrierForward a) (armCarrierInverse a α₀) v hb hr
    ((armToCarrier_contDiff a).contDiffAt.comp v (armForward_smoothAt hv.2.1))
    ((hu.symm ▸ armInverse_smoothAt hs h₁ h₂).comp _ (carrierToArm_contDiff a).contDiffAt)
  · filter_upwards [(armRoom_open α₀).mem_nhds hv] with u hu
    change armInverse α₀ (carrierToArm a (armToCarrier a (armForward u))) = u
    rw [carrierToArm_armToCarrier]
    exact armInverse_forward hu
  · have h := (arm_eventual_right_inverse hv).comp_tendsto
      (hu.symm ▸ (carrierToArm_contDiff a).continuous.continuousAt :
        Tendsto (carrierToArm a) (𝓝 (armCarrierForward a v)) (𝓝 (armForward v)))
    filter_upwards [h] with q hq
    change armForward (armInverse α₀ (carrierToArm a q)) = carrierToArm a q at hq
    change armToCarrier a (armForward (armInverse α₀ (carrierToArm a q))) = q
    rw [hq,armToCarrier_carrierToArm]

/-- This evaluates the strict local flow in the actual original disk
carrier. The selector chooses the original label of the large-radius arm. -/
theorem local_stage_read (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval)
    (u : FiniteKinkPlumbing.LocalPatches (RootSign Q)) (s : Bool)
    (hp : p.val = FiniteKinkPlumbing.localsInclusion (RootSign Q) u)
    (v : CylinderCoords)
    (hflow : (localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient) =
      armOrient s (armForward v))
    (hb : armCarrierForward (u.1,s) v ∈ blockSrc (some (u.1,s))) :
    rootIn Q (cylinderPoint G p t) =
      carrierPoint (some (u.1,s)) ⟨armCarrierForward (u.1,s) v,hb⟩ := by
  rw [local_flow G pin p t u hp]
  apply congrArg (rootIn Q)
  let sign := RootSign Q
  let z := (localRun sign t u).2
  have hh : diskPoint sign (u.1,s) z = armCarrierForward (u.1,s) v := by
    change portMap sign (u.1,s) (localCoordinates (sign u.1) z : Ambient) +
      (FiniteKinkPorts.center (u.1,s),0) = _
    rw [hflow]
    rfl
  change FiniteKinkPlumbing.localInclusion sign u.1 z = diskChart sign (u.1,s) ⟨_,hb⟩
  exact (diskChart_diskPoint sign (u.1,s) z (hh.symm ▸ hb)).symm.trans
    (congrArg (diskChart sign (u.1,s)) (Subtype.ext hh))

theorem strict_arm_stage_read (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval) (ht : t.val < 1)
    (u : FiniteKinkPlumbing.LocalPatches (RootSign Q)) (s : Bool)
    (hp : p.val = FiniteKinkPlumbing.localsInclusion (RootSign Q) u)
    (α : ℝ)
    (hflow : (localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient) =
      armOrient s (armForward ((α,((armOrient s)
        (localCoordinates (RootSign Q u.1) u.2 : Ambient)).1),t.val))) :
    let v : CylinderCoords := ((α,((armOrient s)
      (localCoordinates (RootSign Q u.1) u.2 : Ambient)).1),t.val)
    ∃ hb : armCarrierForward (u.1,s) v ∈ blockSrc (some (u.1,s)),
      rootIn Q (cylinderPoint G p t) =
        carrierPoint (some (u.1,s)) ⟨armCarrierForward (u.1,s) v,hb⟩ := by
  dsimp only
  let sign := RootSign Q
  let z := (localRun sign t u).2
  let v : CylinderCoords := ((α,((armOrient s)
    (localCoordinates (RootSign Q u.1) u.2 : Ambient)).1),t.val)
  have hh : diskPoint sign (u.1,s) z = armCarrierForward (u.1,s) v := by
    change portMap sign (u.1,s) (localCoordinates (sign u.1) z : Ambient) +
      (FiniteKinkPorts.center (u.1,s),0) = _
    rw [hflow]
    rfl
  have hm : diskPoint sign (u.1,s) z ∈ blockSrc (some (u.1,s)) := by
    refine ⟨(ThreeStageSmoothAtlas.diskPoint_dist sign (u.1,s) z).trans_lt
      (by norm_num [GlobalSelfPlumbing.portRadius]),?_⟩
    rw [hh]
    have he : ‖(armCarrierForward (u.1,s) v).2‖ = t.val*N := by
      cases s
      · change ‖(SSRimCharts.polar (t.val*N) α) + 0‖ = _
        rw [add_zero,SSRimCharts.norm_polar (mul_nonneg t.property.1 N_pos.le)]
      · change ‖KinkyPlumbing.planeTwist (sign u.1) (SSRimCharts.polar (t.val*N) α) + 0‖ = _
        rw [add_zero,KinkyPlumbing.norm_planeTwist,
          SSRimCharts.norm_polar (mul_nonneg t.property.1 N_pos.le)]
    rw [he]
    exact mul_lt_of_lt_one_left N_pos ht
  exact ⟨hh ▸ hm,local_stage_read G pin p t u s hp v hflow (hh ▸ hm)⟩

end Poincare4D.B7CylinderRim
