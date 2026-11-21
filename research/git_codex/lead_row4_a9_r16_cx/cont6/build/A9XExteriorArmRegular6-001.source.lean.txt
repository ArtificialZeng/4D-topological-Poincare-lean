import A9XContactRegular5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem joinedCore_regular_on_strict_right_arm {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (q : ℝ × ℝ)
    (hu : q.1 ∈ Ioo (0 : ℝ) 1) (hs : q.2 ∈ Ioo (0 : ℝ) gap)
    (hmax : q.1*normalRadius + (2-q.1)*q.2 < portRadius)
    (hOff : rightArmSource a q ∉ joinTaperSupport a) :
    letI := S.charts
    let g := fun w : Plane => (joinedCore a w).val
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ g (rightArmSource a q) ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) g (rightArmSource a q)) := by
  letI := S.charts
  let Φ := rightArmSource a
  let g := fun w : Plane => (joinedCore a w).val
  let F := rightArmRaw (Q.sign 1 a.1 a.2)
  let G := strictRawCoreRead a F
  obtain ⟨hΦ,hD⟩ := rightArmSource_regular a q hu.1
  have hnear₀ := continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hu)
  have hnear₁ := continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
  have hcont : Continuous (fun q : ℝ × ℝ => q.1*normalRadius+(2-q.1)*q.2) := by fun_prop
  have hnear₂ := hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hmax)
  have hnear₃ := hΦ.continuousAt.preimage_mem_nhds ((joinTaperSupport_closed a).isOpen_compl.mem_nhds hOff)
  have hread : g ∘ Φ =ᶠ[𝓝 q] G := by
    filter_upwards [hnear₀,hnear₁,hnear₂,hnear₃] with u hu' hs' hm' ho'
    have hdu : u.1 ∈ Ioo (0 : ℝ) 1 := hu'
    have hds : u.2 ∈ Ioo (0 : ℝ) gap := hs'
    have hx := rightArmRaw_strict (Q.sign 1 a.1 a.2) u hdu hds.1 hm'
    have he : joinedCore a (Φ u) = actualExtendedCore Q a (Φ u) :=
      joinTrack_fixed_off_taper a 1 (Φ u) ho'
    change (joinedCore a (Φ u)).val = strictRawCoreRead a F u
    rw [he,strictRawCoreRead,dite_eq_left hx]
    exact literalRightArm_read a u hdu hds hx
  obtain ⟨hF,hr⟩ := rightArmRaw_regular (Q.sign 1 a.1 a.2) q hu.2
  exact regular_of_plane_source_read S g Φ G q hΦ hD hread
    (strictRawCoreRead_regular S a F q (rightArmRaw_strict _ q hu hs.1 hmax) hF hr)

end Poincare4D.A9X
