import A9XDiskCoordinates6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open ThreeStageSmoothAtlas (blockSrc blockMap diskSource)

private theorem diskPoint_in_some_coordinates {n : ℕ}
    (z : Plane) (hz : ‖z‖ < outerRadius n) :
    ∃ i : Option (Label n), (z,0) ∈ blockSrc i := by
  by_cases h : ∃ a : Label n, dist z (center a) ≤ portRadius
  · obtain ⟨a,ha⟩ := h
    refine ⟨some a,?_⟩
    change dist z (center a) < 1/2 ∧ ‖(0 : ℂ)‖ < normalRadius
    exact ⟨ha.trans_lt (by norm_num [portRadius]),by norm_num [normalRadius]⟩
  · refine ⟨none,?_⟩
    change (‖z‖ < outerRadius n ∧ ∀ a : Label n, portRadius < dist z (center a)) ∧
      ‖(0 : ℂ)‖ < normalRadius
    exact ⟨⟨hz,fun a => lt_of_not_ge fun ha => h ⟨a,ha⟩⟩,by norm_num [normalRadius]⟩

private theorem joinedCore_disk_block_read {Q : LevelTree} (a : PortIndex Q 1)
    (z : Plane) (i : Option (Label (childCount Q 1 a))) (h : (z,0) ∈ blockSrc i) :
    let v := (Q.children 1).symm a
    (joinedCore a z).val = blockIn Q 2 2 le_rfl v (blockMap (Q.sign 2 v) i ⟨(z,0),h⟩).val := by
  let v := (Q.children 1).symm a
  cases i with
  | none =>
    have hp : (z,0) ∈ FiniteNormalGerms.outsideSource (childCount Q 1 a) := h
    let p : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨z,mem_closedBall_zero_iff.mpr hp.1.1.le⟩
    change (joinTrack a (1,p.val)).val = _
    rw [joinTrack_disk a 1 p]
    exact congrArg (blockIn Q 2 2 le_rfl v) (coreDisk_in_outside_coordinates (Q.sign 2 v) z hp)
  | some j =>
    have hp : (z,0) ∈ diskSource j := h
    let p : FiniteKinkCore.SourceDisk (childCount Q 1 a) :=
      ⟨z,mem_closedBall_zero_iff.mpr (ThreeStageSmoothAtlas.diskSource_norm_lt hp).le⟩
    change (joinTrack a (1,p.val)).val = _
    rw [joinTrack_disk a 1 p]
    exact congrArg (blockIn Q 2 2 le_rfl v) (coreDisk_in_port_coordinates (Q.sign 2 v) j z hp)

/-- Full rank and smoothness at every point strictly inside the depth-two
disk of the joined core, including the internal port rims. -/
theorem joinedCore_regular_in_strict_disk {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (z : Plane) (hz : ‖z‖ < outerRadius (childCount Q 1 a)) :
    letI := S.charts
    let g := fun x : Plane => (joinedCore a x).val
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ g z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) g z) := by
  letI := S.charts
  letI := S.manifold
  let v := (Q.children 1).symm a
  let F := ContinuousLinearMap.inl ℝ Plane Plane
  let g := fun x : Plane => (joinedCore a x).val
  obtain ⟨i,hi⟩ := diskPoint_in_some_coordinates z hz
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 2 le_rfl v i
  have hFz : F z ∈ φ.source := hsrc.symm ▸ hi
  have hnear := F.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hFz)
  have he : g =ᶠ[𝓝 z] φ ∘ F := by
    filter_upwards [hnear] with x hx
    have hxi : (x,0) ∈ blockSrc i := hsrc ▸ hx
    exact (joinedCore_disk_block_read a x i hxi).trans (hφ (F x) hxi).symm
  have hf : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) ∞ (F : Plane → FourSpace) z :=
    contMDiffAt_iff_contDiffAt.mpr F.contDiff.contDiffAt
  have hφ' := φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ hFz
  have hd : Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) (F : Plane → FourSpace) z) := by
    rw [mfderiv_eq_fderiv,F.hasFDerivAt.fderiv]
    exact fun _ _ e => congrArg Prod.fst e
  change ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ g z ∧ _
  refine ⟨(hφ'.contMDiffAt.comp z hf).congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq,mfderiv_comp z (hφ'.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact (tangentSpaceCast (𝓡∂ 4) ((φ ∘ F) z) (g z)).injective.comp
    ((hφ'.isInvertible_mfderiv (by simp)).injective.comp hd)

end Poincare4D.A9X
