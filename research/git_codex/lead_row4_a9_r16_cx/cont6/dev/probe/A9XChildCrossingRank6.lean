import A9XChildCrossingRead6
import A9XPinnedAtlas6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (center)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private def crossingLinear {Q : LevelTree} (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) : Plane →L[ℝ] FourSpace :=
  if b then (ContinuousLinearMap.inr ℝ Plane Plane).comp
    (KinkyPlumbing.planeTwist (Q.sign 2 ((Q.children 1).symm a) k)).toContinuousLinearMap
  else ContinuousLinearMap.inl ℝ Plane Plane

private theorem crossingRead_hasFDerivAt {Q : LevelTree} (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) (z : Plane) :
    HasFDerivAt (depthTwoCrossingRead a k b) (crossingLinear a k b) z := by
  cases b
  · exact (ContinuousLinearMap.inl ℝ Plane Plane).hasFDerivAt
  · let L := (KinkyPlumbing.planeTwist (Q.sign 2 ((Q.children 1).symm a) k)).toContinuousLinearMap
    have hd : HasFDerivAt (fun x : Plane => x-center (k,true))
        (ContinuousLinearMap.id ℝ Plane) z := (hasFDerivAt_id z).sub_const _
    exact (hasFDerivAt_const (center (k,false)) z).prodMk (L.hasFDerivAt.comp z hd)

/-- In every covering compatible chart the actual pair of child centres
has complementary tangent directions, computed in standard source
coordinates in their respective disk neighbourhoods. -/
theorem joinedCore_child_crossing_det {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hc : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (k : Fin (childCount Q 1 a)) :
    let z₀ := center (k,false)
    let z₁ := center (k,true)
    let p := (joinedCore a z₀).val
    let G := fun z : Plane => C.chart p.val (joinedCore a z).val.val
    LinearMap.det ((fderiv ℝ G z₀).coprod (fderiv ℝ G z₁)).toLinearMap ≠ 0 := by
  letI := S.charts
  letI := S.manifold
  let v := (Q.children 1).symm a
  let z₀ := center (k,false)
  let p := (joinedCore a z₀).val
  let G := fun z : Plane => C.chart p.val (joinedCore a z).val.val
  let u : FourSpace := (z₀,0)
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 2 le_rfl v (some (k,false))
  have hp (b : Bool) : dist (center (k,b)) (center (k,b)) < normalRadius := by
    norm_num [normalRadius]
  have hu : u ∈ φ.source := by
    rw [hsrc]
    change dist z₀ z₀ < 1/2 ∧ ‖(0 : ℂ)‖ < normalRadius
    norm_num [normalRadius]
  have hv (b : Bool) (z : Plane) (hz : dist z (center (k,b)) < normalRadius) :
      φ (depthTwoCrossingRead a k b z) = (joinedCore a z).val := by
    exact (hφ _ (depthTwoCrossingRead_mem a k b z hz)).trans
      (joinedCore_read_child_crossing a k b z hz).symm
  have he : φ u = p := by
    have h := hv false z₀ (hp false)
    rwa [depthTwoCrossingRead_at_center] at h
  let P := fun x : Stage Q 2 => C.chart p.val x.val
  let H := P ∘ φ
  have hReg := hcover p (joinTrack_off_physicalBoundary S a 1 z₀)
  obtain ⟨hP,hD⟩ := hc p hReg
  have hP' : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ P (φ u) := he.symm ▸ hP
  have hD' : Function.Injective
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) P (φ u)) := he.symm ▸ hD.1
  have hφ' := φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ hu
  have hH : DifferentiableAt ℝ H u :=
    (contMDiffAt_iff_contDiffAt.mp (hP'.comp u hφ'.contMDiffAt)).differentiableAt (by simp)
  have hI : Function.Injective (fderiv ℝ H u) := by
    have hm : Function.Injective (mfderiv 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) H u) := by
      rw [mfderiv_comp u (hP'.mdifferentiableAt (by simp)) (hφ'.mdifferentiableAt (by simp))]
      exact hD'.comp ((hφ'.isInvertible_mfderiv (by simp)).injective)
    rwa [mfderiv_eq_fderiv] at hm
  have hf (b : Bool) :
      fderiv ℝ G (center (k,b)) = (fderiv ℝ H u).comp (crossingLinear a k b) := by
    have hEq : G =ᶠ[𝓝 (center (k,b))] H ∘ depthTwoCrossingRead a k b := by
      filter_upwards [ball_mem_nhds (center (k,b)) (show 0 < normalRadius by norm_num [normalRadius])] with z hz
      change P ((joinedCore a z).val) = P (φ (depthTwoCrossingRead a k b z))
      rw [hv b z (mem_ball.mp hz)]
    have hsym : depthTwoCrossingRead a k b (center (k,b)) = u := depthTwoCrossingRead_at_center a k b
    have hd : HasFDerivAt H (fderiv ℝ H u) (depthTwoCrossingRead a k b (center (k,b))) :=
      hsym.symm ▸ hH.hasFDerivAt
    rw [hEq.fderiv_eq, (hd.comp _ (crossingRead_hasFDerivAt a k b (center (k,b)))).fderiv]
  change LinearMap.det ((fderiv ℝ G z₀).coprod (fderiv ℝ G (center (k,true)))).toLinearMap ≠ 0
  rw [hf false,hf true]
  intro hn
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hn)
  apply LinearMap.ker_eq_bot.mpr
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  change fderiv ℝ H u (x,0) + fderiv ℝ H u
      (0,KinkyPlumbing.planeTwist (Q.sign 2 v k) y) =
    fderiv ℝ H u (x',0) + fderiv ℝ H u (0,KinkyPlumbing.planeTwist (Q.sign 2 v k) y') at h
  rw [← map_add,← map_add] at h
  have hp' := hI h
  exact Prod.ext (by simpa using congrArg Prod.fst hp')
    ((KinkyPlumbing.planeTwist (Q.sign 2 v k)).injective (by simpa using congrArg Prod.snd hp'))

end Poincare4D.A9X
