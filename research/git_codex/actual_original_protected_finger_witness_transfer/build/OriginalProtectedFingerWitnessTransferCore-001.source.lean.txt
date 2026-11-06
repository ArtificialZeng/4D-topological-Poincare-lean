import OriginalProtectedFingerWitnessTransferTarget
import ProtectedCrossingHomotopy
import OriginalC3Germ

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalProtectedFingerWitnessTransfer
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalOpposingSelfTransversality (protected_crossing_homotopy_trans)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour)

/-- The same extension, marked torus point and old native chart survive the actual finger. -/
theorem originalProtectedFingerWitnessTransferTarget_holds :
    originalProtectedFingerWitnessTransferTarget := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K : Set ℂ := OriginalExpandedDisk T w
  let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
  let c := ieMarkedChart T v hT j
  let neg := T.sign 1 v j
  let Qt := c.toPartialEquiv '' unitTorus
  dsimp only
  intro F g hOld G Pmove hPC hPBall hGJoint hGZero hGFixed hGImm hGAvoid
  rcases hOld with ⟨hF,hGlue,hRange,_hg,_hgRank,hgInt,hgCont,
    r₀,hr₀,hr₀K,hGerm₀,C₀,hC₀,hCS₀,hFar₀,H₀,hEnds₀,hFixed₀,hOutside₀,
    hQt₀,_hMarked₀,hMarkedEnd₀,ψ,hψSource,hψCenter,hψFormula,hψDet,hψGerm,hψDiff,hψTrans⟩
  have hR : 0 < R := mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos _)
  have hPBig : Pmove ⊆ ball (0 : ℂ) (3*R) :=
    hPBall.trans (ball_subset_ball (by linarith))
  have hPIn : Pmove ⊆ K := hPBall.trans ball_subset_closedBall
  have hGSmooth : ContMDiff IPlane JFour ∞ (G 1) :=
    hGJoint.comp (contMDiff_const.prodMk contMDiff_id)
  have hGInterior (z : ℂ) : JFour.IsInteriorPoint (G 1 z) := by
    by_cases hz : z ∈ K
    · exact (hGImm 1 z hz).2
    · have hzP : z ∉ Pmove := fun h => hz (hPIn h)
      rw [hGFixed 1 (show z ∈ Pmoveᶜ from hzP)]
      exact hgInt z
  have hOffGerm (z : ℂ) (hz : z ∉ Pmove) : (G 1) =ᶠ[𝓝 z] g := by
    filter_upwards [hPC.isClosed.isOpen_compl.mem_nhds (show z ∈ Pmoveᶜ from hz)] with x hx
    exact hGFixed 1 hx
  have hOldQt (z : ℂ) (hz : z ∈ K) : g z ∈ Qt ↔ z = z₀ := by
    rw [← (hEnds₀ z).2]
    exact hQt₀ 1 z hz
  have hOldQtOff (z : ℂ) (hz : g z ∈ Qt) : z ∉ Pmove := by
    intro h
    exact Set.disjoint_left.mp (hGAvoid 0) ⟨z,h,congrFun hGZero z⟩ hz
  have hz₀K : z₀ ∈ K := (originalDiskGluing T w (originalHit T w)).property
  have hz₀P : z₀ ∉ Pmove := hOldQtOff z₀ ((hOldQt z₀ hz₀K).mpr rfl)
  have hGQt (t : ℝ) (z : ℂ) : G t z ∈ Qt ↔ g z ∈ Qt := by
    constructor
    · intro hz
      have hOff : z ∉ Pmove := fun h =>
        Set.disjoint_left.mp (hGAvoid t) ⟨z,h,rfl⟩ hz
      exact (hGFixed t (show z ∈ Pmoveᶜ from hOff)) ▸ hz
    · intro hz
      rw [hGFixed t (show z ∈ Pmoveᶜ from hOldQtOff z hz)]
      exact hz
  obtain ⟨ε,hε,hεRoom⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.inter hPC.isClosed.isOpen_compl).mem_nhds
      (show z₀ ∈ ball z₀ r₀ ∩ Pmoveᶜ from ⟨mem_ball_self hr₀,hz₀P⟩))
  let r := min (r₀/2) (ε/2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (by linarith)
  have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have hrP : closedBall z₀ r ⊆ Pmoveᶜ :=
    (closedBall_subset_ball hrε).trans (hεRoom.trans inter_subset_right)
  have hrK : closedBall z₀ r ⊆ ball (0 : ℂ) R :=
    (closedBall_subset_closedBall hrr₀).trans hr₀K
  let H₁ : ContinuousMap (unitInterval × ℂ) (ieSet T v) :=
    ⟨fun q => G (q.1 : ℝ) q.2,
      hGJoint.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hEnds₁ (z : ℂ) : H₁ (0,z) = g z ∧ H₁ (1,z) = G 1 z :=
    ⟨congrFun hGZero z,rfl⟩
  have hFixed₁ (t : unitInterval) (z : ℂ) (hz : z ∈ closedBall z₀ r) :
      H₁ (t,z) = g z := hGFixed (t : ℝ) (hrP hz)
  have hOutside₁ (t : unitInterval) (z : ℂ) (hz : z ∉ ball (0 : ℂ) (3*R)) :
      H₁ (t,z) = g z := hGFixed (t : ℝ) (show z ∈ Pmoveᶜ from fun h => hz (hPBig h))
  have hQt₁ (t : unitInterval) (z : ℂ) (hz : z ∈ K) : H₁ (t,z) ∈ Qt ↔ z = z₀ :=
    (hGQt (t : ℝ) z).trans (hOldQt z hz)
  obtain ⟨H,hEnds,hFixed,hOutside,hQt⟩ := protected_crossing_homotopy_trans
    F g (G 1) hF hgCont hGSmooth.continuous z₀ r₀ r R hrr₀ K Qt H₀ H₁
    hEnds₀ hEnds₁ hFixed₀ hFixed₁ hOutside₀ hOutside₁ hQt₀ hQt₁
  have hg₀ : g z₀ = F z₀ :=
    (hEnds₀ z₀).2.symm.trans (hFixed₀ 1 z₀ (mem_closedBall_self hr₀.le))
  have hMarked (t : unitInterval) :
      OriginalSingleTorusIncidence c (crossingAngles neg).1 (-(crossingAngles neg).2)
        (fun y : OriginalExpandedDisk T w => H (t,(y:ℂ)))
        (originalDiskGluing T w (originalHit T w)) := by
    have hCenter : H (t,z₀) = F z₀ := hFixed t z₀ (mem_closedBall_self hr.le)
    refine ⟨hCenter.trans (hg₀.symm.trans hMarkedEnd₀.1),?_⟩
    intro q hq1 hq2 y heq
    have hyQt : H (t,(y:ℂ)) ∈ Qt := ⟨q,⟨hq1,hq2⟩,heq⟩
    have hy : (y:ℂ) = z₀ := (hQt t y y.property).mp hyQt
    have hq : c.toPartialEquiv q = g z₀ := heq.trans
      ((congrArg (fun z : ℂ => H (t,z)) hy).trans (hCenter.trans hg₀.symm))
    exact ⟨(hMarkedEnd₀.2 q hq1 hq2 (originalDiskGluing T w (originalHit T w)) hq).1,
      Subtype.ext hy⟩
  have hMarkedEnd :
      OriginalSingleTorusIncidence c (crossingAngles neg).1 (-(crossingAngles neg).2)
        (fun y : OriginalExpandedDisk T w => G 1 y)
        (originalDiskGluing T w (originalHit T w)) := by
    have hRead : (fun y : OriginalExpandedDisk T w => H (1,(y:ℂ))) =
        (fun y : OriginalExpandedDisk T w => G 1 y) := funext fun y => (hEnds y).2
    rw [← hRead]
    exact hMarked 1
  have hSameChart (χ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
      (hχSource : (1/8,7/36) ∈ χ.source)
      (hχCenter : χ (1/8,7/36) = originalDiskGluing T w (originalHit T w)) :
      diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G 1 y) χ
        =ᶠ[𝓝 nativeCrossing] diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) χ := by
    let κ : E2 → ℂ := fun x => χ (e2Prod x)
    have hParameter : e2Prod nativeCrossing = (1/8,7/36) := by
      simp only [nativeCrossing,ContinuousLinearEquiv.apply_symm_apply]
    have hχAt : ContinuousAt χ (e2Prod nativeCrossing) := by
      rw [hParameter]
      exact χ.continuousOn.continuousAt (χ.open_source.mem_nhds hχSource)
    have hκAt : ContinuousAt κ nativeCrossing :=
      continuous_subtype_val.continuousAt.comp (hχAt.comp e2Prod.continuous.continuousAt)
    have hκCenter : κ nativeCrossing = z₀ := by
      change (χ (e2Prod nativeCrossing) : ℂ) = z₀
      rw [hParameter,hχCenter]
    have hκ : Tendsto κ (𝓝 nativeCrossing) (𝓝 z₀) := by
      rw [← hκCenter]
      exact hκAt
    exact (hOffGerm z₀ hz₀P).comp_tendsto hκ
  have hChartGerm := hSameChart ψ hψSource hψCenter
  have hChartDiff : MDifferentiableAt 𝓘(ℝ,E2) JFour
      (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G 1 y) ψ) nativeCrossing :=
    hψDiff.congr_of_eventuallyEq hChartGerm
  have hChartTrans := native_transverse_congr_germ 𝓘(ℝ,ℝ × ℝ)
    (originalTorusPatch c (crossingAngles neg).1 (-(crossingAngles neg).2))
    (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => g y) ψ)
    (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G 1 y) ψ)
    0 nativeCrossing hChartGerm hψTrans
  refine ⟨?_,hSameChart⟩
  exact ⟨hF,hGlue,hRange,hGSmooth,(fun z hz => (hGImm 1 z hz).1),hGInterior,hGSmooth.continuous,
    r,hr,hrK,(hOffGerm z₀ hz₀P).trans hGerm₀,
    C₀ ∪ Pmove,hC₀.union hPC,union_subset hCS₀ hPBig,
    (fun z hz => (hOffGerm z (fun h => hz (Or.inr h))).trans (hFar₀ z (fun h => hz (Or.inl h)))),
    H,hEnds,hFixed,hOutside,hQt,hMarked,hMarkedEnd,
    ψ,hψSource,hψCenter,hψFormula,hψDet,hChartGerm.trans hψGerm,hChartDiff,hChartTrans⟩

end Poincare4D.ActualOriginalProtectedFingerWitnessTransfer

#print axioms Poincare4D.ActualOriginalProtectedFingerWitnessTransfer.originalProtectedFingerWitnessTransferTarget_holds
