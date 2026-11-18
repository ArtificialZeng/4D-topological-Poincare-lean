import H3LowerSourceTransition
import NativeWhitneyOriginalCornerColumnCore
import NativeWhitneyPureCornerDiskGermTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar
open Poincare4D.ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open Poincare4D.ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)
open Poincare4D.ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)
open Poincare4D.H3.OriginalCorner (IFour Four)
open Poincare4D.MixedCornerFrame (quarterTurn)

namespace Poincare4D.H3.OriginalNativeLens

private theorem quarter_turn_real_axis : quarterTurn (realAxis 1) = realPlaneCoordinates Complex.I := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> norm_num [quarterTurn,realAxis,realPlaneCoordinates]

private theorem native_chart_real_read
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {old : PartialDiffeomorph IFour JFour Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    {p : Plane} (hp : p ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius) :
    let α := originalPairCornerAlpha S Γ rev N.data.chart
    let β := originalPairCornerBeta g Δ rev N.data.chart
    (β p.2, α p.1) = swappedCoordinates ((p.1 : ℂ),(p.2 : ℂ)) := by
  let z : Four := ((p.1 : ℂ),(p.2 : ℂ))
  let F := originalPairCornerMap S g Γ Δ rev N.data.chart
  have hz : swappedCoordinates z ∈ N.data.chart.target := by
    rw [N.target_eq]
    exact ⟨z,real_square_to_polydisk hp,rfl⟩
  have hInv : N.data.chart.symm (swappedCoordinates z) = F p := by
    rw [N.inverse_eq,swappedCoordinates.symm_apply_apply]
    exact (N.map_eq hp).symm
  exact (N.data.read p hp).2.symm.trans
    ((congrArg N.data.chart hInv.symm).trans (N.data.chart.toPartialEquiv.right_inv hz))

/-- The old prescribed first column is the derivative in the exact
imaginary direction of the actual nonlinear descending corner chart. -/
theorem native_corner_column_original_direction
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    {old : PartialDiffeomorph IFour JFour Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    (hSource : polydisk N.data.radius ⊆ old.source)
    {s : ℝ} (hs : s ∈ ball (0 : ℝ) N.data.radius) :
    originalNativeCornerColumn N.data (s,0) =
      mfderiv IFour JFour old ((s : ℂ),0) (Complex.I,0) := by
  let α := originalPairCornerAlpha S Γ rev N.data.chart
  let β := originalPairCornerBeta g Δ rev N.data.chart
  let L := swappedCoordinates
  let z : Four := ((s : ℂ),0)
  have hz : z ∈ polydisk N.data.radius :=
    real_square_to_polydisk (show (s,0) ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius
      from ⟨hs,mem_ball_self N.data.radius_pos⟩)
  have hAxis : EqOn α realAxis (ball (0 : ℝ) N.data.radius) := by
    intro p hp
    have hP := native_chart_real_read N
      (show (p,0) ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius
        from ⟨hp,mem_ball_self N.data.radius_pos⟩)
    exact congrArg Prod.snd hP
  have hA : fderiv ℝ α s = realAxis := by
    rw [(hAxis.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs)).fderiv_eq,realAxis.fderiv]
  have hPoint : (β 0, α s) = L z :=
    native_chart_real_read N
      (show (s,0) ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius
        from ⟨hs,mem_ball_self N.data.radius_pos⟩)
  have hV : (0,quarterTurn (fderiv ℝ α s (1 : ℝ))) = L (Complex.I,0) := by
    rw [hA,quarter_turn_real_axis]
    exact Prod.ext (map_zero realPlaneCoordinates.toContinuousLinearMap).symm rfl
  have hEq : (N.data.chart.symm : E2 × E2 → X) = old ∘ L.symm := funext N.inverse_eq
  have hDer : HasMFDerivAt CornerModel IFour L.symm (L z) L.symm.toContinuousLinearMap :=
    L.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hBase : L.symm (L z) = z := L.symm_apply_apply z
  have h := mfderiv_comp_apply_of_eq (L z)
    (old.mdifferentiableAt (by simp) (hSource hz)) hDer.mdifferentiableAt hBase (L (Complex.I,0))
  rw [hDer.mfderiv] at h
  change originalNativeCornerColumn N.data (s,0) = _
  unfold originalNativeCornerColumn
  change mfderiv CornerModel JFour N.data.chart.symm (β 0,α s)
    (0,quarterTurn (fderiv ℝ α s (1 : ℝ))) = _
  rw [hPoint,hV,hEq,h]
  exact congrArg (mfderiv IFour JFour old z) (L.symm_apply_apply (Complex.I,0))

/-- Both strict transition intervals belong to the middle tube read and to
the complete pure lower-strip on the corresponding side. -/
theorem lower_pure_overlap_parameters (rev : Bool) {η t : ℝ} (_hη : 0 < η)
    (hηs : η ≤ 1/64) (ht : t ∈ originalPureCornerOverlap rev η) :
    t ∈ Ioo (originalJetLower η) (originalJetUpper η) ∧
    (if rev then t ∈ Ioo (originalPureRightStart η) (1-η/2)
      else t ∈ Ioo (η/2) (originalPureLeftEnd η)) ∧
    0 < seamTime rev t ∧ seamTime rev t < 4*η ∧
    0 < seamScale rev t ∧ t ∈ Icc (0:ℝ) 1 := by
  cases rev
  · change 4*η-(η/2)/4 < t ∧ t < 4*η-(η/2)/8 at ht
    change (_ < t ∧ t < _) ∧ (η/2 < t ∧ t < _) ∧
      0 < t ∧ t < 4*η ∧ 0 < 1-t ∧ (0 ≤ t ∧ t ≤ 1)
    unfold originalJetLower originalJetUpper originalPureLeftEnd
    exact ⟨⟨ht.1,by linarith [ht.2]⟩,⟨by linarith [ht.1],ht.2⟩,
      by linarith [ht.1],by linarith [ht.2],by linarith [ht.2],
      ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  · change 1-4*η+(η/2)/8 < t ∧ t < 1-4*η+(η/2)/4 at ht
    change (_ < t ∧ t < _) ∧ (_ < t ∧ t < 1-η/2) ∧
      0 < 1-t ∧ 1-t < 4*η ∧ 0 < 1-(1-t) ∧ (0 ≤ t ∧ t ≤ 1)
    unfold originalJetLower originalJetUpper originalPureRightStart
    exact ⟨⟨by linarith [ht.1],ht.2⟩,⟨ht.1,by linarith [ht.2]⟩,
      by linarith [ht.2],by linarith [ht.1],by linarith [ht.1],
      ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

theorem lower_pure_overlap_nonempty (rev : Bool) {η : ℝ} (hη : 0 < η) :
    (originalPureCornerOverlap rev η).Nonempty := by
  cases rev
  · change (Ioo (originalJetLower η) (originalPureLeftEnd η)).Nonempty
    exact nonempty_Ioo.mpr (by unfold originalJetLower originalPureLeftEnd; linarith)
  · change (Ioo (originalPureRightStart η) (originalJetUpper η)).Nonempty
    exact nonempty_Ioo.mpr (by unfold originalPureRightStart originalJetUpper; linarith)

/-- The chosen lower strip agrees with the original corner on a genuine
open germ of each pure-overlap parameter, with the exact source read. -/
theorem lower_pure_overlap_germ {X : Type} (L H : Plane → X) (rev : Bool) {η δ r t : ℝ}
    (hη : 0 < η) (hηs : η ≤ 1/64) (hδ : 0 < δ) (hr : 8*η ≤ r) (hrSmall : r ≤ 1/8)
    (hP : EqOn L (nativeCornerEdgeRead H rev false)
      (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
       else edgeBand (η/2) (originalPureLeftEnd η) δ))
    (ht : t ∈ originalPureCornerOverlap rev η) :
    L =ᶠ[𝓝 (t,0)] H ∘ (seamCornerHomeo rev).symm ∧
    (seamCornerHomeo rev).symm (t,0) = (seamTime rev t,0) := by
  obtain ⟨_,hTime,hPos,hUpper,hScale,_⟩ := lower_pure_overlap_parameters rev hη hηs ht
  have hOpen : IsOpen (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
      else edgeBand (η/2) (originalPureLeftEnd η) δ) := by
    cases rev <;> exact isOpen_Ioo.prod isOpen_Ioo
  have hIn : (t,0) ∈ (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
      else edgeBand (η/2) (originalPureLeftEnd η) δ) := by
    cases rev <;> exact ⟨hTime,neg_lt_zero.mpr hδ,hδ⟩
  have hRoom : (t,0) ∈ seamRoom rev false r := by
    refine ⟨hScale,?_⟩
    have hS : seamTime rev t ∈ ball (0 : ℝ) r := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hPos]
      linarith
    have hr' : 0 < r := by linarith
    simpa [Poincare4D.ActualNativeWhitneySmoothInwardGerm.nativeStripCoords,seamToStrip] using
      (show seamTime rev t ∈ ball (0 : ℝ) r ∧ (0 : ℝ) ∈ ball 0 r from
        ⟨hS,mem_ball_self hr'⟩)
  exact ⟨hP.eventuallyEq_of_mem (hOpen.mem_nhds hIn),
    ((nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev).2.2.2 false r hrSmall).2.2.2.2 t hRoom⟩

end Poincare4D.H3.OriginalNativeLens
