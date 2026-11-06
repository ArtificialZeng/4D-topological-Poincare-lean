import NativeWhitneyAddedSphereSourceRoomLiteral
import DoublePointDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyMarkedSphereChart (markedSphereComplexChart)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualSmoothMorseNormalProducts (equalSetChartedSpace cellBoundary3_set_eq_sphere)
open ActualImmersionSelfPairs (tangentTransport)
open ActualDoublePointNormalForm (transport_apply)

private theorem transported_chart_target_univ
    (A B : Set (EuclideanSpace ℝ (Fin 3))) (h : A = B)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    (hB : ∀ v : B, (chartAt (EuclideanSpace ℝ (Fin 2)) v).target = univ) :
    letI := equalSetChartedSpace (H := EuclideanSpace ℝ (Fin 2)) h
    ∀ v : A, (chartAt (EuclideanSpace ℝ (Fin 2)) v).target = univ := by
  subst B
  exact hB

/-- The actual original sphere chart is stereographic. Its target is the
entire model plane, also after the fixed complex coordinate change. -/
private theorem marked_sphere_target_univ (s : CellBoundary 3) :
    (markedSphereComplexChart s).target = univ := by
  let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ s
  have hκ : κ.target = univ := by
    change (_root_.extChartAt SphereModel s).target = univ
    have hChart : (chartAt (EuclideanSpace ℝ (Fin 2)) s).target = univ := by
      refine transported_chart_target_univ _ _ cellBoundary3_set_eq_sphere ?_ s
      intro v
      change (stereographic' 2 (-v)).target = univ
      exact stereographic'_target (-v)
    rw [extChartAt_target,hChart,SphereModel.range_eq_univ,preimage_univ,univ_inter]
  change (univ : Set ℂ) ∩ sphereComplexCoordinates.symm ⁻¹' κ.target = univ
  rw [hκ,preimage_univ,univ_inter]

/-- At the actual unique physical sphere preimage, keep its literal global
chart branch, and remove the full original source remainder by compactness. -/
theorem nativeWhitneyAddedSphereSourceRoomTarget_holds : nativeWhitneyAddedSphereSourceRoomTarget := by
  intro X _ _ _ _ S s q hSq r V hS hRank hUnique hr hV hqV
  let e := markedSphereComplexChart s
  let p := addedSphereSourceParam s
  let f := addedSphereBranch S s
  have heTarget : e.target = univ := marked_sphere_target_univ s
  have heS : s ∈ e.source := by
    change s ∈ (DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ s).source ∩
      (DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ s) ⁻¹' univ
    exact ⟨mem_extChartAt_source s,mem_univ _⟩
  have heAll (z : ℂ) : z ∈ e.target := heTarget ▸ mem_univ z
  have hCenter : p 0 = s := by
    change e.symm (e s + 0) = s
    rw [add_zero]
    exact e.left_inv heS
  have hSource (z : ℂ) : p z ∈ e.source := e.map_target (heAll (e s + z))
  have hRead (z : ℂ) : e (p z) = e s + z := e.right_inv (heAll (e s + z))
  have hpInj : Injective p := by
    intro z w h
    have heq := congrArg e h
    rw [hRead,hRead] at heq
    exact add_left_cancel heq
  have heSmooth : ContMDiff IPlane SphereModel ∞ e.symm := by
    have h : ContMDiffOn IPlane SphereModel ∞ e.symm e.target := e.symm.contMDiffOn
    rw [heTarget] at h
    exact contMDiffOn_univ.mp h
  let τ : Diffeomorph IPlane IPlane ℂ ℂ ∞ := {
    toEquiv := {
      toFun := fun z => e s + z
      invFun := fun z => z - e s
      left_inv := fun z => by dsimp; abel
      right_inv := fun z => by dsimp; abel }
    contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
    contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  have hpSmooth : ContMDiff IPlane SphereModel ∞ p := heSmooth.comp τ.contMDiff
  have hpBij : Bijective (mfderiv IPlane SphereModel p 0) := by
    change Bijective (mfderiv IPlane SphereModel (e.symm ∘ τ) 0)
    rw [mfderiv_comp 0 (heSmooth.mdifferentiableAt (by simp)) (τ.contMDiff.mdifferentiableAt (by simp))]
    exact ((e.symm.isLocalDiffeomorphAt IPlane SphereModel ∞ (heAll (τ 0))).isInvertible_mfderiv
      (by simp)).bijective.comp ((τ.isLocalDiffeomorph 0).isInvertible_mfderiv (by simp)).bijective
  have hfSmooth : ContMDiff IPlane JFour ∞ f := hS.comp hpSmooth
  have hfCenter : f 0 = q := (congrArg S hCenter).trans hSq
  have hChain : mfderiv IPlane JFour f 0 =
      (mfderiv SphereModel JFour S s).comp (mfderiv IPlane SphereModel p 0) := by
    change mfderiv IPlane JFour (S ∘ p) 0 = _
    rw [mfderiv_comp 0 (hS.mdifferentiableAt (by simp)) (hpSmooth.mdifferentiableAt (by simp)),hCenter]
  have hfRank : Injective (mfderiv IPlane JFour f 0) := by
    rw [hChain]
    exact hRank.comp hpBij.injective
  have hRange : (mfderiv IPlane JFour f 0).range = (mfderiv SphereModel JFour S s).range := by
    apply SetLike.coe_injective
    change Set.range (mfderiv IPlane JFour f 0) = Set.range (mfderiv SphereModel JFour S s)
    rw [hChain]
    exact hpBij.surjective.range_comp _
  have hLeftTransport : (tangentTransport hfCenter).toContinuousLinearMap.comp
      (mfderiv IPlane JFour f 0) = mfderiv IPlane JFour f 0 := by
    ext v
    exact transport_apply hfCenter _
  have hRightTransport : (tangentTransport hSq).toContinuousLinearMap.comp
      (mfderiv SphereModel JFour S s) = mfderiv SphereModel JFour S s := by
    ext v
    exact transport_apply hSq _
  let P := p '' ball (0 : ℂ) r
  have hP : P = e.source ∩ e ⁻¹' ball (e s) r := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨hSource z,?_⟩
      change e (p z) ∈ ball (e s) r
      rw [hRead,mem_ball,dist_eq_norm,show e s + z - e s = z by abel]
      exact mem_ball_zero_iff.mp hz
    · rintro ⟨ha,haBall⟩
      change e a ∈ ball (e s) r at haBall
      refine ⟨e a - e s,mem_ball_zero_iff.mpr (by simpa only [mem_ball,dist_eq_norm] using haBall),?_⟩
      change e.symm (e s + (e a - e s)) = a
      rw [show e s + (e a - e s) = e a by abel]
      exact e.left_inv ha
  have hPOpen : IsOpen P := hP ▸ e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hsP : s ∈ P := ⟨0,mem_ball_self hr,hCenter⟩
  let B := S '' Pᶜ
  have hBC : IsClosed B :=
    (hPOpen.isClosed_compl.isCompact.image hS.continuous).isClosed
  have hqB : q ∉ B := by
    rintro ⟨a,ha,haq⟩
    exact ha ((hUnique a haq).symm ▸ hsP)
  let N := V ∩ Bᶜ
  refine ⟨{
    chart_target := heTarget
    source_center := hCenter
    source_smooth := hpSmooth
    source_in_chart := hSource
    source_chart_read := hRead
    source_injective := hpInj
    open_foot := hPOpen
    closed_foot := (isCompact_closedBall _ _).image hpSmooth.continuous
    branch_smooth := hfSmooth
    branch_center := hfCenter
    branch_rank := hfRank
    branch_range := by
      rw [hLeftTransport,hRightTransport]
      exact hRange
    room := N
    room_open := hV.inter hBC.isOpen_compl
    room_center := ⟨hqV,hqB⟩
    room_subset := inter_subset_left
    room_remainder := Set.disjoint_left.mpr (fun _ hz hb => hz.2 hb)
    room_source_exhaustive := ?_ }⟩
  intro a ha
  change a ∈ P
  by_contra h
  exact ha.2 ⟨a,h,rfl⟩

end Poincare4D.ActualNativeWhitneyAddedSphereSourceRoom
