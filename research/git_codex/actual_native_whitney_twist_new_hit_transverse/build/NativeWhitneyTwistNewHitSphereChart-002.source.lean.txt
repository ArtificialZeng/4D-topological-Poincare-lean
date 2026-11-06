import NativeWhitneyTwistNewHitTransverseTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
open ActualBoundaryTwistStrip (Plane)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open WholeWhitneyCollar (planeModel)

theorem correctedSphereChart_range_eq_kernel
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (S : CellBoundary 3 → X) (hS : ContMDiff SphereModel JFour ∞ S) (s : CellBoundary 3)
    (hRank : Injective (mfderiv SphereModel JFour S s)) (hT : S s ∈ Ψ.target)
    (hRead : ∀ z ∈ Ψ.source, Ψ z ∈ range S ↔ z.2.1 = 0 ∧ z.2.2 = 0) :
    (mfderiv SphereModel LowerTwistModel (Ψ.symm ∘ S) s).range = correctedChartSheetNormal.ker := by
  let f := Ψ.symm ∘ S
  let B := mfderiv SphereModel LowerTwistModel f s
  let N := correctedChartSheetNormal
  have hGerm : (N ∘ f) =ᶠ[𝓝 s] fun _ => (0 : Plane) := by
    filter_upwards [hS.continuous.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds hT)] with z hz
    have hzT : S z ∈ Ψ.target := hz
    have hSRead : Ψ (Ψ.symm (S z)) ∈ range S := ⟨z,(Ψ.right_inv hzT).symm⟩
    obtain ⟨h₁,h₂⟩ := (hRead (Ψ.symm (S z)) (Ψ.map_target hzT)).mp hSRead
    exact Prod.ext h₁ h₂
  have hSAt := hS.mdifferentiableAt (by simp) (x := s)
  have hΨAt := Ψ.symm.mdifferentiableAt (by simp) hT
  have hfAt : MDifferentiableAt SphereModel LowerTwistModel f s := hΨAt.comp s hSAt
  have hNAt : MDifferentiableAt LowerTwistModel planeModel (N : LowerTwistSource → Plane) (f s) :=
    ((N.contMDiff : ContMDiff LowerTwistModel planeModel ∞ N).contMDiffAt).mdifferentiableAt (by simp)
  have hNJet : mfderiv LowerTwistModel planeModel N (f s) = N :=
    (show HasMFDerivAt LowerTwistModel planeModel N (f s) N from
      N.hasFDerivAt.hasMFDerivAt).mfderiv
  have hZero : mfderiv SphereModel planeModel (N ∘ f) s = 0 := by
    rw [hGerm.mfderiv_eq (I:=SphereModel) (I':=planeModel),mfderiv_const,ContinuousLinearMap.comp_zero]
  have hNB : N.comp B = 0 := by
    have hComp := mfderiv_comp s hNAt hfAt
    rw [hNJet,hZero] at hComp
    exact hComp.symm
  have hSnd (w : EuclideanSpace ℝ (Fin 2)) : (B w).2 = 0 :=
    DFunLike.congr_fun hNB w
  have hB : Injective B := by
    change Injective (mfderiv SphereModel LowerTwistModel (Ψ.symm ∘ S) s)
    rw [mfderiv_comp s hΨAt hSAt]
    exact ((Ψ.symm.isLocalDiffeomorphAt JFour LowerTwistModel ∞ hT).isInvertible_mfderiv
      (by simp)).injective.comp hRank
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ Plane Plane).comp B
  have hTi : Injective T := by
    intro u v he
    apply hB
    exact Prod.ext he ((hSnd u).trans (hSnd v).symm)
  have hDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ Plane := by
    simp [Plane,Module.finrank_prod]
  have hTs : Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim (f := T.toLinearMap)).mp hTi
  change B.range = N.ker
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    exact hSnd w
  · intro hy
    have hY : y.2 = 0 := hy
    obtain ⟨w,hw⟩ := hTs y.1
    exact ⟨w,Prod.ext hw ((hSnd w).trans hY.symm)⟩

theorem correctedChartRanges_complementary
    (A : ℂ →L[ℝ] LowerTwistSource) (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] LowerTwistSource)
    (hS : B.range = correctedChartSheetNormal.ker)
    (hA : Bijective (correctedChartSheetNormal.comp A)) : IsCompl A.range B.range := by
  rw [hS]
  let P := correctedChartSheetNormal
  constructor
  · rw [Submodule.disjoint_def]
    rintro y ⟨w,rfl⟩ hy
    have hZero : (P.comp A) w = 0 := hy
    have hw : w = 0 := hA.injective (hZero.trans (map_zero (P.comp A)).symm)
    rw [hw,map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro y _
    obtain ⟨w,hw⟩ := hA.surjective (P y)
    refine Submodule.mem_sup.mpr ⟨A w,⟨w,rfl⟩,y-A w,?_,?_⟩
    · change P (y-A w) = 0
      rw [map_sub]
      change P y - (P.comp A) w = 0
      rw [hw,sub_self]
    · abel

end Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
#print axioms Poincare4D.ActualNativeWhitneyTwistNewHitTransverse.correctedSphereChart_range_eq_kernel
#print axioms Poincare4D.ActualNativeWhitneyTwistNewHitTransverse.correctedChartRanges_complementary
