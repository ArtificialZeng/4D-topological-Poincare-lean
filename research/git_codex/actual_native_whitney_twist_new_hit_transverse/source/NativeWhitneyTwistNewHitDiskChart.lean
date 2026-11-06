import NativeWhitneyTwistNewHitTransverseTarget
import NativeWhitneyTwistPatchDerivative

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
open ActualBoundaryTwistStrip (Plane Four)
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (planeModel)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitDomain lowerTwistFitClosed lowerTwistFitMap)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualNativeWhitneyTwistPatchTransition
  (nativeTwistRectangle_subset_domain nativeTwistRectangle_nonnegative nativeTwistModel_smooth
    fittedPatchPosition fittedPatch_chart_mem fittedPatch_point_eq)
open ActualIntegerFrequencyTwistPatch (multiPatch multiSheetReading)
open ClosedBoundaryTwistPatch (rectangle)

theorem fittedDiskChartNormal_bijective
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] {β : ℂ → X}
    {Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞}
    {r : ℝ} {V sphereSheet forbidden : Set X} {δ : ℝ} {m : ℤ}
    (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (hBox : lowerTwistClosedBox r ⊆ Ψ.source) (q : rectangle)
    (hModel : Bijective (fderiv ℝ (multiSheetReading m) q.val)) :
    Bijective (correctedChartSheetNormal.comp
      (mfderiv IPlane LowerTwistModel (Ψ.symm ∘ lowerTwistActualDisk β Ψ δ m)
        (lowerTwistFitSource δ q.val))) := by
  let d := lowerTwistActualDisk β Ψ δ m
  let F := lowerTwistFitSource δ
  let x := F q.val
  let f := Ψ.symm ∘ d
  let N := correctedChartSheetNormal
  let A := mfderiv IPlane LowerTwistModel f x
  have hxT : d x ∈ Ψ.target := by
    change lowerTwistActualDisk β Ψ δ m (lowerTwistFitSource δ q.val) ∈ Ψ.target
    rw [fittedPatch_point_eq G q]
    exact Ψ.map_source (fittedPatch_chart_mem G hBox q)
  have hfAt : MDifferentiableAt IPlane LowerTwistModel f x :=
    (Ψ.symm.mdifferentiableAt (by simp) hxT).comp x
      (G.smooth.contMDiffAt.mdifferentiableAt (by simp))
  have hFAt : MDifferentiableAt planeModel IPlane F q.val :=
    (G.fit.source_smooth.contMDiff.contMDiffAt :
      ContMDiffAt planeModel IPlane ∞ F q.val).mdifferentiableAt (by simp)
  have hNAt : MDifferentiableAt LowerTwistModel planeModel (N : LowerTwistSource → Plane) (f x) :=
    ((N.contMDiff : ContMDiff LowerTwistModel planeModel ∞ N).contMDiffAt).mdifferentiableAt (by simp)
  have hNJet : mfderiv LowerTwistModel planeModel N (f x) = N :=
    (show HasMFDerivAt LowerTwistModel planeModel N (f x) N from
      N.hasFDerivAt.hasMFDerivAt).mfderiv
  have hGerm : (N ∘ (f ∘ F)) =ᶠ[𝓝 q.val] fun p => δ • multiSheetReading m p := by
    have hOpen : IsOpen ((Prod.snd : Plane → ℝ) ⁻¹' Ioi (-1/4 : ℝ)) :=
      isOpen_Ioi.preimage continuous_snd
    have hSide : q.val ∈ (Prod.snd : Plane → ℝ) ⁻¹' Ioi (-1/4 : ℝ) :=
      show (-1/4 : ℝ) < q.val.2 by linarith [nativeTwistRectangle_nonnegative q]
    filter_upwards [G.fit.domain_open.mem_nhds (nativeTwistRectangle_subset_domain q.property),
      hOpen.mem_nhds hSide] with p hp hSideP
    have hpC : p ∈ lowerTwistFitClosed := by rw [← G.fit.closure_eq]; exact subset_closure hp
    have hCut : (-1/4 : ℝ) ≤ p.2 := (show (-1/4 : ℝ) < p.2 from hSideP).le
    change N (Ψ.symm (lowerTwistActualDisk β Ψ δ m (lowerTwistFitSource δ p))) =
      δ • multiSheetReading m p
    rw [G.model_read p hp,G.fit.patch_inverse p hpC,G.fit.cut_eq_patch p hCut]
    rfl
  have hFJet : mfderiv planeModel LowerTwistModel (f ∘ F) q.val =
      A.comp (mfderiv planeModel IPlane F q.val) :=
    mfderiv_comp q.val hfAt hFAt
  have hChain := mfderiv_comp q.val hNAt (hfAt.comp q.val hFAt)
  change mfderiv planeModel planeModel (N ∘ (f ∘ F)) q.val =
    (mfderiv LowerTwistModel planeModel N (f x)).comp
      (mfderiv planeModel LowerTwistModel (f ∘ F) q.val) at hChain
  rw [hNJet,hFJet] at hChain
  let P : Four →L[ℝ] Plane := (ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3)
  have hDiff : DifferentiableAt ℝ (multiSheetReading m) q.val :=
    P.differentiableAt.comp q.val
      ((nativeTwistModel_smooth m).differentiable (by simp)).differentiableAt
  have hJet : mfderiv planeModel planeModel (fun p => δ • multiSheetReading m p) q.val =
      δ • fderiv ℝ (multiSheetReading m) q.val := by
    rw [mfderiv_eq_fderiv]
    exact (hDiff.hasFDerivAt.const_smul δ).fderiv
  have hActual := hJet.symm.trans
    ((hGerm.mfderiv_eq (I:=planeModel) (I':=planeModel)).symm.trans hChain)
  have hScalar : Surjective (fun p : Plane => δ • p) :=
    fun p => ⟨δ⁻¹ • p,by simp [smul_smul,G.fit.pos.ne']⟩
  have hScaled : Surjective (δ • fderiv ℝ (multiSheetReading m) q.val) :=
    hScalar.comp hModel.surjective
  have hSurj : Surjective (N.comp A) := by
    intro p
    obtain ⟨w,hw⟩ := hScaled p
    exact ⟨mfderiv planeModel IPlane F q.val w,(DFunLike.congr_fun hActual w).symm.trans hw⟩
  have hDim : Module.finrank ℝ ℂ = Module.finrank ℝ Plane := by
    simp [Plane,Module.finrank_prod]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim
    (f := (N.comp A).toLinearMap)).mpr hSurj,hSurj⟩

end Poincare4D.ActualNativeWhitneyTwistNewHitTransverse
#print axioms Poincare4D.ActualNativeWhitneyTwistNewHitTransverse.fittedDiskChartNormal_bijective
