import NativeWhitneyOriginalCornerColumnCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyOriginalCornerColumn
open WholeWhitneyCollar (Plane)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar
  (originalPairCornerAlpha originalPairCornerMap)
open MixedCornerFrame (quarterTurn frameMap frameInvMap frameInvMap_frameMap)

private theorem chart_sheet_coordinate_derivative_zero
    {X E H M : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞)
    (f : M → X) (z : M) (P : (E2 × E2) →L[ℝ] E2)
    (hsrc : f z ∈ c.source) (hf : ContMDiffAt I JFour ∞ f z)
    (hgerm : (fun x : M => P (c (f x))) =ᶠ[𝓝 z] fun _ => (0 : E2))
    (w : TangentSpace I z) :
    P (mfderiv JFour CornerModel c (f z) (mfderiv I JFour f z w)) = 0 := by
  have hC := c.mdifferentiableAt (by simp) hsrc
  have hF := hf.mdifferentiableAt (by simp)
  have hP : MDifferentiableAt CornerModel 𝓘(ℝ,E2) (P : E2 × E2 → E2) (c (f z)) :=
    ((P.contMDiff : ContMDiff CornerModel 𝓘(ℝ,E2) ∞ P).contMDiffAt).mdifferentiableAt (by simp)
  have hPC : mfderiv CornerModel 𝓘(ℝ,E2) P (c (f z)) = P :=
    (show HasMFDerivAt CornerModel 𝓘(ℝ,E2) P (c (f z)) P from
      P.hasFDerivAt.hasMFDerivAt).mfderiv
  have hZ : mfderiv I 𝓘(ℝ,E2) (fun x : M => P (c (f x))) z = 0 := by
    rw [hgerm.mfderiv_eq (I:=I) (I':=𝓘(ℝ,E2)),mfderiv_const,ContinuousLinearMap.comp_zero]
  have hCF := mfderiv_comp_apply z hC hF w
  have hPCF := mfderiv_comp_apply z hP (hC.comp z hF) w
  change mfderiv I 𝓘(ℝ,E2) (fun x : M => P (c (f x))) z w =
    mfderiv CornerModel 𝓘(ℝ,E2) P (c (f z))
      (mfderiv I CornerModel (c ∘ f) z w) at hPCF
  rw [hPC,hCF] at hPCF
  exact hPCF.symm.trans (DFunLike.congr_fun hZ w)

private theorem quarterTurn_ne_zero {a : E2} (ha : a ≠ 0) : quarterTurn a ≠ 0 := by
  intro h
  have hh : frameMap a (0,1) = frameMap a (0,0) := by simpa [frameMap] using h
  have hInv := congrArg (frameInvMap a) hh
  rw [frameInvMap_frameMap a ha,frameInvMap_frameMap a ha] at hInv
  exact one_ne_zero (congrArg Prod.snd hInv)

theorem nativeWhitneyOriginalCornerSheetColumnTarget_holds :
    nativeWhitneyOriginalCornerSheetColumnTarget := by
  intro X _ _ _ _ S g R Γ Δ rev C hS hg hSRank t ht
  let H := originalPairCornerMap S g Γ Δ rev C.chart
  let α := originalPairCornerAlpha S Γ rev C.chart
  let B := ball (0 : ℝ) C.radius ×ˢ ball (0 : ℝ) C.radius
  have h0 : (0 : ℝ) ∈ ball 0 C.radius := mem_ball_self C.radius_pos
  have hL : (t,0) ∈ B := ⟨ht,h0⟩
  have hR : (0,t) ∈ B := ⟨h0,ht⟩
  have hCols := (nativeWhitneyOriginalCornerColumnTarget_holds X S g R Γ Δ rev C).2
  constructor
  · let z := Γ (seamTime rev t)
    have hBase : H (t,0) = S z := (C.edges t ht).1
    have hSrc : S z ∈ C.chart.source := hBase ▸ (C.read (t,0) hL).1
    let D := mfderiv SphereModel JFour S z
    let A := mfderiv JFour CornerModel C.chart (S z)
    let π := ContinuousLinearMap.fst ℝ E2 E2
    have hGerm : (fun x : CellBoundary 3 => π (C.chart (S x))) =ᶠ[𝓝 z]
        fun _ => (0 : E2) := by
      filter_upwards [hS.continuous.continuousAt.preimage_mem_nhds
        (C.chart.open_source.mem_nhds hSrc)] with x hx
      exact (C.axes (S x) hx).1.mp ⟨x,rfl⟩
    have hFirst (w : E2) : (A (D w)).1 = 0 :=
      chart_sheet_coordinate_derivative_zero SphereModel C.chart S z π hSrc hS.contMDiffAt hGerm w
    obtain ⟨J,hJ⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
      C.chart (by simp) hSrc
    have hA : Injective A := by
      change Injective (mfderiv JFour CornerModel C.chart (S z))
      rw [←hJ]
      exact J.injective
    let P : E2 →L[ℝ] E2 := (ContinuousLinearMap.snd ℝ E2 E2).comp (A.comp D)
    have hP : Injective P := by
      intro v w he
      apply hSRank z
      apply hA
      exact Prod.ext ((hFirst v).trans (hFirst w).symm) he
    have hSurj : Surjective P := LinearMap.injective_iff_surjective.mp hP
    let v := originalNativeCornerColumn C (t,0)
    have hCol : A v = (0,quarterTurn (fderiv ℝ α t (1 : ℝ))) := by
      have h := (hCols (t,0) hL).1
      change mfderiv JFour CornerModel C.chart (H (t,0)) v =
        (0,quarterTurn (fderiv ℝ α t (1 : ℝ))) at h
      rwa [hBase] at h
    obtain ⟨w,hw⟩ := hSurj (quarterTurn (fderiv ℝ α t (1 : ℝ)))
    exact ⟨w,hA (Prod.ext ((hFirst w).trans (congrArg Prod.fst hCol).symm)
      (hw.trans (congrArg Prod.snd hCol).symm))⟩
  · intro hz
    let z := Δ (seamTime rev t)
    have hBase : H (0,t) = g z := (C.edges t ht).2
    have hSrc : g z ∈ C.chart.source := hBase ▸ (C.read (0,t) hR).1
    let D := mfderiv IPlane JFour g z
    let A := mfderiv JFour CornerModel C.chart (g z)
    let π := ContinuousLinearMap.snd ℝ E2 E2
    have hGerm : (fun x : ℂ => π (C.chart (g x))) =ᶠ[𝓝 z] fun _ => (0 : E2) := by
      filter_upwards [isOpen_ball.mem_nhds hz, hg.continuous.continuousAt.preimage_mem_nhds
        (C.chart.open_source.mem_nhds hSrc)] with x hDisk hx
      exact (C.axes (g x) hx).2.mp ⟨x,ball_subset_closedBall hDisk,rfl⟩
    have hSecond (w : ℂ) : (A (D w)).2 = 0 :=
      chart_sheet_coordinate_derivative_zero IPlane C.chart g z π hSrc hg.contMDiffAt hGerm w
    let v := originalNativeCornerColumn C (0,t)
    have hCol : A v = (0,quarterTurn (fderiv ℝ α 0 (1 : ℝ))) := by
      have h := (hCols (0,t) hR).1
      change mfderiv JFour CornerModel C.chart (H (0,t)) v =
        (0,quarterTurn (fderiv ℝ α 0 (1 : ℝ))) at h
      rwa [hBase] at h
    rintro ⟨w,hw⟩
    have hu : fderiv ℝ α 0 (1 : ℝ) ≠ 0 := (C.axis_rank 0 h0).1
    exact quarterTurn_ne_zero hu
      ((congrArg Prod.snd hCol).symm.trans ((congrArg (fun u => (A u).2) hw).symm.trans (hSecond w)))

end Poincare4D.ActualNativeWhitneyOriginalCornerColumn
#print axioms Poincare4D.ActualNativeWhitneyOriginalCornerColumn.nativeWhitneyOriginalCornerSheetColumnTarget_holds
