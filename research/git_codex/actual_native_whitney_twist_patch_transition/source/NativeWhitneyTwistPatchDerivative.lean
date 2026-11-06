import NativeWhitneyTwistPatchTransitionTarget
import IntegerFrequencyFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistPatchTransition
open ActualBoundaryTwistStrip (Plane Four)
open WholeWhitneyCollar (planeModel lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk GlobalIntegerTwistData)
open ActualIntegerFrequencyTwistPatch (multiPatch integerFrequencyPatchTarget_holds)
open ClosedBoundaryTwistPatch (rectangle)

theorem nativeTwistRectangle_subset_domain : rectangle ⊆ lowerTwistFitDomain := by
  rintro ⟨u,v⟩ ⟨⟨hu0,hu1⟩,⟨hv0,hv2⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem nativeTwistRectangle_nonnegative (q : rectangle) : 0 ≤ q.val.2 := q.property.2.1

theorem nativeTwistModel_smooth (m : ℤ) : ContDiff ℝ ∞ (multiPatch m) :=
  integerFrequencyPatchTarget_holds.1.2.2 m |>.1

private theorem affine_hasFDerivAt (δ : ℝ) (x : Four) :
    HasFDerivAt (lowerTwistFitAffine δ) (δ • lowerTwistFitLinear) x := by
  have he : lowerTwistFitAffine δ = fun w =>
      (((1/2-δ/2,0),(0,0)) : LowerTwistSource) + (δ • lowerTwistFitLinear) w := by
    funext w
    apply Prod.ext
    · apply Prod.ext
      · change 1/2+δ*(w 0-1/2) = 1/2-δ/2+δ*w 0
        ring
      · change δ*w 1 = 0+δ*w 1
        exact (zero_add _).symm
    · apply Prod.ext
      · change δ*w 2 = 0+δ*w 2
        exact (zero_add _).symm
      · change δ*w 3 = 0+δ*w 3
        exact (zero_add _).symm
  rw [he]
  exact (δ • lowerTwistFitLinear).hasFDerivAt.const_add _

private theorem model_scaled_bijective (δ : ℝ) (hδ : 0 < δ) :
    Bijective (δ • lowerTwistFitLinear) := by
  have hs : Bijective (fun w : LowerTwistSource => δ • w) :=
    ⟨smul_right_injective _ hδ.ne',
      fun w => ⟨δ⁻¹ • w,by simp [smul_smul,hδ.ne']⟩⟩
  have hL : Bijective lowerTwistFitLinear :=
    ⟨lowerTwistFitLinear_injective,fun w => ⟨![w.1.1,w.1.2,w.2.1,w.2.2],rfl⟩⟩
  exact hs.comp hL

section Physical
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {β : ℂ → X} {Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞}
variable {r : ℝ} {V sphereSheet forbidden : Set X} {δ : ℝ} {m : ℤ}

def fittedPatchPosition (δ : ℝ) (m : ℤ) (q : Plane) : LowerTwistSource :=
  lowerTwistFitAffine δ (multiPatch m q)

def fittedPatchPush (β : ℂ → X)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (δ : ℝ) (m : ℤ) (q : Plane) :
    Four →L[ℝ] TangentSpace JFour (lowerTwistActualDisk β Ψ δ m (lowerTwistFitSource δ q)) :=
  (tangentSpaceCast JFour (Ψ (fittedPatchPosition δ m q))
    (lowerTwistActualDisk β Ψ δ m (lowerTwistFitSource δ q))).toContinuousLinearMap.comp
    ((mfderiv LowerTwistModel JFour Ψ (fittedPatchPosition δ m q)).comp (δ • lowerTwistFitLinear))

omit [T2Space X] in
theorem fittedPatch_lens_mem (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (q : rectangle) : lowerTwistFitSource δ q.val ∈ planeCoordinates ⁻¹' lens :=
  ((G.fit.source_side q.val (nativeTwistRectangle_subset_domain q.property)).1).mpr
    (nativeTwistRectangle_nonnegative q)

def fittedPatchBase (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (q : rectangle) : (planeCoordinates ⁻¹' lens : Set ℂ) :=
  ⟨lowerTwistFitSource δ q.val,fittedPatch_lens_mem G q⟩

omit [T2Space X] in
theorem fittedPatch_chart_mem (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (hBox : lowerTwistClosedBox r ⊆ Ψ.source) (q : rectangle) :
    fittedPatchPosition δ m q.val ∈ Ψ.source := by
  have hd := nativeTwistRectangle_subset_domain q.property
  have hc : q.val ∈ lowerTwistFitClosed := by rw [← G.fit.closure_eq]; exact subset_closure hd
  have hfit := G.fit.fit_cut hc
  change lowerTwistFitAffine δ (lowerTwistFitCut m q.val) ∈ lowerTwistClosedBox r at hfit
  rw [G.fit.cut_eq_patch q.val (by linarith [nativeTwistRectangle_nonnegative q])] at hfit
  exact hBox hfit

omit [T2Space X] in
theorem fittedPatch_point_eq (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (q : rectangle) :
    lowerTwistActualDisk β Ψ δ m (lowerTwistFitSource δ q.val) = Ψ (fittedPatchPosition δ m q.val) := by
  rw [G.model_read q.val (nativeTwistRectangle_subset_domain q.property)]
  unfold lowerTwistFitMap fittedPatchPosition
  rw [G.fit.cut_eq_patch q.val (by linarith [nativeTwistRectangle_nonnegative q])]

omit [T2Space X] in
theorem fittedPatchPush_bijective (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (hBox : lowerTwistClosedBox r ⊆ Ψ.source) (q : rectangle) :
    Bijective (fittedPatchPush β Ψ δ m q.val) := by
  have hΨ : Ψ.toOpenPartialHomeomorph.MDifferentiable LowerTwistModel JFour :=
    ⟨Ψ.contMDiffOn.mdifferentiableOn (by simp),Ψ.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  exact (tangentSpaceCast JFour _ _).bijective.comp
    ((hΨ.mfderiv_bijective (fittedPatch_chart_mem G hBox q)).comp (model_scaled_bijective δ G.fit.pos))

omit [T2Space X] in
private theorem fittedSource_derivative_surjective
    (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m) (q : Plane) :
    Surjective (mfderiv planeModel IPlane (lowerTwistFitSource δ) q) := by
  rw [mfderiv_eq_fderiv]
  let F := lowerTwistFitSource δ
  let J := lowerTwistFitInverse δ
  have hFJ : F ∘ J = id := funext G.fit.source_right_inv
  have hJF : J (F q) = q := G.fit.source_left_inv q
  have hC := fderiv_comp (F q) ((G.fit.source_smooth.differentiable (by simp)).differentiableAt)
    ((G.fit.inverse_smooth.differentiable (by simp)).differentiableAt)
  change fderiv ℝ (F ∘ J) (F q) =
      (fderiv ℝ F (J (F q))).comp (fderiv ℝ J (F q)) at hC
  rw [hFJ,fderiv_id,hJF] at hC
  intro z
  exact ⟨fderiv ℝ J (F q) z,(congrArg (fun L : ℂ →L[ℝ] ℂ => L z) hC).symm⟩

omit [T2Space X] in
theorem fittedPatch_derivative_range (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m)
    (hBox : lowerTwistClosedBox r ⊆ Ψ.source) (q : rectangle) :
    (mfderiv IPlane JFour (lowerTwistActualDisk β Ψ δ m) (lowerTwistFitSource δ q.val)).range =
      ((fittedPatchPush β Ψ δ m q.val).comp (fderiv ℝ (multiPatch m) q.val)).range := by
  let d := lowerTwistActualDisk β Ψ δ m
  let F := lowerTwistFitSource δ
  let A := lowerTwistFitAffine δ ∘ multiPatch m
  have hGerm : d ∘ F =ᶠ[𝓝 q.val] (Ψ ∘ A) := by
    have hs : IsOpen ((Prod.snd : Plane → ℝ) ⁻¹' Ioi (-1/4 : ℝ)) :=
      isOpen_Ioi.preimage continuous_snd
    have hv : q.val ∈ (Prod.snd : Plane → ℝ) ⁻¹' Ioi (-1/4 : ℝ) :=
      show (-1/4 : ℝ) < q.val.2 by linarith [nativeTwistRectangle_nonnegative q]
    filter_upwards [G.fit.domain_open.mem_nhds (nativeTwistRectangle_subset_domain q.property),
      hs.mem_nhds hv] with w hw hvw
    have hvc : (-1/4 : ℝ) ≤ w.2 := (show (-1/4 : ℝ) < w.2 from hvw).le
    change lowerTwistActualDisk β Ψ δ m (lowerTwistFitSource δ w) =
      Ψ (lowerTwistFitAffine δ (multiPatch m w))
    rw [G.model_read w hw,lowerTwistFitMap,G.fit.cut_eq_patch w hvc]
  have hAd : ContDiff ℝ ∞ A := G.fit.affine_smooth.comp (nativeTwistModel_smooth m)
  have hFAt : MDifferentiableAt planeModel IPlane F q.val :=
    (G.fit.source_smooth.contMDiff.contMDiffAt : ContMDiffAt planeModel IPlane ∞ F q.val).mdifferentiableAt
      (by simp)
  have hAAt : MDifferentiableAt planeModel LowerTwistModel A q.val :=
    (hAd.contMDiff.contMDiffAt : ContMDiffAt planeModel LowerTwistModel ∞ A q.val).mdifferentiableAt
      (by simp)
  have h1 := mfderiv_comp q.val (G.smooth.contMDiffAt.mdifferentiableAt (by simp)) hFAt
  have h2 := mfderiv_comp q.val (Ψ.mdifferentiableAt (by simp) (fittedPatch_chart_mem G hBox q)) hAAt
  have h3 : mfderiv planeModel LowerTwistModel (fittedPatchPosition δ m) q.val =
      (δ • lowerTwistFitLinear).comp (fderiv ℝ (multiPatch m) q.val) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (lowerTwistFitAffine δ ∘ multiPatch m) q.val = _
    rw [fderiv_comp q.val ((G.fit.affine_smooth.differentiable (by simp)).differentiableAt)
      (((nativeTwistModel_smooth m).differentiable (by simp)).differentiableAt),
      (affine_hasFDerivAt δ _).fderiv]
  have h4 := h1.symm.trans (hGerm.mfderiv_eq.trans h2)
  rw [h3] at h4
  have hEval (w : Plane) :
      mfderiv IPlane JFour d (F q.val) (mfderiv planeModel IPlane F q.val w) =
      fittedPatchPush β Ψ δ m q.val (fderiv ℝ (multiPatch m) q.val w) := by
    exact congrArg (fun L : Plane →L[ℝ] TangentSpace JFour (d (F q.val)) => L w) h4
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨w,hw⟩ := fittedSource_derivative_surjective G q.val x
    refine ⟨w,(hEval w).symm.trans ?_⟩
    exact congrArg (fun v : ℂ => mfderiv IPlane JFour d (F q.val) v) hw
  · rintro ⟨w,rfl⟩
    exact ⟨mfderiv planeModel IPlane F q.val w,hEval w⟩

end Physical
end Poincare4D.ActualNativeWhitneyTwistPatchTransition
