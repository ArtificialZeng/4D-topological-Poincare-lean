import NativeChartMixedCoefficientCore
import NativeWhitneyCapFingerSignedDoublesTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff Topology

namespace Poincare4D.ActualOriginalQtProtectedSecondCapFinger
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualNativeChartMixedCoefficient
  (nativeChartPlaneCoefficient nativeChartPlaneCoefficient_eq_written)
open ActualImmersionSelfPairs (selfPairs doublePointImages NativeSelfTransverse)
open ActualFiniteTripleExclusion (selfTriples)

private theorem native_coefficient_eq_of_same_source_germs
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f f₂ : ℂ → X) (u v : ℂ)
    (hf : ContMDiff IPlane JFour ∞ f) (hf₂ : ContMDiff IPlane JFour ∞ f₂)
    (hu : f₂ =ᶠ[𝓝 u] f) (hv : f₂ =ᶠ[𝓝 v] f) (hc : f u ∈ c.source)
    (hOld : f u = f v) (hNew : f₂ u = f₂ v) :
    nativeChartPlaneCoefficient c f₂ f₂ u v hNew =
      nativeChartPlaneCoefficient c f f u v hOld := by
  have hc₂ : f₂ u ∈ c.source := by rw [hu.eq_of_nhds]; exact hc
  have hug : (fun z : ℂ => c (f₂ z)) =ᶠ[𝓝 u] fun z : ℂ => c (f z) := by
    filter_upwards [hu] with z hz
    exact congrArg (fun x : X => c x) hz
  have hvg : (fun z : ℂ => c (f₂ z)) =ᶠ[𝓝 v] fun z : ℂ => c (f z) := by
    filter_upwards [hv] with z hz
    exact congrArg (fun x : X => c x) hz
  rw [nativeChartPlaneCoefficient_eq_written c f₂ f₂ hf₂ hf₂ u v hNew hc₂,
    nativeChartPlaneCoefficient_eq_written c f f hf hf u v hOld hc,
    hug.fderiv_eq (𝕜 := ℝ), hvg.fderiv_eq (𝕜 := ℝ)]

/-- Keep all actual first-pair fibres and native chart coefficients through the second move. -/
theorem second_finger_preserves_first_pairs
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (f : ℂ → X) (Hcap₂ : ℝ → ℂ → X) (K Pmove Pmove₂ : Set ℂ) (Q₂ : Set X)
    (aCap bCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (BCap : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (rCap : ℝ)
    (hrCap : 0 < rCap) (hOldSupport : Pmove = aCap.symm '' closedBall (0 : ℂ) (4*rCap))
    (hOldImage : f '' Pmove ⊆ Q₂)
    (hPlusFibre : K ∩ f ⁻¹' {BCap (1, (rCap : ℂ))} =
      {aCap.symm (rCap : ℂ),bCap.symm ((rCap : ℂ)*Complex.I)})
    (hMinusFibre : K ∩ f ⁻¹' {BCap (1, ((-rCap : ℝ) : ℂ))} =
      {aCap.symm ((-rCap : ℝ) : ℂ),bCap.symm (((-rCap : ℝ) : ℂ)*Complex.I)})
    (hPlusTarget : BCap (1, (rCap : ℂ)) ∈ BCap.target)
    (hMinusTarget : BCap (1, ((-rCap : ℝ) : ℂ)) ∈ BCap.target)
    (hf : ContMDiff IPlane JFour ∞ f)
    (hf₂ : ContMDiff IPlane JFour ∞ (Hcap₂ 1))
    (hSecondCompact : IsCompact Pmove₂)
    (hZero : Hcap₂ 0 = f)
    (hFixed : ∀ t : ℝ, EqOn (Hcap₂ t) f Pmove₂ᶜ)
    (hProtected : ∀ t : ℝ, Disjoint ((Hcap₂ t) '' Pmove₂) Q₂) :
    let f₂ := Hcap₂ 1
    let uFirstPlus := aCap.symm (rCap : ℂ)
    let uFirstMinus := aCap.symm ((-rCap : ℝ) : ℂ)
    let vFirstPlus := bCap.symm ((rCap : ℂ) * Complex.I)
    let vFirstMinus := bCap.symm (((-rCap : ℝ) : ℂ) * Complex.I)
    let qFirstPlus := BCap (1, (rCap : ℂ))
    let qFirstMinus := BCap (1, ((-rCap : ℝ) : ℂ))
    let firstChart := BCap.symm
    Disjoint Pmove₂ Pmove ∧ qFirstPlus ∈ Q₂ ∧ qFirstMinus ∈ Q₂ ∧
    (∀ (t : ℝ) (x : ℂ) (q : X), q ∈ Q₂ → (Hcap₂ t x = q ↔ f x = q)) ∧
    (∀ (t : ℝ) (x : ℂ), f x ∈ Q₂ → (Hcap₂ t) =ᶠ[𝓝 x] f) ∧
    (∀ t : ℝ, K ∩ (Hcap₂ t) ⁻¹' {qFirstPlus} = {uFirstPlus,vFirstPlus} ∧
      K ∩ (Hcap₂ t) ⁻¹' {qFirstMinus} = {uFirstMinus,vFirstMinus}) ∧
    (∀ (t : ℝ) (x : ℂ), x ∈ ({uFirstPlus,vFirstPlus,uFirstMinus,vFirstMinus} : Set ℂ) →
      (Hcap₂ t) =ᶠ[𝓝 x] f) ∧
    (∀ (hOld : f uFirstPlus = f vFirstPlus) (hNew : f₂ uFirstPlus = f₂ vFirstPlus),
      nativeChartPlaneCoefficient firstChart f₂ f₂ uFirstPlus vFirstPlus hNew =
        nativeChartPlaneCoefficient firstChart f f uFirstPlus vFirstPlus hOld) ∧
    (∀ (hOld : f uFirstMinus = f vFirstMinus) (hNew : f₂ uFirstMinus = f₂ vFirstMinus),
      nativeChartPlaneCoefficient firstChart f₂ f₂ uFirstMinus vFirstMinus hNew =
        nativeChartPlaneCoefficient firstChart f f uFirstMinus vFirstMinus hOld) := by
  classical
  intro f₂ uFirstPlus uFirstMinus vFirstPlus vFirstMinus qFirstPlus qFirstMinus firstChart
  have outside_of_initial_protected (x : ℂ) (hx : f x ∈ Q₂) : x ∉ Pmove₂ := by
    intro hP
    have hm : f x ∈ (Hcap₂ 0) '' Pmove₂ := ⟨x,hP,congrFun hZero x⟩
    exact disjoint_left.mp (hProtected 0) hm hx
  have hDisjoint : Disjoint Pmove₂ Pmove := by
    refine disjoint_left.mpr ?_
    intro x hx₂ hx
    exact outside_of_initial_protected x (hOldImage ⟨x,hx,rfl⟩) hx₂
  have hRead (t : ℝ) (x : ℂ) (q : X) (hq : q ∈ Q₂) : Hcap₂ t x = q ↔ f x = q := by
    constructor
    · intro h
      have hx : x ∉ Pmove₂ := by
        intro hm
        exact disjoint_left.mp (hProtected t) ⟨x,hm,h⟩ hq
      exact (hFixed t hx).symm.trans h
    · intro h
      have hx : f x ∈ Q₂ := by rwa [h]
      exact (hFixed t (outside_of_initial_protected x hx)).trans h
  have hGerm (t : ℝ) (x : ℂ) (hx : f x ∈ Q₂) : Hcap₂ t =ᶠ[𝓝 x] f := by
    have hout : x ∈ Pmove₂ᶜ := outside_of_initial_protected x hx
    filter_upwards [hSecondCompact.isClosed.isOpen_compl.mem_nhds hout] with z hz
    exact hFixed t hz
  have hPoints {q : X} {u v : ℂ} (hFibre : K ∩ f ⁻¹' {q} = {u,v}) : f u = q ∧ f v = q := by
    have hu : u ∈ K ∩ f ⁻¹' {q} := by rw [hFibre]; simp
    have hv : v ∈ K ∩ f ⁻¹' {q} := by rw [hFibre]; simp
    exact ⟨mem_singleton_iff.mp hu.2,mem_singleton_iff.mp hv.2⟩
  have hPlus : f uFirstPlus = qFirstPlus ∧ f vFirstPlus = qFirstPlus := hPoints hPlusFibre
  have hMinus : f uFirstMinus = qFirstMinus ∧ f vFirstMinus = qFirstMinus := hPoints hMinusFibre
  have hArgPlus : (rCap : ℂ) ∈ closedBall (0 : ℂ) (4*rCap) := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrCap]
    linarith
  have hArgMinus : ((-rCap : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (4*rCap) := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hrCap]
    linarith
  have hInPlus : uFirstPlus ∈ Pmove := by
    rw [hOldSupport]
    exact ⟨rCap,hArgPlus,rfl⟩
  have hInMinus : uFirstMinus ∈ Pmove := by
    rw [hOldSupport]
    exact ⟨(-rCap : ℝ),hArgMinus,rfl⟩
  have hQPlus : qFirstPlus ∈ Q₂ := hOldImage ⟨uFirstPlus,hInPlus,hPlus.1⟩
  have hQMinus : qFirstMinus ∈ Q₂ := hOldImage ⟨uFirstMinus,hInMinus,hMinus.1⟩
  have hFibre (t : ℝ) (q : X) (hq : q ∈ Q₂) :
      K ∩ (Hcap₂ t) ⁻¹' {q} = K ∩ f ⁻¹' {q} := by
    ext x
    exact and_congr Iff.rfl (hRead t x q hq)
  have huPlus (t : ℝ) : (Hcap₂ t) =ᶠ[𝓝 uFirstPlus] f := hGerm t _ (by rwa [hPlus.1])
  have hvPlus (t : ℝ) : (Hcap₂ t) =ᶠ[𝓝 vFirstPlus] f := hGerm t _ (by rwa [hPlus.2])
  have huMinus (t : ℝ) : (Hcap₂ t) =ᶠ[𝓝 uFirstMinus] f := hGerm t _ (by rwa [hMinus.1])
  have hvMinus (t : ℝ) : (Hcap₂ t) =ᶠ[𝓝 vFirstMinus] f := hGerm t _ (by rwa [hMinus.2])
  refine ⟨hDisjoint,hQPlus,hQMinus,hRead,hGerm,?_,?_,?_,?_⟩
  · intro t
    exact ⟨(hFibre t _ hQPlus).trans hPlusFibre,(hFibre t _ hQMinus).trans hMinusFibre⟩
  · intro t x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact huPlus t
    · exact hvPlus t
    · exact huMinus t
    · exact hvMinus t
  · intro hOld hNew
    have hc : f uFirstPlus ∈ firstChart.source := by rw [hPlus.1]; exact hPlusTarget
    exact native_coefficient_eq_of_same_source_germs firstChart f f₂ _ _ hf hf₂
      (huPlus 1) (hvPlus 1) hc hOld hNew
  · intro hOld hNew
    have hc : f uFirstMinus ∈ firstChart.source := by rw [hMinus.1]; exact hMinusTarget
    exact native_coefficient_eq_of_same_source_germs firstChart f f₂ _ _ hf hf₂
      (huMinus 1) (hvMinus 1) hc hOld hNew

/-- Compose the already supplied exact ledgers and conditional native transfers. -/
theorem combine_second_finger_ledgers
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (g f f₂ : ℂ → X) (K : Set ℂ)
    (firstPairs newPairs : Set (ℂ × ℂ)) (firstImages newImages : Set X)
    (hPairs₁ : selfPairs f K = selfPairs g K ∪ firstPairs)
    (hPairs₂ : selfPairs f₂ K = selfPairs f K ∪ newPairs)
    (hImages₁ : doublePointImages f K = doublePointImages g K ∪ firstImages)
    (hImages₂ : doublePointImages f₂ K = doublePointImages f K ∪ newImages)
    (hPairDisj₂ : Disjoint newPairs (selfPairs f K))
    (hImageDisj₂ : Disjoint newImages (doublePointImages f K))
    (hTriples₁ : selfTriples f K = selfTriples g K)
    (hTriples₂ : selfTriples f₂ K = selfTriples f K)
    (hPairsFinite₁ : (selfPairs g K).Finite → (selfPairs f K).Finite)
    (hPairsFinite₂ : (selfPairs f K).Finite → (selfPairs f₂ K).Finite)
    (hImagesFinite₁ : (doublePointImages g K).Finite → (doublePointImages f K).Finite)
    (hImagesFinite₂ : (doublePointImages f K).Finite → (doublePointImages f₂ K).Finite)
    (hTrans₁ : NativeSelfTransverse g K → NativeSelfTransverse f K)
    (hTrans₂ : NativeSelfTransverse f K → NativeSelfTransverse f₂ K) :
    selfPairs f₂ K = selfPairs g K ∪ firstPairs ∪ newPairs ∧
    doublePointImages f₂ K = doublePointImages g K ∪ firstImages ∪ newImages ∧
    Disjoint newPairs firstPairs ∧ Disjoint newImages firstImages ∧
    selfTriples f₂ K = selfTriples g K ∧
    ((selfPairs g K).Finite → (selfPairs f₂ K).Finite) ∧
    ((doublePointImages g K).Finite → (doublePointImages f₂ K).Finite) ∧
    (selfTriples g K = ∅ → selfTriples f₂ K = ∅) ∧
    (NativeSelfTransverse g K → NativeSelfTransverse f₂ K) := by
  have hPairs : selfPairs f₂ K = selfPairs g K ∪ firstPairs ∪ newPairs := by rw [hPairs₂,hPairs₁]
  have hImages : doublePointImages f₂ K = doublePointImages g K ∪ firstImages ∪ newImages := by
    rw [hImages₂,hImages₁]
  have hPairsSub : firstPairs ⊆ selfPairs f K := by rw [hPairs₁]; exact subset_union_right
  have hImagesSub : firstImages ⊆ doublePointImages f K := by rw [hImages₁]; exact subset_union_right
  have hTriples := hTriples₂.trans hTriples₁
  exact ⟨hPairs,hImages,hPairDisj₂.mono_right hPairsSub,hImageDisj₂.mono_right hImagesSub,hTriples,
    fun h => hPairsFinite₂ (hPairsFinite₁ h),fun h => hImagesFinite₂ (hImagesFinite₁ h),
    fun h => hTriples.trans h,fun h => hTrans₂ (hTrans₁ h)⟩

end Poincare4D.ActualOriginalQtProtectedSecondCapFinger

#print axioms Poincare4D.ActualOriginalQtProtectedSecondCapFinger.second_finger_preserves_first_pairs
#print axioms Poincare4D.ActualOriginalQtProtectedSecondCapFinger.combine_second_finger_ledgers
