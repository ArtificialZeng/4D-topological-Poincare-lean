import NativePipingStripDifferentialInputsCore
import NativePipingMatchedPhysicalStripCore
import NativePipingEndpointSourceChartsCore
import NativePipingSimultaneousWindowsCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (tangentTransport)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)
open ActualNativePipingStripDifferentialInputs (nativePipingStripDifferentialInputsTarget_holds)
open ActualNativePipingMatchedPhysicalStrip (nativePipingMatchedPhysicalStripTarget_holds)
open ActualNativePipingEndpointSourceCharts (nativePipingEndpointSourceChartsTarget_holds)
open ActualNativePipingSimultaneousWindows (nativePipingSimultaneousWindowsTarget_holds)

/-- Match the current cap and normalized lens on the same ambient axis, then isolate their entire source images. -/
theorem matched_window_of_current_endpoint_reads
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β f : ℂ → X) (γ : ℝ → ℂ) (R : ℝ) (p y₀ y₁ : ℂ) (W : Set X)
    (Aw : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
    (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (V : Set ℂ)
    (dLens : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1})
    (Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (f₁ : ℂ → X) (U₀ U₁ : Set ℂ)
    (hβSmooth : ContMDiff IPlane JFour ∞ β) (hfSmooth : ContMDiff IPlane JFour ∞ f)
    (hβRank : ∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z))
    (hfRank : Injective (mfderiv IPlane JFour f y₀))
    (hγ₀ : γ 0 = p) (hStart : β (γ 0) = f y₀)
    (hCurrentCompl : ∀ h : f y₀ = β p,
      IsCompl (mfderiv IPlane JFour β p).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y₀)).range))
    (hAwTarget : Aw.target ⊆ W)
    (hAwAxis : ∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Aw.source ∧ Aw (axis t) = β (γ t))
    (hσSmooth : ContDiff ℝ ∞ (σ : ℂ → ℂ))
    (hV : IsOpen V) (hVσ : V ⊆ σ.source) (hAxisV : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V)
    (hσγ : ∀ t : ℝ, σ (t : ℂ) = γ t)
    (hSide : ∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1)
    (hDSource : dLens.source = Subtype.val ⁻¹' (σ '' V)) (hDTarget : dLens.target = Subtype.val ⁻¹' V)
    (hDForward : ∀ x ∈ dLens.source, (dLens x).val = σ.symm x.val ∧ σ (dLens x).val = x.val)
    (hFibre : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ complexLens, β z = β (γ t) → z = γ t)
    (hΨ₀ : (0 : ℂ) ∈ Ψ.source) (hΨy : Ψ 0 = y₁)
    (hf₁Smooth : ContMDiffOn IPlane JFour ∞ f₁ Ψ.source)
    (hf₁Read : ∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x)
    (hf₁Edge : ∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = (β ∘ σ) (1 + (u : ℂ)*Complex.I))
    (hf₁Trans : mfderiv IPlane JFour f₁ 0 Complex.I ∉ (mfderiv IPlane JFour (β ∘ σ) 1).toLinearMap.range)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hyU : y₀ ∈ U₀) (hΔU : y₁ ∈ U₁)
    (hU₀Ball : U₀ ⊆ ball (0 : ℂ) R) (hU₁Ball : U₁ ⊆ ball (0 : ℂ) R) (hUD : Disjoint U₀ U₁)
    (hFront : Disjoint U₀ (f ⁻¹' (β '' frontier complexLens)))
    (hIso : ∀ z ∈ interior complexLens, ∀ x ∈ U₀ ∩ closedBall (0 : ℂ) R, β z = f x → z = p ∧ x = y₀)
    (hStartFibre : closedBall (0 : ℂ) R ∩ f ⁻¹' {β (γ 0)} = {y₀})
    (hExitFibre : closedBall (0 : ℂ) R ∩ f ⁻¹' {β (γ 1)} = {y₁})
    (hCapIff : ∀ t ∈ Icc (0 : ℝ) 1, β (γ t) ∈ f '' closedBall (0 : ℂ) R ↔ t = 0 ∨ t = 1) :
    let K := closedBall (0 : ℂ) R
    let Γ := β ∘ γ
    let βs := β ∘ σ
    let f₀ := fun z : ℂ => f (y₀ + z)
    ∃ (L : ℂ ≃L[ℝ] ℂ) (M : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞) (δM : ℝ),
      0 < δM ∧ M.target ⊆ Aw.target ∧
      ((fun z : ℂ => M (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ M.source ∧ M (axis t) = Γ t ∧
        Γ t ∈ M.target ∧ M.symm (Γ t) = axis t) ∧
      cthickening δM (axis '' Icc (0 : ℝ) 1) ⊆ M.source ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : ℂ,
        max |u| ‖w‖ ≤ δM → ((⟨t,u⟩ : ℂ),w) ∈ M.source) ∧
      (∀ᶠ w : ℂ in 𝓝 0, startAxis w ∈ M.source ∧ M (startAxis w) = f₀ (L w)) ∧
      (∀ᶠ z : ℂ in 𝓝 0, exitAxis z ∈ M.source ∧ M (exitAxis z) = f₁ z) ∧
      ∃ (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
        (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
        Ewin.source ⊆ M.source ∧ Ewin.target ⊆ M.target ∧ Ewin.target ⊆ W ∧
        (Ewin : (ℂ × ℂ) → X) = M ∧ (Ewin.symm : X → (ℂ × ℂ)) = M.symm ∧
        (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y₀ ∧ b.symm 0 = y₁ ∧
        a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
        Disjoint a.source (f ⁻¹' (β '' frontier complexLens)) ∧
        (∀ x ∈ a.source, a x = L.symm (x - y₀)) ∧
        (∀ z : ℂ, a.symm z = y₀ + L z) ∧
        (∀ x ∈ b.source, b x = Ψ.symm x) ∧ (∀ z : ℂ, b.symm z = Ψ z) ∧
        (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K, β z = f x → z = p ∧ x = y₀) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = Γ t ∧
          Γ t ∈ Ewin.target ∧ Ewin.symm (Γ t) = axis t) ∧
        K ∩ f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
        (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ f x = Ewin (startAxis (a x))) ∧
        (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ f x = Ewin (exitAxis (b x))) ∧
        ((fun z : ℂ => Ewin (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
        ∀ z ∈ complexLens, β z ∈ Ewin.target →
          z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
            (v,0) ∈ Ewin.source ∧ β z = Ewin (v,0) := by
  intro K Γ βs f₀
  have hσ₀ : σ 0 = p := by simpa only [Complex.ofReal_zero,hγ₀] using hσγ 0
  have hσAxisSource : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ σ.source := hAxisV.trans hVσ
  have hσAxisLens : ∀ t ∈ Icc (0 : ℝ) 1, σ (t : ℂ) ∈ complexLens := by
    intro t ht
    exact (hSide (t : ℂ) (hAxisV ⟨t,ht,rfl⟩)).2 (by simpa using ht.2)
  have hStartEq : f y₀ = β p := by simpa only [hγ₀] using hStart.symm
  obtain ⟨hβsSmooth,hf₀Smooth,hβsRank,hf₀At,hf₀Rank,hStartDisjoint⟩ :=
    nativePipingStripDifferentialInputsTarget_holds X β f σ p y₀ hβSmooth hfSmooth
      hσSmooth hσAxisSource hσAxisLens hβRank hσ₀ hStartEq hfRank (hCurrentCompl hStartEq)
  have hAAxis : ∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Aw.source ∧ Aw (axis t) = βs (t : ℂ) := by
    intro t ht
    simpa only [βs,Function.comp_apply,hσγ] using hAwAxis t ht
  obtain ⟨L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit⟩ :=
    nativePipingMatchedPhysicalStripTarget_holds
      X Aw βs f₀ f₁ univ univ Ψ.source isOpen_univ isOpen_univ Ψ.open_source
      hβsSmooth.contMDiffOn hf₀Smooth.contMDiffOn hf₁Smooth (subset_univ _) (mem_univ _) hΨ₀
      hAAxis hβsRank hf₀At hf₀Rank hStartDisjoint hf₁Trans hf₁Edge
  have hMRead (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : M (axis t) = β (γ t) := by
    simpa only [βs,Function.comp_apply,hσγ] using (hMAxis t ht).2.1
  refine ⟨L,M,δM,hδM,hMT,hMStrip,?_,hMThick,hMBox,hMStart,hMExit,?_⟩
  · intro t ht
    simpa only [Γ,βs,Function.comp_apply,hσγ] using hMAxis t ht
  obtain ⟨a₀,b₀,ha₀Zero,hb₀Zero,ha₀U,hb₀U,_ha₀b₀,hb₀Ψ,ha₀Fun,ha₀Inv,hb₀Fun,hb₀Inv,
    ha₀Center,hb₀Center,ha₀Read,_hb₀Read⟩ :=
    nativePipingEndpointSourceChartsTarget_holds
      y₀ L Ψ hΨ₀ U₀ U₁ hU₀ hU₁ hyU (by simpa only [hΨy] using hΔU) hUD
  have hStartFormula : ∀ x ∈ a₀.source, f x = (f₀ ∘ L) (a₀ x) := by
    intro x hx
    exact congrArg f (ha₀Read x hx).symm
  have hExitFormula : ∀ x ∈ b₀.source, f x = f₁ (b₀ x) := by
    intro x hx
    simpa only [hb₀Fun] using (hf₁Read x (hb₀Ψ hx)).symm
  have hMStartFiber : ∀ x ∈ K, f x = M (axis 0) → x = a₀.symm 0 := by
    intro x hx he
    have hmem : x ∈ closedBall (0 : ℂ) R ∩ f ⁻¹' {β (γ 0)} :=
      ⟨hx,mem_singleton_iff.mpr (he.trans (hMRead 0 ⟨le_rfl,zero_le_one⟩))⟩
    rw [hStartFibre] at hmem
    exact (mem_singleton_iff.mp hmem).trans ha₀Center.symm
  have hMEndFiber : ∀ x ∈ K, f x = M (axis 1) → x = b₀.symm 0 := by
    intro x hx he
    have hmem : x ∈ closedBall (0 : ℂ) R ∩ f ⁻¹' {β (γ 1)} :=
      ⟨hx,mem_singleton_iff.mpr (he.trans (hMRead 1 ⟨zero_le_one,le_rfl⟩))⟩
    rw [hExitFibre] at hmem
    exact (mem_singleton_iff.mp hmem).trans (hb₀Center.trans hΨy).symm
  have hMInterior : ∀ t ∈ Ioo (0 : ℝ) 1, M (axis t) ∉ f '' K := by
    intro t ht he
    rw [hMRead t ⟨ht.1.le,ht.2.le⟩] at he
    rcases (hCapIff t ⟨ht.1.le,ht.2.le⟩).1 he with h0 | h1
    · exact (ne_of_gt ht.1) h0
    · exact (ne_of_lt ht.2) h1
  obtain ⟨a,b,Ewin,hES,hET,haFun,hbFun,haInv,hbInv,hEF,hEI,
    haZero,hbZero,haAS,hbBS,haBall,hbBall,hab,hAxis,hCover,haStart,hbExit,hEStrip,hLens⟩ :=
    nativePipingSimultaneousWindowsTarget_holds
      X β hβSmooth γ σ V dLens hV hVσ hAxisV hσγ hDSource hDTarget hDForward
      (fun z hz t ht => hFibre t ht z hz) M (fun t ht => (hMAxis t ht).1) hMStrip
      R f hfSmooth a₀ b₀ ha₀Zero hb₀Zero (ha₀U.trans hU₀Ball) (hb₀U.trans hU₁Ball)
      (hUD.mono ha₀U hb₀U) (f₀ ∘ L) f₁ hStartFormula hExitFormula
      (hMStart.mono fun _ h => h.2) (hMExit.mono fun _ h => h.2)
      hMStartFiber hMEndFiber hMInterior
  have haCenter : a.symm 0 = y₀ := (congrFun haInv 0).trans ha₀Center
  have hbCenter : b.symm 0 = y₁ := (congrFun hbInv 0).trans (hb₀Center.trans hΨy)
  have haFront : Disjoint a.source (f ⁻¹' (β '' frontier complexLens)) :=
    hFront.mono_left (haAS.trans ha₀U)
  refine ⟨a,b,Ewin,hES,hET,hET.trans (hMT.trans hAwTarget),hEF,hEI,haZero,hbZero,haCenter,hbCenter,
    haBall,hbBall,hab,haFront,?_,?_,?_,?_,?_,?_,hCover,haStart,hbExit,hEStrip,hLens⟩
  · intro x hx
    exact (congrFun haFun x).trans (ha₀Fun x)
  · intro z
    exact (congrFun haInv z).trans (ha₀Inv z)
  · intro x hx
    exact (congrFun hbFun x).trans (hb₀Fun x)
  · intro z
    exact (congrFun hbInv z).trans (hb₀Inv z)
  · intro z hz x hx he
    exact hIso z hz x ⟨ha₀U (haAS hx.1),hx.2⟩ he
  · intro t ht
    obtain ⟨hs,he,hi⟩ := hAxis t ht
    refine ⟨hs,he,?_,hi⟩
    change β (γ t) ∈ Ewin.target
    rw [← he]
    exact Ewin.map_source hs

end Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow.matched_window_of_current_endpoint_reads
