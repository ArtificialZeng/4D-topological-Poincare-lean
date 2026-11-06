import NativeWhitneyEdgeNormalColumnsLiteral
import NativeWhitneyMiddleQuotientLineCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyEdgeNormalColumns
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyMiddleQuotientLine (nativeWhitneyMiddleQuotientLineTarget_holds)

theorem nativeWhitneyEdgeNormalColumnsTarget_holds :
    nativeWhitneyEdgeNormalColumnsTarget := by
  intro X _ _ _ _ Φ W U sheet ρ l u d γ A F ν s t a b r hr hOuter hMiddle hChart hF hTarget
    hSheetRank hν hRead k hk D N L v
  obtain ⟨hρ,_,hSource,_,_,_,_,_,hData⟩ := hChart
  obtain ⟨hγW,hΦA,_,hdA,hOverlap⟩ := hData k (hMiddle hk)
  have hBand : IsOpen (edgeBand s t r) := isOpen_Ioo.prod isOpen_Ioo
  have hp : (k,0) ∈ edgeBand s t r := ⟨hOuter hk,neg_lt_zero.mpr hr,hr⟩
  have hpCentral : (k,0) ∈ edgeBand a b r := ⟨hk,neg_lt_zero.mpr hr,hr⟩
  have hFAt : ContMDiffAt planeModel JFour ∞ F (k,0) :=
    hF.smooth.contMDiffAt (hBand.mem_nhds hp)
  have hΦAt : ContMDiffAt JFour TubeModel ∞ Φ.symm (F (k,0)) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hTarget _ hpCentral))
  let read : Plane → ℂ × ℂ := Φ.symm ∘ F
  have hReadM : ContMDiffAt planeModel TubeModel ∞ read (k,0) := hΦAt.comp (k,0) hFAt
  have hReadR : ContDiffAt ℝ ∞ read (k,0) := by
    have h₁ : ContMDiffAt planeModel IPlane ∞ (Prod.fst ∘ read) (k,0) := hReadM.fst
    have h₂ : ContMDiffAt planeModel IPlane ∞ (Prod.snd ∘ read) (k,0) := hReadM.snd
    exact h₁.contDiffAt.prodMk h₂.contDiffAt
  have hProjection (w : Plane) :
      (mfderiv planeModel TubeModel read (k,0) w).2 = (fderiv ℝ read (k,0) w).2 := by
    have hM := mfderiv_comp_apply (k,0) (mdifferentiableAt_snd (I:=IPlane) (I':=IPlane))
      (hReadM.mdifferentiableAt (by simp)) w
    have hSnd : mfderiv TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) (read (k,0)) =
        ContinuousLinearMap.snd ℝ ℂ ℂ := mfderiv_snd
    have hMF : mfderiv planeModel IPlane (Prod.snd ∘ read) (k,0) =
        fderiv ℝ (Prod.snd ∘ read) (k,0) := mfderiv_eq_fderiv
    rw [hMF,hSnd] at hM
    have hR := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp (k,0)
      (hReadR.differentiableAt (by simp)).hasFDerivAt
    exact hM.symm.trans (DFunLike.congr_fun hR.fderiv w)
  have hColumn (w : Plane) : N (D w) = (fderiv ℝ read (k,0) w).2 := by
    have h := mfderiv_comp_apply (k,0)
      (hΦAt.mdifferentiableAt (by simp)) (hFAt.mdifferentiableAt (by simp)) w
    change mfderiv planeModel TubeModel read (k,0) w =
      mfderiv JFour TubeModel Φ.symm (F (k,0)) (D w) at h
    exact (congrArg Prod.snd h.symm).trans (hProjection w)
  have hAxisDer : HasDerivAt (fun x : ℝ => (x,(0 : ℝ))) ((1,0) : Plane) k :=
    (hasDerivAt_id k).prodMk (hasDerivAt_const k (0 : ℝ))
  have hReadAxis : HasDerivAt (fun x : ℝ => read (x,0))
      (fderiv ℝ read (k,0) (1,0)) k :=
    (hReadR.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt k hAxisDer
  have hNormalAxis : HasDerivAt (fun x : ℝ => (read (x,0)).2)
      (fderiv ℝ read (k,0) (1,0)).2 k :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt k hReadAxis
  have hGerm : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 k] (fun x : ℝ => (read (x,0)).2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hk] with x hx
    exact (congrArg Prod.snd (hRead x hx).1).symm
  have hLong : N (D (1,0)) = 0 :=
    (hColumn (1,0)).trans
      ((hNormalAxis.congr_of_eventuallyEq hGerm).unique (hasDerivAt_const k (0 : ℂ)))
  have hIn : N (D (0,1)) = ν k := (hColumn (0,1)).trans (hRead k hk).2
  have hFD : F (k,0) = d (γ k) := (hF.axis k (hOuter hk)).trans hdA.symm
  have hLongAt : (mfderiv JFour TubeModel Φ.symm (d (γ k)) (D (1,0))).2 = 0 := by
    rw [←hFD]
    exact hLong
  have hInAt : (mfderiv JFour TubeModel Φ.symm (d (γ k)) (D (0,1))).2 = ν k := by
    rw [←hFD]
    exact hIn
  have hSrc : (γ k,0) ∈ Φ.source := by
    rw [hSource]
    exact ⟨hγW,mem_ball_self hρ⟩
  obtain ⟨hLine,hRank,hLift,hNonzero⟩ :=
    nativeWhitneyMiddleQuotientLineTarget_holds X sheet d W (γ k) Φ F k (ν k)
      hOverlap hSrc hFD (hΦA.trans hdA.symm) hFAt (hSheetRank k hk)
      (hF.regular _ hp).1 hLongAt hInAt (hν k hk)
  refine ⟨hLong,hIn,hLine,hRank,?_,hNonzero⟩
  change (mfderiv JFour TubeModel Φ.symm (F (k,0)) v).2 = Complex.I * ν k
  rw [hFD]
  exact hLift

end Poincare4D.ActualNativeWhitneyEdgeNormalColumns
#print axioms Poincare4D.ActualNativeWhitneyEdgeNormalColumns.nativeWhitneyEdgeNormalColumnsTarget_holds
