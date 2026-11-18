import H3UpperCornerColumn

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar
open Poincare4D.ActualNativeWhitneySmoothInwardGerm
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime)
open Poincare4D.H3.OriginalCorner (IFour Four)

namespace Poincare4D.H3.OriginalNativeLens

/-- The selected upper inward derivative is the literal original corner's
first real axis minus its second, projected into the actual upper tube. -/
theorem original_upper_strip_normal {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {old : PartialDiffeomorph IFour JFour Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (hSource : polydisk N.data.radius ⊆ old.source)
    {s : ℝ} (hs : s ∈ ball (0 : ℝ) N.data.radius)
    (hTarget : old (0,(s : ℂ)) ∈ Φ.target) :
    let P := originalPairCornerMap S g Γ Δ rev N.data.chart
    P (0,s) = old (0,(s : ℂ)) ∧
    nativeStripInwardField Φ P true s =
      (mfderiv JFour TubeModel Φ.symm (old (0,(s : ℂ)))
        (mfderiv IFour JFour old (0,(s : ℂ)) (1,-1))).2 := by
  let L : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  let J : Plane →L[ℝ] Four :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  let P := originalPairCornerMap S g Γ Δ rev N.data.chart
  let z : Four := (0,(s : ℂ))
  let p : Plane := (s,0)
  have h₀ : J (L p) = z := by ext <;> simp [J,L,p,z]
  have h₁ : J (L (0,1)) = (1,-1) := by ext <;> norm_num [J,L]
  have hMem : (0,s) ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius :=
    ⟨mem_ball_self N.data.radius_pos,hs⟩
  have hz : z ∈ old.source := hSource (real_square_to_polydisk hMem)
  have hv : P (0,s) = old z := N.map_eq hMem
  have hA : (fun q : Plane => P (nativeStripCoords true q)) =ᶠ[𝓝 p] old ∘ (J.comp L) := by
    have hL : Continuous L := L.continuous
    have hLP : L p = (0,s) := by ext <;> simp [L,p]
    filter_upwards [hL.continuousAt.eventually_mem
       ((isOpen_ball.prod isOpen_ball).mem_nhds (hLP.symm ▸ hMem))] with q hq
    exact N.map_eq hq
  have hB := hA.fun_comp Φ.symm
  let F := old ∘ (J.comp L)
  have hJL : HasMFDerivAt planeModel IFour (J.comp L) p (J.comp L) :=
    (J.comp L).hasFDerivAt.hasMFDerivAt
  have hOld := old.mdifferentiableAt (by simp) hz
  have hΦ := Φ.symm.mdifferentiableAt (by simp) hTarget
  have hF : MDifferentiableAt planeModel JFour F p :=
    hOld.comp_of_eq p hJL.mdifferentiableAt h₀
  have hR : MDifferentiableAt planeModel TubeModel (Φ.symm ∘ F) p :=
    hΦ.comp_of_eq p hF (congrArg old h₀)
  have hInner := mfderiv_comp_apply_of_eq p hOld hJL.mdifferentiableAt h₀ (0,1)
  have hOuter := mfderiv_comp_apply_of_eq p hΦ hF (congrArg old h₀) (0,1)
  have hSnd := mfderiv_comp_apply p (mdifferentiableAt_snd (I:=IPlane) (I':=IPlane)) hR (0,1)
  change mfderiv planeModel IPlane (fun q => (Φ.symm (F q)).2) p (0,1) =
     mfderiv TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) ((Φ.symm ∘ F) p)
       (mfderiv planeModel TubeModel (Φ.symm ∘ F) p (0,1)) at hSnd
  change mfderiv planeModel TubeModel (Φ.symm ∘ F) p (0,1) = _ at hOuter
  change mfderiv planeModel JFour F p (0,1) = _ at hInner
  have hSndEq : nativeStripNormalRead Φ P true =ᶠ[𝓝 p] fun q => (Φ.symm (F q)).2 :=
    hB.fun_comp Prod.snd
  rw [mfderiv_eq_fderiv,mfderiv_snd,hOuter,hInner,hJL.mfderiv] at hSnd
  change _ = (mfderiv JFour TubeModel Φ.symm (old z)
    (mfderiv IFour JFour old z (J (L (0,1))))).2 at hSnd
  rw [h₁] at hSnd
  exact ⟨hv,(DFunLike.congr_fun hSndEq.fderiv_eq (0,1)).trans hSnd⟩

end Poincare4D.H3.OriginalNativeLens
