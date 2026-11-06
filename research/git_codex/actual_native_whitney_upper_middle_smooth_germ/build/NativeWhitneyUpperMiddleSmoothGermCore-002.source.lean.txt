import NativeWhitneyUpperMiddleSmoothGermTarget
import NativeWhitneyLowerMiddleSmoothGermCore
import NativeWhitneyLensSeamCoordinatesCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLowerMiddleSmoothGerm (nativeWhitneyProtectedLowerMiddleSmoothGermTarget_holds)
open ActualNativeWhitneyLensSeamCoordinates
  (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneySmoothBoundarySplice (signedSpliceSource signedSpliceNative originalSpliceMiddle)

theorem nativeWhitneyUpperMiddleSmoothGermTarget_holds : nativeWhitneyUpperMiddleSmoothGermTarget := by
  intro X _ _ _ _ β g R Δ ν Φ W U ρ l u σ hChart hν hβRead v t ht
  obtain ⟨hρ,_,hSource,_,_,hΔSmooth,_,_,hAxis⟩ := hChart
  have hBaseGerm : (fun s => β (signedSpliceSource true s)) =ᶠ[𝓝 t] (fun s => Φ (Δ s,0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hβRead s hs).trans (hAxis s hs).2.1.symm
  let velocity : ℝ → ℂ := fun s => σ • (Complex.I * ν s)
  have hVel₀ : ContDiffAt ℝ ∞ (fun s => Complex.I * ν s) t :=
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => Complex.I) t).mul hν.contDiffAt
  have hVel : ContDiffAt ℝ ∞ velocity t :=
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => σ) t).smul hVel₀
  have hΔ : ContDiffAt ℝ ∞ Δ t := hΔSmooth.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hZero : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℂ)) t := contDiffAt_const
  let first : ℝ → TangentBundle IPlane ℂ := fun s => ⟨Δ s,0⟩
  let second : ℝ → TangentBundle IPlane ℂ := fun s => ⟨0,velocity s⟩
  have hFirst : ContMDiffAt 𝓘(ℝ,ℝ) IPlane.tangent ∞ first t :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IPlane) (n := ∞)).contMDiffAt.comp t
      (hΔ.prodMk hZero).contMDiffAt
  have hSecond : ContMDiffAt 𝓘(ℝ,ℝ) IPlane.tangent ∞ second t :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IPlane) (n := ∞)).contMDiffAt.comp t
      (hZero.prodMk hVel).contMDiffAt
  let inp : ℝ → TangentBundle TubeModel (ℂ × ℂ) := fun s => ⟨(Δ s,0),(0,velocity s)⟩
  have hInput : ContMDiffAt 𝓘(ℝ,ℝ) TubeModel.tangent ∞ inp t :=
    (contMDiff_equivTangentBundleProd_symm (I := IPlane) (I' := IPlane) (n := ∞)).contMDiffAt.comp t
      (hFirst.prodMk hSecond)
  have hMem : (inp t).proj ∈ Φ.source := by
    rw [hSource]
    exact ⟨(hAxis t ht).1,mem_ball_self hρ⟩
  have hΦ := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hMem)
  have hTangent := (hΦ.contMDiffAt_tangentMap (X := inp t) (m := ∞) (by simp)).comp t hInput
  refine ⟨hBaseGerm, hTangent.congr_of_eventuallyEq ?_⟩
  filter_upwards [hBaseGerm] with s hs
  have hDirection : ((0,velocity s) : ℂ × ℂ) = σ • ((0,Complex.I * ν s) : ℂ × ℂ) := by
    change (0,velocity s) = (σ • (0 : ℂ),σ • (Complex.I * ν s))
    simp only [smul_zero,velocity]
  change (⟨β (signedSpliceSource true s),v s⟩ : TangentBundle JFour X) =
    ⟨Φ (Δ s,0),mfderiv TubeModel JFour Φ (Δ s,0) (0,velocity s)⟩
  let L := mfderiv TubeModel JFour Φ (Δ s,0)
  have hLinear : L (0,velocity s) = v s :=
    (congrArg L hDirection).trans (L.map_smul σ (0,Complex.I * ν s))
  rw [hs]
  exact congrArg (fun w : TangentSpace JFour (Φ (Δ s,0)) =>
    (⟨Φ (Δ s,0),w⟩ : TangentBundle JFour X)) hLinear.symm

theorem nativeWhitneyProtectedUpperMiddleSmoothGermTarget_holds :
    nativeWhitneyProtectedUpperMiddleSmoothGermTarget := by
  intro X ι _ _ _ _ S g R E i j D a
  have hRead (t : ℝ) (ht : t ∈ Ioo D.l D.u) :
      D.β (signedSpliceSource true t) = g (D.Δ t) := by
    have h := (D.boundaryRead t (Ioo_subset_Icc_self (D.middleTime ht))).2
    change D.β (planeCoordinates.symm (seamEdgeChart true (t,0))) = _
    rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 true).2.2 t]
    simpa only [eq_self_iff_true,ite_true] using h
  have hUpper := nativeWhitneyUpperMiddleSmoothGermTarget_holds X D.β g R D.Δ D.νD D.ΦD
    D.WD D.UD D.ρD D.l D.u D.ε D.upperChart D.upperJet.normal_smooth hRead
  have hSub : Icc a (1-a) ⊆ Ioo D.l D.u :=
    (nativeWhitneyProtectedLowerMiddleSmoothGermTarget_holds X ι S g R E i j D).1
  have hLiteral : originalSpliceMiddle D true = fun t =>
      D.ε • mfderiv TubeModel JFour D.ΦD (D.Δ t,0) (0,Complex.I * D.νD t) := by
    funext t
    rfl
  have hSmooth (t : ℝ) (ht : t ∈ Ioo D.l D.u) :
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
        (signedSpliceNative D.β true (originalSpliceMiddle D true)) t := by
    rw [hLiteral]
    exact (hUpper t ht).2
  exact ⟨hSub,hSmooth,fun t ht => hSmooth t (hSub ht)⟩

end Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm
#print axioms Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm.nativeWhitneyUpperMiddleSmoothGermTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyUpperMiddleSmoothGerm.nativeWhitneyProtectedUpperMiddleSmoothGermTarget_holds
