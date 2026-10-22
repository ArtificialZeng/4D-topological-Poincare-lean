import SmoothNativeTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable (Ω : Opens ℂ)
local instance : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω

/-- The actual lift to the native tangent bundle is smooth. The pullback chart
has exactly the same native fibre coordinates, so no global E4 identification is used. -/
theorem nativeLift_contMDiff (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) :
    letI := nativeFiberBundle Ω d hd
    letI := nativeVectorBundle Ω d hd
    letI := nativeSmoothVectorBundle Ω d hd
    ContMDiff (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) JFour.tangent ∞
      (Pullback.lift (fun z : (Ω : Set ℂ) => d z) :
        NativePullback d (Ω : Set ℂ) → TangentBundle JFour X) := by
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  intro p
  have hident := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ id p))
  apply Bundle.contMDiffAt_totalSpace.mpr
  constructor
  · exact ((hd.comp contMDiff_subtype_val).contMDiffAt).comp p hident.1
  · exact hident.2

/-- The genuine native quotient is smooth in the actual derivative coordinates. -/
theorem nativeQuotient_contMDiff (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (C : ∀ z : Ω, ImmersionChart d z) : nativeQuotientSmoothProperty Ω d hd C := by
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  letI := normalFiberBundle hd (Ω : Set ℂ) C
  letI := normalVectorBundle hd (Ω : Set ℂ) C
  letI := quotient_contMDiffVectorBundle hd Ω C
  intro p
  let A := C p.proj
  have hp : ContMDiff (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) IPlane ∞
      (π (EuclideanSpace ℝ (Fin 4))
        (Bundle.Pullback (fun z : (Ω : Set ℂ) => d z) (TangentSpace JFour))) :=
    Bundle.contMDiff_proj _
  have hc := A.chart.contMDiffOn.contMDiffAt
    (A.chart.open_source.mem_nhds A.center_mem)
  have hmap : ContMDiffAt (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ICoord.tangent ∞
      (fun t : NativePullback d (Ω : Set ℂ) => tangentMap JFour ICoord A.chart
        (Pullback.lift (fun z : (Ω : Set ℂ) => d z) t)) p :=
    (hc.contMDiffAt_tangentMap (by simp)).comp_of_eq
      (nativeLift_contMDiff Ω d hd).contMDiffAt rfl
  have hv : ContMDiffAt (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ICoord ∞
      (fun t : NativePullback d (Ω : Set ℂ) =>
        mfderiv JFour ICoord A.chart (d t.proj) t.2) p :=
    (contMDiff_snd_tangentBundle_modelSpace Ambient ICoord).contMDiffAt.comp_of_eq hmap rfl
  have hn : ContMDiffAt (IPlane.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) IPlane ∞
      (fun t : NativePullback d (Ω : Set ℂ) =>
        (mfderiv JFour ICoord A.chart (d t.proj) t.2).2) p :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiff.contMDiffAt.comp_of_eq hv rfl
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hp.contMDiffAt,?_⟩
  apply hn.congr_of_eventuallyEq
  have hcenter : p.proj ∈ normalPatch A (Ω : Set ℂ) := by
    change (p.proj : ℂ)-(p.proj : ℂ) ∈ ball 0 A.radius
    simpa using A.radius_pos
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds
    ((normalPatch_open A (Ω : Set ℂ)).mem_nhds hcenter)] with t ht
  change (if h : (t.proj : ℂ)-(p.proj : ℂ) ∈ ball 0 A.radius then
    patchCoordinates hd A t.proj h (Submodule.Quotient.mk (show TangentSpace JFour (d t.proj) from t.2)) else 0)=
      (mfderiv JFour ICoord A.chart (d t.proj) t.2).2
  have ht' : (t.proj : ℂ)-(p.proj : ℂ) ∈ ball 0 A.radius := ht
  rw [dite_eq_left ht']
  rfl

/-- CP3 expanded raw same-map producer: the regular room, bundle and atlas are outputs. -/
theorem actualSmoothNativeQuotientTarget_holds : actualSmoothNativeQuotientTarget := by
  intro X _ _ _ _ d hd S hS himm hint
  obtain ⟨B⟩ := actualSmoothNormalQuotientTarget_holds X d hd S hS himm hint
  exact ⟨B,nativeQuotient_contMDiff B.room.omega d hd B.charts⟩

end Poincare4D.ActualSmoothNormalQuotientBundle
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.nativeLift_contMDiff
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.nativeQuotient_contMDiff
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.actualSmoothNativeQuotientTarget_holds
