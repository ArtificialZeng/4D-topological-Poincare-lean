import FrameThickeningHorizontal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Only irrelevant exterior values are extended by zero. -/
def nativeColumn (d : ℂ → X) (Ω : Set ℂ) (F : ℂ × ℂ → X)
    (hF0 : ∀ z ∈ Ω, F (z,0) = d z) (i : Fin 2) (z : ℂ) : TangentSpace JFour (d z) :=
  if hz : z ∈ Ω then tangentTransport (hF0 z hz)
    (mfderiv (IPlane.prod IPlane) JFour F (z,0) (0,Complex.basisOneI i)) else 0

@[simp] theorem nativeColumn_of_mem (d : ℂ → X) (Ω : Set ℂ) (F : ℂ × ℂ → X)
    (hF0 : ∀ z ∈ Ω, F (z,0) = d z) (i : Fin 2) (z : ℂ) (hz : z ∈ Ω) :
    nativeColumn d Ω F hF0 i z = tangentTransport (hF0 z hz)
      (mfderiv (IPlane.prod IPlane) JFour F (z,0) (0,Complex.basisOneI i)) := by
  simp only [nativeColumn,dite_eq_left hz]

/-- F3: smoothness is in the actual total tangent bundle, on Ω alone. -/
theorem nativeColumn_smooth (d : ℂ → X) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (ρ : ℝ) (hρ : 0 < ρ) (F : ℂ × ℂ → X)
    (hFd : ContMDiffOn (IPlane.prod IPlane) JFour ∞ F (Ω ×ˢ ball (0 : ℂ) ρ))
    (hF0 : ∀ z ∈ Ω, F (z,0) = d z) (i : Fin 2) :
    ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,nativeColumn d Ω F hF0 i z⟩ : TangentBundle JFour X)) Ω := by
  let σ : ℂ → TangentBundle (IPlane.prod IPlane) (ℂ × ℂ) :=
    fun z => ⟨(z,0),(0,Complex.basisOneI i)⟩
  have hσ : ContMDiff IPlane (IPlane.prod IPlane).tangent ∞ σ := by
    intro y
    apply contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_id.prodMk contMDiffAt_const,?_⟩
    simpa [σ,TangentBundle.trivializationAt_apply,mfld_simps] using
      (contMDiffAt_const : ContMDiffAt IPlane 𝓘(ℝ,ℂ × ℂ) ∞
        (fun _ : ℂ => ((0 : ℂ),Complex.basisOneI i)) y)
  intro z hz
  have hp : (z,(0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ := ⟨hz,mem_ball_self hρ⟩
  have hf := hFd.contMDiffAt ((hΩ.prod isOpen_ball).mem_nhds hp)
  have hs : ContMDiffAt IPlane JFour.tangent ∞
      (fun y => tangentMap (IPlane.prod IPlane) JFour F (σ y)) z :=
    (hf.contMDiffAt_tangentMap (X := σ z) (by simp)).comp z (hσ z)
  apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  apply Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz)
  intro y hy
  change (⟨d y,nativeColumn d Ω F hF0 i y⟩ : TangentBundle JFour X) = _
  rw [nativeColumn_of_mem d Ω F hF0 i y hy]
  exact tangent_bundle_transport (hF0 y hy) _

end Poincare4D.ActualFrameFromThickening
