import SourceNormalTransportTarget
import NativeSourceAdapter
import FrameThickeningColumns
import FrameThickeningQuotient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSourceNormalTransport
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSupportedPlumbingIsotopy ActualSelectedPrescribedSigns
open ActualRelativeGermFinite ActualGlobalSourceNormalization ActualDoublePointPlumbing


open ActualSourceNormalTransportSpec ActualFrameFromThickening ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ActualImmersedNormalThickening
set_option linter.style.haveILetI false

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S : Set ℂ}

/-- Actual native columns assembled locally; no global smoothness of d is assumed. -/
theorem actual_columns_on_open_source :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X)
    (S Ω : Set ℂ) (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω)
    (ρ : ℝ) (hρ : 0 < ρ) (F : (ℂ × ℂ) → X)
    (hFd : ContMDiffOn (IPlane.prod IPlane) JFour ∞ F (Ω ×ˢ ball (0 : ℂ) ρ))
    (hF0 : ∀ z ∈ Ω, F (z,0) = d z)
    (hFr : ∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ,
      Injective (mfderiv (IPlane.prod IPlane) JFour F p))
    (hdr : ∀ z ∈ Ω, Injective (mfderiv IPlane JFour d z))
    (hdi : ∀ z ∈ Ω, JFour.IsInteriorPoint (d z)),
    ∃ E : FreeImmersion d S,
      E.H = F ∧ E.Omega = Ω ∧ E.rho = ρ ∧
      ∀ (i : Fin 2) (z : ℂ) (hz : z ∈ Ω),
        E.v i z = tangentTransport (hF0 z hz)
          (mfderiv (IPlane.prod IPlane) JFour F (z,0) (0,Complex.basisOneI i)) := by
  intro X _ _ _ _ d S Ω hΩ hSΩ ρ hρ F hFd hF0 hFr hdr hdi
  let v := nativeColumn d Ω F hF0
  have hjets : ∀ z ∈ Ω, ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
      (∀ i, b i = Submodule.Quotient.mk (v i z)) ∧
      ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z),
        mfderiv (IPlane.prod IPlane) JFour F (z,0) = L.toContinuousLinearMap ∧
        (∀ a : ℂ, L (a,0) = mfderiv IPlane JFour d z a) ∧
        (∀ w : ℂ, L (0,w) = frameColumn (fun i => v i z) w) := by
    intro z hz
    have hp : (z,(0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ := ⟨hz,mem_ball_self hρ⟩
    have hF := (hFd.contMDiffAt ((hΩ.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt
      (by simp)
    let D : (ℂ × ℂ) →L[ℝ] TangentSpace JFour (d z) :=
      (tangentTransport (hF0 z hz)).toContinuousLinearMap.comp
        (mfderiv (IPlane.prod IPlane) JFour F (z,0))
    have hi : Injective D := (tangentTransport (hF0 z hz)).injective.comp (hFr (z,0) hp)
    have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (TangentSpace JFour (d z)) := by
      change Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
      simp
    have hs : Surjective D :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
    let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
    have hLH : mfderiv (IPlane.prod IPlane) JFour F (z,0) = L.toContinuousLinearMap := by
      ext p
      change (mfderiv (IPlane.prod IPlane) JFour F (z,0)) p =
        tangentTransport (hF0 z hz) ((mfderiv (IPlane.prod IPlane) JFour F (z,0)) p)
      rw [transport_apply]
    have hLa : ∀ a : ℂ, L (a,0) = mfderiv IPlane JFour d z a :=
      horizontal_derivative d Ω hΩ F hF0 z hz hF
    have hcol (i : Fin 2) : L (0,Complex.basisOneI i) = v i z :=
      (nativeColumn_of_mem d Ω F hF0 i z hz).symm
    obtain ⟨b,hb⟩ := quotient_basis_of_actual_jet d z L hLa
    refine ⟨b,?_,L,hLH,hLa,?_⟩
    · intro i
      rw [hb,hcol]
    · intro w
      have he : (L.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)).toLinearMap =
          frameColumn (fun i => v i z) := by
        apply Complex.basisOneI.ext
        intro i
        exact (hcol i).trans (frameColumn_apply_basis (fun i => v i z) i).symm
      exact congrArg (fun A : ℂ →ₗ[ℝ] TangentSpace JFour (d z) => A w) he
  refine ⟨{
    Omega := Ω
    open_Omega := hΩ
    source_sub := hSΩ
    source_rank := hdr
    source_interior := hdi
    v := v
    frame_smooth := nativeColumn_smooth d Ω hΩ ρ hρ F hFd hF0
    rho := ρ
    rho_pos := hρ
    H := F
    smooth := hFd
    zero := hF0
    jets := hjets
    rank := hFr },rfl,rfl,rfl,?_⟩
  exact nativeColumn_of_mem d Ω F hF0


end Poincare4D.ActualSourceNormalTransport
