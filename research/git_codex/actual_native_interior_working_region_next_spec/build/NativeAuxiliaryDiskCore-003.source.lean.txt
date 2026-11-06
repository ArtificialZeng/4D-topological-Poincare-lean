import NativeAuxiliaryDiskTarget
import NativeDiskInteriorPreparation
import NativeInteriorLiftCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion

/-- Actual disk lifting, conditional only on the separately assigned REAL
source-saturation primitive. No successful disk extension is assumed. -/
theorem nativeAuxiliaryDiskLift_of_sourceSaturation (hSat : sourceSaturationTarget) :
    nativeAuxiliaryDiskLiftTarget := by
  intro X _ _ _ δ hδ E hE hEsub hs hint
  obtain ⟨R, hR, hRI⟩ := native_disk_interior_radius δ hδ hint
  obtain ⟨σ, hσ, hcσ, hrσ, ε, hε, hid, hout⟩ := hSat R hR
  have hpre := saturation_preimage_exceptional σ ε hε hid hout E hEsub
  let f : ℂ → X := δ ∘ σ
  have hfi : ∀ z, JFour.IsInteriorPoint (f z) :=
    fun z => hRI (σ z) (mem_ball_zero_iff.mpr (hrσ z))
  let δI : C(ℂ, nativeInteriorOpen X) :=
    ⟨nativeInteriorLift f hfi, (hδ.comp hcσ).subtype_mk _⟩
  have hm : MapsTo σ Eᶜ Eᶜ := by
    intro z hz hbad
    exact hz (by change z ∈ σ ⁻¹' E at hbad; rwa [hpre] at hbad)
  have hfOld : ContMDiffOn IPlane JFour ∞ f Eᶜ :=
    hs.comp hσ.contMDiff.contMDiffOn hm
  let D := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph JFour ∞
    (M := nativeInteriorOpen X)
  have hrestrict : ContMDiffOn IPlane JFour ∞ δI Eᶜ := by
    intro z hz
    exact (ContMDiffWithinAt.subtypeVal_comp_iff (nativeInteriorOpen X) δI Eᶜ z).mp (hfOld z hz)
  letI := nativeInteriorAtlas X
  have hsI : ContMDiffOn IPlane IFour ∞ δI Eᶜ :=
    D.contMDiff.comp_contMDiffOn hrestrict
  have hgerm (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      (Subtype.val ∘ δI) =ᶠ[𝓝 z] δ := by
    have hzv : z ∈ ball (0 : ℂ) (1 + ε) :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith))
    filter_upwards [isOpen_ball.mem_nhds hzv] with w hw
    change δ (σ w) = δ w
    exact congrArg δ (hid hw)
  have heq : EqOn (Subtype.val ∘ δI) δ (closedBall (0 : ℂ) 1) :=
    fun z hz => (hgerm z hz).self_of_nhds
  refine ⟨δI, hsI, heq, hgerm, ?_, ?_⟩
  · intro z hz hzE
    have hi := native_interior_inclusion_localDiffeomorph X (δI z)
    have hsat : ContMDiffAt IPlane IFour ∞ δI z :=
      (hsI z hzE).contMDiffAt (hE.isClosed.isOpen_compl.mem_nhds hzE)
    have hchain := mfderiv_comp z (hi.mdifferentiableAt (by simp))
      (hsat.mdifferentiableAt (by simp))
    rw [(hgerm z hz).mfderiv_eq] at hchain
    have hinj : Injective (mfderiv IFour JFour
        (Subtype.val : nativeInteriorOpen X → X) (δI z)) :=
      (hi.isInvertible_mfderiv (by simp)).injective
    have hv (v : TangentSpace IPlane z) :
        tangentSpaceCast JFour (δ z) ((Subtype.val ∘ δI) z) (mfderiv IPlane JFour δ z v) =
          mfderiv IFour JFour (Subtype.val : nativeInteriorOpen X → X) (δI z)
            (mfderiv IPlane IFour δI z v) := DFunLike.congr_fun hchain v
    constructor
    · intro h a b hab
      apply h
      apply hinj
      rw [← hv a, ← hv b, hab]
    · intro h a b hab
      apply h
      apply (tangentSpaceCast JFour (δ z) ((Subtype.val ∘ δI) z)).injective
      rw [hv a, hv b, hab]
  · intro z hz w hw
    constructor
    · intro h
      exact (heq hw).symm.trans ((congrArg Subtype.val h).trans (heq hz))
    · intro h
      exact Subtype.ext ((heq hw).trans (h.trans (heq hz).symm))

#print axioms nativeAuxiliaryDiskLift_of_sourceSaturation
end Poincare4D.NativeInteriorWorkingRegion
