import CommonNativeFamilyWorkingTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCommonClearedWhitneyFamilyNext
open NativeInteriorWorkingRegion

/-- A single finite-chart work region is chosen before any source saturation.
Every member retains its original closed disk and all nearby germs; the compact
source f is lifted once into that same region. -/
theorem commonNativeFamilyWorkingTarget_holds : commonNativeFamilyWorkingTarget := by
  intro X _ _ _ _ N _ _ f hf ι _ δ hδ E hE hEsub hs hint
  let D := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph JFour ∞
    (M := nativeInteriorOpen X)
  let δK (i : ι) : C(closedBall (0 : ℂ) 1, nativeInteriorOpen X) :=
    ⟨fun z => ⟨δ i z.val, hint i z.val z.property⟩,
      ((hδ i).comp continuous_subtype_val).subtype_mk _⟩
  let fI : C(N, nativeInteriorOpen X) :=
    ⟨nativeInteriorLift f hf, f.continuous.subtype_mk _⟩
  letI := nativeInteriorAtlas X
  letI := nativeInteriorIsManifold X
  obtain ⟨V, hKV, hSC, hmetric, hcoherent, hi⟩ :=
    nativeFiniteWorkingRegionTarget_holds X ((⋃ i, range (δK i)) ∪ range fI)
      ((isCompact_iUnion (fun i => isCompact_range (δK i).continuous)).union
        (isCompact_range fI.continuous))
  let U : Set X := Subtype.val '' (V : Set (nativeInteriorOpen X))
  have hU : IsOpen U := (nativeInteriorOpen X).isOpen.isOpenMap_subtype_val _ V.isOpen
  have hδU (i : ι) : MapsTo (δ i) (closedBall (0 : ℂ) 1) U := by
    intro z hz
    exact ⟨δK i ⟨z,hz⟩, hKV (Or.inl (mem_iUnion.mpr ⟨i,mem_range_self _⟩)), rfl⟩
  have hfU : ∀ u, f u ∈ U := by
    intro u
    exact ⟨fI u, hKV (Or.inr (mem_range_self _)), rfl⟩
  let fV : C(N, V) := ⟨nativeWorkingLift V f hfU,
    (f.continuous.subtype_mk _).subtype_mk _⟩
  have hex (i : ι) : ∃ δV : C(ℂ,V),
      ContMDiffOn IPlane IFour ∞ δV (E i)ᶜ ∧
      EqOn (fun z => (δV z).val.val) (δ i) (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        (fun w => (δV w).val.val) =ᶠ[𝓝 z] δ i) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ E i →
        (Injective (mfderiv IPlane IFour δV z) ↔
          Injective (mfderiv IPlane JFour (δ i) z))) := by
    obtain ⟨R, hR, hRU⟩ := native_disk_open_radius (δ i) (hδ i) U hU (hδU i)
    obtain ⟨σ, hσ, hcσ, hrσ, ε, hε, hid, hout⟩ := sourceSaturationTarget_holds R hR
    have hpre := saturation_preimage_exceptional σ ε hε hid hout (E i) (hEsub i)
    let δV : C(ℂ, V) := ⟨nativeWorkingLift V (δ i ∘ σ)
        (fun z => hRU (mem_ball_zero_iff.mpr (hrσ z))),
      (((hδ i).comp hcσ).subtype_mk _).subtype_mk _⟩
    have hm : MapsTo σ (E i)ᶜ (E i)ᶜ := by
      intro z hz hbad
      exact hz (by change z ∈ σ ⁻¹' E i at hbad; rwa [hpre] at hbad)
    have hsold : ContMDiffOn IPlane JFour ∞ (δ i ∘ σ) (E i)ᶜ :=
      (hs i).comp hσ.contMDiff.contMDiffOn hm
    have hsoldI : ContMDiffOn IPlane JFour ∞ (fun z => (δV z).val) (E i)ᶜ := by
      intro z hz
      exact (ContMDiffWithinAt.subtypeVal_comp_iff (nativeInteriorOpen X)
        (fun z => (δV z).val) (E i)ᶜ z).mp (hsold z hz)
    have hsfullI : ContMDiffOn IPlane IFour ∞ (fun z => (δV z).val) (E i)ᶜ :=
      D.contMDiff.comp_contMDiffOn hsoldI
    have hsV : ContMDiffOn IPlane IFour ∞ δV (E i)ᶜ := by
      intro z hz
      exact (ContMDiffWithinAt.subtypeVal_comp_iff V δV (E i)ᶜ z).mp (hsfullI z hz)
    have hgerm (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
        (fun w => (δV w).val.val) =ᶠ[𝓝 z] δ i := by
      have hzv : z ∈ ball (0 : ℂ) (1 + ε) :=
        mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith))
      filter_upwards [isOpen_ball.mem_nhds hzv] with w hw
      change δ i (σ w) = δ i w
      exact congrArg (δ i) (hid hw)
    have heq : EqOn (fun z => (δV z).val.val) (δ i) (closedBall (0 : ℂ) 1) :=
      fun z hz => (hgerm z hz).self_of_nhds
    refine ⟨δV, hsV, heq, hgerm, ?_⟩
    intro z hz hzE
    have hsat : ContMDiffAt IPlane IFour ∞ δV z :=
      (hsV z hzE).contMDiffAt ((hE i).isClosed.isOpen_compl.mem_nhds hzE)
    have hchain := mfderiv_comp z ((hi (δV z)).mdifferentiableAt (by simp))
      (hsat.mdifferentiableAt (by simp))
    change mfderiv IPlane JFour (fun w => (δV w).val.val) z =
      (mfderiv IFour JFour (fun v : V => v.val.val) (δV z)).comp
        (mfderiv IPlane IFour δV z) at hchain
    rw [(hgerm z hz).mfderiv_eq] at hchain
    have hinj : Injective (mfderiv IFour JFour (fun v : V => v.val.val) (δV z)) :=
      ((hi (δV z)).isInvertible_mfderiv (by simp)).injective
    have hv (v : TangentSpace IPlane z) :
        tangentSpaceCast JFour (δ i z) ((δV z).val.val) (mfderiv IPlane JFour (δ i) z v) =
          mfderiv IFour JFour (fun v : V => v.val.val) (δV z)
            (mfderiv IPlane IFour δV z v) := DFunLike.congr_fun hchain v
    constructor
    · intro h a b hab
      apply h
      apply hinj
      rw [← hv a, ← hv b, hab]
    · intro h a b hab
      apply h
      apply (tangentSpaceCast JFour (δ i z) ((δV z).val.val)).injective
      rw [hv a, hv b, hab]
  choose δV hsV heq hgerm hrank using hex
  refine ⟨V,hSC,hmetric,hcoherent,hi,δV,fV,hsV,(fun _ => rfl),heq,hgerm,hrank,?_⟩
  intro i j z hz w hw
  constructor
  · intro h
    exact (heq i hz).symm.trans ((congrArg (fun v : V => v.val.val) h).trans (heq j hw))
  · intro h
    apply Subtype.ext
    exact Subtype.ext ((heq i hz).trans (h.trans (heq j hw).symm))

end Poincare4D.ActualCommonClearedWhitneyFamilyNext
#print axioms Poincare4D.ActualCommonClearedWhitneyFamilyNext.commonNativeFamilyWorkingTarget_holds
