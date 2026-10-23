import NativeCompactDiskWorkingTarget
import NativeFiniteWorkingCore
import NativeDiskInteriorPreparation
import SourceSaturationMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Literal codomain restriction to a genuine open subset of native interior.
Both nested subtype topologies are the original induced topologies. -/
def nativeWorkingLift {Z : Type} (V : Opens (nativeInteriorOpen X))
    (g : Z → X) (h : ∀ z, g z ∈ Subtype.val '' (V : Set (nativeInteriorOpen X))) : Z → V :=
  fun z => ⟨⟨g z, by obtain ⟨x, _, hx⟩ := h z; exact hx ▸ x.property⟩,
    by
      obtain ⟨x, hxV, hx⟩ := h z
      have he : (⟨g z, by obtain ⟨x, _, hx⟩ := h z; exact hx ▸ x.property⟩ :
        nativeInteriorOpen X) = x := Subtype.ext hx.symm
      exact he ▸ hxV⟩

/-- Compact-source disk image inside ANY open target has a genuine larger
source ball there. The finite work region is chosen before saturation. -/
theorem native_disk_open_radius (δ : ℂ → X) (hδ : Continuous δ)
    (U : Set X) (hU : IsOpen U) (hsub : MapsTo δ (closedBall (0 : ℂ) 1) U) :
    ∃ R : ℝ, 1 < R ∧ MapsTo δ (ball (0 : ℂ) R) U := by
  obtain ⟨ε, hε, hs⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hU.preimage hδ) hsub
  rw [thickening_closedBall hε (by norm_num) (0 : ℂ)] at hs
  exact ⟨1 + ε, by linarith, fun z hz => hs (by simpa only [add_comm] using hz)⟩

/-- Actual finite native work region and exact-germ whole-source auxiliary map.
The sphere/compact source remains literal; only the auxiliary exterior is saturated. -/
theorem nativeCompactDiskWorkingTarget_holds : nativeCompactDiskWorkingTarget := by
  intro X _ _ _ _ N _ _ f hf δ hδ E hE hEsub hs hint
  let D := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph JFour ∞
    (M := nativeInteriorOpen X)
  let δK : C(closedBall (0 : ℂ) 1, nativeInteriorOpen X) :=
    ⟨fun z => ⟨δ z.val, hint z.val z.property⟩,
      (hδ.comp continuous_subtype_val).subtype_mk _⟩
  let fI : C(N, nativeInteriorOpen X) :=
    ⟨nativeInteriorLift f hf, f.continuous.subtype_mk _⟩
  letI := nativeInteriorAtlas X
  letI := nativeInteriorIsManifold X
  obtain ⟨V, hKV, hSC, hmetric, hcoherent, hi⟩ :=
    nativeFiniteWorkingRegionTarget_holds X (range δK ∪ range fI)
      ((isCompact_range δK.continuous).union (isCompact_range fI.continuous))
  let U : Set X := Subtype.val '' (V : Set (nativeInteriorOpen X))
  have hU : IsOpen U := (nativeInteriorOpen X).isOpen.isOpenMap_subtype_val _ V.isOpen
  have hδU : MapsTo δ (closedBall (0 : ℂ) 1) U := by
    intro z hz
    exact ⟨δK ⟨z,hz⟩, hKV (Or.inl (mem_range_self _)), rfl⟩
  have hfU : ∀ u, f u ∈ U := by
    intro u
    exact ⟨fI u, hKV (Or.inr (mem_range_self _)), rfl⟩
  obtain ⟨R, hR, hRU⟩ := native_disk_open_radius δ hδ U hU hδU
  obtain ⟨σ, hσ, hcσ, hrσ, ε, hε, hid, hout⟩ := sourceSaturationTarget_holds R hR
  have hpre := saturation_preimage_exceptional σ ε hε hid hout E hEsub
  let δV : C(ℂ, V) := ⟨nativeWorkingLift V (δ ∘ σ)
      (fun z => hRU (mem_ball_zero_iff.mpr (hrσ z))),
    ((hδ.comp hcσ).subtype_mk _).subtype_mk _⟩
  let fV : C(N, V) := ⟨nativeWorkingLift V f hfU,
    (f.continuous.subtype_mk _).subtype_mk _⟩
  have hm : MapsTo σ Eᶜ Eᶜ := by
    intro z hz hbad
    exact hz (by change z ∈ σ ⁻¹' E at hbad; rwa [hpre] at hbad)
  have hsold : ContMDiffOn IPlane JFour ∞ (δ ∘ σ) Eᶜ :=
    hs.comp hσ.contMDiff.contMDiffOn hm
  have hsoldI : ContMDiffOn IPlane JFour ∞ (fun z => (δV z).val) Eᶜ := by
    intro z hz
    exact (ContMDiffWithinAt.subtypeVal_comp_iff (nativeInteriorOpen X)
      (fun z => (δV z).val) Eᶜ z).mp (hsold z hz)
  have hsfullI : ContMDiffOn IPlane IFour ∞ (fun z => (δV z).val) Eᶜ :=
    D.contMDiff.comp_contMDiffOn hsoldI
  have hsV : ContMDiffOn IPlane IFour ∞ δV Eᶜ := by
    intro z hz
    exact (ContMDiffWithinAt.subtypeVal_comp_iff V δV Eᶜ z).mp (hsfullI z hz)
  have hgerm (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      (fun w => (δV w).val.val) =ᶠ[𝓝 z] δ := by
    have hzv : z ∈ ball (0 : ℂ) (1 + ε) :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith))
    filter_upwards [isOpen_ball.mem_nhds hzv] with w hw
    change δ (σ w) = δ w
    exact congrArg δ (hid hw)
  have heq : EqOn (fun z => (δV z).val.val) δ (closedBall (0 : ℂ) 1) :=
    fun z hz => (hgerm z hz).self_of_nhds
  refine ⟨V, hSC, hmetric, hcoherent, hi, δV, fV, hsV, fun _ => rfl,
    heq, hgerm, ?_, ?_⟩
  · intro z hz hzE
    have hsat : ContMDiffAt IPlane IFour ∞ δV z :=
      (hsV z hzE).contMDiffAt (hE.isClosed.isOpen_compl.mem_nhds hzE)
    have hchain := mfderiv_comp z ((hi (δV z)).mdifferentiableAt (by simp))
      (hsat.mdifferentiableAt (by simp))
    change mfderiv IPlane JFour (fun w => (δV w).val.val) z =
      (mfderiv IFour JFour (fun v : V => v.val.val) (δV z)).comp
        (mfderiv IPlane IFour δV z) at hchain
    rw [(hgerm z hz).mfderiv_eq] at hchain
    have hinj : Injective (mfderiv IFour JFour (fun v : V => v.val.val) (δV z)) :=
      ((hi (δV z)).isInvertible_mfderiv (by simp)).injective
    have hv (v : TangentSpace IPlane z) :
        tangentSpaceCast JFour (δ z) ((δV z).val.val) (mfderiv IPlane JFour δ z v) =
          mfderiv IFour JFour (fun v : V => v.val.val) (δV z)
            (mfderiv IPlane IFour δV z v) := DFunLike.congr_fun hchain v
    constructor
    · intro h a b hab
      apply h
      apply hinj
      rw [← hv a, ← hv b, hab]
    · intro h a b hab
      apply h
      apply (tangentSpaceCast JFour (δ z) ((δV z).val.val)).injective
      rw [hv a, hv b, hab]
  · intro z hz w hw
    constructor
    · intro h
      exact (heq hw).symm.trans ((congrArg (fun v : V => v.val.val) h).trans (heq hz))
    · intro h
      apply Subtype.ext
      exact Subtype.ext ((heq hw).trans (h.trans (heq hz).symm))

#print axioms nativeWorkingLift
#print axioms native_disk_open_radius
#print axioms nativeCompactDiskWorkingTarget_holds
end Poincare4D.NativeInteriorWorkingRegion
