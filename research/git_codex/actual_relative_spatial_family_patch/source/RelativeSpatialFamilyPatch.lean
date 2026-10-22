import SupportedSpatialPatch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeSpatialFamilyPatch
open ProperCobordism NativeComparisonTransport ActualGlobalSpatialFamilyField

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- Relative compact patch of the SAME original time-dependent normalized
SpatialFamilyField, preserving every field of the existing record. -/
theorem relativeSpatialFamilyTarget_holds : relativeSpatialFamilyTarget U := by
  intro F working old K G hK hG hKG hGi localV hlocal hlocalRate
  obtain ⟨O,φ,hO,hKO,hOG,hφ,hφb,hφc,hφG,hφone⟩ :=
    compact_room_cutoff (nativeModel.prod 𝓘(ℝ,ℝ)) K G hK hG hKG
  let V : SpatialSection U := fun z => old.V z + φ z • (localV z-old.V z)
  let oldLift : (z : CappedCylinder (U : Set P) × ℝ) →
      TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z := fun z => (old.V z,0)
  let localLift : (z : CappedCylinder (U : Set P) × ℝ) →
      TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z := fun z => (localV z,0)
  have hlocalLift := zero_time_lift_of_spatial_smoothOn U G localV hlocal
  have hsm := supported_difference_smooth (nativeModel.prod 𝓘(ℝ,ℝ)) G hG
    oldLift localLift old.lift_smooth hlocalLift φ hφ hφG
  have hlift : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z => (⟨z,(V z,0)⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) := by
    convert hsm using 1
    funext z
    have he : oldLift z + φ z • (localLift z-oldLift z) = (V z,0) := by
      apply Prod.ext
      · rfl
      · change (0 : ℝ) + φ z * (0-0) = 0
        ring
    exact congrArg (fun v : TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z =>
      (⟨z,v⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) he.symm
  have hsmooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle nativeModel _)) :=
    ((contMDiff_equivTangentBundleProd (I:=nativeModel) (I':=𝓘(ℝ,ℝ)) (n:=∞)).comp hlift).fst
  have hsame : ∀ z, z ∉ tsupport φ → V z = old.V z := by
    intro z hz
    have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    dsimp [V]
    rw [hzero,zero_smul,add_zero]
  have hsameOff : ∀ z, z ∉ G → V z = old.V z :=
    fun z hz => hsame z (fun h => hz (hφG h))
  have hdiff : tsupport (fun z => V z-old.V z) ⊆ tsupport φ := by
    apply closure_minimal ?_ (isClosed_tsupport φ)
    intro z hz
    by_contra hn
    exact hz (sub_eq_zero.mpr (hsame z hn))
  have hsup : tsupport V ⊆ tsupport old.V ∪ tsupport φ := by
    apply closure_minimal ?_ (old.compact_support.union hφc).isClosed
    intro z hz
    by_contra hn
    have ho : old.V z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inl h))
    exact hz ((hsame z (fun h => hn (Or.inr h))).trans ho)
  have hends : ∀ z, z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
      z ∉ tsupport φ := by
    intro z hz hmod
    have hint := hGi z (hφG hmod)
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint z.1).mp hint
    change z.1 ∈ nativeModel.boundary (CappedCylinder (U : Set P))
    rw [CappedBoundary.boundary_eq_ends U]
    exact hz
  let rate : (z : CappedCylinder (U : Set P) × ℝ) →
      TangentSpace nativeModel z.1 →L[ℝ] ℝ := fun z =>
    mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => F (x,z.2)) z.1
  have hvalue : ∀ z, rate z (V z) =
      rate z (old.V z) + φ z * (rate z (localV z)-rate z (old.V z)) :=
    fun z => linear_patch_value (rate z).toLinearMap (old.V z) (localV z) (φ z)
  have hrate : ∀ z ∈ working, rate z (V z) = -1 := by
    intro z hz
    by_cases hzG : z ∈ G
    · have ho : rate z (old.V z) = -1 := old.rate z hz
      have hl : rate z (localV z) = -1 := hlocalRate z hzG
      rw [hvalue,ho,hl]
      ring
    · rw [hsameOff z hzG]
      exact old.rate z hz
  have hbounds : ∀ z, rate z (V z) ∈ Icc (-1) 0 := by
    intro z
    have ho : rate z (old.V z) ∈ Icc (-1) 0 := old.rate_bounds z
    by_cases hzG : z ∈ G
    · have hl : rate z (localV z) = -1 := hlocalRate z hzG
      rw [hvalue,hl]
      exact normalized_patch_bounds ho (hφb z)
    · rw [hsameOff z hzG]
      exact ho
  let patched : SpatialFamilyField U F working := {
    V := V
    smooth := hsmooth
    lift_smooth := hlift
    compact_support := (old.compact_support.union hφc).of_isClosed_subset (isClosed_tsupport V) hsup
    rate := hrate
    rate_bounds := hbounds
    tangent_ends := by
      intro z hz
      rw [hsame z (hends z hz)]
      exact old.tangent_ends z hz
    nonzero := by
      intro z hz hzero
      have hr := hrate z hz
      rw [hzero,map_zero] at hr
      norm_num at hr }
  refine ⟨{
    field := patched
    cutoff := φ
    cutoff_smooth := hφ
    cutoff_bounds := hφb
    cutoff_compact := hφc
    cutoff_support := hφG
    room := O
    room_open := hO
    room_contains := hKO
    room_subset := hOG
    cutoff_one := hφone
    formula := fun _ => rfl
    agreement := ?_
    unchanged := hsame
    unchanged_off := hsameOff
    difference_support := hdiff
    difference_compact := hφc.of_isClosed_subset (isClosed_tsupport _) hdiff
    support := hsup
    ends_avoid := hends }⟩
  intro z hz
  change old.V z + φ z • (localV z-old.V z) = localV z
  rw [hφone z hz,one_smul]
  abel

end Poincare4D.ActualRelativeSpatialFamilyPatch
