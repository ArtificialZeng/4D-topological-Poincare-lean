import HTAFieldNormalize
import HTAFieldTangency
import HTAFieldCutoff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Scalar height horizontality implies the end-tangency hypothesis of the flow engine. -/
theorem hta_tangent_of_height {Y : (w : W U) → TangentSpace nativeModel w}
    (hY : ∀ w ∈ sideSet U .bottom ∪ sideSet U .top, haD (haHeight U) w (Y w) = 0) :
    NativeFlow.TangentToEnds U Y := by
  intro w hw
  change haD (haHeight U) w (Y w) = 0
  exact hY w hw

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G)

theorem htaNormalizedField_tangent (b : W U → ℝ)
    (hs : tsupport b ⊆ htaPositiveRegion T) :
    NativeFlow.TangentToEnds U (htaNormalizedField T b) := by
  apply hta_tangent_of_height
  intro w hw
  by_cases hp : w ∈ htaPositiveRegion T
  · change (mfderiv nativeModel 𝓘(ℝ) (haHeight U) w)
      ((b w / htaRadialRate T w) • htaPushRadial T w) = 0
    rw [map_smul]
    have hh := htaPushRadial_height_zero T hp.1 hw
    change (b w / htaRadialRate T w) • haD (haHeight U) w (htaPushRadial T w) = 0
    rw [hh, smul_zero]
  · have hb : b w = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hs h))
    simp [haD, htaNormalizedField, hb]

/-- Finite-cutoff data for the normalised radial adaptation field. -/
structure HTAAdaptFieldData where
  b : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ b
  compact : IsCompact (tsupport b)
  support : tsupport b ⊆ htaPositiveRegion T
  one_near : ∀ x ∈ attachArc S.placement S.k, b =ᶠ[𝓝 (S.core x)] 1

theorem hta_adaptField_exists : Nonempty (HTAAdaptFieldData T) := by
  have hA : IsCompact (attachArc S.placement S.k) := by
    cases hp : S.placement with
    | interior => simpa only [hp, attachArc] using isCompact_sphere (0 : Disk S.k) 1
    | half e => simpa only [hp, attachArc] using isCompact_sphere (0 : Disk S.k) 1
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  have hK : IsCompact (S.core '' attachArc S.placement S.k) := hA.image S.smooth.continuous
  obtain ⟨b, hb, hc, hs, h1⟩ := hta_compact_cutoff hK (htaPositiveRegion_open T)
    (by rintro w ⟨x, hx, rfl⟩; exact htaPositiveRegion_core T hx)
  exact ⟨⟨b, hb, hc, hs, fun x hx => h1 _ ⟨x, hx, rfl⟩⟩⟩

variable (D : HTAAdaptFieldData T)

theorem HTAAdaptFieldData.field_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun w => (⟨w, htaNormalizedField T D.b w⟩ : TangentBundle nativeModel (W U))) :=
  htaNormalizedField_smooth T D.b D.smooth D.support

theorem HTAAdaptFieldData.field_compact : IsCompact (tsupport (htaNormalizedField T D.b)) :=
  htaNormalizedField_compact T D.b D.compact

theorem HTAAdaptFieldData.field_support : tsupport (htaNormalizedField T D.b) ⊆ G :=
  (htaNormalizedField_support T D.b).trans (D.support.trans (htaPositiveRegion_sub T))

theorem HTAAdaptFieldData.field_tangent : NativeFlow.TangentToEnds U (htaNormalizedField T D.b) :=
  htaNormalizedField_tangent T D.b D.support

/-- The exact unit-rate law holds on an open neighbourhood of the attaching sphere. -/
theorem HTAAdaptFieldData.unit_rate : ∃ O : Set (W U), IsOpen O ∧
    S.core '' attachArc S.placement S.k ⊆ O ∧
    ∀ w ∈ O, haD N.ρ w (htaNormalizedField T D.b w) = 1 := by
  let O : Set (W U) := htaPositiveRegion T ∩ interior {w | D.b w = 1}
  refine ⟨O, (htaPositiveRegion_open T).inter isOpen_interior, ?_, ?_⟩
  · rintro w ⟨x, hx, rfl⟩
    exact ⟨htaPositiveRegion_core T hx, mem_interior_iff_mem_nhds.mpr (D.one_near x hx)⟩
  · intro w hw
    rw [htaNormalizedField_rate T D.b hw.1]
    exact interior_subset (s := {w : W U | D.b w = 1}) hw.2

end Poincare4D.H1.Handle
