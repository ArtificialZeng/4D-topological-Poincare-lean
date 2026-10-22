import RelativeSuspensionVelocity

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeSpatialFamilyPatch
open ProperCobordism NativeComparisonTransport ActualGlobalSpatialFamilyField
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract ActualJointGlobalRegularFamily

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- Exactly the frozen raw target, without assuming the desired replacement. -/
theorem original_record_expanded_consumer :
  ∀ (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    (working : Set (CappedCylinder (U : Set P) × ℝ))
    (old : SpatialFamilyField U F working)
    (K G : Set (CappedCylinder (U : Set P) × ℝ)),
    IsCompact K → IsOpen G → K ⊆ G →
    (∀ z ∈ G, nativeModel.IsInteriorPoint z.1) →
    ∀ localV : SpatialSection U,
      ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
        (fun z => (⟨z.1,localV z⟩ : TangentBundle nativeModel _)) G →
      (∀ z ∈ G,
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => F (x,z.2)) z.1 (localV z) : ℝ) = -1) →
      Nonempty (RelativePatch U F working K G old localV) :=
  relativeSpatialFamilyTarget_holds U

variable {U}
  {g : CappedCylinder (U : Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ} {lo hi : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {c η : ℝ}

/-- Literal adapter for the SAME normalized family and original compact
working strip used by ActualSpatialFamilyField and GeneralComparisonSuspension.
Time still ranges over all R in G and in the matching neighborhood. -/
theorem original_normalized_family_consumer
    {F : JointFamily U g f₀ f₁ lo hi N} (A : JointRoundings F c η)
    (old : SpatialFamilyField U (normalizedFamily A)
      {z | |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1})
    (K G : Set (CappedCylinder (U : Set P) × ℝ))
    (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G)
    (hGi : ∀ z ∈ G, nativeModel.IsInteriorPoint z.1)
    (localV : SpatialSection U)
    (hlocal : ContMDiffOn (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
      (fun z => (⟨z.1,localV z⟩ : TangentBundle nativeModel _)) G)
    (hrate : ∀ z ∈ G,
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => normalizedFamily A (x,z.2)) z.1 (localV z) : ℝ) = -1) :
    Nonempty (RelativePatch U (normalizedFamily A)
      {z | |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1}
      K G old localV) :=
  relativeSpatialFamilyTarget_holds U (normalizedFamily A) _ old K G hK hG hKG hGi localV hlocal hrate

end Poincare4D.ActualRelativeSpatialFamilyPatch
