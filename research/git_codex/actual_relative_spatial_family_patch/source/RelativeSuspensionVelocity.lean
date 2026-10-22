import RelativeSpatialFamilyPatch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeSpatialFamilyPatch
open ProperCobordism NativeComparisonTransport ActualGlobalSpatialFamilyField NativeJointSuspension

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- The actual spatial speed used in the original suspension point formula.
This is deliberately distinct from its normalized SpatialFamilyField record. -/
def suspensionVelocity
    (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    {working : Set (CappedCylinder (U : Set P) × ℝ)}
    (V : SpatialFamilyField U F working) : SpatialSection U :=
  fun z => parameterDerivative nativeModel F z • V.V z

theorem suspensionVelocity_lift_smooth
    (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hF : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    {working : Set (CappedCylinder (U : Set P) × ℝ)}
    (V : SpatialFamilyField U F working) :
    ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) (nativeModel.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z => (⟨z,(suspensionVelocity U F V z,0)⟩ :
        TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _)) := by
  have h := (parameterDerivative_smooth nativeModel F hF).smul_section V.lift_smooth
  convert h using 1
  funext z
  apply congrArg (fun v : TangentSpace (nativeModel.prod 𝓘(ℝ,ℝ)) z =>
    (⟨z,v⟩ : TangentBundle (nativeModel.prod 𝓘(ℝ,ℝ)) _))
  apply Prod.ext
  · rfl
  · change (0 : ℝ) = parameterDerivative nativeModel F z * 0
    ring

theorem suspensionVelocity_smooth
    (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    (hF : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    {working : Set (CappedCylinder (U : Set P) × ℝ)}
    (V : SpatialFamilyField U F working) :
    ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) nativeModel.tangent ∞
      (fun z => (⟨z.1,suspensionVelocity U F V z⟩ : TangentBundle nativeModel _)) :=
  ((contMDiff_equivTangentBundleProd (I:=nativeModel) (I':=𝓘(ℝ,ℝ)) (n:=∞)).comp
    (suspensionVelocity_lift_smooth U F hF V)).fst

theorem suspensionVelocity_compact
    (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    {working : Set (CappedCylinder (U : Set P) × ℝ)}
    (V : SpatialFamilyField U F working) : IsCompact (tsupport (suspensionVelocity U F V)) := by
  apply V.compact_support.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro z hz
  change V.V z ≠ 0
  intro hv
  have he : suspensionVelocity U F V z = 0 :=
    (congrArg (fun v : TangentSpace nativeModel z.1 =>
      parameterDerivative nativeModel F z • v) hv).trans (smul_zero _)
  exact hz he

/-- The correct actual linear equation for the suspension's spatial speed. -/
theorem suspensionVelocity_equation
    (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    {working : Set (CappedCylinder (U : Set P) × ℝ)}
    (V : SpatialFamilyField U F working) (z : CappedCylinder (U : Set P) × ℝ)
    (hz : z ∈ working) :
    parameterDerivative nativeModel F z +
      NormedSpace.fromTangentSpace (F z)
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => F (x,z.2)) z.1
          (suspensionVelocity U F V z)) = 0 := by
  have hr : NormedSpace.fromTangentSpace (F z)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (fun x => F (x,z.2)) z.1 (V.V z)) = -1 := V.rate z hz
  dsimp [suspensionVelocity]
  rw [map_smul,map_smul,hr]
  change parameterDerivative nativeModel F z + parameterDerivative nativeModel F z * (-1) = 0
  ring

theorem suspensionVelocity_tangent_ends
    (F : CappedCylinder (U : Set P) × ℝ → ℝ)
    {working : Set (CappedCylinder (U : Set P) × ℝ)}
    (V : SpatialFamilyField U F working) (z : CappedCylinder (U : Set P) × ℝ)
    (hz : z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1
      (suspensionVelocity U F V z) : ℝ) = 0 := by
  dsimp [suspensionVelocity]
  rw [map_smul,V.tangent_ends z hz,smul_zero]

variable {U}

theorem RelativePatch.velocity_agreement
    {F : CappedCylinder (U : Set P) × ℝ → ℝ}
    {working K G : Set (CappedCylinder (U : Set P) × ℝ)}
    {old : SpatialFamilyField U F working} {localV : SpatialSection U}
    (A : RelativePatch U F working K G old localV)
    (z : CappedCylinder (U : Set P) × ℝ) (hz : z ∈ A.room) :
    suspensionVelocity U F A.field z = parameterDerivative nativeModel F z • localV z := by
  dsimp [suspensionVelocity]
  rw [A.agreement z hz]

theorem RelativePatch.velocity_unchanged_off
    {F : CappedCylinder (U : Set P) × ℝ → ℝ}
    {working K G : Set (CappedCylinder (U : Set P) × ℝ)}
    {old : SpatialFamilyField U F working} {localV : SpatialSection U}
    (A : RelativePatch U F working K G old localV)
    (z : CappedCylinder (U : Set P) × ℝ) (hz : z ∉ G) :
    suspensionVelocity U F A.field z = suspensionVelocity U F old z := by
  dsimp [suspensionVelocity]
  rw [A.unchanged_off z hz]

/-- The actual physical ends have open product neighborhoods where even the
normalized field is literally unchanged, not merely tangent. -/
theorem RelativePatch.unchanged_near_ends
    {F : CappedCylinder (U : Set P) × ℝ → ℝ}
    {working K G : Set (CappedCylinder (U : Set P) × ℝ)}
    {old : SpatialFamilyField U F working} {localV : SpatialSection U}
    (A : RelativePatch U F working K G old localV)
    (z : CappedCylinder (U : Set P) × ℝ)
    (hz : z.1 ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
    ∀ᶠ y in 𝓝 z, A.field.V y = old.V y := by
  have hroom : (tsupport A.cutoff)ᶜ ∈ 𝓝 z :=
    (isClosed_tsupport A.cutoff).isOpen_compl.mem_nhds (A.ends_avoid z hz)
  filter_upwards [hroom] with y hy
  exact A.unchanged y hy

end Poincare4D.ActualRelativeSpatialFamilyPatch
