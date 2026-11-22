import B2SOriginalSupportedAscentField
import B2SOriginalRecenterDerivative

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeBoundaryFlow NativeFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

omit [T2Space P] in
/-- Literal tangency of the original field follows from its actual flow's
preservation of the physical ends at every time. -/
theorem original_strip_tangent_to_native_ends (C : NativePair S) :
    TangentToEnds U (toNativeField C.strip.V) := by
  intro x hx
  have hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (BoundaryCompatibleSeed.height U) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)))
  have hconst : BoundaryCompatibleSeed.height U ∘ (fun t => C.flow.flow t x) = fun _ : ℝ => BoundaryCompatibleSeed.height U x := by
    funext t
    change BoundaryCompatibleSeed.height U (C.flow.flow t x) = BoundaryCompatibleSeed.height U x
    rcases hx with h | h
    · obtain ⟨b,hb⟩ := (C.flow.ends x t).1.mpr h
      obtain ⟨a,ha⟩ := h
      rw [← hb, ← ha]
      rfl
    · obtain ⟨b,hb⟩ := (C.flow.ends x t).2.mpr h
      obtain ⟨a,ha⟩ := h
      rw [← hb, ← ha]
      rfl
  have hder := mfderiv_comp (0 : ℝ)
    (hf.mdifferentiableAt (by simp) (x := C.flow.flow 0 x))
    (C.flow.native_integral x 0).mdifferentiableAt
  rw [hconst, mfderiv_const] at hder
  have he := DFunLike.congr_fun hder (1 : ℝ)
  change (0 : ℝ) = mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) (C.flow.flow 0 x)
    (mfderiv 𝓘(ℝ,ℝ) nativeModel (fun r => C.flow.flow r x) 0 1) at he
  rw [original_native_time_derivative_zero C, one_smul] at he
  let a : W U → ℝ := fun z =>
    mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z (toNativeField C.strip.V x)
  change (0 : ℝ) = a (C.flow.flow 0 x) at he
  rw [C.flow.flow_zero] at he
  exact he.symm

namespace OriginalSupportedAscentField

variable {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}
variable (A : OriginalSupportedAscentField C K O L)

/-- The compactly supported whole-W perturbation is complete as an actual
field on the original capped cylinder when its admitted room is native
interior. Both literal physical ends remain invariant. -/
theorem exists_complete_native_solution
    (hO : ∀ x ∈ O, nativeModel.IsInteriorPoint x) :
    HasNativeCompleteSolutionFamily U (toNativeField A.field) := by
  have ht : TangentToEnds U (toNativeField A.field) := by
    intro x hx
    have hb : nativeModel.IsBoundaryPoint x := by
      change x ∈ nativeModel.boundary _
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
      exact hx
    have hxs : x ∉ A.changeSupport := by
      intro hs
      exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp
        (hO x (A.support_in hs)) hb
    have he : toNativeField A.field x = toNativeField C.strip.V x := by
      change _ = mfderiv fiveModel nativeModel (modelChange U).symm x (C.strip.V x)
      change mfderiv fiveModel nativeModel (modelChange U).symm x (A.field x) = _
      rw [A.agreement x hxs]
    change NormedSpace.fromTangentSpace (BoundaryCompatibleSeed.height U x)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (toNativeField A.field x)) = 0
    rw [he]
    exact original_strip_tangent_to_native_ends C x hx
  exact exists_capped_complete_solution_family U (toNativeField A.field)
    (toNativeField_smooth A.field A.smooth) ht (toNativeField_compact A.field A.compact)

/-- The modified field admits a jointly smooth complete flow on the same
carrier, with the actual ends and literal flow law. -/
theorem exists_complete_smooth_native_flow
    (hO : ∀ x ∈ O, nativeModel.IsInteriorPoint x) :
    ∃ Φ : W U → ℝ → W U,
      (∀ x, Φ x 0 = x) ∧ (∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field)) ∧
      (∀ x s t, Φ x (t + s) = Φ (Φ x s) t) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ (fun q : ℝ × W U => Φ q.2 q.1) ∧
      (∀ x t, (Φ x t ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (Φ x t ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P))) ∧
        (Φ x t ∈ tsupport (toNativeField A.field) ↔ x ∈ tsupport (toNativeField A.field))) ∧
      ∀ x, x ∉ tsupport (toNativeField A.field) → ∀ t, Φ x t = x :=
  exists_smooth_native_complete_family U (toNativeField A.field)
    (toNativeField_compact A.field A.compact) (A.exists_complete_native_solution hO)

end OriginalSupportedAscentField

end Poincare4D.B2S
