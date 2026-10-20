import ActualNativeHighHandleUnion
import SameOriginalCriticalWindow

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualNativeStageInclusionPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
open NativeComparisonTransport ActualNativeHighHandlePi1 HCCommonEndCutContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

omit [T2Space P] in
/-- Empty physical center cells are PROVED from physical regularity on the
original band, not silently removed from the original all-stratum sum. -/
theorem bottomAt_isEmpty_of_regular_band
    (hc : c∈Icc u v)
    (hBreg : ∀x:P,f₀ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x) :
    IsEmpty (BottomAt (f₀:=f₀) (u:=u) (v:=v) c) := by
  refine ⟨fun q=>?_⟩
  apply hBreg q.val.val
  · simpa only [q.property] using hc
  · exact q.val.property.2

omit [T2Space P] in
theorem topAt_isEmpty_of_regular_band
    (hc : c∈Icc u v)
    (hTreg : ∀x:U,f₁ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    IsEmpty (TopAt (f₁:=f₁) (u:=u) (v:=v) c) := by
  refine ⟨fun q=>?_⟩
  apply hTreg q.val.val
  · simpa only [q.property] using hc
  · exact q.val.property.2

omit [T2Space P] in
/-- All original indices are proved to be the selected native index. -/
theorem stage_index_eq_native
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (honly : ∀x,g x∈Icc u v→IsCriticalPointAt nativeModel g x→x=p.val.val)
    (hBreg : ∀x:P,f₀ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x:U,f₁ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (i : Index F c) : i=.inl p := by
  rcases i with q | (q | q)
  · congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact honly q.val.val q.val.property.1 q.val.property.2
  · exact False.elim (hBreg q.val.val q.val.property.1 q.val.property.2)
  · exact False.elim (hTreg q.val.val q.val.property.1 q.val.property.2)

omit [T2Space P] in
/-- Literal equality with the full original all-cell union follows only
AFTER every physical index and every other native index has been eliminated. -/
theorem original_all_cell_union_eq_native (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (honly : ∀x,g x∈Icc u v→IsCriticalPointAt nativeModel g x→x=p.val.val)
    (hBreg : ∀x:P,f₀ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x:U,f₁ x∈Icc u v→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    (T.lowerSet∪range T.allCellMap : Set (CappedCylinder (U:Set P)))=
      nativeCellUnion T p := by
  ext x
  constructor
  · rintro (hx|⟨⟨i,z⟩,rfl⟩)
    · exact Or.inl hx
    · have hi:=stage_index_eq_native p honly hBreg hTreg i
      subst i
      exact Or.inr ⟨z,rfl⟩
  · rintro (hx|⟨z,rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨⟨.inl p,z⟩,rfl⟩

end Poincare4D.ActualNativeStageInclusionPi1
