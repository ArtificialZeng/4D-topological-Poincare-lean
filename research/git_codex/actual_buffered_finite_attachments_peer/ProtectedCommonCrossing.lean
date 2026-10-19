import ActualCommonFiniteData
import ActualProtectedRegularTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract
open NativeComparisonTransport FiniteCommonCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- A specified low cut is protected by shrinking the actual original critical
band, not by assuming a desired relative homeomorphism. All original cells
and all three strata remain in the same actual adjunction. -/
theorem exists_protected_common_crossing
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (d c : ℝ) (hdc : d<c) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃C : CommonCrossing F c η, d≤c-C.scales.b ∧
      (∀x : C.scales.cut.lowerSet, g x.val≤d →
        (C.homeo (C.scales.cut.lowerCopy x)).val=x.val) ∧
      (∀y : SublevelSpace g (c+C.scales.b/4), g y.val≤d →
        ∃hy : y.val∈C.scales.cut.lowerSet,
          C.homeo.symm y=C.scales.cut.lowerCopy ⟨y.val,hy⟩) := by
  let η' := min η (c-d)
  have hp : 0<η' := lt_min hη (sub_pos.mpr hdc)
  obtain ⟨C₀⟩ := exists_common_crossing F hends c hc η' hp hg hsub hbottom htop
  let C : CommonCrossing F c η := {
    ρ := C₀.ρ
    positive := C₀.positive
    small := C₀.small.trans (min_le_left _ _)
    scales := C₀.scales
    homeo := C₀.homeo
    deep := C₀.deep
    ends := C₀.ends }
  have hbound : d≤c-C.scales.b := by
    have hw : C.scales.b≤c-d := C₀.width_le.trans (min_le_right _ _)
    linarith
  have hfix (x : C.scales.cut.lowerSet) (hx : g x.val≤d) :
      (C.homeo (C.scales.cut.lowerCopy x)).val=x.val :=
    C.deep x (hx.trans hbound)
  refine ⟨C,hbound,hfix,?_⟩
  intro y hy
  have hl : y.val∈C.scales.cut.lowerSet := by
    change g y.val≤c-C.scales.cut.δ
    rw [C.scales.cut_eq]
    linarith [C.scales.positive]
  refine ⟨hl,?_⟩
  apply C.homeo.injective
  rw [Homeomorph.apply_symm_apply]
  exact (Subtype.ext (hfix ⟨y.val,hl⟩ hy)).symm

end Poincare4D.ProtectedFiniteCriticalAttachments
