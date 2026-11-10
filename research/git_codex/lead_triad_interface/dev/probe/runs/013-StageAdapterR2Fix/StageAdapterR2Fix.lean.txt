import TriadPresentation
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CompactTriadInterfaceR2
open ProperCobordism OriginalCountableMorseDecomposition CountableBufferedAttachments
open CompactTriadInterface
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem subset_sublevelR2 (R : OriginalRealization U) (K : Set (W U))
    (n : ℕ) (h : K ⊆ R.exhaustion n) (x : K) : R.function x.val ≤ R.inputs.level n := by
  have hx := h x.property
  rw [R.exhaustion_eq n] at hx
  exact hx

def compactLiftR2 (R : OriginalRealization U) (K : Set (W U))
    (n : ℕ) (h : K ⊆ R.exhaustion n) : C(K, OriginalStage R n) :=
  let S := stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n
  { toFun := fun x => S.homeo.symm ⟨x.val, subset_sublevelR2 R K n h x⟩
    continuous_toFun := S.homeo.symm.continuous.comp (continuous_subtype_val.subtype_mk _) }


theorem compactLift_pointR2 (R : OriginalRealization U) (K : Set (W U))
    (n : ℕ) (h : K ⊆ R.exhaustion n) (x : K) :
    R.realization (colimitInclusion R.inputs R.data.smooth R.data.sublevels
      R.bottom_baseline R.top_baseline n (compactLiftR2 R K n h x)) = x.val := by
  rw [R.point]
  change ((stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n).homeo
    ((stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n).homeo.symm
      ⟨x.val, subset_sublevelR2 R K n h x⟩)).val = x.val
  rw [Homeomorph.apply_symm_apply]
