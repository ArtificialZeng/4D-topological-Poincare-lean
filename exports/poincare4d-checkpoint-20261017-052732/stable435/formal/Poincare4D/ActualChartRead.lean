import Poincare4D.FiniteFrameTransport
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Genuine inverse-coordinate readings in the complete finite physical
interior atlas. Openness derives their local transition equality; no
coordinate-germ equality is assumed. The values outside a chart range are
only a total-function extension and have no geometric role. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.FiniteChartSignInvariance
open Set Metric Topology Filter
open GlobalSelfPlumbing (Plane Ambient)
open FiniteOrientationTransitions
open PlumbingFrameTransport (derivativeFrame)
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

def chartRangeHomeomorph (sign : Fin n → Bool) (i : ChartIndex n) :
    sourceSet i ≃ₜ range (chartMap sign i) :=
  (isOpenEmbedding_chartMap sign i).isEmbedding.toHomeomorph

def coordinateRead (sign : Fin n → Bool) (i : ChartIndex n)
    (p : FiniteKinkPlumbing.Space sign) : Ambient := by
  classical
  exact if hp : p ∈ range (chartMap sign i) then
    ((chartRangeHomeomorph sign i).symm ⟨p, hp⟩ : Ambient) else 0

theorem coordinateRead_eq (sign : Fin n → Bool) (i : ChartIndex n)
    (p : FiniteKinkPlumbing.Space sign) (hp : p ∈ range (chartMap sign i)) :
    coordinateRead sign i p = ((chartRangeHomeomorph sign i).symm ⟨p, hp⟩ : Ambient) := by
  classical
  simp only [coordinateRead, dite_eq_left hp]

theorem coordinateRead_chartMap (sign : Fin n → Bool) (i : ChartIndex n) (p : sourceSet i) :
    coordinateRead sign i (chartMap sign i p) = (p : Ambient) := by
  rw [coordinateRead_eq sign i _ (mem_range_self p)]
  exact congrArg Subtype.val ((chartRangeHomeomorph sign i).symm_apply_apply p)

theorem coordinateRead_transition (sign : Fin n → Bool) (i j : ChartIndex n)
    (p : FiniteKinkPlumbing.Space sign)
    (hi : p ∈ range (chartMap sign i)) (hj : p ∈ range (chartMap sign j)) :
    coordinateRead sign j p = transition sign i j (coordinateRead sign i p) := by
  let pi := (chartRangeHomeomorph sign i).symm ⟨p, hi⟩
  let pj := (chartRangeHomeomorph sign j).symm ⟨p, hj⟩
  have he : chartMap sign i pi = chartMap sign j pj := by
    exact (congrArg Subtype.val ((chartRangeHomeomorph sign i).apply_symm_apply ⟨p, hi⟩)).trans
      (congrArg Subtype.val ((chartRangeHomeomorph sign j).apply_symm_apply ⟨p, hj⟩)).symm
  rw [coordinateRead_eq sign i p hi, coordinateRead_eq sign j p hj]
  exact chartMap_overlap_transition sign i j pi pj he

/-- Every actual continuous surface through an overlap has the genuine
inverse-coordinate transition on a whole neighborhood of its parameter. -/
theorem eventually_coordinateRead_transition {X : Type*} [TopologicalSpace X]
    (sign : Fin n → Bool) (i j : ChartIndex n) (u : X → FiniteKinkPlumbing.Space sign)
    (x : X) (hu : ContinuousAt u x)
    (hi : u x ∈ range (chartMap sign i)) (hj : u x ∈ range (chartMap sign j)) :
    (coordinateRead sign j ∘ u) =ᶠ[𝓝 x]
      (transition sign i j ∘ (coordinateRead sign i ∘ u)) := by
  have hI : ∀ᶠ z in 𝓝 x, u z ∈ range (chartMap sign i) :=
    hu.preimage_mem_nhds ((isOpenEmbedding_chartMap sign i).isOpen_range.mem_nhds hi)
  have hJ : ∀ᶠ z in 𝓝 x, u z ∈ range (chartMap sign j) :=
    hu.preimage_mem_nhds ((isOpenEmbedding_chartMap sign j).isOpen_range.mem_nhds hj)
  filter_upwards [hI, hJ] with z hzi hzj
  exact coordinateRead_transition sign i j (u z) hzi hzj

theorem hasFDerivAt_coordinateRead_transition
    (sign : Fin n → Bool) (i j : ChartIndex n) (u : Plane → FiniteKinkPlumbing.Space sign)
    (x : Plane) (hu : ContinuousAt u x)
    (hi : u x ∈ range (chartMap sign i)) (hj : u x ∈ range (chartMap sign j))
    (F : Plane →L[ℝ] Ambient) (hF : HasFDerivAt (coordinateRead sign i ∘ u) F x) :
    HasFDerivAt (coordinateRead sign j ∘ u)
      ((transitionLinear sign i j).toContinuousLinearMap.comp F) x :=
  (FiniteOrientationTransitions.hasFDerivAt_transition_comp sign i j
    (coordinateRead sign i ∘ u) F x hF).congr_of_eventuallyEq
      (eventually_coordinateRead_transition sign i j u x hu hi hj)

/-- This compares the derivatives of two actual chart inverse readings,
not merely the derivatives of a formally supplied transition composite. -/
theorem derivativeFrame_coordinateRead_transition
    (sign : Fin n → Bool) (i j : ChartIndex n)
    (u v : Plane → FiniteKinkPlumbing.Space sign) (x y : Plane)
    (hu : ContinuousAt u x) (hv : ContinuousAt v y) (hmeet : u x = v y)
    (hi : u x ∈ range (chartMap sign i)) (hj : u x ∈ range (chartMap sign j))
    (F G : Plane →L[ℝ] Ambient)
    (hF : HasFDerivAt (coordinateRead sign i ∘ u) F x)
    (hG : HasFDerivAt (coordinateRead sign i ∘ v) G y) :
    derivativeFrame (coordinateRead sign j ∘ u) (coordinateRead sign j ∘ v) x y =
      (transitionLinear sign i j).toContinuousLinearMap.comp
        (derivativeFrame (coordinateRead sign i ∘ u) (coordinateRead sign i ∘ v) x y) := by
  have hFj := hasFDerivAt_coordinateRead_transition sign i j u x hu hi hj F hF
  have hGj := hasFDerivAt_coordinateRead_transition sign i j v y hv
    (hmeet ▸ hi) (hmeet ▸ hj) G hG
  simp only [derivativeFrame, hFj.fderiv, hGj.fderiv, hF.fderiv, hG.fderiv]
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, map_add]

theorem actual_coordinateRead_frame_invariance
    (sign : Fin n → Bool) (i j : ChartIndex n)
    (u v : Plane → FiniteKinkPlumbing.Space sign) (x y : Plane)
    (hu : ContinuousAt u x) (hv : ContinuousAt v y) (hmeet : u x = v y)
    (hi : u x ∈ range (chartMap sign i)) (hj : u x ∈ range (chartMap sign j))
    (F G : Plane →L[ℝ] Ambient)
    (hF : HasFDerivAt (coordinateRead sign i ∘ u) F x)
    (hG : HasFDerivAt (coordinateRead sign i ∘ v) G y) :
    (derivativeFrame (coordinateRead sign j ∘ u) (coordinateRead sign j ∘ v) x y).toLinearMap.det =
        (derivativeFrame (coordinateRead sign i ∘ u) (coordinateRead sign i ∘ v) x y).toLinearMap.det ∧
      (SignType.sign
        (derivativeFrame (coordinateRead sign j ∘ u) (coordinateRead sign j ∘ v) x y).toLinearMap.det : ℤ) =
        (SignType.sign
          (derivativeFrame (coordinateRead sign i ∘ u) (coordinateRead sign i ∘ v) x y).toLinearMap.det : ℤ) := by
  have hd : (derivativeFrame (coordinateRead sign j ∘ u) (coordinateRead sign j ∘ v) x y).toLinearMap.det =
      (derivativeFrame (coordinateRead sign i ∘ u) (coordinateRead sign i ∘ v) x y).toLinearMap.det := by
    rw [derivativeFrame_coordinateRead_transition sign i j u v x y hu hv hmeet hi hj F G hF hG]
    change LinearMap.det ((transitionLinear sign i j).toLinearMap.comp _) = _
    rw [LinearMap.det_comp, det_transitionLinear, one_mul]
  exact ⟨hd, congrArg (fun t : ℝ => (SignType.sign t : ℤ)) hd⟩

end Poincare4D.FiniteChartSignInvariance
