import ActualHalfhandleEndpointConnections
import ActualRetainedNeighborhood
import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualFiniteBoundaryComponentSelection
open ManifoldArcRealization DifferentialGeometry.Topology.Morse

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M]

private theorem morseHalfSpace_locallyPathConnected : LocallyPathConnectedSpace (MorseHalfSpace 3) := by
  have hc : Convex ℝ {x : MorseModel 4 | 0 ≤ x (Fin.last 3)} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ a * x (Fin.last 3) + b * y (Fin.last 3)
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact hc.locallyPathConnectedSpace

/-- True regular-level topology on the original boundaryless physical4D model,
using the already compiled level atlas with an explicit linear model transfer. -/
theorem physical_level_locallyPathConnected
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    (a : ℝ) (hr : ∀ x, f x = a → mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f x ≠ 0) :
    LocallyPathConnectedSpace {x : M // f x = a} := by
  let L : Euclidean4 ≃L[ℝ] MorseModel 4 :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let J := (𝓘(ℝ,Euclidean4)).transContinuousLinearEquiv L
  let _ : J.Boundaryless := ⟨by
    change Set.range (fun x : Euclidean4 => L x) = Set.univ
    exact L.surjective.range_eq⟩
  have hfJ : ContMDiff J 𝓘(ℝ,ℝ) ∞ f := L.contMDiff_transContinuousLinearEquiv_left.mpr hf
  have hrJ : ∀ x, f x = a → mfderiv J 𝓘(ℝ,ℝ) f x ≠ 0 := by
    intro x hx h
    exact hr x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff (𝓘(ℝ,Euclidean4)) L f x).mp h)
  let _ : ChartedSpace (MorseModel 3) {x : M // f x = a} :=
    manifoldLevelSetChartedSpace J f a hfJ hrJ
  exact ChartedSpace.locallyPathConnectedSpace (MorseModel 3) _

/-- The closed physical raw superlevel has its actual regular halfspace
atlas; it is not assumed locally path connected. -/
theorem physical_superlevel_locallyPathConnected
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    (a : ℝ) (hr : ∀ x, f x = a → mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f x ≠ 0) :
    LocallyPathConnectedSpace {x : M // a ≤ f x} := by
  let L : Euclidean4 ≃L[ℝ] MorseModel 4 :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let J := (𝓘(ℝ,Euclidean4)).transContinuousLinearEquiv L
  let _ : J.Boundaryless := ⟨by
    change Set.range (fun x : Euclidean4 => L x) = Set.univ
    exact L.surjective.range_eq⟩
  have hfJ : ContMDiff J 𝓘(ℝ,ℝ) ∞ f := L.contMDiff_transContinuousLinearEquiv_left.mpr hf
  have hrJ : ∀ x, (-f) x = -a → ¬IsCriticalPointAt J (-f) x := by
    intro x hx h
    have he : f x = a := neg_inj.mp hx
    apply hr x he
    apply (isCriticalPointAt_transContinuousLinearEquiv_iff (𝓘(ℝ,Euclidean4)) L f x).mp
    change mfderiv J 𝓘(ℝ,ℝ) f x = 0
    change mfderiv J 𝓘(ℝ,ℝ) (-f) x = 0 at h
    rw [mfderiv_neg] at h
    exact neg_eq_zero.mp h
  let _ : ChartedSpace (MorseHalfSpace 3) {x : M // (-f) x ≤ -a} :=
    manifoldSublevelChartedSpace J (-f) (-a) hfJ.neg hrJ
  let _ : LocallyPathConnectedSpace (MorseHalfSpace 3) := morseHalfSpace_locallyPathConnected
  have hlocal : LocallyPathConnectedSpace {x : M // (-f) x ≤ -a} :=
    ChartedSpace.locallyPathConnectedSpace (MorseHalfSpace 3) _
  let _ := hlocal
  let e : {x : M // (-f) x ≤ -a} ≃ₜ {x : M // a ≤ f x} :=
    Homeomorph.setCongr (by
      ext x
      change -f x ≤ -a ↔ a ≤ f x
      exact neg_le_neg_iff)
  exact e.locallyPathConnectedSpace

end Poincare4D.ActualFiniteBoundaryComponentSelection
