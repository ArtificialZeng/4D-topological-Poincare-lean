import ActualNativePhysicalNormal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism NativeComparisonTransport ActualRegularFootOpenCornerChart
open DifferentialGeometry.Manifold.RegularLevel DifferentialGeometry.Topology.Morse

/-- Open interior coordinates preserve the original signed height and
replace one free coordinate by a strictly positive unused physical normal. -/
def interiorHeightOpenCoordinates (a c : ℝ) :
    OpenPartialHomeomorph (ℝ×Euclidean4) OpenFootModel where
  toFun z := ((z.1-a,(splitFour z.2).2),
    ⟨max ((splitFour z.2).1+c) 0,by change 0≤max ((splitFour z.2).1+c) 0; exact le_max_right _ _⟩)
  invFun q := (a+q.1.1,splitFour.symm ((q.2:ℝ)-c,q.1.2))
  source := {z | 0<(splitFour z.2).1+c}
  target := {q | 0<(q.2:ℝ)}
  map_source' := by
    intro z hz
    change 0<max ((splitFour z.2).1+c) 0
    exact lt_max_of_lt_left hz
  map_target' := by
    intro q hq
    change 0<(splitFour (splitFour.symm ((q.2:ℝ)-c,q.1.2))).1+c
    rw [splitFour.apply_symm_apply]
    change 0<(q.2:ℝ)-c+c
    change 0<(q.2:ℝ) at hq
    linarith
  left_inv' := by
    intro z hz
    change (a+(z.1-a),splitFour.symm (max ((splitFour z.2).1+c) 0-c,(splitFour z.2).2))=z
    rw [max_eq_left hz.le]
    have h1 : a+(z.1-a)=z.1 := by ring
    have h2 : (splitFour z.2).1+c-c=(splitFour z.2).1 := by ring
    rw [h1,h2,splitFour.symm_apply_apply]
  right_inv' := by
    intro q hq
    have hpair : (a+q.1.1-a,(splitFour (splitFour.symm ((q.2:ℝ)-c,q.1.2))).2)=q.1 := by
      rw [splitFour.apply_symm_apply]
      have h : a+q.1.1-a=q.1.1 := by ring
      rw [h]
    have hn : max ((splitFour (splitFour.symm ((q.2:ℝ)-c,q.1.2))).1+c) 0=(q.2:ℝ) := by
      rw [splitFour.apply_symm_apply]
      change max ((q.2:ℝ)-c+c) 0=(q.2:ℝ)
      have h : (q.2:ℝ)-c+c=(q.2:ℝ) := by ring
      rw [h,max_eq_left (show 0≤(q.2:ℝ) from hq.le)]
    exact Prod.ext hpair (Subtype.ext hn)
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The actual interior IFT retains the original height on its entire
source. Only the given point is regular; no open window is assumed regular. -/
theorem exists_actual_interior_height_coordinates
    (g : CappedCylinder (U:Set P)→ℝ) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (w₀ : CappedCylinder (U:Set P)) (hi : nativeModel.IsInteriorPoint w₀)
    (hr : ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g w₀) :
    ∃ θ : PartialDiffeomorph nativeModel 𝓘(ℝ,ℝ×Euclidean4)
      (CappedCylinder (U:Set P)) (ℝ×Euclidean4) ∞,
      w₀∈θ.source ∧ (∀w∈θ.source,(θ w).1=g w) ∧ (θ w₀).2=0 := by
  let dg : (Euclidean4×EuclideanSpace ℝ (Fin 1))→L[ℝ] ℝ := mfderiv nativeModel 𝓘(ℝ,ℝ) g w₀
  have hdg : dg≠0 := hr
  have hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ) g w₀) :=
    ActualRegularMiddleLevelSmooth.real_clm_surjective dg hdg
  obtain ⟨φ,hφ,hgφ,hzero⟩ := exists_interior_submersion_coordinates hg hi hsurj
  let L : (Fin (Module.finrank ℝ (Euclidean4×EuclideanSpace ℝ (Fin 1))-
      Module.finrank ℝ ℝ)→ℝ) ≃L[ℝ] Euclidean4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean4])
  let A := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L
  let θ := φ.trans (sliceAffine A (0 : ℝ×Euclidean4)).toPartialDiffeomorph
  refine ⟨θ,⟨hφ,mem_univ _⟩,?_,?_⟩
  · intro w hw
    change (φ w).1+0=g w
    simpa only [add_zero] using hgφ w hw.1
  · change L (φ w₀).2+0=0
    rw [hzero,map_zero,zero_add]

end Poincare4D.ActualCompactSlabCorners
