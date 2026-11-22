import H2KRidgeDepth
import H2KProductFlow

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem axisAreaOpen (f g : W U → ℝ) (v : ℝ × ℝ) :
    IsOpen {x | LocalAxisFields f g v {x}} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨A,hA,V,hV,hreads⟩ := hx x rfl
  refine Filter.mem_of_superset (interior_mem_nhds.2 hA) ?_
  intro y hy z hz
  have he : z = y := hz
  subst z
  exact ⟨A,mem_interior_iff_mem_nhds.1 hy,V,hV,hreads⟩

structure ActualRidgeBox (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) (C : Set (W U)) where
  depths : RidgeDepthData O i j C
  scale : ℝ
  scale_pos : 0 < scale
  boxContainer : Set (W U)
  compact : IsCompact boxContainer
  within : boxContainer ⊆ interior C
  localBox : ProductFlowData (fun x => (depths.cut x,ridgeDepth O i j.1 x))
    (ridgeAt O i j) boxContainer scale
  cutAxis : NativeField U
  endAxis : NativeField U
  cutAxis_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x => (⟨x,cutAxis x⟩ : TangentBundle nativeModel (W U)))
  endAxis_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x => (⟨x,endAxis x⟩ : TangentBundle nativeModel (W U)))
  cutAxis_read : ∀ x ∈ boxContainer, cutAxis x ∈ axisRead depths.cut (ridgeDepth O i j.1) (1,0) x
  endAxis_read : ∀ x ∈ boxContainer, endAxis x ∈ axisRead depths.cut (ridgeDepth O i j.1) (0,1) x

/-- The two fields construct the entire multi-component normal product of
a positive cut/end ridge inside the actual certified clearance. -/
theorem actualRidgeBox_nonempty (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (hn : 0 < cutIndex O i j.2) {C : Set (W U)}
    (hC : IsCompact C) (hCG : C ⊆ germRegion O i j)
    (hrC : ridgeAt O i j ⊆ interior C) :
    Nonempty (ActualRidgeBox O i j C) := by
  let K := ridgeAt O i j
  have hK : IsCompact K := ridgeAt_compact O i j
  have hEnds : Disjoint C (cylinderBoundary U) := by
    refine disjoint_left.2 fun x hx hb => ?_
    have hp := ((germRegion_clear O i j) (hCG hx)).1
    change level U x ∈ Ioo (3*squeezeScale O i/8) (1-3*squeezeScale O i/8) at hp
    have hr := squeezeScale_pos O i
    have hh : 0 < physicalDepth x := by
      change 0 < level U x * (1-level U x)
      exact mul_pos (by linarith [hp.1]) (by linarith [hp.2])
    exact hh.ne' ((physicalDepth_zero_iff x).2 hb)
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨D⟩ := ridgeDepthData_nonempty O i j hC hCG hrC
  let f := D.cut
  let g := ridgeDepth O i j.1
  let A := {x | LocalAxisFields f g (1,0) {x}} ∩ {x | LocalAxisFields f g (0,1) {x}}
  have hA : IsOpen A := (axisAreaOpen _ _ _).inter (axisAreaOpen _ _ _)
  have hKA : K ⊆ A := fun x hx =>
    ⟨fun _ hz => D.local_axis (1,0) _ ((show _ = x from hz).symm ▸ hx),
      fun _ hz => D.local_axis (0,1) _ ((show _ = x from hz).symm ▸ hx)⟩
  obtain ⟨L,hL,hKL,hLA⟩ := exists_compact_between hK (hA.inter isOpen_interior)
    (fun x hx => ⟨hKA hx,hrC hx⟩)
  have hLC : L ⊆ interior C := hLA.trans inter_subset_right
  obtain ⟨V,hV,hVC,hVcmp,hVR⟩ := axisField_of_local seed (1,0)
    hL.isClosed isOpen_interior hC hLC interior_subset
      (fun x hx => (hLA hx).1.1 x rfl)
  obtain ⟨W',hW',hWC,hWcmp,hWR⟩ := axisField_of_local seed (0,1)
    hL.isClosed isOpen_interior hC hLC interior_subset
      (fun x hx => (hLA hx).1.2 x rfl)
  obtain ⟨F⟩ := nativeFlowFamily_exists V hV hVcmp (hEnds.mono_left hVC)
  obtain ⟨H⟩ := nativeFlowFamily_exists W' hW' hWcmp (hEnds.mono_left hWC)
  obtain ⟨a,ha,C',hC',hC'L,⟨B⟩⟩ := productFlowData_of_axes D.smooth (ridgeDepth_smooth O i j.1)
    hK (ridgeAt_nonempty O i j hn) isOpen_interior hKL
    (fun x hx => D.zero_iff x (interior_subset (hLC (interior_subset hx)))) F H
    (fun x hx => hVR x (interior_subset hx)) (fun x hx => hWR x (interior_subset hx))
  exact ⟨⟨D,a,ha,C',hC',hC'L.trans (interior_subset.trans hLC),B,V,W',hV,hW',
    fun x hx => hVR x (interior_subset (hC'L hx)),
    fun x hx => hWR x (interior_subset (hC'L hx))⟩⟩

end Poincare4D.H2K
