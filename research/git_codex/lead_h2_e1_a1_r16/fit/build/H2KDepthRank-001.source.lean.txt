import H2KActualBoxes
import H2KBevel

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Every point on the chosen support box has both independent depth
directions, including the transitions of the side and endpoint marks. -/
theorem ActualRidgeBox.depth_rank {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole}
    {C : Set (W U)} (B : ActualRidgeBox O i j C) {x : W U} (hx : x ∈ B.boxContainer) :
    Surjective (mfderiv nativeModel ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,ℝ)))
      (fun y => (B.depths.cut y,ridgeDepth O i j.1 y)) x) := by
  let f := B.depths.cut
  let g := ridgeDepth O i j.1
  have hf := (B.depths.smooth x).mdifferentiableAt (by simp)
  have hg := (ridgeDepth_smooth O i j.1 x).mdifferentiableAt (by simp)
  rw [mfderiv_prodMk hf hg]
  intro p
  let v := B.cutAxis x
  let w := B.endAxis x
  have hv := B.cutAxis_read x hx
  have hw := B.endAxis_read x hx
  refine ⟨p.1 • v + p.2 • w,?_⟩
  apply Prod.ext
  · change mvfderiv nativeModel f x (p.1 • v+p.2 • w) = p.1
    rw [map_add,map_smul,map_smul,hv.1,hw.1]
    simp
  · change mvfderiv nativeModel g x (p.1 • v+p.2 • w) = p.2
    rw [map_add,map_smul,map_smul,hv.2,hw.2]
    simp

/-- The whole planar side band, at any nonnegative side depth, has
unit descent in its longitudinal coordinate. -/
theorem bevelSide_unit_derivative {r n h : ℝ} (hr : 0 < r) (hn : 0 ≤ n) :
    HasDerivAt (fun t : ℝ => (bevelCoordinates r (bevelPoint r (n,h-t))).2) (-1) 0 := by
  have he : (fun t : ℝ => (bevelCoordinates r (bevelPoint r (n,h-t))).2) = fun t => h-t :=
    funext fun t => congrArg Prod.snd (bevelCoordinates_read hr hn)
  rw [he]
  exact (hasDerivAt_id (0:ℝ)).const_sub h

end Poincare4D.H2K
