import GlobalPlaneTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3GlobalPlaneGerm
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalSourceCollar)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SupportedRounding (H K)


def coreStrip : Set (ℝ × ℝ) := {y | 6/64 < y.1 ∧ y.1 < 10/64}

lemma isOpen_coreStrip : IsOpen coreStrip :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)

/-- The region where a germ is asserted is nonempty, with the original central radius. -/
lemma center_mem_core : ((1/8,1/8) : ℝ × ℝ) ∈ readoutRect ∩ coreStrip := by
  norm_num [coreStrip, ActualC3NativeRadiusReadout.readoutRect]

/-- A native annulus norm bound on the actual source marking, not on a replacement disk. -/
lemma collar_norm_bounds (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ readoutRect) :
    FiniteKinkPorts.outerRadius m < ‖originalSourceCollar m true x‖ ∧
    ‖originalSourceCollar m true x‖ < (1+t₁)*FiniteKinkPorts.outerRadius m := by
  have ht0 := hx.1.1
  have ht1 := hx.1.2
  rw [ActualOriginalC3TransverseAssembly.originalSourceCollar_norm _ _ _ (by linarith)]
  have hR := FiniteKinkPorts.outerRadius_pos m
  change _ ∧ _ < (1+(1:ℝ)/4)*_
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
theorem globalPlaneGermTarget_holds : globalPlaneGermTarget := by
  intro T w hk
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨f,ψ,G,hf,hglue,hs,hv,hG,hzero,hK,hout,hends,hloc,hcoord⟩ :=
    ActualC3GlobalRounding.globalRoundingTarget_holds T w hk
  refine ⟨f,ψ,G,hf,hglue,hs,hv,hG,hzero,hK,hout,hends,hloc,hcoord,?_⟩
  intro x hx ht0 ht1
  obtain ⟨e,j,hex,heSub,heCollar,_,hreg,hcollar⟩ :=
    ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget_holds T w hk x hx
  let V : Set ℂ := e '' (e.source ∩ coreStrip)
  have hVopen : IsOpen V :=
    e.isOpen_image_of_subset_source (e.open_source.inter isOpen_coreStrip) inter_subset_left
  have hVmem : (ψ x : ℂ) ∈ V := by
    refine ⟨x,⟨hex,ht0,ht1⟩,?_⟩
    rw [heCollar x hex,hv x (ActualC3GlobalRounding.rect_subset_source ψ hs hx)]
  refine ⟨V,j,hVopen,hVmem,?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,⟨hy,_⟩,rfl⟩ := hz
    rw [heCollar y hy]
    exact collar_norm_bounds _ (heSub hy)
  · intro z hz
    obtain ⟨y,⟨hy,_⟩,rfl⟩ := hz
    exact hreg (e y) (e.map_source hy)
  · intro z hz
    obtain ⟨y,⟨hy,hstrip⟩,heyz⟩ := hz
    have hyr := heSub hy
    have hys := ActualC3GlobalRounding.rect_subset_source ψ hs hyr
    have hpoint : ψ y = z := Subtype.ext ((hv y hys).trans ((heCollar y hy).symm.trans heyz))
    calc
      G (1,z) = G (1,ψ y) := by rw [hpoint]
      _ = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
          (ActualC3SmoothCrease.creaseMap (ActualC3SmoothCrease.smoothCrease (1/1024)) y + readoutShift T w) := by
        rw [hloc 1 y hyr,ActualC3SupportedRounding.H_one_core y hstrip.1.le hstrip.2.le]
        rfl
      _ = j (originalSourceCollar (T.kinkCount 2 w) true y) := (hcollar y hy).symm
      _ = j (z : ℂ) := congrArg j ((heCollar y hy).symm.trans heyz)

end Poincare4D.ActualC3GlobalPlaneGerm
