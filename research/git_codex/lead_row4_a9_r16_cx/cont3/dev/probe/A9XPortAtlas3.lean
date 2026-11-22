import A9XNativeChart

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock region disjoint_regions
  isClosedEmbedding_nodeBlock)

private theorem strictNative_mem_region {Q : LevelTree} (a : PortIndex Q 1)
    (z : strictStrip) : strictNative a z ∈ region Q 1 a.1 := by
  exact ⟨_, rfl⟩

theorem strictNative_read_index {Q : LevelTree} (a b : PortIndex Q 1)
    (z w : strictStrip) (h : strictNative a z = strictNative b w) : a = b := by
  have hv : a.1 = b.1 := by
    by_contra hn
    exact disjoint_left.mp (disjoint_regions Q 1 hn)
      (strictNative_mem_region a z) (h ▸ strictNative_mem_region b w)
  rcases a with ⟨v,i⟩
  rcases b with ⟨v',j⟩
  change v = v' at hv
  subst v'
  have hloc := (isClosedEmbedding_nodeBlock Q 1 v).injective h
  have he := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion (Q.sign 1 v)).injective hloc
  have hij : i = j := congrArg Sigma.fst he
  subst j
  rfl

theorem strictNativeChart_target {Q : LevelTree} (a : PortIndex Q 1) :
    (strictNativeChart a).target = range (strictNative a) := by
  ext x
  constructor
  · intro hx
    let z := (strictNativeChart a).symm x
    have hz := (strictNativeChart a).map_target hx
    rw [strictNativeChart_source] at hz
    refine ⟨⟨z,hz⟩,?_⟩
    rw [← strictNativeChart_apply]
    exact (strictNativeChart a).right_inv hx
  · rintro ⟨z,rfl⟩
    rw [← strictNativeChart_apply]
    apply (strictNativeChart a).map_source
    rw [strictNativeChart_source]
    exact z.property

theorem strictNativeChart_disjoint {Q : LevelTree} {a b : PortIndex Q 1}
    (hab : a ≠ b) : Disjoint (strictNativeChart a).target (strictNativeChart b).target := by
  rw [strictNativeChart_target,strictNativeChart_target]
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,hz⟩ ⟨w,hw⟩
  exact hab (strictNative_read_index a b z w (hz.trans hw.symm))

def nativePortLocus (Q : LevelTree) : Set (Handle Q) :=
  ⋃ a : PortIndex Q 1, (strictNativeChart a).target

private def chartIndex {Q : LevelTree} (a₀ : PortIndex Q 1) (x : Handle Q) : PortIndex Q 1 := by
  classical
  exact if h : x ∈ nativePortLocus Q then Classical.choose (mem_iUnion.mp h) else a₀

private theorem mem_chartIndex {Q : LevelTree} (a₀ : PortIndex Q 1) {x : Handle Q}
    (hx : x ∈ nativePortLocus Q) : x ∈ (strictNativeChart (chartIndex a₀ x)).target := by
  simpa only [chartIndex,dite_eq_left hx] using (Classical.choose_spec (mem_iUnion.mp hx))

private theorem chartIndex_eq {Q : LevelTree} (a₀ : PortIndex Q 1) {a : PortIndex Q 1}
    {x : Handle Q} (hx : x ∈ (strictNativeChart a).target) : chartIndex a₀ x = a := by
  by_contra hn
  exact disjoint_left.mp (strictNativeChart_disjoint hn)
    (mem_chartIndex a₀ (mem_iUnion.mpr ⟨a,hx⟩)) hx

private def indexChart {Q : LevelTree} (a : PortIndex Q 1) :
    OpenPartialHomeomorph (Handle Q) FourSpace := (strictNativeChart a).symm

private theorem native_transition {Q : LevelTree} (a b : PortIndex Q 1) {z : FourSpace}
    (hz : z ∈ (indexChart a).target ∩ (indexChart a).symm ⁻¹' (indexChart b).source) :
    (indexChart b ∘ (indexChart a).symm) =ᶠ[𝓝 z] id := by
  have ha := (indexChart a).map_target hz.1
  have hab : a = b := by
    by_contra hn
    exact disjoint_left.mp (strictNativeChart_disjoint hn) ha hz.2
  subst b
  apply Filter.eventuallyEq_of_mem ((indexChart a).open_target.mem_nhds hz.1)
  exact fun _ h => (indexChart a).right_inv h

/-- One oriented ambient atlas for the entire family of inward torus images. -/
def nativePortAtlas {Q : LevelTree} (a₀ : PortIndex Q 1) : OrientedCharts FourSpace (Handle Q) where
  regular := nativePortLocus Q
  open_regular := isOpen_iUnion fun a => (strictNativeChart a).open_target
  chart x := indexChart (chartIndex a₀ x)
  source_subset x := fun _ h => mem_iUnion.mpr ⟨chartIndex a₀ x,h⟩
  mem_source _ h := mem_chartIndex a₀ h
  smooth_transition x y := by
    intro z hz
    exact (contDiffAt_id.congr_of_eventuallyEq
      (native_transition (chartIndex a₀ x) (chartIndex a₀ y) hz)).contDiffWithinAt
  positive_transition x y z hz₁ hz₂ := by
    let P := indexChart (chartIndex a₀ x)
    let C := indexChart (chartIndex a₀ y)
    have ht : P z ∈ P.target ∩ P.symm ⁻¹' C.source := by
      refine ⟨P.map_source hz₁,?_⟩
      change P.symm (P z) ∈ C.source
      rwa [P.left_inv hz₁]
    show 0 < (fderiv ℝ (C ∘ P.symm) (P z)).toLinearMap.det
    rw [(native_transition (chartIndex a₀ x) (chartIndex a₀ y) ht).fderiv_eq,fderiv_id]
    change 0 < (LinearMap.id : FourSpace →ₗ[ℝ] FourSpace).det
    simp

theorem nativePortAtlas_chart {Q : LevelTree} (a₀ : PortIndex Q 1) {a : PortIndex Q 1}
    {x : Handle Q} (h : x ∈ (strictNativeChart a).target) :
    (nativePortAtlas a₀).chart x = (strictNativeChart a).symm := by
  change indexChart (chartIndex a₀ x) = indexChart a
  rw [chartIndex_eq a₀ h]

end Poincare4D.A9X
