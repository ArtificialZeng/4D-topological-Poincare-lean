import CutOpposingSelfTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing

/-- Restrict actual original ordered pairs before taking physical double images. -/
theorem double_images_source_mono {X : Type} (f : ℂ → X) {C K : Set ℂ}
    (hSub : C⊆K) : doublePointImages f C⊆doublePointImages f K := by
  rintro q ⟨u,⟨p,hp,rfl⟩,rfl⟩
  exact ⟨p.1,⟨p,⟨hSub hp.1,hSub hp.2.1,hp.2.2⟩,rfl⟩,rfl⟩

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {cap g : ℂ → X} {S K : Set ℂ} {x y : ℂ} {q : X}

/-- For the opposing sheet, the RIGHT original coordinate is the source
parameter. No left-sheet formula or generic rank-to-injectivity shortcut. -/
theorem mixed_right_injective (P : IsolatedMixedPlumbing cap g S K x y q) :
    InjOn g (K∩g ⁻¹' P.neighborhood) := by
  intro u hu v hv heq
  have hcoords : ((0:ℂ),u-y)=(0,v-y) :=
    (P.right_entire_axis u hu.1 hu.2).symm.trans
      ((congrArg P.plumbing.normalForm.chart heq).trans (P.right_entire_axis v hv.1 hv.2))
  have h := congrArg Prod.snd hcoords
  simpa only [sub_add_cancel] using congrArg (fun z : ℂ => z+y) h

/-- Actual g-self centers cannot enter an existing mixed neighborhood on the
right sheet, even though old Q has the whole old K as right source. -/
theorem right_self_image_not_mem_mixed
    (P : IsolatedMixedPlumbing cap g S K x y q) (z : X)
    (hz : z∈doublePointImages g K) : z∉P.neighborhood := by
  rcases hz with ⟨u,⟨p,hp,rfl⟩,rfl⟩
  intro hN
  have hN' : g p.2∈P.neighborhood := hp.2.2.2 ▸ hN
  exact hp.2.2.1 (mixed_right_injective P ⟨hp.1,hN⟩ ⟨hp.2.1,hN'⟩ hp.2.2.2)

/-- The original cap avoidance and genuine mixed RIGHT-axis isolation SUPPLY
all obstacle disjointness for cut opposing self-images. No new original success
premise and no identification of old-K and cut-C whole-source cores. -/
theorem cut_self_obstacle_disjoint (C : Set ℂ) (hSub : C⊆K)
    (Q : FiniteMixedPlumbingFamily cap g S K)
    (hCap : Disjoint (cap '' S) (doublePointImages g K)) :
    Disjoint (doublePointImages g C)
      ((cap '' S)∪⋃ p : MixedPairs cap g S K, mixedCell (Q.localData p)) := by
  apply Set.disjoint_left.mpr
  intro z hz hObstacle
  have hOld := double_images_source_mono g hSub hz
  rcases hObstacle with hCapImage|hMixed
  · exact Set.disjoint_left.mp hCap hCapImage hOld
  · obtain ⟨p,hp⟩ := mem_iUnion.mp hMixed
    exact right_self_image_not_mem_mixed (Q.localData p) z hOld
      (mixedCell_subset_neighborhood (Q.localData p) hp)

end Poincare4D.ActualOriginalCutOpposingSelfPlumbing
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cut_self_obstacle_disjoint
