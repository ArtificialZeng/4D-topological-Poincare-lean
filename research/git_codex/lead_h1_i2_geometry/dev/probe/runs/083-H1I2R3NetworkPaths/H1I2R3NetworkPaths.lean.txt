import H1I2NetRouting
import H1I2NetCoreFacts
import H1I2NetFrontier
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem old_side_joinedIn_network {X : Set (W U)} {j : ℕ} (A : Fin j → ArcRequest X)
    (s : Side) (x y : {w : X | w.val ∈ sideSet U s}) (hxy : Joined x y) :
    JoinedIn (networkGraph X A ∩ sideSet U s) x.val.val y.val.val := by
  refine ⟨hxy.somePath.map (continuous_subtype_val.comp continuous_subtype_val),?_⟩
  intro t
  exact ⟨Or.inl (hxy.somePath t).val.property,(hxy.somePath t).property⟩

theorem network_side_reaches_old {X : Set (W U)} (N : NeatFrontier U X) {j : ℕ}
    (A : Fin j → ArcRequest X) (s : Side) :
    ∀ y : {w : networkGraph X A | w.val ∈ sideSet U s},
      ∃ z : {w : X | w.val ∈ sideSet U s},
        JoinedIn (networkGraph X A ∩ sideSet U s) y.val.val z.val.val := by
  letI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by simp⟩)
  intro y
  rcases y.val.property with hy | hy
  · exact ⟨⟨⟨y.val.val,hy⟩,y.property⟩,Path.refl _,fun _ => ⟨y.val.property,y.property⟩⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have hV : range (A i).path ⊆ sideSet U s := by
      rcases arcStratum_uniform (U := U) (A i).placement (A i).not_mixed s with hs | hs
      · exact (A i).in_stratum.trans hs
      · exact False.elim (Set.disjoint_left.mp hs ((A i).in_stratum hi) y.property)
    have hsrc : (A i).source ∈ sideSet U s := hV ⟨0,(A i).path.source⟩
    let z : {w : X | w.val ∈ sideSet U s} :=
      ⟨⟨(A i).source,(neat_isClosed N).frontier_subset (A i).source_frontier⟩,hsrc⟩
    refine ⟨z,?_⟩
    exact ((isPathConnected_range (A i).path.continuous).joinedIn _ hi _
      ⟨0,(A i).path.source⟩).mono
      (fun _ hw => ⟨Or.inr (mem_iUnion.mpr ⟨i,hw⟩),hV hw⟩)

theorem network_side_joined_of_old {X : Set (W U)} (N : NeatFrontier U X) {j : ℕ}
    (A : Fin j → ArcRequest X) (s : Side)
    (hold : ∀ x y : {w : X | w.val ∈ sideSet U s},
      JoinedIn (networkGraph X A ∩ sideSet U s) x.val.val y.val.val) :
    ∀ x y : {w : networkGraph X A | w.val ∈ sideSet U s}, Joined x y := by
  intro x y
  obtain ⟨a,hxa⟩ := network_side_reaches_old N A s x
  obtain ⟨b,hyb⟩ := network_side_reaches_old N A s y
  have hp := hxa.trans ((hold a b).trans hyb.symm)
  let k : (networkGraph X A ∩ sideSet U s : Set (W U)) →
      {w : networkGraph X A | w.val ∈ sideSet U s} :=
    fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
  have hk : Continuous k := (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact hp.joined_subtype.map hk
end Poincare4D.H1.Handle.H1I2
