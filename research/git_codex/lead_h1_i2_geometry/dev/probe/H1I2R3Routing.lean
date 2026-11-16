import H1I2R3Connected
import H1I2R3Representatives
import H1I2R3GenericBand
import H1I2R3DisjointPaths
import H1I2R3NetworkPaths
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

/-- The sole remaining geometric input is normalization of a GIVEN finite
family of side paths into disjoint exterior requests. Branch selection, old-tail
connectivity, uniform depth, common upper band and support separation are proved. -/
theorem netInjectiveRouting_of_disjointPaths (R : OriginalRealization U)
    (hDP : DisjointPaths U) : NetInjectiveRouting R := by
  classical
  letI : Fintype Side := { elems := {.bottom,.top}, complete := by intro s; cases s <;> simp }
  refine ⟨1,?_⟩
  intro m n hn X N hX hInv hdeep h htail
  have hInv1 : Inv1 X := hInv.1 (by omega)
  have hjoin : ∀ x y : X, Joined x y := neat_all_joined R N hInv1 h htail
  have hfinite := fun s : Side => finite_side_branches R N h htail s
  choose t ht using hfinite
  let I : Type := Σ s : Side, {a // a ∈ t s} × {b // b ∈ t s}
  let s : I → Side := fun i => i.1
  let p : I → W U := fun i => i.2.1.val.val.val
  let q : I → W U := fun i => i.2.2.val.val.val
  have hproj : ∀ i : I, JoinedIn
      ({w | R.inputs.level m < R.function w} ∩ sideSet U (s i)) (p i) (q i) := by
    intro i
    exact joined_side_above_level R m hdeep i.1 i.2.1.val i.2.2.val
      (hjoin i.2.1.val.val i.2.2.val.val)
  choose γ hγ using hproj
  obtain ⟨b,hb,hband⟩ := finite_paths_common_band_any R m h s p q γ hγ
  have hB : IsOpen (band R m b) :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  obtain ⟨j,A,hd,hAB,hlinks⟩ := hDP X N (band R m b) hB I s p q γ
    (fun i => ⟨i.2.1.val.val.property,i.2.2.val.val.property⟩) hband
  obtain ⟨A',hG,hdSupp,hSupp⟩ := requests_disjoint_supports A (band R m b) hB hd hAB
  have hlinks' (i : I) : JoinedIn (networkGraph X A' ∩ sideSet U (s i)) (p i) (q i) := by
    rw [hG]
    exact hlinks i
  refine ⟨b,hb,j,A',hdSupp,hSupp,?_⟩
  intro side x y hxy
  apply network_side_joined_of_old N A' side ?_ x y
  intro a b
  obtain ⟨u,hu,hau⟩ := ht side a
  obtain ⟨v,hv,hbv⟩ := ht side b
  let i : I := ⟨side,⟨u,hu⟩,⟨v,hv⟩⟩
  have hmid : JoinedIn (networkGraph X A' ∩ sideSet U side) u.val.val v.val.val := hlinks' i
  exact (old_side_joinedIn_network A' side a u hau).trans
    (hmid.trans (old_side_joinedIn_network A' side b v hbv).symm)

/-- Conditional on the explicitly frozen relative general-position input. -/
theorem networkLeaf_holds' (R : OriginalRealization U) (hDP : DisjointPaths U) : NetworkLeaf R :=
  networkLeaf_of_injectiveRouting R (netInjectiveRouting_of_disjointPaths R hDP)

theorem i2GeometryW_of_arc_disjointPaths (R : OriginalRealization U)
    (hArc : ArcSiteLeaf U) (hDP : DisjointPaths U) : i2GeometryW R :=
  i2GeometryW_of_arc_and_injectiveRouting R hArc (netInjectiveRouting_of_disjointPaths R hDP)
end Poincare4D.H1.Handle.H1I2
