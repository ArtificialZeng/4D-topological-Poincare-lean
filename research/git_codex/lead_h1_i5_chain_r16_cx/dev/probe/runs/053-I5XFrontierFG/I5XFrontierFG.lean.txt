import I5XCoverGenerators
import I5XHalfSpace

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Apply the finite cover argument on the compact open component of the
basepoint, then map its finite generating set by the actual inclusion. -/
theorem fundamentalGroup_fg_of_compact_halfSpace_chart {A : Type}
    [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [ChartedSpace (EuclideanHalfSpace 4) A] (x : A) :
    ∃ g : Finset (FundamentalGroup A x),
      Subgroup.closure (g : Set (FundamentalGroup A x)) = ⊤ := by
  classical
  let : LocallyPathConnectedSpace A := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) A
  let K : Opens A := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : LocallyPathConnectedSpace K := K.isOpen.locallyPathConnectedSpace
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : PathConnectedSpace K := PathConnectedSpace.of_locallyPathConnectedSpace
  let : ChartedSpace (EuclideanHalfSpace 4) K := TopologicalSpace.Opens.instChartedSpace K
  let y : K := ⟨x, mem_connectedComponent⟩
  obtain ⟨D⟩ := nonempty_finitePathCover_of_compact
    (fun z : K => halfSpace_chart_simplyConnected_neighborhood z)
  obtain ⟨g, hg⟩ := fundamentalGroup_generators_of_finitePathCover D y
  let f : C(K, A) := ⟨Subtype.val, continuous_subtype_val⟩
  let m : FundamentalGroup K y →* FundamentalGroup A x := FundamentalGroup.map f y
  have hm : Surjective m := by
    intro q
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep q.toPath
    have hpath (t : unitInterval) : γ t ∈ (K : Set A) := by
      change γ t ∈ connectedComponent x
      rw [← pathComponent_eq_connectedComponent]
      exact ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩
    let δ : Path y y :=
      ⟨⟨fun t => ⟨γ t, hpath t⟩, γ.continuous.subtype_mk _⟩,
        Subtype.ext γ.source, Subtype.ext γ.target⟩
    have hδ : δ.map f.continuous = γ := by
      apply Path.ext
      rfl
    refine ⟨.fromPath (.mk δ), ?_⟩
    exact congrArg FundamentalGroup.fromPath
      ((congrArg Path.Homotopic.Quotient.mk hδ).trans hγ)
  refine ⟨g.image m, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hg, Subgroup.map_top_of_surjective m hm]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem compactFrontierFGTarget_holds : compactFrontierFGTarget U := by
  intro X N hK x
  obtain ⟨Q⟩ := neatPieceTarget_of_level (fun _ N => neat_frontier_eq N) X N
  let : ChartedSpace (EuclideanHalfSpace 4) (frontier X) := Q.charts
  let : CompactSpace (frontier X) := isCompact_iff_compactSpace.mp hK
  exact fundamentalGroup_fg_of_compact_halfSpace_chart x

end Poincare4D.H1.Handle.I5X
