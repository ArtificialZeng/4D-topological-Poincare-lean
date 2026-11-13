import BetaLocalizationTarget
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaLocalization

/-- Scalar walls and compact layers ARE automatic on the punctured compact
metric target. This does not claim the walls are tame sphere boundaries. -/
theorem scalar_layers {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (V : Set Y) (hV : IsOpen V) (N : Set Y) (hN : N.Countable) :
    ∃ G : LayerCover ↥V, ∀ n, Disjoint (G.wall n) (Subtype.val ⁻¹' N) := by
  obtain ⟨d⟩ := AnnularLayers.scalarBandCover_exists V hV N hN
  let B : ℕ → Set ↥V := fun n => Subtype.val ⁻¹' d.band n
  let W : ℕ → Set ↥V := fun n => Subtype.val ⁻¹' d.wall n
  have hc : ∀ n, IsCompact (B n) := by
    intro n
    letI : CompactSpace ↥(d.band n) := isCompact_iff_compactSpace.1 (d.compact_band n)
    let f : ↥(d.band n) → ↥V := fun x => ⟨x,d.inside n x.2⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have he : f '' univ = B n := by
      ext y
      constructor
      · rintro ⟨x,_,rfl⟩; exact x.2
      · intro hy
        exact ⟨⟨y,hy⟩,mem_univ _,Subtype.ext rfl⟩
    rw [← he]
    exact isCompact_univ.image hf
  have hcover : ⋃ n, B n = univ := by
    ext y
    constructor
    · exact fun _ => mem_univ _
    · intro _
      have hy : (y : Y) ∈ ⋃ n, d.band n := by rw [d.cover]; exact y.2
      obtain ⟨n,hn⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨n,hn⟩
  let G : LayerCover ↥V := ⟨B,W,
    fun n => (d.closed_band n).preimage continuous_subtype_val,hc,hcover,d.locallyFinite,
    fun i j hij y hy => d.overlap i j hij hy⟩
  refine ⟨G,fun n => ?_⟩
  exact (d.avoid n).preimage Subtype.val

/-- Finite-large-fiber control supplies the countable exceptional values for
scalar walls, retaining the precise frozen sphere map. -/
theorem beta_scalar_layers
    {L : FiniteBranchingPlumbingTower.LevelTree} {D : PlacementContract.SBDefiningData L}
    (B : ActualBetaDesign.BetaPresentation D) (hB : ActualBetaDesign.betaSphereControlTarget B) :
    ∃ (s : OnePoint B.Interior ≃ₜ DiagramSphere)
      (t : B.SphereQuotient ≃ₜ DiagramSphere)
      (G : LayerCover ↥({ActualBetaDesign.betaSphereMap B s t (s (OnePoint.infty))}ᶜ : Set DiagramSphere)),
      ∀ n, Disjoint (G.wall n) (Subtype.val ⁻¹' SingularValues (ActualBetaDesign.betaSphereMap B s t)) := by
  obtain ⟨s,t,hnull,_,_⟩ := hB
  obtain ⟨G,hG⟩ := scalar_layers
    ({ActualBetaDesign.betaSphereMap B s t (s OnePoint.infty)}ᶜ : Set DiagramSphere)
    isClosed_singleton.isOpen_compl _ (BetaSphereBridge.beta_countable_of_finite_large _ hnull)
  exact ⟨s,t,G,hG⟩
end Poincare4D.BetaLocalization
