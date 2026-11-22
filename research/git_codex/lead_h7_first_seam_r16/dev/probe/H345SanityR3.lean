import H345LeavesR3
import H345HuntChecksR3
import H7SModelLeavesR3

/-! Scope of the shared active-model test and the exact residual belt conflict. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345.R3

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H1.Handle.H1F H2F H2R5 H3 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}

/-- An anchored ambient cover must populate unboundedly many chunks. -/
theorem no_cover_of_eventually_empty (R : OriginalRealization U) {Q : H67Source U}
    (C : ExchangeFamily Q) (bound : ℕ)
    (empty_after : ∀ i, bound ≤ i → (exchangedTriads C i).carrier = ∅) :
    ¬ AmbientCoverLeaf C := by
  intro cover
  have eq : (⋃ i : Fin bound, (exchangedTriads C i.val).carrier) = (univ : Set (W U)) := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := cover x
    have hlt : i < bound := by
      by_contra! h
      simp only [empty_after i h, mem_empty_iff_false] at hi
    exact mem_iUnion.mpr ⟨⟨i, hlt⟩, hi⟩
  have hW : IsCompact (univ : Set (W U)) := by
    rw [← eq]
    exact isCompact_iUnion fun i => (exchangedTriads C i.val).compact
  have surj : Function.Surjective R.top_retraction := by
    intro x
    refine ⟨ProperCobordism.top (U : Set P) x, ?_⟩
    exact congrArg (fun f : C(U, U) => f x) R.top_retracts
  have hc := hW.image R.top_retraction.continuous
  rw [image_univ, surj.range_eq] at hc
  obtain ⟨e⟩ := R.cap_euclidean
  have hE := hc.image e.continuous
  rw [image_univ, e.surjective.range_eq] at hE
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace Euclidean4))
    (isCompact_univ_iff.mp hE)

structure JointActiveModel (LabelsAdmissible : Diagram106Labels → Prop)
    (seed : OriginalRealization U) (labels : Diagram106Labels) where
  admissible : LabelsAdmissible labels
  h1 : H1LeavesR22 seed
  h2 : H2LeavesR2 seed labels
  h345 : H345LeafContractR3 seed labels
  h67 : H67LeafContractR3 seed labels
  output : AnchoredOutput seed
  layout : H2Read output labels
  middle : H345CertificateR3 layout
  active : ∃ i, Nonempty (Fin (middle.h3.T.Bconstructed i).count)
  chunks : ExchangeFamily middle.live.source
  incidence : H7S.R3.ExchangeIncidenceLeaf chunks
  cover : AmbientCoverLeaf chunks
  finite : LocalFinitenessLeaf chunks
  trajectory : H7S.R3.ProductTrajectoryLeaf chunks incidence cover finite
  occupied : ∀ i : Fin 3, Nonempty ((chunks i.val).triad.carrier)

theorem jointActiveModel_populated_unbounded {LabelsAdmissible : Diagram106Labels → Prop}
    (M : JointActiveModel LabelsAdmissible seed labels) (bound : ℕ) :
    ∃ i, bound ≤ i ∧ ((M.chunks i).triad.carrier).Nonempty := by
  by_contra! h
  have hempty (i : ℕ) (hi : bound ≤ i) : (exchangedTriads M.chunks i).carrier = ∅ :=
    h i hi
  exact no_cover_of_eventually_empty seed M.chunks bound hempty M.cover

/-- The forward trapped plus-orbit conflicts with the unchanged H5 belt
in the exact shared active frame. This refutes that branch of the test. -/
theorem jointActiveModel_no_trapped_plus {LabelsAdmissible : Diagram106Labels → Prop}
    (M : JointActiveModel LabelsAdmissible seed labels) :
    IsEmpty (ForwardTrappedPlus M.middle.h3) :=
  ⟨fun T => (h5Read_empty_of_forward_trapped_plus M.middle.h3 M.middle.h4
    T.i T.c T.s T.limit T.noncritical T.domain T.orbit T.tends
    T.continuous_height T.separates).false M.middle.h5⟩

theorem jointActiveModel_trapped_plus_empty (LabelsAdmissible : Diagram106Labels → Prop)
    (seed : OriginalRealization U) (labels : Diagram106Labels) :
    IsEmpty {M : JointActiveModel LabelsAdmissible seed labels //
      Nonempty (ForwardTrappedPlus M.middle.h3)} :=
  ⟨fun M => M.property.elim (jointActiveModel_no_trapped_plus M.val).false⟩

end Poincare4D.H345.R3

namespace Poincare4D.H7S.R3.Model
open Set Topology TopologicalSpace
open OriginalCountableMorseDecomposition Section10Skeleton ProperCobordism
open Poincare4D.H7S.Model (Base modelU Ambient)

/-- The model's even raw lower faces lie on the physical H2 bottom. -/
theorem even_model_raw_lower_subset_bottom (i : ℕ) (hi : i % 2 = 0) :
    (rawTriad i).lower ⊆ range (bottom (modelU : Set Base)) := by
  intro x hx
  let y : (system.Z i).lower := ⟨x, by
    change x ∈ (orientedTriad flipEven i (rawTriad i)).lower
    simpa [orientedTriad, even_unflipped i hi] using hx⟩
  exact ⟨baseOf modelMarks i y, ((modelRemainder.physical_root i y (baseOf modelMarks i y)).mpr
    ⟨rfl, modelRemainder.first_start i y hi⟩).symm⟩

theorem threeChunk_component_has_no_seed : IsEmpty (OriginalRealization modelU) := by
  constructor
  intro R
  obtain ⟨e⟩ := R.cap_euclidean
  have : CompactSpace (modelU : Set Base) := by
    change CompactSpace (Set.univ : Set Base)
    exact isCompact_iff_compactSpace.mp isCompact_univ
  have hm : IsCompact (e '' (Set.univ : Set (modelU : Set Base))) :=
    isCompact_univ.image e.continuous
  rw [image_univ, e.surjective.range_eq] at hm
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace Euclidean4))
    (isCompact_univ_iff.mp hm)

end Poincare4D.H7S.R3.Model
