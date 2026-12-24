import Submission.P4D.Port436
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UnitInterval

noncomputable section

/-! The max-subordinate functions used in Milnor, Microbundles I, Lemma 6.9
(printed page 68). The family is produced from an arbitrary open cover using
native paracompact refinement, shrinking and Urysohn bump coverings. -/

namespace PunctureSmoothing.MicrobundleHomotopy

open Set Topology

/-- A paracompact Hausdorff base admits max-subordinate functions for any indexed
open cover. In fact at every point some function is identically one nearby.
The closed cover and the locally finite closed supports are constructed, not inputs. -/
theorem exists_subordinate_max_functions
    {ι B : Type*} [TopologicalSpace B] [T2Space B] [ParacompactSpace B]
    (V : ι → Set B) (hV : ∀ i, IsOpen (V i)) (hcover : ⋃ i, V i = univ) :
    ∃ (lam : ι → C(B, unitInterval)) (C : ι → Set B),
      (∀ i, IsClosed (C i)) ∧ LocallyFinite C ∧ (⋃ i, C i = univ) ∧
      (∀ i, C i ⊆ V i) ∧ (∀ i b, b ∈ C i → lam i b = 1) ∧
      LocallyFinite (fun i ↦ tsupport (fun b ↦ (lam i b : ℝ))) ∧
      (∀ i, tsupport (fun b ↦ (lam i b : ℝ)) ⊆ V i) ∧
      ∀ b, ∃ i, ∀ᶠ x in 𝓝 b, lam i x = 1 := by
  obtain ⟨f, hf⟩ := BumpCovering.exists_isSubordinate isClosed_univ V hV
    (by rw [hcover])
  let lam : ι → C(B, unitInterval) := fun i ↦
    ⟨fun b ↦ ⟨f i b, f.nonneg i b, f.le_one i b⟩,
      (f i).continuous.subtype_mk (fun b ↦ ⟨f.nonneg i b, f.le_one i b⟩)⟩
  let C : ι → Set B := fun i ↦ {b | f i b = 1}
  have hCs (i : ι) : C i ⊆ tsupport (f i) := by
    intro b hb
    apply subset_closure
    change f i b ≠ 0
    rw [show f i b = 1 from hb]
    exact one_ne_zero
  refine ⟨lam, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isClosed_eq (f i).continuous continuous_const
  · exact f.locallyFinite_tsupport.subset hCs
  · apply iUnion_eq_univ_iff.mpr
    intro b
    exact ⟨f.ind b (mem_univ b), f.ind_apply b (mem_univ b)⟩
  · intro i
    exact (hCs i).trans (hf i)
  · intro i b hb
    exact Subtype.ext hb
  · simpa only [lam, ContinuousMap.coe_mk] using f.locallyFinite_tsupport
  · intro i
    simpa only [lam, ContinuousMap.coe_mk] using hf i
  · intro b
    refine ⟨f.ind b (mem_univ b), ?_⟩
    filter_upwards [f.eventuallyEq_one b (mem_univ b)] with x hx
    exact Subtype.ext hx

end PunctureSmoothing.MicrobundleHomotopy
