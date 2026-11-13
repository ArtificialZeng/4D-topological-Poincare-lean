import CompactCarrierTarget

set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.CompactCarrierStage
open ProperCobordism OriginalCountableMorseDecomposition CountableBufferedAttachments

/-- Pull the compact carrier back through the homeomorphism of one original stage. -/
theorem compactCarrierStageTarget_holds : compactCarrierStageTarget := by
  intro P _ _ _ _ U R Z hZ
  obtain ⟨n, hn⟩ := R.exhaustion.exists_superset_of_isCompact hZ
  let i : Z → {x : CappedCylinder (U : Set P) | R.function x ≤ R.inputs.level n} :=
    fun z => ⟨z.val, by
      rw [← R.exhaustion_eq n]
      exact hn z.property⟩
  let H := (stages R.inputs R.data.smooth R.data.sublevels
    R.bottom_baseline R.top_baseline n).homeo
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  have hi_cont : Continuous i := continuous_subtype_val.subtype_mk _
  have hi_inj : Injective i := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg
      (fun w : {x : CappedCylinder (U : Set P) | R.function x ≤ R.inputs.level n} => w.val) hxy
  have hi : IsClosedEmbedding i := hi_cont.isClosedEmbedding hi_inj
  refine ⟨n, H.symm ∘ i, H.symm.isClosedEmbedding.comp hi, ?_⟩
  intro z
  rw [R.point]
  exact congrArg Subtype.val (H.apply_symm_apply (i z))

end Poincare4D.CompactCarrierStage
