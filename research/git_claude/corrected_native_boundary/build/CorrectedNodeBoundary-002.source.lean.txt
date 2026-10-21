import CorrectedNodeBoundaryTarget
import CorrectedNativeBoundary
import NodeBoundaryTrace

/-!
# CL-CORRECTED-NATIVE-BOUNDARY, checkpoint 2: the signed node-block boundary law

We prove the frozen `nodeBoundaryTarget`:

  `nodeBlock T d v p ∈ compactBoundary (rootN T) ↔ p ∈ nodeKeptBoundary T d v`.

Inputs, all existing and none rebuilt:
* checkpoint 1, `parentBoundary` (this scope): the parent boundary law for `ArbitraryTree.block`;
* `ActualBoundaryTrace.nodeEmbedding_zero_mem_iff` and `nodeEmbedding_mem_boundary_iff`
  (`actual_4d_boundary_trace/NodeBoundaryTrace.lean`, built on the whole closed cap law
  `CapBoundaryTrace.cap_mem_boundary_iff`). For depth `d + 1`, a node point is on the root boundary
  exactly at its own coface, i.e. normal norm `= normalRadius`;
* `ArbitraryTree.block_outer` with injectivity of `block`. On the parent, the open part of the
  literal outer torus is exactly the open incoming trace (`block_incoming_iff`).

The new finite step is `block_normal_iff`. A parent point has block normal on the normal circle
iff it is a parent boundary point off both the open outgoing and the open incoming traces.

`outgoingOpen_eq_rescaled` also records that the outgoing traces are the same set for every
child-count normalization `count`. This is the form in which the actual tree edges use them.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedNativeBoundary

open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)

variable {n : ℕ}

/-- On the whole parent, the open part of the literal outer torus is exactly the open incoming trace. -/
theorem block_incoming_iff (sign : Fin n → Bool) (p : FiniteKinkPlumbing.Space sign) :
    (‖((CassonDesignRealization.ArbitraryTree.block sign p).1 : Plane)‖ =
        FiniteKinkPorts.outerRadius n ∧
      ‖((CassonDesignRealization.ArbitraryTree.block sign p).2 : Plane)‖ < normalRadius) ↔
      p ∈ incomingOpen sign := by
  constructor
  · rintro ⟨h1, h2⟩
    let a : FiniteKinkPorts.OuterTorus n :=
      (⟨((CassonDesignRealization.ArbitraryTree.block sign p).1 : Plane),
        mem_sphere_zero_iff_norm.mpr h1⟩, (CassonDesignRealization.ArbitraryTree.block sign p).2)
    have he : CassonDesignRealization.ArbitraryTree.block sign
        (FiniteCorrectedOuterMark.correctedMark sign a) =
        CassonDesignRealization.ArbitraryTree.block sign p := by
      rw [CassonDesignRealization.ArbitraryTree.block_outer]
    exact ⟨a, h2, (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_block sign).injective he⟩
  · rintro ⟨a, ha, rfl⟩
    rw [CassonDesignRealization.ArbitraryTree.block_outer]
    exact ⟨mem_sphere_zero_iff_norm.mp a.1.property, ha⟩

/-- **The finite node step.** The block normal is on the normal circle iff the parent point is a
parent boundary point off both the open outgoing and the open incoming traces. -/
theorem block_normal_iff (sign : Fin n → Bool) (p : FiniteKinkPlumbing.Space sign) :
    ‖((CassonDesignRealization.ArbitraryTree.block sign p).2 : Plane)‖ = normalRadius ↔
      p ∈ FiniteKinkBoundary.boundarySet sign ∧ p ∉ outgoingOpen sign ∧ p ∉ incomingOpen sign := by
  have h := parentBoundary n sign p
  rw [← block_incoming_iff]
  have hle := mem_closedBall_zero_iff.mp (CassonDesignRealization.ArbitraryTree.block sign p).2.property
  change (_ ∨ _) ↔ _ at h
  constructor
  · intro hn
    obtain ⟨hb, ho⟩ := h.1 (Or.inr hn)
    refine ⟨hb, ho, fun hi => ?_⟩
    have h2 := hi.2
    rw [hn] at h2
    exact lt_irrefl _ h2
  · rintro ⟨hb, ho, hi⟩
    rcases h.2 ⟨hb, ho⟩ with h1 | h2
    · by_contra hne
      exact hi ⟨h1, lt_of_le_of_ne hle hne⟩
    · exact h2

/-- The outgoing open traces are the same for every child-count normalization. -/
theorem outgoingOpen_eq_rescaled (sign : Fin n → Bool) (count : Fin n → ℕ) :
    outgoingOpen sign =
      ⋃ k : Fin n, CoreFramedTubeBridge.explicitAttachMap sign count k ''
        {a : FiniteKinkPorts.OuterTorus (count k) | ‖(a.2 : Plane)‖ < normalRadius} := by
  ext p
  simp only [outgoingOpen, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨k, a, ha, rfl⟩
    refine ⟨k, (CassonMarkedFamily.Arbitrary.traceRescale (count k)).symm a, ?_, ?_⟩
    · have hn : (((CassonMarkedFamily.Arbitrary.traceRescale (count k)).symm a).2 : Plane) =
          (a.2 : Plane) := by
        have h := congrArg (fun z : FiniteKinkPorts.OuterTorus 0 => (z.2 : Plane))
          ((CassonMarkedFamily.Arbitrary.traceRescale (count k)).apply_symm_apply a)
        exact h
      rw [hn]
      exact ha
    · rw [CassonMarkedFamily.Arbitrary.explicitAttachMap_rescale, Homeomorph.apply_symm_apply]
  · rintro ⟨k, a, ha, rfl⟩
    exact ⟨k, CassonMarkedFamily.Arbitrary.traceRescale (count k) a, ha,
      (CassonMarkedFamily.Arbitrary.explicitAttachMap_rescale sign count k a).symm⟩

/-- **Checkpoint 2.** The signed node-block boundary law, for every tree, depth, vertex and point. -/
theorem nodeBoundary : nodeBoundaryTarget := by
  intro T d v p
  cases d with
  | zero =>
    have h := ActualBoundaryTrace.nodeEmbedding_zero_mem_iff T v
      (CassonDesignRealization.ArbitraryTree.block (T.sign 0 v) p)
    have hp := parentBoundary _ (T.sign 0 v) p
    exact h.trans (hp.trans ⟨fun hq => ⟨hq.1, hq.2, fun h0 => absurd rfl h0⟩,
      fun hq => ⟨hq.1, hq.2.1⟩⟩)
  | succ d =>
    have h := ActualBoundaryTrace.nodeEmbedding_mem_boundary_iff T d v
      (CassonDesignRealization.ArbitraryTree.block (T.sign (d + 1) v) p)
    have hc : CassonDesignRealization.ArbitraryTree.block (T.sign (d + 1) v) p ∈
        range (ActualSignedRamifiedDesignBridge.cofaceParam (T.kinkCount (d + 1) v)) ↔
        ‖((CassonDesignRealization.ArbitraryTree.block (T.sign (d + 1) v) p).2 : Plane)‖ =
          normalRadius := by
      constructor
      · rintro ⟨a, ha⟩
        rw [← ha]
        exact ActualMultiChildFramed.cofaceParam_normal _ a
      · exact ActualBoundaryTrace.mem_range_cofaceParam_of_normal _
    exact h.trans (hc.trans ((block_normal_iff _ p).trans
      ⟨fun hq => ⟨hq.1, hq.2.1, fun _ => hq.2.2⟩,
        fun hq => ⟨hq.1, hq.2.1, hq.2.2 (Nat.succ_ne_zero d)⟩⟩))

end Poincare4D.CorrectedNativeBoundary
