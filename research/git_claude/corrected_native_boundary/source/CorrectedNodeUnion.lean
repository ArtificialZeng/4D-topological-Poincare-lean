import CorrectedNodeUnionTarget
import CorrectedNodeBoundary

/-!
# CL-CORRECTED-NATIVE-BOUNDARY, checkpoint 3: the BlockUnion physical boundary

We prove the frozen `blockUnionBoundaryTarget`. On the EXISTING corrected infinite edge quotient,
the physical boundary assembled from the original node boundaries is exactly the
`InfiniteCorrected.homeomorph` preimage of the literal root boundary.

Inputs, none rebuilt:
* `BlockUnion T` is a quotient of the literal block sum, so every point is some
  `blockIn T d v p`;
* `InfiniteCorrected.homeomorph_block` holds by `rfl`;
* checkpoint 2, `nodeBoundary`.

`rootOuter_mem_correctedPhysicalBoundary` records that the WHOLE root attaching torus lies in this
physical boundary, through `homeomorph_root_outer`. A later corrected retained space must therefore
delete the physical boundary except the open root attaching region, exactly as the raw
`CoreCassonTarget.retainedSet` does. That space, its openness/charts and any raw/corrected comparison
are NOT constructed here.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedNativeBoundary

open Set Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn homeomorph Complement)

/-- **Checkpoint 3.** The BlockUnion physical boundary equality. -/
theorem blockUnionBoundary : blockUnionBoundaryTarget := by
  intro T
  ext x
  constructor
  · intro hx
    obtain ⟨d, v, p, hp, rfl⟩ : ∃ (d : ℕ) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)),
        p ∈ nodeKeptBoundary T d v ∧ blockIn T d v p = x := by
      obtain ⟨d, hd⟩ := mem_iUnion.mp hx
      obtain ⟨v, hv⟩ := mem_iUnion.mp hd
      obtain ⟨p, hp, he⟩ := hv
      exact ⟨d, v, p, hp, he⟩
    change ((homeomorph T (blockIn T d v p) : CassonDesignRealization.ArbitraryTree.RootHandle T)) ∈
      compactBoundary (T.kinkCount 0 (rootVertex T))
    rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block]
    exact (nodeBoundary T d v p).2 hp
  · intro hx
    induction x using Quotient.inductionOn with
    | h y =>
      rcases y with ⟨⟨d, v⟩, p⟩
      have hb : CassonDesignRealization.ArbitraryTree.nodeBlock T d v p ∈
          compactBoundary (T.kinkCount 0 (rootVertex T)) := by
        have h := hx
        change ((homeomorph T (blockIn T d v p) : CassonDesignRealization.ArbitraryTree.RootHandle T)) ∈
          compactBoundary (T.kinkCount 0 (rootVertex T)) at h
        rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block] at h
        exact h
      exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨v, p, (nodeBoundary T d v p).1 hb, rfl⟩⟩

/-- The whole root attaching torus lies in the corrected physical boundary. -/
theorem rootOuter_mem_correctedPhysicalBoundary (T : LevelTree)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    blockIn T 0 (rootVertex T)
        (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a) ∈
      correctedPhysicalBoundary T := by
  rw [blockUnionBoundary T]
  change ((homeomorph T (blockIn T 0 (rootVertex T)
      (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a)) :
      CassonDesignRealization.ArbitraryTree.RootHandle T)) ∈
    compactBoundary (T.kinkCount 0 (rootVertex T))
  rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_root_outer]
  left
  exact mem_sphere_zero_iff_norm.mp a.1.property

end Poincare4D.CorrectedNativeBoundary
