import TorusLoops

/-!
# CL-ACTUAL-DISTINGUISHED-TORUS-PI1, CP3: the actual child torus map is a topological embedding

We prove the frozen optional qualification `childTorEmbeddingTarget`: `childTor T v j` is a topological
embedding into `T₃ − C₁₋₂`. It is the composite of:
- the face-B product torus `(u₁, u₂) ↦ (normalRadius • u₁, faceRadius • u₂)`, an embedding;
- the existing local plumbing homeomorphism `closedPlumbingHomeomorph`;
- the existing closed embedding `localInclusion`;
- `blockIn`, an embedding because `InfiniteCorrected.homeomorph` carries it to the closed embedding
  `nodeBlock` (`homeomorph_block`).
No T2, embedding or framing premise is added.

**Scope of the qualification.** This is the LOCAL Hopf torus: the product of the two normal circles of
the two sheets at the double point of kink `j`, in the actual corrected three-stage complement
(Freedman 1982 §2 local model). No correspondence with a global oriented smooth distinguished torus, and
no normal framing of it, is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.DistinguishedTorus

open Set Metric Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian


theorem isEmbedding_blockIn (T : LevelTree) (d : ℕ) (v : Vertex T d) : IsEmbedding (blockIn T d v) := by
  have h1 : IsEmbedding (fun p => (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T (blockIn T d v p) :
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T)) := by
    rw [← IsEmbedding.subtypeVal.of_comp_iff]
    have : (Subtype.val ∘ fun p => (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T (blockIn T d v p) :
        CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T)) =
        CassonDesignRealization.ArbitraryTree.nodeBlock T d v := by
      funext p
      exact CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block T d v p
    rw [this]
    exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T d v).isEmbedding
  exact (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T).isEmbedding.of_comp_iff.mp h1

theorem isEmbedding_circleAmbient : IsEmbedding circleAmbient := by
  have hc : IsEmbedding (fun u : Circle => (u : ℂ)) := IsEmbedding.subtypeVal
  have hs : ∀ r : ℝ, r ≠ 0 → IsEmbedding (fun z : ℂ => r • z) := fun r hr =>
    (Homeomorph.smulOfNeZero r hr).isEmbedding
  exact ((hs _ normalRadius_pos.ne').comp hc).prodMap
    ((hs _ (by norm_num [faceRadius, BoundaryPeriodicLocal.gap, portRadius, normalRadius])).comp hc)

theorem isEmbedding_circlePatch (negative : Bool) : IsEmbedding (circlePatch negative) := by
  unfold circlePatch
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative _).symm.isEmbedding.comp
  rw [← IsEmbedding.subtypeVal.of_comp_iff]
  exact isEmbedding_circleAmbient

/-- **CP3.** -/
theorem childTorEmbedding_holds : childTorEmbeddingTarget := by
  intro T v j
  rw [← IsEmbedding.subtypeVal.of_comp_iff]
  exact (isEmbedding_blockIn T 1 v).comp
    ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ j).isEmbedding.comp (isEmbedding_circlePatch _))

end Poincare4D.DistinguishedTorus
