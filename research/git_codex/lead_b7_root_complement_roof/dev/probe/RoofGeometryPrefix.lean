import B7RoofTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval Function
open scoped ContinuousMap
namespace Poincare4D.B7Roof

open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open PlacementContractR3 (Stage GeometricTower Spines blockIn lowerSpine stageSet)
open Thm51Rows34 (upperPart)
open Thm51Rows34.R2 (BlockPin)
open CassonDesignRealization.ArbitraryTree (nodeBlock block isClosedEmbedding_nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet block_not_mem_two_levels)
open ActualReembeddingContract (PositiveBoundary positiveBoundary)
open ActualPositiveRayOpenProof (coreCompl)
open ActualLowSpinePi1Proof (rayHomeo oneTime rayHomeo_one blockPush blockPush_ray
  blockPush_zero pushTime pushTime_one pushTime_oneTime continuous_blockPush root_overlap_mem_positiveBoundary)

variable {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)

theorem rootBlock_embedding (Q : LevelTree) : IsClosedEmbedding (rootBlock Q) :=
  (rootBlock Q).continuous.isClosedEmbedding
    (fun _ _ h => (isClosedEmbedding_nodeBlock Q 0 (rootVertex Q)).injective (congrArg Subtype.val h))

include pin in
theorem rootSpine_eq : lowerSpine G.spines 0 = B7A.coreRange Q 3 0 (Nat.zero_le _) (rootVertex Q) := by
  rw [B7A.lowerSpine_model _ pin]
  unfold B7A.modelSpine
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
      change Fin 1 at d
      have he : d = (0 : Fin 1) := Subsingleton.elim _ _
      subst d
      obtain ⟨v, hv⟩ := mem_iUnion.mp hd
      change x ∈ B7A.coreRange Q 3 0 (Nat.zero_le _) v at hv
      rwa [rootVertex_unique Q v] at hv
    · obtain ⟨d, _⟩ := mem_iUnion.mp hx
      exact Fin.elim0 d
  · intro x hx
    exact Or.inl (mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, hx⟩⟩)

include pin in
theorem rootBlock_mem_spine_iff (p : FiniteKinkPlumbing.Space (sign Q)) :
    rootBlock Q p ∈ lowerSpine G.spines 0 ↔ p ∈ FiniteKinkRetraction.coreSet (sign Q) := by
  rw [rootSpine_eq G pin, ← FiniteKinkRetraction.range_coreDisk]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (rootBlock_embedding Q).injective hc⟩
  · rintro ⟨c, rfl⟩
    exact mem_range_self c

include pin in
theorem rootBlock_off_iff (p : FiniteKinkPlumbing.Space (sign Q)) :
    rootBlock Q p ∈ (lowerSpine G.spines 0)ᶜ ↔ p ∈ coreCompl (sign Q) := by
  change rootBlock Q p ∉ lowerSpine G.spines 0 ↔ p ∉ range (FiniteKinkCore.coreDisk _)
  rw [rootBlock_mem_spine_iff G pin, FiniteKinkRetraction.range_coreDisk]

theorem positiveBoundary_off_core (b : FiniteKinkPlumbing.Space (sign Q))
    (hb : b ∈ positiveBoundary (sign Q)) : b ∈ coreCompl (sign Q) := by
  have hr := (rayHomeo (sign Q) (⟨b,hb⟩, oneTime)).property
  rwa [rayHomeo_one] at hr

theorem root_cover (x : Stage Q 3) : x ∈ range (rootBlock Q) ∨ x ∈ upperPart Q 3 := by
  obtain ⟨d, hd⟩ := mem_iUnion.mp x.property
  obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
  rcases d with ⟨_ | n, hn⟩
  · left
    have he := rootVertex_unique Q v
    subst v
    exact ⟨p,Subtype.ext hp⟩
  · right
    exact mem_iUnion.mpr ⟨(⟨n, by omega⟩ : Fin 3), mem_iUnion.mpr ⟨v, p, Subtype.ext hp⟩⟩

theorem upper_isClosed (Q : LevelTree) : IsClosed (upperPart Q 3) :=
  isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun v =>
    (isCompact_range (blockIn Q 3 (d.val+1) (by omega) v).continuous).isClosed

theorem root_overlap_positive (p : FiniteKinkPlumbing.Space (sign Q))
    (hp : rootBlock Q p ∈ upperPart Q 3) : p ∈ positiveBoundary (sign Q) := by
  obtain ⟨d, hd⟩ := mem_iUnion.mp hp
  obtain ⟨v, q, hq⟩ := mem_iUnion.mp hd
  have he : nodeBlock Q 0 (rootVertex Q) p = nodeBlock Q (d.val+1) v q :=
    congrArg Subtype.val hq.symm
  rcases d with ⟨_ | n, hn⟩
  · exact root_overlap_mem_positiveBoundary Q _ p v q he
  · have hq' : nodeBlock Q (n+1+1) v q ∈ levelSet Q 2 :=
      antitone_levelSet Q (by omega)
        (mem_iUnion.mpr ⟨v, ⟨block (Q.sign (n+1+1) v) q, rfl⟩⟩)
    exact False.elim (block_not_mem_two_levels Q 0 (rootVertex Q) p (he.symm ▸ hq'))

include pin in
theorem upper_off : upperPart Q 3 ⊆ (lowerSpine G.spines 0)ᶜ := by
  intro x hx hsp
  rw [rootSpine_eq G pin] at hsp
  obtain ⟨p, rfl⟩ := hsp
  let q := FiniteKinkCore.coreDisk (sign Q) p
  have hb := root_overlap_positive q hx
  exact positiveBoundary_off_core q hb (mem_range_self p)

include pin in
theorem roof_off : roof Q ⊆ (lowerSpine G.spines 0)ᶜ := by
  rintro x (⟨p, hp, rfl⟩ | hx)
  · exact (rootBlock_off_iff G pin p).mpr (positiveBoundary_off_core p hp)
  · exact upper_off G pin hx


end Poincare4D.B7Roof
