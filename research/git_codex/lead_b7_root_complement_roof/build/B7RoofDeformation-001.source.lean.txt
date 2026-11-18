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
      antitone_levelSet Q (show 2 ≤ n + 1 + 1 by omega)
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

def rootRange (Q : LevelTree) :
    FiniteKinkPlumbing.Space (sign Q) ≃ₜ ↥(range (rootBlock Q)) :=
  (rootBlock_embedding Q).isEmbedding.toHomeomorph

def rootPre (x : X G) (h : x.val ∈ range (rootBlock Q)) : ↥(coreCompl (sign Q)) :=
  ⟨(rootRange Q).symm ⟨x.val,h⟩, (rootBlock_off_iff G pin _).mp (by
    have he := congrArg (fun z : ↥(range (rootBlock Q)) => z.val)
      ((rootRange Q).apply_symm_apply ⟨x.val,h⟩)
    change rootBlock Q ((rootRange Q).symm ⟨x.val,h⟩) = x.val at he
    rw [he]
    exact x.property)⟩

include pin in
theorem rootPre_spec (x : X G) (h : x.val ∈ range (rootBlock Q)) :
    rootBlock Q (rootPre G pin x h).val = x.val :=
  congrArg Subtype.val ((rootRange Q).apply_symm_apply ⟨x.val,h⟩)

open Classical in
def pushStage (t : I) (x : X G) : Stage Q 3 :=
  if h : x.val ∈ range (rootBlock Q) then
    rootBlock Q (blockPush (sign Q) t (rootPre G pin x h)).val
  else x.val

include pin in
theorem pushStage_root (t : I) (q : ↥(coreCompl (sign Q))) (x : X G)
    (h : x.val = rootBlock Q q.val) : pushStage G pin t x = rootBlock Q (blockPush (sign Q) t q).val := by
  have hx : x.val ∈ range (rootBlock Q) := ⟨q.val,h.symm⟩
  rw [pushStage, dite_eq_left hx]
  have he : rootPre G pin x hx = q :=
    Subtype.ext ((rootBlock_embedding Q).injective ((rootPre_spec G pin x hx).trans h))
  rw [he]

theorem blockPush_fixed (t : I) (q : ↥(coreCompl (sign Q))) (hq : q.val ∈ positiveBoundary (sign Q)) :
    blockPush (sign Q) t q = q := by
  have he : q = rayHomeo (sign Q) (⟨q.val,hq⟩,oneTime) :=
    Subtype.ext (rayHomeo_one (sign Q) ⟨q.val,hq⟩).symm
  rw [he, blockPush_ray, pushTime_oneTime]

include pin in
theorem pushStage_upper (t : I) (x : X G) (hx : x.val ∈ upperPart Q 3) :
    pushStage G pin t x = x.val := by
  by_cases hr : x.val ∈ range (rootBlock Q)
  · have he := rootPre_spec G pin x hr
    rw [pushStage_root G pin t (rootPre G pin x hr) x he.symm,
      blockPush_fixed t _ (root_overlap_positive _ (he.symm ▸ hx)), he]
  · rw [pushStage, dite_eq_right hr]

include pin in
theorem pushStage_off (t : I) (x : X G) :
    pushStage G pin t x ∈ (lowerSpine G.spines 0)ᶜ := by
  by_cases h : x.val ∈ range (rootBlock Q)
  · rw [pushStage, dite_eq_left h]
    exact (rootBlock_off_iff G pin _).mpr (blockPush _ _ _).property
  · rw [pushStage, dite_eq_right h]
    exact x.property

include pin in
theorem continuous_pushStage : Continuous (fun z : I × X G => pushStage G pin z.1 z.2) := by
  let A : Set (I × X G) := {z | z.2.val ∈ range (rootBlock Q)}
  let B : Set (I × X G) := {z | z.2.val ∈ upperPart Q 3}
  have hp : Continuous (fun z : I × X G => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hA : IsClosed A := (rootBlock_embedding Q).isClosed_range.preimage hp
  have hB : IsClosed B := (upper_isClosed Q).preimage hp
  have hcov : A ∪ B = univ := eq_univ_of_forall fun z => root_cover z.2.val
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · rw [continuousOn_iff_continuous_domRestrict]
    let f : A → ↥(range (rootBlock Q)) := fun z => ⟨z.val.2.val,z.property⟩
    have hf : Continuous f := (hp.comp continuous_subtype_val).subtype_mk _
    let pre : A → ↥(coreCompl (sign Q)) := fun z => rootPre G pin z.val.2 z.property
    have hc : Continuous pre := ((rootRange Q).symm.continuous.comp hf).subtype_mk _
    let arg : A → I × ↥(coreCompl (sign Q)) := fun z => (z.val.1, pre z)
    have harg : Continuous arg := (continuous_fst.comp continuous_subtype_val).prodMk hc
    let move : I × ↥(coreCompl (sign Q)) → ↥(coreCompl (sign Q)) :=
      fun z => blockPush (sign Q) z.1 z.2
    have hmove : Continuous move := continuous_blockPush (sign Q)
    let embed : ↥(coreCompl (sign Q)) → Stage Q 3 := fun q => rootBlock Q q.val
    have hembed : Continuous embed := (rootBlock Q).continuous.comp continuous_subtype_val
    have he : A.domRestrict (fun z : I × X G => pushStage G pin z.1 z.2) =
        fun z : A => rootBlock Q (blockPush (sign Q) z.val.1 (pre z)).val := by
      funext z
      exact pushStage_root G pin z.val.1 (pre z) z.val.2 (rootPre_spec G pin z.val.2 z.property).symm
    rw [he]
    change Continuous (embed ∘ (move ∘ arg))
    exact hembed.comp (hmove.comp harg)
  · have hEq : EqOn (fun z : I × X G => pushStage G pin z.1 z.2) (fun z => z.2.val) B :=
      fun z hz => pushStage_upper G pin z.1 z.2 hz
    exact (hp.continuousOn : ContinuousOn (fun z : I × X G => z.2.val) B).congr hEq

/-- The original four-level root complement strongly retracts to the actual roof. -/
def actualDeformation : Deformation G where
  off := roof_off G pin
  motion := ⟨fun p => ⟨pushStage G pin p.1 p.2, pushStage_off G pin p.1 p.2⟩,
    (continuous_pushStage G pin).subtype_mk _⟩
  zero x := by
    apply Subtype.ext
    change pushStage G pin 0 x = x.val
    by_cases h : x.val ∈ range (rootBlock Q)
    · rw [pushStage, dite_eq_left h, blockPush_zero]
      exact rootPre_spec G pin x h
    · rw [pushStage, dite_eq_right h]
  one_mem x := by
    change pushStage G pin 1 x ∈ roof Q
    rcases root_cover x.val with h | h
    · let q := rootPre G pin x h
      rw [pushStage_root G pin 1 q x (rootPre_spec G pin x h).symm]
      apply Or.inl
      let b := ((rayHomeo (sign Q)).symm q).1
      refine ⟨b.val,b.property,?_⟩
      apply congrArg (rootBlock Q)
      change b.val = (rayHomeo (sign Q) (b, pushTime 1 ((rayHomeo (sign Q)).symm q).2)).val
      rw [pushTime_one, rayHomeo_one]
    · rw [pushStage_upper G pin 1 x h]
      exact Or.inr h
  fixed t x hx := by
    apply Subtype.ext
    change pushStage G pin t x = x.val
    rcases hx with ⟨p,hp,he⟩ | h
    · let q : ↥(coreCompl (sign Q)) := ⟨p,positiveBoundary_off_core p hp⟩
      rw [pushStage_root G pin t q x he.symm, blockPush_fixed t q hp]
      exact he
    · exact pushStage_upper G pin t x h
  root_step t q x h := pushStage_root G pin t q x h

theorem rootComplementRoof : rootComplementRoofTarget :=
  fun _ G pin => ⟨actualDeformation G pin⟩

end Poincare4D.B7Roof
