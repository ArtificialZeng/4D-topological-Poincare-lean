import B7WholeExteriorOverlap
import B7UpperGeometry

/-! Literal positive and child pieces of the restricted roof and their attaching annuli. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Metric
open scoped ContinuousMap
namespace Poincare4D.B7WholeExterior
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 (GeometricTower Stage)
open PlacementContract (negativeFace)
open Thm51Rows34 (upperPart)
open Thm51Rows34.R2 (BlockPin)
open ActualReembeddingContract (positiveBoundary)
open Row4Design (theorem41Strong branchSet)
open SmoothStageLead.SeamCompression (compressMark)
open GlobalSelfPlumbing (normalRadius)
open B7Theorem42Actual B7Thinning

variable {Q : LevelTree}

/-- The part of the old negative face that lies on the positive face. -/
def negativeCorner (Q : LevelTree) : Set (Stage Q 3) :=
  B7Roof.rootBlock Q '' (positiveBoundary (B7Roof.sign Q) ∩ negativeFace (RootSign Q))

/-- The old positive face with the actual compact retained marks and corner removed. -/
def positiveExterior (Q : LevelTree) : Set (Stage Q 3) :=
  B7Roof.positiveFace Q  ((⋃ k, newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k) ∪
    negativeCorner Q)

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

local notation "K" => certifiedCollars Q
local notation "R" => rootMap G K
local notation "J" => childMap h41 G pin K

private def restrictedRoof : Set (Stage Q 3) :=
  B7Roof.roof Q ∩ (range (actualPlacement h41 G pin).I.into)ᶜ

/-- Each old branch with its entire adjusted child removed. -/
def childExterior (a : PortIndex Q 0) : Set (Stage Q 3) := branchSet Q 2 a \ range (J a)

omit h41 pin in
/-- The actual root map retains exactly these points on the original positive face. -/
theorem retained_stage :
    B7Roof.positiveFace Q ∩ range R =
      (⋃ k, newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k) ∪ negativeCorner Q := by
  have hmem (b : RootPositive Q) :
      B7Roof.rootBlock Q b.val ∈ range R ↔ b ∈ retained Q (half Q) (half_pos Q) (half_lt_one Q) := by
    rw [← (thinnedRoot G K).positive_range b]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,(B7Roof.rootBlock_embedding Q).injective hp⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,congrArg (B7Roof.rootBlock Q) hp⟩
  ext x
  constructor
  · rintro ⟨⟨b,hb,rfl⟩,hr⟩
    rcases (hmem ⟨b,hb⟩).1 hr with ha | hn
    · obtain ⟨k,p,hp⟩ := mem_iUnion.mp ha
      exact Or.inl (mem_iUnion.mpr ⟨k,p,congrArg (fun a : RootPositive Q => B7Roof.rootBlock Q a.val) hp⟩)
    · exact Or.inr ⟨b,⟨hb,hn⟩,rfl⟩
  · rintro (ha | hn)
    · obtain ⟨k,p,rfl⟩ := mem_iUnion.mp ha
      let b := rootAttach Q k (compressMark (half Q (rootPort Q k)) (half_pos Q _) (half_lt_one Q _) p)
      exact ⟨⟨b.val,b.property,rfl⟩,(hmem b).2 (Or.inl (mem_iUnion.mpr ⟨k,p,rfl⟩))⟩
    · obtain ⟨b,⟨hb,hn⟩,rfl⟩ := hn
      exact ⟨⟨b,hb,rfl⟩,(hmem ⟨b,hb⟩).2 (Or.inr hn)⟩

theorem positiveExterior_eq :
    positiveExterior Q = B7Roof.positiveFace Q ∩ (range (actualPlacement h41 G pin).I.into)ᶜ := by
  unfold positiveExterior
  rw [← retained_stage G, (actualPlacement h41 G pin).whole_image]
  ext x
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp,?_⟩
    rintro (hr | hj)
    · exact hn ⟨hp,hr⟩
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hj
      obtain ⟨b,hb,he⟩ := hp
      exact hn ⟨⟨b,hb,he⟩,
        oldRoot_child_mem_rootMap h41 G pin K ⟨b,he⟩ ha⟩
  · rintro ⟨hp,hn⟩
    exact ⟨hp,fun hr => hn (Or.inl hr.2)⟩

theorem childExterior_eq (a : PortIndex Q 0) :
    childExterior h41 G pin a = branchSet Q 2 a ∩ (range (actualPlacement h41 G pin).I.into)ᶜ := by
  unfold childExterior
  rw [(actualPlacement h41 G pin).whole_image]
  ext x
  constructor
  · rintro ⟨ha,hn⟩
    refine ⟨ha,?_⟩
    rintro (hr | hj)
    · obtain ⟨k,rfl⟩ := rootPort_surjective Q a
      have hb : x ∈ range (rootIn Q) ∩ branchSet Q 2 (rootPort Q k) := by
        obtain ⟨p,rfl⟩ := hr
        exact ⟨mem_range_self _,ha⟩
      rw [original_root_branch_overlap k] at hb
      have hm : x ∈ range R ∩ oldAttach Q k := ⟨hr,hb⟩
      rw [(thinnedRoot G K).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k,
        ← oldRoot_inter_child h41 G pin K k] at hm
      exact hn hm.2
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hj
      by_cases h : b = a
      · exact hn (h ▸ hb)
      · exact (Set.disjoint_left.mp (B7BBranch.branchSet_pairwise_disjoint Q 2 h)
          (((adjustedFamily h41 G pin K).child b).range_subset hb) ha)
  · rintro ⟨ha,hn⟩
    exact ⟨ha,fun hj => hn (Or.inr (mem_iUnion.mpr ⟨a,hj⟩))⟩

/-- The literal cover by the positive exterior and the finitely many original child exteriors. -/
theorem restrictedRoof_pieces :
    restrictedRoof h41 G pin = positiveExterior Q ∪ ⋃ a, childExterior h41 G pin a := by
  unfold restrictedRoof B7Roof.roof
  rw [B7UpperAccess.upper_eq_union Q, positiveExterior_eq h41 G pin]
  simp only [childExterior_eq h41 G pin]
  ext x
  constructor
  · rintro ⟨(hp | hu),hn⟩
    · exact Or.inl ⟨hp,hn⟩
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hu
      exact Or.inr (mem_iUnion.mpr ⟨a,ha,hn⟩)
  · rintro (⟨hp,hn⟩ | hu)
    · exact ⟨Or.inl hp,hn⟩
    · obtain ⟨a,ha,hn⟩ := mem_iUnion.mp hu
      exact ⟨Or.inr (mem_iUnion.mpr ⟨a,ha⟩),hn⟩

/-- The remaining attaching annulus is the old full attaching torus minus the compressed torus. -/
theorem positive_inter_child (k : RootPort Q) :
    positiveExterior Q ∩ childExterior h41 G pin (rootPort Q k) =
      oldAttach Q k \ newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k := by
  rw [positiveExterior_eq h41 G pin]
  ext x
  constructor
  · rintro ⟨⟨hp,hn⟩,ha⟩
    obtain ⟨b,_,hb⟩ := hp
    have ho : x ∈ range (rootIn Q) ∩ branchSet Q 2 (rootPort Q k) := ⟨⟨b,hb⟩,ha.1⟩
    rw [original_root_branch_overlap k] at ho
    refine ⟨ho,?_⟩
    rw [← oldRoot_inter_child h41 G pin K k]
    exact fun h => ha.2 h.2
  · rintro ⟨ho,hn⟩
    have hr := ho
    rw [← original_root_branch_overlap k] at hr
    have hp : x ∈ B7Roof.positiveFace Q := by
      obtain ⟨p,rfl⟩ := ho
      exact ⟨_,(rootAttach Q k p).property,rfl⟩
    have hj : x ∉ range (J (rootPort Q k)) := by
      intro h
      apply hn
      rw [← oldRoot_inter_child h41 G pin K k]
      exact ⟨hr.1,h⟩
    have ha : x ∈ childExterior h41 G pin (rootPort Q k) := ⟨hr.2,hj⟩
    exact ⟨⟨hp,((Set.ext_iff.mp (childExterior_eq h41 G pin (rootPort Q k)) x).1 ha).2⟩,ha⟩

private theorem attach_mem_new_iff (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    B7Roof.rootBlock Q (rootAttach Q k p).val ∈ newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k ↔
      ‖(p.2 : ℂ)‖ ≤ half Q (rootPort Q k) * normalRadius := by
  let a := rootPort Q k
  let lam := half Q a
  have hp : 0 < lam := half_pos Q a
  let f := fun z : FiniteKinkPorts.OuterTorus (childCount Q 0 a) =>
    B7Roof.rootBlock Q (rootAttach Q k z).val
  have hf : Injective f := (B7Roof.rootBlock_embedding Q).injective.comp
    (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (RootSign Q)
      (fun j => childCount Q 0 (rootPort Q j)) k).injective
  constructor
  · rintro ⟨z,hz⟩
    have he : compressMark lam (half_pos Q a) (half_lt_one Q a) z = p := hf hz
    rw [← he]
    change ‖lam • (z.2 : ℂ)‖ ≤ lam * normalRadius
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2.property) hp.le
  · intro hn
    let z : FiniteKinkPorts.OuterTorus (childCount Q 0 a) := (p.1,
      ⟨lam⁻¹ • (p.2 : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
        exact (div_le_iff₀ hp).2 (by rwa [mul_comm]))⟩)
    refine ⟨z, congrArg f ?_⟩
    refine Prod.ext (show z.1 = p.1 from rfl) (Subtype.ext ?_)
    change lam • (lam⁻¹ • (p.2 : ℂ)) = p.2.val
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- The overlap has its exact original phase parameters and strict inner radial bound. -/
theorem positive_inter_child_annulus (k : RootPort Q) :
    positiveExterior Q ∩ childExterior h41 G pin (rootPort Q k) =
      (fun p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k)) =>
        B7Roof.rootBlock Q (rootAttach Q k p).val) ''
      {p | half Q (rootPort Q k) * normalRadius < ‖(p.2 : ℂ)‖} := by
  rw [positive_inter_child h41 G pin]
  ext x
  constructor
  · rintro ⟨⟨p,rfl⟩,hn⟩
    exact ⟨p, lt_of_not_ge (fun hp => hn ((attach_mem_new_iff k p).2 hp)), rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,rfl⟩,fun h => (not_le_of_gt hp) ((attach_mem_new_iff k p).1 h)⟩

end Poincare4D.B7WholeExterior
