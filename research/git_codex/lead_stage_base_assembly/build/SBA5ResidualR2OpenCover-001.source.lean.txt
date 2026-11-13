import SBA5ResidualR2ChildClosed
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead SSLeafCarrier
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index)

/-- The finite compact block cover detects Stage openness. -/
theorem isOpen_of_block_preimages {T : LevelTree} {m : ℕ} (U : Set (Stage T m))
    (hU : ∀ d (hd : d ≤ m) v, IsOpen ((blockIn T m d hd v) ⁻¹' U)) : IsOpen U := by
  let F : Set (Stage T m) := ⋃ d : Fin (m+1), ⋃ v : Vertex T d.val,
    blockIn T m d.val (by omega) v '' ((blockIn T m d.val (by omega) v) ⁻¹' Uᶜ)
  have hF : IsClosed F := isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun v =>
    (((hU d.val (by omega) v).isClosed_compl.isCompact).image (blockIn T m d.val (by omega) v).continuous).isClosed
  have heq : Uᶜ = F := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := x
      obtain ⟨d,hy'⟩ := mem_iUnion.mp hy
      obtain ⟨v,p,hp⟩ := mem_iUnion.mp hy'
      have hs : blockIn T m d.val (by omega) v p = (⟨y,hy⟩ : Stage T m) := Subtype.ext hp
      exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨v,p,by change blockIn T m d.val (by omega) v p ∈ Uᶜ; rw [hs]; exact hx,hs⟩⟩
    · intro hx
      obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨v,p,hp,rfl⟩ := mem_iUnion.mp hx
      exact hp
  have hc : IsClosed Uᶜ := heq ▸ hF
  simpa only [compl_compl] using hc.isOpen_compl

variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (H : Halves s)

abbrev Window (τ : ℝ) := (seamModel s.delta H.P.ε ∩ phaseWindow τ : Set Ambient)
abbrev ParentWindow (τ : ℝ) := (ParentCollarLead.parentSide s.delta H.P.ε ∩ phaseWindow τ : Set Ambient)

def parentInto (τ : ℝ) (q : ParentWindow s H τ) : Window s H τ := ⟨q.val,q.property.1.1,q.property.2⟩
def childInto (τ : ℝ) (q : closedChildWindow s.delta H.P.ε τ) : Window s H τ :=
  ⟨q.val,⟨by rw [abs_of_nonneg q.property.1.1]; exact q.property.1.2.1,
    lt_of_le_of_lt q.property.1.2.2 (lt_add_of_pos_right s.delta H.P.ε_pos),Or.inr q.property.1.2.2⟩,q.property.2⟩

theorem parentInto_continuous (τ : ℝ) : Continuous (parentInto s H τ) := continuous_subtype_val.subtype_mk _
theorem childInto_continuous (τ : ℝ) : Continuous (childInto s H τ) := continuous_subtype_val.subtype_mk _

theorem parent_range_nonpos {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε)
    (hp : glued s H q ∈ range (blockIn T m s.d (le_of_lt s.hd) s.parent)) : q.1.im ≤ 0 := by
  by_contra hi
  obtain ⟨p,hp⟩ := hp
  have hs : glued s H q ∈ seamLocus T m := by
    have he : blockIn T m (s.d+1) s.hd s.w (H.C.G q) =
        blockIn T m s.d (le_of_lt s.hd) s.parent p := by simpa [glued,hi] using hp.symm
    have hn : (⟨s.d+1,s.w⟩ : Index T) ≠ ⟨s.d,s.parent⟩ := by
      intro he; have hd := congrArg (fun i : Index T => i.1) he; dsimp at hd; omega
    simpa [glued,hi] using block_meet_seam T m s.hd (le_of_lt s.hd) s.w s.parent (H.C.G q) p hn he
  have hc := glued_off_seams s H hq hs
  exact not_le_of_gt (lt_of_not_ge hi) (le_of_eq hc.1)

theorem child_range_closed {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε)
    (hp : glued s H q ∈ range (blockIn T m (s.d+1) s.hd s.w)) :
    0 ≤ q.1.im ∧ ‖q.2‖ ≤ s.delta := by
  by_cases hi : q.1.im ≤ 0
  · obtain ⟨p,hp⟩ := hp
    have he : blockIn T m s.d (le_of_lt s.hd) s.parent (H.P.G q) = blockIn T m (s.d+1) s.hd s.w p := by
      simpa [glued,hi] using hp.symm
    have hn : (⟨s.d,s.parent⟩ : Index T) ≠ ⟨s.d+1,s.w⟩ := by
      intro he; have hd := congrArg (fun i : Index T => i.1) he; dsimp at hd; omega
    have hs : glued s H q ∈ seamLocus T m := by
      simpa [glued,hi] using block_meet_seam T m (le_of_lt s.hd) s.hd s.parent s.w (H.P.G q) p hn he
    have hc := glued_off_seams s H hq hs
    exact ⟨by rw [hc.1],hc.2⟩
  · exact ⟨(lt_of_not_ge hi).le,hq.2.2.resolve_left hi⟩

theorem glued_incident {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε)
    {d : ℕ} (hd : d ≤ m) (v : Vertex T d) (p : SBase.Block (T.sign d v))
    (hp : blockIn T m d hd v p = glued s H q) :
    (⟨d,v⟩ : Index T) = ⟨s.d,s.parent⟩ ∨ (⟨d,v⟩ : Index T) = ⟨s.d+1,s.w⟩ := by
  by_cases hc : q ∈ seamModelCore s.delta
  · obtain ⟨a,_,_,ha⟩ := glued_seam s H hq hc.1 hc.2
    exact seam_incident hd v p s a (hp.trans ha)
  · by_cases hi : q.1.im ≤ 0
    · by_cases hn : (⟨d,v⟩ : Index T) = ⟨s.d,s.parent⟩
      · exact Or.inl hn
      · have hs := block_meet_seam T m hd (le_of_lt s.hd) v s.parent p (H.P.G q) hn
          (hp.trans (glued_parent_eq s H hi))
        exact False.elim (hc (glued_off_seams s H hq (hp ▸ hs)))
    · by_cases hn : (⟨d,v⟩ : Index T) = ⟨s.d+1,s.w⟩
      · exact Or.inr hn
      · have he : blockIn T m d hd v p = blockIn T m (s.d+1) s.hd s.w (H.C.G q) := by
          simpa [glued,hi] using hp
        have hs := block_meet_seam T m hd s.hd v s.w p (H.C.G q) hn he
        exact False.elim (hc (glued_off_seams s H hq (hp ▸ hs)))

theorem parent_image_preimage (τ : ℝ) (W : Set (Window s H τ)) :
    (blockIn T m s.d (le_of_lt s.hd) s.parent) ⁻¹'
      ((fun q : Window s H τ => glued s H q) '' W) =
    (fun q : ParentWindow s H τ => H.P.G q) '' (parentInto s H τ ⁻¹' W) := by
  ext p
  constructor
  · rintro ⟨q,hq,he⟩
    have hi := parent_range_nonpos s H q.property.1 ⟨p,he.symm⟩
    let r : ParentWindow s H τ := ⟨q.val,⟨q.property.1,hi⟩,q.property.2⟩
    exact ⟨r,hq,blockIn_injective T m s.d (le_of_lt s.hd) s.parent
      ((glued_parent_eq s H hi).symm.trans he)⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨parentInto s H τ q,hq,glued_parent_eq s H q.property.1.2⟩

theorem child_image_preimage (τ : ℝ) (W : Set (Window s H τ)) :
    (blockIn T m (s.d+1) s.hd s.w) ⁻¹' ((fun q : Window s H τ => glued s H q) '' W) =
    (fun q : closedChildWindow s.delta H.P.ε τ => H.C.G q) '' (childInto s H τ ⁻¹' W) := by
  ext p
  constructor
  · rintro ⟨q,hq,he⟩
    have hc := child_range_closed s H q.property.1 ⟨p,he.symm⟩
    let r : closedChildWindow s.delta H.P.ε τ :=
      ⟨q.val,⟨hc.1,lt_of_le_of_lt (le_abs_self _) q.property.1.1,hc.2⟩,q.property.2⟩
    exact ⟨r,hq,blockIn_injective T m (s.d+1) s.hd s.w
      ((glued_child_nonneg s H q.property.1 hc.1 hc.2).symm.trans he)⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨childInto s H τ q,hq,glued_child_nonneg s H (childInto s H τ q).property.1
      q.property.1.1 q.property.1.2.2⟩

theorem collarOpenness_holds : CollarOpenness s H := by
  intro τ W hW
  apply isOpen_of_block_preimages
  intro d hd v
  by_cases hp : (⟨d,v⟩ : Index T) = ⟨s.d,s.parent⟩
  · cases hp
    rw [parent_image_preimage s H τ W]
    exact (H.P.emb τ).isOpenMap _ (hW.preimage (parentInto_continuous s H τ))
  · by_cases hc : (⟨d,v⟩ : Index T) = ⟨s.d+1,s.w⟩
    · cases hc
      rw [child_image_preimage s H τ W]
      exact (childHalf_closed_open _ (ExplicitFiniteGeneratorTubes.radius_pos _ _) H.C H.width_le
        (lt_of_le_of_lt H.width_le H.C.ε_small) τ).isOpenMap _ (hW.preimage (childInto_continuous s H τ))
    · have he : (blockIn T m d hd v) ⁻¹' ((fun q : Window s H τ => glued s H q) '' W) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro p ⟨q,hq,he⟩
        exact (glued_incident s H q.property.1 hd v p he.symm).elim hp hc
      rw [he]
      exact isOpen_empty
end Poincare4D.SBA5.R2
