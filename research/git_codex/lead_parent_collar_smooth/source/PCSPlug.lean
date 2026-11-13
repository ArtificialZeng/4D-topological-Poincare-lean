import PCSPlugParams
import PCSPlugTopology
import PCSOutside

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.ParentCollarLead
open SmoothStageLead (H4 parentPiece phaseWindow seamModel)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)

/-- Revision-2 parent collars supply the exact topological parent plug. -/
theorem pcollParentHalfTargetR2_holds : pcollParentHalfTargetR2 := by
  intro T m s P
  let Γ : ℂ × ℂ → Stage T m := fun q => blockIn T m s.d (le_of_lt s.hd) s.parent (P.G q)
  refine ⟨fun q _ _ => ⟨P.G q,rfl⟩,?_,?_⟩
  · intro q hq h0 he hn
    obtain ⟨a,h1,h2,h3⟩ := P.trace q ⟨hq,h0⟩ he hn
    exact ⟨a,h1,h2,congrArg (blockIn T m s.d (le_of_lt s.hd) s.parent) h3⟩
  · intro τ
    let D : Set (ℂ × ℂ) := parentPiece s.delta P.ε ∩ phaseWindow τ
    let W : Set (ℂ × ℂ) := parentSide s.delta P.ε ∩ phaseWindow τ
    have hsub : D ⊆ W := fun q hq => ⟨⟨hq.1.1,RevPC.parentPiece_im hq.1⟩,hq.2⟩
    let O : Set (ℂ × ℂ) := {q | q.1.im < 0 ∨ s.delta < ‖q.2‖}
    have hO : IsOpen O := (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const).union
      (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
    have he : (Subtype.val : W → ℂ × ℂ) ⁻¹' D = (Subtype.val : W → ℂ × ℂ) ⁻¹' O := by
      ext q
      constructor
      · intro hq; exact hq.1.2
      · intro hq; exact ⟨⟨q.property.1.1,hq⟩,q.property.2⟩
    have hinc : IsOpenEmbedding (inclusion hsub) := IsOpenEmbedding.inclusion hsub (by
      change IsOpen ((Subtype.val : W → ℂ × ℂ) ⁻¹' D)
      rw [he]; exact hO.preimage continuous_subtype_val)
    let g : D → FiniteKinkPlumbing.Space (T.sign s.d s.parent) := fun q => P.G q
    have hg : IsOpenEmbedding g := (P.emb τ).comp hinc
    let U := range g
    have hfree : ∀ p ∈ U, FreeBlockPoint T ⟨⟨s.d,s.parent⟩,p⟩ := by
      rintro p ⟨q,rfl⟩
      have hq : q.val ∈ parentSide s.delta P.ε := (hsub q.property).1
      refine ⟨?_,?_⟩
      · intro count k a heq
        have hc := (P.off_tubes q.val hq count k a heq).2
        rcases q.property.1.2 with hneg | hn
        · exact (ne_of_lt hneg) hc.1
        · exact (not_le.mpr hn) hc.2
      · exact P.off_outer q.val hq
    have hb := isOpenEmbedding_block_patch T m s.d (le_of_lt s.hd) s.parent U hg.isOpen_range hfree
    have hgr := SBase.open_codRestrict g hg U (fun q => mem_range_self q)
    have hΓ : IsOpenEmbedding (fun q : D => Γ q) := hb.comp hgr
    let V := parentTarget s.delta P.ε τ
    let f : V → Stage T m := fun u => Γ (parentQ u.val)
    have hf : IsOpenEmbedding f := hΓ.comp (parentParams s.delta P.ε τ).symm.isOpenEmbedding
    have hδ : 0 < s.delta := ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port
    let e := SBase.chartFrom V (parentTarget_open s.delta P.ε τ) (parentTarget_nonempty hδ P.ε_pos τ) f hf
    refine ⟨e,?_,?_⟩
    · rw [SBase.chartFrom_source]
      ext x
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨parentQ u.val,(parentQ_mem s.delta P.ε τ u.val).mpr u.property,rfl⟩
      · rintro ⟨q,hq,rfl⟩
        refine ⟨parentParams s.delta P.ε τ ⟨q,hq⟩,?_⟩
        exact congrArg (fun p : D => Γ p.val) ((parentParams s.delta P.ε τ).symm_apply_apply ⟨q,hq⟩)
    · intro q hq
      let u : V := parentParams s.delta P.ε τ ⟨q,hq⟩
      have hu : f u = Γ q := congrArg (fun p : D => Γ p.val)
        ((parentParams s.delta P.ε τ).symm_apply_apply ⟨q,hq⟩)
      change (e (Γ q)).val = !₂[-q.1.im,q.1.re,q.2.re,q.2.im]
      rw [← hu]
      exact congrArg (fun w : H4 => w.val) (SBase.chartFrom_apply V (parentTarget_open s.delta P.ε τ)
        (parentTarget_nonempty hδ P.ε_pos τ) f hf u)

end Poincare4D.ParentCollarLead
#print axioms Poincare4D.ParentCollarLead.pcollParentHalfTargetR2_holds
