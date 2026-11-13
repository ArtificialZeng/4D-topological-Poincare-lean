import SBA5AvoidanceR2
import SBA5OpenSeamsR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage blockIn physicalBoundary)
open SmoothStageLead
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (H : Halves s)

theorem modelBoundary_parent {q : Ambient} (hi : q.1.im ≤ 0) (hc : q ∉ seamModelCore s.delta) :
    q ∈ seamModelBoundary s.delta ↔ q.1.im = 0 := by
  constructor
  · rintro (h | h)
    · exact h.1
    · exact le_antisymm hi h.1
  · intro h0
    have hz : s.delta < ‖q.2‖ := lt_of_not_ge (fun hz => hc ⟨h0,hz⟩)
    exact Or.inl ⟨h0,hz.le⟩

theorem modelBoundary_child {q : Ambient} (hi : 0 < q.1.im) :
    q ∈ seamModelBoundary s.delta ↔ ‖q.2‖ = s.delta := by
  constructor
  · rintro (h | h)
    · exact False.elim (ne_of_gt hi h.1)
    · exact h.2
  · intro hz
    exact Or.inr ⟨hi.le,hz⟩

theorem modelBoundary_core {q : Ambient} (hc : q ∈ seamModelCore s.delta) :
    q ∈ seamModelBoundary s.delta ↔ ‖q.2‖ = s.delta := by
  constructor
  · rintro (h | h)
    · exact le_antisymm hc.2 h.2
    · exact h.2
  · intro hz
    exact Or.inr ⟨by rw [hc.1],hz⟩

theorem glued_boundary_core {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε)
    (hc : q ∈ seamModelCore s.delta) :
    glued s H q ∈ physicalBoundary T m ↔ q ∈ seamModelBoundary s.delta := by
  obtain ⟨a,_,han,ha⟩ := glued_seam s H hq hc.1 hc.2
  have hδ : 0 < s.delta := ExplicitFiniteGeneratorTubes.radius_pos _ _
  have hn : ‖(a.2 : ℂ)‖ = normalRadius / s.delta * ‖q.2‖ := by
    rw [han,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num [normalRadius]) hδ)]
  rw [ha,childMark_boundary_iff,hn,modelBoundary_core s hc]
  constructor
  · intro he
    have hmul := div_mul_cancel₀ normalRadius hδ.ne'
    have hscale : 0 < normalRadius / s.delta := div_pos (by norm_num [normalRadius]) hδ
    nlinarith
  · intro he
    rw [he,div_mul_cancel₀ _ hδ.ne']

theorem glued_boundary {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε) :
    glued s H q ∈ physicalBoundary T m ↔ q ∈ seamModelBoundary s.delta := by
  by_cases hc : q ∈ seamModelCore s.delta
  · exact glued_boundary_core s H hq hc
  · by_cases hi : q.1.im ≤ 0
    · let p : BaseR2.offBlock T m s.d (le_of_lt s.hd) s.parent :=
        ⟨H.P.G q,parent_off_seams s H hq hi hc⟩
      rw [glued_parent_eq s H hi]
      exact ((BaseR2.offBlock_boundary T m s.d (le_of_lt s.hd) s.parent p).trans
        (H.P.boundary q ⟨hq,hi⟩)).trans (modelBoundary_parent s hi hc).symm
    · have hpos := lt_of_not_ge hi
      let p : BaseR2.offBlock T m (s.d+1) s.hd s.w :=
        ⟨H.C.G q,child_off_seams s H hq hpos⟩
      rw [show glued s H q = blockIn T m (s.d+1) s.hd s.w (H.C.G q) from by simp [glued,hi]]
      exact ((BaseR2.offBlock_boundary T m (s.d+1) s.hd s.w p).trans
        (H.C.boundary q (model_child s H hq hpos) hpos)).trans (modelBoundary_child s hpos).symm
end Poincare4D.SBA5.R2
