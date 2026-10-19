import RegularCollarGluing

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.RegularCollarAttachment
open DifferentialGeometry.Topology

/-- Concrete zero-critical real identity model: the SOURCE really adds a full
regular interval. Its upper point is not an old lower-copy point. This is a
nonvacuity check on the new source, not a replacement for the original native W. -/
theorem real_identity_collar_adds_source_point :
    (∀x : ℝ, HasDerivAt (fun y : ℝ => y) 1 x) ∧
    ∃z : source (fun x : ℝ => x) 0 1 (show (0:ℝ)≤1 from zero_le_one),
      z∉range (adjunctionLower (i:=face (fun x : ℝ => x) 0 1 (show (0:ℝ)≤1 from zero_le_one))
        (attaching (fun x : ℝ => x) 0)) := by
  refine ⟨fun x => hasDerivAt_id x,?_⟩
  let q : level (fun x : ℝ => x) 0 := ⟨0,rfl⟩
  let t : times (0:ℝ) 1 := ⟨1,by norm_num,le_rfl⟩
  refine ⟨adjunctionCell (face (fun x : ℝ => x) 0 1 (show (0:ℝ)≤1 from zero_le_one))
    (attaching (fun x : ℝ => x) 0) (q,t),?_⟩
  rintro ⟨x,hx⟩
  have hinj : Injective (attaching (fun x : ℝ => x) 0) := by
    intro x y h
    have hh : x.val=y.val := congrArg
      (fun z : DifferentialGeometry.Topology.Morse.SublevelSpace (fun x : ℝ => x) 0 => z.val) h
    exact Subtype.ext hh
  obtain ⟨p,hp,_⟩ := (adjunction_cell_eq_lower_iff
    (face (fun x : ℝ => x) 0 1 (show (0:ℝ)≤1 from zero_le_one))
    (attaching (fun x : ℝ => x) 0) hinj (q,t) x).mp hx.symm
  have hh := congrArg (fun z => z.2.val) hp
  norm_num [face,t] at hh

end Poincare4D.RegularCollarAttachment
