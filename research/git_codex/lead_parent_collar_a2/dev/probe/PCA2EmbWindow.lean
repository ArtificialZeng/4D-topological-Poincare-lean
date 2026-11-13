import PCA2WindowLift

/-! The embedding argument uses a different lifted readout on each phase window. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2

/-- A continuous inverse on the actual image supplies an embedding into the block. -/
theorem window_embedding_of_readout {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (τ : ℝ)
    (R : FiniteKinkPlumbing.Space sign → ℂ × ℂ) (hR : ReadoutLaw C N R)
    (hf : Continuous (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ : Set (ℂ × ℂ)) =>
        pieceMap C N q))
    (hr : ContinuousOn (windowReadout τ R) (range (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ : Set (ℂ × ℂ)) =>
        pieceMap C N q))) :
    IsEmbedding (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ : Set (ℂ × ℂ)) =>
        pieceMap C N q) := by
  let D := parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ
  let f : D → FiniteKinkPlumbing.Space sign := fun q => pieceMap C N q
  let F : D → range f := fun q => ⟨f q,⟨q,rfl⟩⟩
  let r : range f → ℂ × ℂ := fun p => windowReadout τ R p
  have hF : Continuous F := hf.subtype_mk _
  have hr' : Continuous r := continuousOn_iff_continuous_restrict.mp hr
  have he : r ∘ F = (Subtype.val : D → ℂ × ℂ) := by
    funext q
    exact windowReadout_left C N R hR τ q q.2.1 q.2.2
  have hcomp : IsEmbedding (r ∘ F) := by rw [he]; exact IsEmbedding.subtypeVal
  have hEF : IsEmbedding F := IsEmbedding.of_comp hF hr' hcomp
  exact IsEmbedding.subtypeVal.comp hEF

/-- Openness is a separate actual geometric input, not a consequence of the inverse law alone. -/
theorem window_openEmbedding_of_readout {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (τ : ℝ)
    (R : FiniteKinkPlumbing.Space sign → ℂ × ℂ) (hR : ReadoutLaw C N R)
    (hf : Continuous (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ : Set (ℂ × ℂ)) =>
        pieceMap C N q))
    (hr : ContinuousOn (windowReadout τ R) (range (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ : Set (ℂ × ℂ)) =>
        pieceMap C N q)))
    (ho : IsOpen (range (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ : Set (ℂ × ℂ)) =>
        pieceMap C N q))) :
    IsOpenEmbedding (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ : Set (ℂ × ℂ)) =>
        pieceMap C N q) :=
  ⟨window_embedding_of_readout C N τ R hR hf hr,ho⟩

end Poincare4D.ParentCollarLead.PCA2
