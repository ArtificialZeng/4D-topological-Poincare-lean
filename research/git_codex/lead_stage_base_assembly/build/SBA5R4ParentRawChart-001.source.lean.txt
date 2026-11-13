import SBA5R4Statements
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R4
open ParentCollarLead
open SmoothStageLead (H4 parentPiece phaseWindow)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem parentPiece_embedding (P : ParentCollarR2 sign k N) (τ : ℝ) :
    IsOpenEmbedding (fun q : (parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩
      phaseWindow τ : Set (ℂ × ℂ)) => P.G q) := by
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  let D := parentPiece δ P.ε ∩ phaseWindow τ
  let W := parentSide δ P.ε ∩ phaseWindow τ
  have hsub : D ⊆ W := fun q hq => ⟨⟨hq.1.1,RevPC.parentPiece_im hq.1⟩,hq.2⟩
  let O : Set (ℂ × ℂ) := {q | q.1.im < 0 ∨ δ < ‖q.2‖}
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
  exact (P.emb τ).comp hinc

def rawParentChart (P : ParentCollarR2 sign k N) (τ : ℝ) : SBase.Chart sign :=
  SBase.chartFrom (parentTarget (ExplicitFiniteGeneratorTubes.radius sign k) P.ε τ)
    (parentTarget_open _ _ _) (parentTarget_nonempty (ExplicitFiniteGeneratorTubes.radius_pos sign k) P.ε_pos τ)
    (fun u => P.G (parentQ u.val))
    ((parentPiece_embedding P τ).comp (parentParams _ _ τ).symm.isOpenEmbedding)

theorem rawParentChart_target (P : ParentCollarR2 sign k N) (τ : ℝ) :
    (rawParentChart P τ).target = parentTarget (ExplicitFiniteGeneratorTubes.radius sign k) P.ε τ :=
  SBase.chartFrom_target _ _ _ _ _

theorem rawParentChart_source (P : ParentCollarR2 sign k N) (τ : ℝ) :
    (rawParentChart P τ).source = P.G '' (parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ phaseWindow τ) := by
  rw [rawParentChart,SBase.chartFrom_source]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨parentQ u.val,(parentQ_mem _ _ _ _).mpr u.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨parentParams _ _ τ ⟨q,hq⟩,?_⟩
    exact congrArg (fun p => P.G p.val) ((parentParams _ _ τ).symm_apply_apply ⟨q,hq⟩)

theorem rawParentChart_apply (P : ParentCollarR2 sign k N) (τ : ℝ) (q : ℂ × ℂ)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ phaseWindow τ) :
    ((rawParentChart P τ) (P.G q)).val = !₂[-q.1.im,q.1.re,q.2.re,q.2.im] := by
  let u := parentParams (ExplicitFiniteGeneratorTubes.radius sign k) P.ε τ ⟨q,hq⟩
  have hu : P.G (parentQ u.val) = P.G q :=
    congrArg (fun p => P.G p.val) ((parentParams _ _ τ).symm_apply_apply ⟨q,hq⟩)
  rw [← hu]
  exact congrArg (fun w : H4 => w.val) (SBase.chartFrom_apply _ _ _ _ _ u)
end Poincare4D.SBA5.R4
