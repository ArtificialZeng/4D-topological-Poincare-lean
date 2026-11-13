import SBA5TransportR2
import SBaseChildChart
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open SmoothStageLead
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (H : Halves s)

def CollarEmbedding : Prop := ∀ τ : ℝ, IsOpenEmbedding
  (fun q : (seamModel s.delta H.P.ε ∩ phaseWindow τ : Set Ambient) => glued s H q)

theorem positive_subset (τ : ℝ) :
    SBase.childPositive s.delta H.P.ε τ ⊆ seamModel s.delta H.P.ε ∩ phaseWindow τ := by
  intro q hq
  exact ⟨⟨by rw [abs_of_pos hq.1.2]; exact hq.1.1.2.1,
    lt_of_le_of_lt hq.1.1.2.2 (lt_add_of_pos_right s.delta H.P.ε_pos),Or.inr hq.1.1.2.2⟩,hq.2⟩

theorem positive_inclusion_open (τ : ℝ) : IsOpenEmbedding (Set.inclusion (positive_subset s H τ)) := by
  apply IsOpenEmbedding.inclusion
  have heq : (Subtype.val ⁻¹' SBase.childPositive s.delta H.P.ε τ :
      Set (seamModel s.delta H.P.ε ∩ phaseWindow τ : Set Ambient)) =
      {q | 0 < q.val.1.im} := by
    ext q
    constructor
    · intro hq
      exact hq.1.2
    · intro hi
      change 0 < q.val.1.im at hi
      exact ⟨⟨⟨hi.le,by simpa only [abs_of_pos hi] using q.property.1.1,
        q.property.1.2.2.resolve_left (not_le_of_gt hi)⟩,hi⟩,q.property.2⟩
  rw [heq]
  exact isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val))

def sheetMap (τ θ : ℝ) (u : SBase.sheetTarget s.delta H.P.ε τ θ) : Stage T m :=
  glued s H (SBase.sheetToPositive s.delta H.P.ε τ θ u)

theorem sheetMap_open (E : CollarEmbedding s H) (τ θ : ℝ) : IsOpenEmbedding (sheetMap s H τ θ) :=
  ((E τ).comp (positive_inclusion_open s H τ)).comp (SBase.sheetToPositive_open s.delta H.P.ε τ θ)

def childChart (E : CollarEmbedding s H) (τ θ : ℝ) : OpenPartialHomeomorph (Stage T m) H4 :=
  SBase.chartFrom (SBase.sheetTarget s.delta H.P.ε τ θ) (SBase.sheetTarget_open _ _ _ _)
    (SBase.sheetTarget_nonempty (ExplicitFiniteGeneratorTubes.radius_pos _ _) H.P.ε_pos τ θ)
    (sheetMap s H τ θ) (sheetMap_open s H E τ θ)

theorem childChart_source (E : CollarEmbedding s H) (τ θ : ℝ) :
    (childChart s H E τ θ).source = glued s H '' (childPiece s.delta H.P.ε θ ∩ phaseWindow τ) := by
  rw [childChart,SBase.chartFrom_source]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨SBase.sheetQ s.delta u,SBase.sheetQ_piece H.P.ε_pos u,?_⟩
    change glued s H (SBase.sheetQ s.delta u) = glued s H (SBase.sheetToPositive _ _ _ _ u)
    rw [SBase.sheetToPositive_val]
  · rintro ⟨q,hq,rfl⟩
    let u : SBase.sheetTarget s.delta H.P.ε τ θ :=
      ⟨SBase.pieceCoords ⟨q,hq⟩,SBase.pieceCoords_target ⟨q,hq⟩⟩
    refine ⟨u,?_⟩
    change glued s H (SBase.sheetToPositive _ _ _ _ u) = glued s H q
    rw [SBase.sheetToPositive_val]
    exact congrArg (glued s H) (SBase.sheetQ_pieceCoords ⟨q,hq⟩)

theorem childChart_apply (E : CollarEmbedding s H) (τ θ : ℝ) (q : Ambient)
    (hq : q ∈ childPiece s.delta H.P.ε θ ∩ phaseWindow τ) :
    (childChart s H E τ θ (glued s H q)).val = !₂[s.delta-‖q.2‖,q.1.re,q.1.im,argNear θ q.2] := by
  let u : SBase.sheetTarget s.delta H.P.ε τ θ :=
    ⟨SBase.pieceCoords ⟨q,hq⟩,SBase.pieceCoords_target ⟨q,hq⟩⟩
  have he : sheetMap s H τ θ u = glued s H q := by
    change glued s H (SBase.sheetToPositive _ _ _ _ u) = glued s H q
    rw [SBase.sheetToPositive_val]
    exact congrArg (glued s H) (SBase.sheetQ_pieceCoords ⟨q,hq⟩)
  rw [← he]
  exact congrArg Subtype.val (SBase.chartFrom_apply _ _ _ _ _ u)
end Poincare4D.SBA5.R2
