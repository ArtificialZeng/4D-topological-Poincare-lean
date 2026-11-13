import SBA5ResidualR2OpenCover
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.SBA5.R2
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead

/-- Diagnostic remainder, NOT a theorem supplied to close the frozen residual.
The openness component has been proved, leaving exactly the two compatibility
families against the existing, unchanged selected base. -/
def CompatibilityOnlyTargetR2 : Prop :=
  pcollCornerSmoothTarget → pcollA3OutsideTarget → pcollA3JunctionTargetR2 →
  ∀ (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) (s : SeamIndex T m),
    Nonempty (Halves s) → (∀ H : Halves s, Nonempty (ParentCharts s H)) →
    ∃ (H : Halves s) (Q : ParentCharts s H),
      (∀ τ j, Compat (Q.chart τ) ((BaseR2.baseOfA1 T m hA1).chart j)) ∧
      (∀ τ θ j, Compat (childChart s H (collarEmbedding_of_open s H (collarOpenness_holds s H)) τ θ)
        ((BaseR2.baseOfA1 T m hA1).chart j))

theorem collarResidualTargetR2_iff_compatibility :
    CollarResidualTargetR2 ↔ CompatibilityOnlyTargetR2 := by
  constructor
  · intro h hLocal hOutside hJunction hA1 T m s hH hQ
    obtain ⟨H,Q,O,hp,hc⟩ := h hLocal hOutside hJunction hA1 T m s hH hQ
    exact ⟨H,Q,hp,hc⟩
  · intro h hLocal hOutside hJunction hA1 T m s hH hQ
    obtain ⟨H,Q,hp,hc⟩ := h hLocal hOutside hJunction hA1 T m s hH hQ
    exact ⟨H,Q,collarOpenness_holds s H,hp,hc⟩
end Poincare4D.SBA5.R2
