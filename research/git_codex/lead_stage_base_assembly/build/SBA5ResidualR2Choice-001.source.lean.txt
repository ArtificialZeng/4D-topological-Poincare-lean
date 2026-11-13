import SBA5BaseR2
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- The current selection is insensitive to the proof/witness of Nonempty.
This does NOT identify the selected value with a supplied atlas. -/
theorem rawOfA1_eq_choice {T : LevelTree} (hA1 : SBase.A1) (d : ℕ) (v : Vertex T d)
    (p : Nonempty (RawAtlas (T.sign d v))) :
    BaseR2.rawOfA1 T hA1 d v = Classical.choice p := rfl

theorem rawOfA1_eq_choice_from_atlas {T : LevelTree} (hA1 : SBase.A1) (d : ℕ) (v : Vertex T d)
    (A : RawAtlas (T.sign d v)) :
    BaseR2.rawOfA1 T hA1 d v = Classical.choice (show Nonempty (RawAtlas (T.sign d v)) from ⟨A⟩) := rfl
end Poincare4D.SBA5.R2
