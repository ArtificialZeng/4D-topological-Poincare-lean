import B7ExteriorCore

/-! The height and protected root core of the accepted adjusted child. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression B7BBranch

/-- The protection uses the exact height chosen by the accepted adjusted child. -/
theorem adjustedChild_coreAxis {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : StageBase Q 3} {s : SeamIndex Q 3} (C : SeamCollar B s) (hs : s.d = 0)
    (J : Reembedding (theorem42Branches G pin (seamPort s)).tower 2)
    (agree : J.AgreesUpTo 1 (Nat.le_succ 1) (Nat.le_succ 1))
    (lam : ℝ) (hp : 0 < lam) (hl : lam < 1) :
    CoreAxis C (adjustChild G pin C hs rfl J agree lam hp hl).height
      (rootCore (s := s) (theorem42Branches G pin (seamPort s)).tower) := by
  let H := B7A.exists_strip_protects_branch_spines G pin C hs
  change CoreAxis C H.choose _
  intro q hq hN
  have h := (Set.ext_iff.mp (B7A.spine_eq G pin (seamPort s) 0) (C.Γ q)).1 hN
  exact (H.choose_spec.choose_spec.choose_spec 0 q hq h).1

end Poincare4D.B7Exterior
