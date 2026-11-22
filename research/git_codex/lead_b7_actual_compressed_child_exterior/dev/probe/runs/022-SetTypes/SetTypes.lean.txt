import B7ExteriorShell

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 50000
open Set Topology
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage physicalBoundary rootMark)
open SmoothStageLead B7BBranch SeamCompression

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)} {h lam : ℝ}
local notation "T" => B7A.tree Q (seamPort s)
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
variable (D : Set ↥(Stage T m))
#check D
#check (physicalBoundary T m : Set ↥(Stage T m))
#check (⇑(B7A.into Q (seamPort s) m) : ↥(Stage T m) → ↥(Stage Q (m+1)))
#check (⇑(canonical C hh hhε hp hl hs) : ↥(Stage T m) → ↥(Stage Q (m+1)))
#check (D ∩ physicalBoundary T m : Set ↥(Stage T m))
#check (D ∩ physicalBoundary T m = range (rootMark T m))
def tmp0 : Set ↥(Stage Q (m+1)) := @Set.image ↥(Stage T m) ↥(Stage Q (m+1)) (⇑(B7A.into Q (seamPort s) m)) D
def tmp1 : Set ↥(Stage Q (m+1)) := @Set.image ↥(Stage T m) ↥(Stage Q (m+1)) (⇑(canonical C hh hhε hp hl hs)) D

end Poincare4D.B7Exterior
