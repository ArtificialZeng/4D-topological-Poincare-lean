import TypeIIStagePlacementTarget
import FlatCellStar

/-!
# CL-ACTUAL-TYPE-II-OPEN-ROOM: frozen raw targets (S10 successor named by root 97683da35)

Codex root's approval of the stage placement (`integration 97683da35`) says what must come before Lemma 8.1. A
successor must establish an actual ambient open-chart room containing the whole transported disk and its collar,
with continuity, inverse and flatness. The piecewise `stagePlacement` of `CL-ACTUAL-TYPE-II-STAGE-PLACEMENT` is not
claimed continuous, open or flat. These targets supply that room for the SAME same-child placement.

* **`stageOpenRoomTarget`.** There is ONE `OpenPartialHomeomorph E : Ambient → Ambient`, so `E` is continuous with
  continuous inverse on open source and target, such that:
  - its source contains the whole prototype region `{x | ‖x.2.2‖ ≤ 2}`;
  - in particular its source contains the whole ORIGINAL capsule lift `boxLift W L '' spanDomain`, which includes the
    collar removed from `truncDisk`, and every prototype box `spanBox 2 L w₀`;
  - `E` equals `stagePlacement T D w` on that region;
  - `E` keeps the height on its source.
* **`placedDiskFlatTarget`.** The placed ORIGINAL type II disk
  `stagePlacement T D w '' (boxLift W L '' truncDisk 2)` is a flat 2-cell (`IsFlatTwoCell`, `FlatCellStar`).

Not claimed:
- Lemma 8.1 itself;
- the signed Cantor heights, `θ` (1)–(4), the hairs and the Step 3 mapping cylinder;
- Casson standardness, DET and Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIOpenRoom

open Set
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement)

/-- **The actual ambient open-chart room of the same-child placement.** -/
def stageOpenRoomTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)),
    ∃ E : OpenPartialHomeomorph Ambient Ambient,
      {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source ∧
      (∀ W L : ℝ, boxLift W L '' spanDomain ⊆ E.source) ∧
      (∀ L w₀ : ℝ, spanBox 2 L w₀ ⊆ E.source) ∧
      (∀ x : Ambient, ‖x.2.2‖ ≤ 2 → E x = stagePlacement T D w x) ∧
      (∀ x ∈ E.source, (E x).2.1 = x.2.1)

/-- **The placed ORIGINAL type II disk is a flat 2-cell.** -/
def placedDiskFlatTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) {W : ℝ}, 0 < W → ∀ L : ℝ,
    Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (boxLift W L '' truncDisk 2))

end Poincare4D.ActualTypeIIOpenRoom
