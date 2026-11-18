import B7WholeExteriorPieces
import B7RoofCoverRetractions

/-! The exact accepted half compression, used at its selected cutoff height. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression B7BBranch B7Theorem42Actual
open B7RoofCover (Input Radii seam seamPort_seam chooseRadii)

variable {Q : LevelTree}

def coverInput (G : GeometricTower Q 3) (pin : BlockPin G) : Input Q :=
  ⟨G, pin, (certifiedCollars Q).base, fun s => (certifiedCollars Q).seam s.val⟩

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

abbrev selectedHeight (a : PortIndex Q 0) : ℝ :=
  ((adjustedFamily h41 G pin (certifiedCollars Q)).child a).height

def radii : Radii (coverInput G pin) :=
  { chooseRadii (coverInput G pin) with
    h := selectedHeight h41 G pin
    h_pos := fun a => ((adjustedFamily h41 G pin (certifiedCollars Q)).child a).height_pos
    h_lt := fun a => ((adjustedFamily h41 G pin (certifiedCollars Q)).child a).height_lt }

abbrev outside : Set (Stage Q 3) := (range (actualPlacement h41 G pin).I.into)ᶜ

abbrev canonicalRange (a : PortIndex Q 0) : Set (Stage Q 3) :=
  range (canonical ((coverInput G pin).collar a)
    ((radii h41 G pin).h_pos a) ((radii h41 G pin).h_lt a)
    (half_pos Q a) (half_lt_one Q a) (show (seam Q a).val.d = 0 from rfl))

private theorem adjustChild_range_canonical
    {B : StageBase Q 3} {s : SeamIndex Q 3} {a : PortIndex Q 0}
    (C : SeamCollar B s) (hs : s.d = 0) (ha : seamPort s = a)
    (J : Reembedding (theorem42Branches G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    {lam : ℝ} (hp : 0 < lam) (hl : lam < 1) :
    let F := adjustChild G pin C hs ha J agree lam hp hl
    range F.map ⊆ range (canonical C F.height_pos F.height_lt hp hl hs) := by
  subst a
  dsimp only
  rintro y ⟨x,hx⟩
  exact ⟨J.into.into x,hx⟩

theorem child_subset_canonical (a : PortIndex Q 0) :
    range (childMap h41 G pin (certifiedCollars Q) a) ⊆ canonicalRange h41 G pin a := by
  let C := (coverInput G pin).collar a
  let D := theorem42ChildReembeddings h41 G pin
  exact adjustChild_range_canonical G pin C rfl (seamPort_seam a)
    (D.J a) (D.agrees a) (half_pos Q a) (half_lt_one Q a)

theorem canonical_subset_branch (a : PortIndex Q 0) :
    canonicalRange h41 G pin a ⊆ branchSet Q 2 a := by
  unfold canonicalRange
  rw [range_canonical]
  apply union_subset
  · apply (image_mono (B7Exterior.compressed_subset_strip ((coverInput G pin).collar a) ((radii h41 G pin).h_pos a)
      (half_pos Q a) (half_lt_one Q a))).trans
    exact B7RoofCover.closedStrip_subset_branch (radii h41 G pin) a
  · intro x hx
    exact (seamPort_seam a) ▸ hx.1

theorem canonical_isClosed (a : PortIndex Q 0) :
    IsClosed (canonicalRange h41 G pin a) :=
  (isCompact_range (canonical ((coverInput G pin).collar a)
    ((radii h41 G pin).h_pos a) ((radii h41 G pin).h_lt a)
    (half_pos Q a) (half_lt_one Q a) rfl).continuous).isClosed

theorem canonical_gamma_iff (a : PortIndex Q 0) {q : ℂ × ℂ}
    (hq : q ∈ strip (seam Q a).val.delta ((radii h41 G pin).h a)) :
    ((coverInput G pin).collar a).Γ q ∈ canonicalRange h41 G pin a ↔
      ‖q.2‖ ≤ scale ((radii h41 G pin).h a) (half Q a) q.1.im * (seam Q a).val.delta :=
  B7Exterior.gamma_mem_canonical_range_iff _ ((radii h41 G pin).h_pos a)
    ((radii h41 G pin).h_lt a) (half_pos Q a) (half_lt_one Q a) rfl hq

theorem branch_outside_iff (a : PortIndex Q 0) {x : Stage Q 3} (hx : x ∈ branchSet Q 2 a) :
    x ∈ outside h41 G pin ↔ x ∉ range (childMap h41 G pin (certifiedCollars Q) a) := by
  have h := Set.ext_iff.mp (B7WholeExterior.childExterior_eq h41 G pin a) x
  exact ⟨fun ho => (h.mpr ⟨hx,ho⟩).2, fun hj => (h.mp ⟨hx,hj⟩).2⟩

theorem branch_outside_of_noncanonical (a : PortIndex Q 0) {x : Stage Q 3}
    (hx : x ∈ branchSet Q 2 a) (hc : x ∉ canonicalRange h41 G pin a) : x ∈ outside h41 G pin :=
  (branch_outside_iff h41 G pin a hx).2 fun hj => hc (child_subset_canonical h41 G pin a hj)

end Poincare4D.B7RestrictedRoof
