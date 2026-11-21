import R10FSourceChecks
import R10FAssociationR41

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open IdealDesign IdealHandleModel ActualAlphaDesign JointAssociation JointAssociationR4
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (SBDefiningData)
open Poincare4D.BingShrinking.Whitehead (Ambient)

abbrev ClosedBidisk := {z : ℂ × ℂ | ‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 4}
abbrev ClosedDesignAnnular := {X : Ambient | 0 ≤ X.2.1 ∧ X.2.1 ≤ 1 ∧ ‖X.2.2‖ ≤ 4}

def closedDesignChart (X : ClosedDesignAnnular) : ClosedBidisk := ⟨rawChart X, X.2.2.2, by
  rw [norm_rawChart (by dsimp [radial]; linarith [X.2.1])]
  dsimp [radial]
  linarith [X.2.2.1]⟩

theorem closedDesignChart_rim_iff (X : ClosedDesignAnnular) :
    ‖(closedDesignChart X).val.2‖ = 4 ↔ X.val.2.1 = 1 := by
  change ‖(rawChart X).2‖ = 4 ↔ X.val.2.1 = 1
  rw [norm_rawChart (by dsimp [radial]; linarith [X.2.1])]
  dsimp [radial]
  constructor <;> intro h <;> linarith

abbrev ClosedCarrier (S : CantorTreeCode) := R10F.closedDesignCarrier S

/-- The same all-depth Whitehead relation, now including radial level one. -/
def closedDesignWhGen (S : CantorTreeCode) (a b : ClosedCarrier S) : Prop :=
  ∃ X Y : ClosedDesignAnnular,
    (∀ n, SameStagePiece (pathDesignOf S) n (X : Ambient) (Y : Ambient)) ∧
    a.val = (closedDesignChart X).val ∧ b.val = (closedDesignChart Y).val

def closedDesignSetoid (S : CantorTreeCode) : Setoid (ClosedCarrier S) where
  r := Relation.EqvGen (closedDesignWhGen S)
  iseqv := Relation.EqvGen.is_equivalence _

abbrev ClosedDesign (S : CantorTreeCode) := Quotient (closedDesignSetoid S)

def closedProjection (S : CantorTreeCode) : C(ClosedCarrier S, ClosedDesign S) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

def closedRim (S : CantorTreeCode) : Set (ClosedCarrier S) := {a | ‖a.val.2‖ = 4}

def openRepresentative {S : CantorTreeCode} (a : designCarrier S) : ClosedCarrier S :=
  ⟨a.val.val, subset_closure ⟨a, a.property, rfl⟩⟩

theorem openRepresentative_continuous (S : CantorTreeCode) :
    Continuous (openRepresentative (S := S)) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem open_wh_into_closed {S : CantorTreeCode} {a b : designCarrier S}
    (h : designWhGen S a b) : closedDesignWhGen S (openRepresentative a) (openRepresentative b) := by
  rcases h with ⟨X,Y,hXY,ha,hb⟩
  exact ⟨⟨X, X.2.1, X.2.2.1.le, X.2.2.2.le⟩,
    ⟨Y, Y.2.1, Y.2.2.1.le, Y.2.2.2.le⟩, hXY, congrArg Subtype.val ha, congrArg Subtype.val hb⟩

def includeDesign (S : CantorTreeCode) : C(DesignSpace S, ClosedDesign S) :=
  ⟨Quot.lift (fun a => closedProjection S (openRepresentative a))
      (fun _ _ h => Quotient.sound (.rel _ _ (open_wh_into_closed h))),
    continuous_quot_lift _ ((closedProjection S).continuous.comp (openRepresentative_continuous S))⟩

theorem includeDesign_reads (S : CantorTreeCode) (a : designCarrier S) :
    includeDesign S (designProjection S a) = closedProjection S (openRepresentative a) := rfl

/-- Canonical compact comparison target, kept outside the row assembly. -/
def canonicalCompactExtension {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) : Prop :=
  ∃ e : ClosedDesign O.readout ≃ₜ M.B.design,
    (∀ z, (e (includeDesign O.readout z)).val = (M.g z).val) ∧
    (fun a => (e (closedProjection O.readout a)).val) '' closedRim O.readout = D.positiveFrontier

theorem cantorHeight_top : cantorHeight (fun _ => true) = 1 := by
  unfold cantorHeight
  simp only [↓reduceIte]
  calc
    (∑' n : ℕ, (2 : ℝ) / 3^(n+1)) = ∑' n : ℕ, (2/3 : ℝ) * (1/3 : ℝ)^n := by
      apply tsum_congr
      intro n
      rw [pow_succ, one_div_pow]
      field_simp
    _ = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/3 : ℝ)‖ < 1)]
      norm_num

theorem frontierSlice_top_empty (S : CantorTreeCode) :
    frontierSlice S (fun _ => true) = ∅ := by
  have h : {x : DesignAnnular | x.val.2.1 = cantorHeight (fun _ => true) ∧ ‖x.val.2.2‖ ≤ 3} = ∅ := by
    rw [cantorHeight_top]
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => (ne_of_lt x.2.2.1) hx.1)
  rw [frontierSlice, h, image_empty]
  simp [designSubset]

theorem branchBinding_top_empty {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {G : R41.GeometricAssociation O D}
    {Y : Type} [MetricSpace Y] {M : MeetingR4 O D Y} (A : R41.BranchBinding G M) :
    A.sliceDomain (fun _ => true) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  let z : A.sliceDomain (fun _ => true) := ⟨x,hx⟩
  have h : A.slice (fun _ => true) z ∈ range (A.slice (fun _ => true)) := mem_range_self z
  rw [A.slice_range, frontierSlice_top_empty] at h
  exact h

end Poincare4D.R10F.R42
