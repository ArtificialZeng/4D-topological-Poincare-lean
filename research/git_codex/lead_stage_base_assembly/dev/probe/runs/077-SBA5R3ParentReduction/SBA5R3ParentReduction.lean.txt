import SBA5R3ChildTransport
import SBA5R3ParentFacts
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set
namespace Poincare4D.SBA5.R3
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead
open R2
variable {T : LevelTree} {m : ℕ}

def parentCharts_changeChild (s : SeamIndex T m) (H : Halves s) (Q : ParentCharts s H) :
    ParentCharts s (concreteHalves s H.P) where
  chart := Q.chart
  source := by
    intro τ
    rw [Q.source]
    apply image_congr
    intro q hq
    have hi := R2.parentPiece_nonpos s H hq.1
    exact (R2.glued_parent_eq s H hi).trans (R2.glued_parent_eq s (concreteHalves s H.P) hi).symm
  apply := by
    intro τ q hq
    have hi := R2.parentPiece_nonpos s H hq.1
    have heq : R2.glued s (concreteHalves s H.P) q = R2.glued s H q :=
      (R2.glued_parent_eq s (concreteHalves s H.P) hi).trans (R2.glued_parent_eq s H hi).symm
    rw [heq]
    exact Q.apply τ q hq

/-- Remaining parent-chart family for the certified base. -/
def ParentCompatibilityTargetR3 : Prop :=
  pcollCornerSmoothTarget → pcollA3OutsideTarget → pcollA3JunctionTargetR2 →
  ∀ (hA1 : SBase.A1) (T : LevelTree) (m : ℕ) (s : SeamIndex T m),
    Nonempty (Halves s) → (∀ H : Halves s, Nonempty (ParentCharts s H)) →
    ∃ (P : R2.Parent s) (Q : ParentCharts s (concreteHalves s P)),
      ∀ τ j, Compat (Q.chart τ) ((baseOfA1Certified T m hA1).chart j)

theorem collarResidualTargetR3_iff_parent :
    CollarResidualTargetR3 ↔ ParentCompatibilityTargetR3 := by
  constructor
  · intro h hL hO hJ hA1 T m s hH hQ
    obtain ⟨H,Q,O,hp,_⟩ := h hL hO hJ hA1 T m s hH hQ
    exact ⟨H.P,parentCharts_changeChild s H Q,hp⟩
  · intro h hL hO hJ hA1 T m s hH hQ
    obtain ⟨P,Q,hp⟩ := h hL hO hJ hA1 T m s hH hQ
    let H := concreteHalves s P
    let O := R2.collarOpenness_holds s H
    exact ⟨H,Q,O,hp,child_compat_certified_base s P hA1 (R2.collarEmbedding_of_open s H O)⟩
end Poincare4D.SBA5.R3
