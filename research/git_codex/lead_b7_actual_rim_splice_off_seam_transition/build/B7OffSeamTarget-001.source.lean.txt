import B7OffSeamObstruction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead B7Theorem42Actual
open B7RimGerm (graftPortSeam)
open B7FullRim (placedRadius)
open B7SectorSplice (Scale Fits formula)
open SSRimCharts (rimChart_source)

/-- The former affine plateau cannot be the wide overlap with the accepted
old placement. The mismatch occupies an actual open set in every window. -/
def wideAgreementObstruction : Prop :=
  ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    (a : PortIndex Q 0) {B' : StageBase (OldSource h41 G pin) 3}
    (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))
    {P : Scale} {η : ℝ}, Fits P C' (oldHost a) (placedRadius a) η →
    ∀ τ θ : ℝ, ∃ U : Set (Stage (OldSource h41 G pin) 3),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ B7SpliceRank.patch C' η τ θ ∧
      ∀ x ∈ U, P.b < ‖B7SpliceRank.rawNormal C' τ θ x‖ ∧
        formula C' (oldHost a) P (placedRadius a) η x ≠ (actualPlacement h41 G pin).I.into x

theorem wideAgreementObstruction_holds : wideAgreementObstruction := by
  intro h41 Q G pin a B' C' P η F τ θ
  let U := B7SpliceRank.patch C' η τ θ ∩
    {x | P.b < ‖B7SpliceRank.rawNormal C' τ θ x‖} ∩
    {x | formula C' (oldHost a) P (placedRadius a) η x ≠ oldMap h41 G pin x}
  refine ⟨U,isOpen_affine_mismatch h41 G pin a C' F τ θ,?_,fun _ hx => hx.1.1,
    fun _ hx => ⟨hx.1.2,hx.2⟩⟩
  obtain ⟨d,hb,hd⟩ := exists_between F.b_lt
  let delta := (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta
  let q := B7RimGerm.rimPoint (delta+d) τ θ
  obtain ⟨ht,hw,hn,he⟩ := outward_affine_ray h41 G pin a C' F τ θ d hb.le hd
  refine ⟨C'.Γ q,⟨⟨⟨q,ht,rfl⟩,?_⟩,?_⟩,he⟩
  · rw [rimChart_source]
    exact ⟨q,hw,rfl⟩
  · change P.b < ‖B7SpliceRank.rawNormal C' τ θ (C'.Γ q)‖
    rw [B7SpliceRank.rawNormal_rep C' τ θ hw,hn]
    exact hb

end Poincare4D.B7OffSeam
