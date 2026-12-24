import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_27_SelectedThinningHandoff4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The narrow-shell contact projection of the entire thinned Whitney chart,
including closed local-fill balls and retained bases, is restricted to the
prespecified body-disc neighborhood. -/
def Cdx24P2NarrowProjection
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (U : Qv.Q.S.κ → Set (Euc 2)) : Prop :=
  ∀ k (p : StandardHandle),
    (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈ sub24NarrowClosedShellUnion Qv →
      (p.1 : Euc 2) ∈ U k

/-- Native selected ClosedLoc handoff, with all of its original clearance
conditions, plus narrow-shell projection control. The body-disc neighborhoods
are chosen before the handoff. No universal assertion about arbitrary S1 is made. -/
theorem cdx24P2_exists_selected_narrowProjection
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ D : Qv.Q.S.κ → EmbeddedDisc2D,
      (∀ k, (D k).disc ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
      (∀ k (x : ClosedD2), (Qv.Q.S.whitney k).core x ∈ Qv.swarmClosedTorusCarrier k → x.1 ∈ (D k).disc) ∧
      (∀ k (x : ClosedD2), x.1 ∈ (D k).disc →
        (Qv.Q.S.whitney k).core x ∈ (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) ∧
      (∀ k (x y : ClosedD2), x.1 ∈ (D k).disc → y.1 ∈ (D k).disc →
        (Qv.Q.S.whitney k).core x = (Qv.Q.S.whitney k).core y → x = y) ∧
      ∀ U : Qv.Q.S.κ → Set (Euc 2),
        (∀ k, IsOpen (U k)) → (∀ k, (D k).disc ⊆ U k) →
        ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ), (∀ i, 0 < ε i) →
        ∀ Z_extra : Set M, IsClosed Z_extra →
          (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) →
          (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) →
          ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
            V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧ Cdx24P2NarrowProjection S1 U := by
  classical
  have hD (k : Qv.Q.S.κ) := cdx24P2_narrowShell_thinning_outside_bodyDisc Qv hLift hEx k
  choose D hDsmall hDcover hDmodel hDinj hDavoid using hD
  refine ⟨D,hDsmall,hDcover,hDmodel,hDinj,?_⟩
  intro U hU hDU ε hε Z hZ hZw hZc
  have hBounds (k : Qv.Q.S.κ) := hDavoid k (U k) (hU k) (hDU k)
  choose a_req ρ_req ha hρ hAv using hBounds
  obtain ⟨S1,hClear,haS,hρS⟩ :=
    cdx24P2_stage1_closedLoc_withBounds η_fill Qv hLift ε hε a_req ρ_req ha hρ Z hZ hZw hZc
  refine ⟨S1,hClear,?_⟩
  intro k p hp
  have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  exact hAv k (S1.B.a k) (S1.ρ k).1 (haS k) (S1.B.a_room k).2 (S1.ρ k).2.1
    (hρS k) hρ1 p hp

/-- Entire local puncture balls outside the protected parameter neighborhoods
are safe for the narrow guard, including both normal unit faces. -/
theorem cdx24P2_localBall_narrowClear_of_projection
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {U : Qv.Q.S.κ → Set (Euc 2)} (hProj : Cdx24P2NarrowProjection S1 U)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (hBall : Disjoint (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) (U k)) :
    Disjoint (s24cPunctureClosedBall S1 k j) (sub24NarrowClosedShellUnion Qv) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ hsh
  exact Set.disjoint_left.mp hBall (mem_closedBall.mpr (by simpa [dist_eq_norm] using hp))
    (hProj k p hsh)

/-- Fibrewise clearance of every straightened base path follows if its raw
base parameters stay outside the selected protected parameter neighborhood. -/
theorem cdx24P2_straightened_fibre_narrowClear_of_projection
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {U : Qv.Q.S.κ → Set (Euc 2)} (hProj : Cdx24P2NarrowProjection S1 U)
    (k : Qv.Q.S.κ) (Φ : SmoothEucDiffeo 4)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z)
    (u : Euc 2) (v : ClosedD2)
    (hGood : ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u,v.1)))‖ ≤ 1 ∧
      euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u,v.1))) ∉ U k) :
    (S1.B.base k).F (S1.ρ k) (Φ.toEquiv (euc2ProdToEuc4 (u,v.1))) ∉
      sub24NarrowClosedShellUnion Qv := by
  let z := Φ.toEquiv (euc2ProdToEuc4 (u,v.1))
  have hs : euc4SndCLM z = v.1 := by
    rw [show z = Φ.toEquiv (euc2ProdToEuc4 (u,v.1)) from rfl,hΦ_snd]
    exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u,v.1))
  let p : StandardHandle := (⟨euc4FstCLM z,mem_closedBall_zero_iff.mpr hGood.1⟩,v)
  have he : handleToEuc4 p = z := by
    change euc2ProdToEuc4 (euc4FstCLM z,v.1) = z
    rw [← hs]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  intro h
  exact hGood.2 (hProj k p (he.symm ▸ h))

end
#print axioms cdx24P2_exists_selected_narrowProjection
#print axioms cdx24P2_localBall_narrowClear_of_projection
#print axioms cdx24P2_straightened_fibre_narrowClear_of_projection
end Poincare4DModern.Core
