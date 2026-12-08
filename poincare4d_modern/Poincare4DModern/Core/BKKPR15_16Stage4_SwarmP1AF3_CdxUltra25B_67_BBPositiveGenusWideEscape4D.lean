import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_66_WideSeamCoincidence4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D

/-! Keep one actual geometric collision and the single selected body.
A surviving B/B collision cannot disappear by the choice of puncture
selector, and the corresponding genus index is retained on the body
itself. The same puncture forces escape from the common end chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
  {ρ : Qv.Q.S.κ → ℝ}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {W : CdxUltra25WideGlobalPlan Sel V ρ}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

local notation "Idx" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Every actual B/B collision of the selected family's cores is
realized by a B-source, B-target genus index of the given wide body.
At that very puncture some wide coordinate must be outside the
injective Voronoi chart. No reselection of either body or family is
used. -/
theorem cdxUltra25B_BB_hit_on_same_positive_genus_wide_body
    (B : CdxUltra25WideBodyData GN) {m : M}
    (hHit : m ∈ cdxUltra25B_geometricHits (fun x : Idx => (G.C x).disc.core)
      (fun x => x.2.1.isRight)) :
    ∃ p : S2BPuncIdx Sel,
      p.1.2.1.isRight = true ∧ (Sel.partner p.1 p.2).1.2.1.isRight = true ∧
      (G.C p.1).disc.core p.2.1 = m ∧ 0 < (B.branch p.1).g ∧
      (∃ j : Fin (B.branch p.1).g, (B.branch p.1).puncEquiv j = p.2) ∧
      ∃ z ∈ swarmFullThickTorus4D,
        cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
          (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1 z ∉
          V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
  let bad : Idx → Bool := fun x => x.2.1.isRight
  obtain ⟨a,ha⟩ := cdxUltra25B_doubleBadPunctureImage_surj Sel bad ⟨m,hHit⟩
  let p : S2BPuncIdx Sel := a.1
  have hpA : p.1.2.1.isRight = true := a.2.1
  have hpB : (Sel.partner p.1 p.2).1.2.1.isRight = true := a.2.2
  have hpHit : (G.C p.1).disc.core p.2.1 = m := congrArg Subtype.val ha
  let j := (B.branch p.1).puncEquiv.symm p.2
  refine ⟨p,hpA,hpB,hpHit,Nat.zero_lt_of_lt j.isLt,⟨j,(B.branch p.1).puncEquiv.apply_symm_apply p.2⟩,?_⟩
  exact cdxUltra25B_wide_B_forces_coordinate_escape GN p hpB

#print axioms cdxUltra25B_BB_hit_on_same_positive_genus_wide_body
end Poincare4DModern.Core
