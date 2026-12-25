import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedDonorReserve4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Separation of the original ambient crossing points from their assigned
full donor tori. Each receiver has finitely many marked sources. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private def fullDonorStrip (Qv : P1APreparedStage3Output_v5 η P) (hL : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) (s : Bool) (a w : ℝ) (ha : 0 < a) (hab : a ≤ 1/200)
    (hw : 0 < w) (hwb : w ≤ a/8) : Set M :=
  (SwarmV5.swarmLiftParTorus Qv hL k s (extra05_abs_le_16_of_le ha hab) hw
    (extra05_rho_le_32_of_le hab hwb)).torusMap '' swarmFullThickTorus4D

/-- A fixed physical point misses all sufficiently low positive normal
strips. A single strip through the point, if it exists, provides the bound. -/
theorem cdxAstra25_full_donors_below_point (Qv : P1APreparedStage3Output_v5 η P)
    (hL : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ) (m : M) :
    ∃ b > (0:ℝ), ∀ (s : Bool) (a w : ℝ) (ha : 0<a) (hab : a≤1/200)
      (hw : 0<w) (hwb : w≤a/8), a < b →
      m ∉ (SwarmV5.swarmLiftParTorus Qv hL k s (extra05_abs_le_16_of_le ha hab) hw
        (extra05_rho_le_32_of_le hab hwb)).torusMap '' swarmFullThickTorus4D := by
  classical
  by_cases hit : ∃ s a w ha hab hw hwb, m ∈ fullDonorStrip Qv hL k s a w ha hab hw hwb
  · obtain ⟨s₀,a₀,w₀,ha₀,hab₀,hw₀,hwb₀,hm⟩ := hit
    refine ⟨a₀/2,half_pos ha₀,?_⟩
    intro s a w ha hab hw hwb hlt
    exact fun h => disjoint_left.mp
      (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hL k s s₀ ha hab hw hwb
        ha₀ hab₀ hw₀ hwb₀ (by linarith)) h hm
  · exact ⟨1,zero_lt_one,fun s a w ha hab hw hwb _ hm =>
      hit ⟨s,a,w,ha,hab,hw,hwb,hm⟩⟩

section Selected
variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift} {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- One compatible donor family on the selected separator avoids each
matched source point throughout its full thickened torus. -/
theorem cdxAstra25_selected_donors_off_marks_below (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hc : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (c : Qv.Q.S.κ → ℝ) (hcpos : ∀ l, 0 < c l) :
    ∃ R : CdxAstra25SelectedDonors Sel, (∀ p, R.offset p < c (cdxAstra25_partnerBase Sel p)) ∧
      ∀ p : S2BPuncIdx Sel,
      (G.C p.1).disc.core p.2.1 ∉ (R.torus p).torusMap '' swarmFullThickTorus4D := by
  classical
  let lab := cdxAstra25_partnerBase Sel
  let mark (p : S2BPuncIdx Sel) := (G.C p.1).disc.core p.2.1
  choose d hd hoff using cdxAstra25_full_donors_below_point Qv hLift
  let J (l : Qv.Q.S.κ) := (partnerBase_finite Sel l).toFinset
  let b (l : Qv.Q.S.κ) := if h : (J l).Nonempty then (J l).inf' h (fun p => d l (mark p)) else 1
  have hb (l) : 0 < b l := by
    dsimp only [b]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun p _ => hd l (mark p)
    · exact zero_lt_one
  obtain ⟨R,hR⟩ := cdxAstra25_selected_donor_reserve_below Sel hFull hc (fun l => min (c l) (b l))
    (fun l => lt_min (hcpos l) (hb l))
  refine ⟨R,fun p => (hR p).trans_le (min_le_left _ _),?_⟩
  intro p
  have hp : p ∈ J (lab p) := (partnerBase_finite Sel _).mem_toFinset.mpr rfl
  have hbound : b (lab p) ≤ d (lab p) (mark p) := by
    dsimp only [b]
    rw [dite_eq_left ⟨p,hp⟩]
    exact Finset.inf'_le _ hp
  have h := hoff (lab p) (mark p) false (R.offset p) (R.width p) (R.offset_pos p) (R.offset_le p)
    (R.width_pos p) (R.width_le p) ((hR p).trans_le ((min_le_right _ _).trans hbound))
  have heq : (R.torus p).torusMap = (SwarmV5.swarmLiftParTorus Qv hLift (lab p) false
      (R.offset_bd p) (R.width_pos p) (R.width_bd p)).torusMap := funext (R.torus p).torusMap_eq
  rw [heq]
  exact h

theorem cdxAstra25_selected_donors_off_marks (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hc : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1) :
    ∃ R : CdxAstra25SelectedDonors Sel, ∀ p : S2BPuncIdx Sel,
      (G.C p.1).disc.core p.2.1 ∉ (R.torus p).torusMap '' swarmFullThickTorus4D := by
  obtain ⟨R,_,h⟩ := cdxAstra25_selected_donors_off_marks_below Sel hFull hc
    (fun _ => 1) (fun _ => zero_lt_one)
  exact ⟨R,h⟩

theorem cdxAstra25_selected_full_donor_isCompact {Sel : Extra05EPunctureSelection G}
    (R : CdxAstra25SelectedDonors Sel) (p : S2BPuncIdx Sel) :
    IsCompact ((R.torus p).torusMap '' swarmFullThickTorus4D) :=
  SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
    ((R.torus p).htor_cd.continuousOn.mono (R.torus p).htor_dom_full)

end Selected
#print axioms cdxAstra25_full_donors_below_point
#print axioms cdxAstra25_selected_donors_off_marks_below
#print axioms cdxAstra25_selected_donors_off_marks
#print axioms cdxAstra25_selected_full_donor_isCompact
end Poincare4DModern.Core
