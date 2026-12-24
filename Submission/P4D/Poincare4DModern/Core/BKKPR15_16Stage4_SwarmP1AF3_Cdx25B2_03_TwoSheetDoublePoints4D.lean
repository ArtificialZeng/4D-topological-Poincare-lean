import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00A2_TwoBallPairing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer the finite self-intersection threshold to a punctured sphere
whose two localized sheet charts contain every self-intersection.
This proves the finite-double-point and half-core separation fields
without assuming finiteness for the new cap. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {k : Qv.Q.S.κ}
  {Th : S31SSheetPairingThresh (s31sSixthCapRadius η_fill) Qv hLift S1 sep k}
  {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
  {D : SmoothCap4D b}

set_option maxHeartbeats 900000 in
theorem cdx25B2_twoSheet_finDP_half_disj
    (TB : S31STwoBallSheetData Qv hLift S1 sep k Th D)
    (hOff : Function.Injective TB.o_s)
    (hDP : ∀ p ∈ D.disc.doublePoints,
      ∃ s t : Bool, p.1.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) ∧
        p.2.1 ∈ Metric.closedBall (TB.c_s t) (TB.R_s t)) :
    D.disc.doublePoints.Finite ∧
      Disjoint (D.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2})
        (D.disc.core '' {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖}) := by
  classical
  let A (s t : Bool) : Set (ClosedD2 × ClosedD2) :=
    {p | p ∈ D.disc.doublePoints ∧ p.1.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) ∧
      p.2.1 ∈ Metric.closedBall (TB.c_s t) (TB.R_s t)}
  let φ (s : Bool) (u : ClosedD2) : ClosedD2 :=
    if hu : u.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) then
      ⟨TB.φ_s s u.1, by
        have hmem : TB.φ_s s u.1 ∈ Metric.closedBall (0 : Euc 2) (1/2-TB.r₀) := by
          rw [← TB.hφ_image s]; exact ⟨_,hu,rfl⟩
        exact mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hmem,TB.hr₀_pos])⟩
    else ⟨0,mem_closedBall_self zero_le_one⟩
  have hφ (s : Bool) (u : ClosedD2) (hu : u.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s)) :
      (φ s u).1 = TB.φ_s s u.1 := by
    dsimp only [φ]
    rw [dite_eq_left hu]
  have hφinj (s : Bool) : InjOn (φ s) {u : ClosedD2 | u.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s)} := by
    intro u hu v hv h
    apply Subtype.ext
    apply TB.hφ_inj s hu hv
    rw [← hφ s u hu,← hφ s v hv,h]
  have hcore (s : Bool) (u : ClosedD2) (hu : u.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s)) :
      D.disc.core u = SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) (φ s u) := by
    have h := TB.hAgree_ball s u.1 hu
    have he : (⟨u.1, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (1/2:ℝ) ≤ 1) (TB.hBall_half s hu))⟩ : ClosedD2) = u :=
      Subtype.ext rfl
    rw [he] at h
    change D.disc.core u = (sep.M_B1 k).disc.framing (φ s u,TB.o_s s)
    rw [← (sep.M_B1 k).disc.extMap_eq ((φ s u),TB.o_s s),handleToEuc4,hφ s u hu]
    exact h
  have hA (s t : Bool) : (A s t).Finite := by
    let B := {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ (TB.o_s s).1 ≠ (TB.o_s t).1) ∧
      SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s s) p.1 =
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (TB.o_s t) p.2}
    have hB : B.Finite := Th.hSlice_fin_self _ _ (TB.ho_lt s) (TB.ho_lt t)
    let f : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p => (φ s p.1,φ t p.2)
    apply Set.Finite.of_injOn (f := f) _ _ hB
    · intro p hp
      have hpDP : p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2 := hp.1
      refine ⟨?_,(hcore s p.1 hp.2.1).symm.trans (hpDP.2.trans (hcore t p.2 hp.2.2))⟩
      by_cases hst : s = t
      · subst t
        exact Or.inl (fun he => hpDP.1 (hφinj s hp.2.1 hp.2.2 he))
      · exact Or.inr (fun he => hst (hOff (Subtype.ext he)))
    · intro p hp q hq he
      exact Prod.ext (hφinj s hp.2.1 hq.2.1 (congrArg Prod.fst he))
        (hφinj t hp.2.2 hq.2.2 (congrArg Prod.snd he))
  refine ⟨(Set.finite_iUnion fun s => Set.finite_iUnion fun t => hA s t).subset ?_,?_⟩
  · intro p hp
    obtain ⟨s,t,hs,ht⟩ := hDP p hp
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨t,⟨hp,hs,ht⟩⟩⟩
  · rw [Set.disjoint_left]
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    change ‖(u : Euc 2)‖ < 1/2 at hu
    change 1/2 ≤ ‖(v : Euc 2)‖ at hv
    have hne : u ≠ v := by intro h; rw [h] at hu; exact not_lt_of_ge hv hu
    obtain ⟨s,t,hs,ht⟩ := hDP (u,v) ⟨hne,he.symm⟩
    exact not_lt_of_ge hv (mem_ball_zero_iff.mp (TB.hBall_half t ht))

theorem cdx25B2_twoSheet_half_core_inj
    (TB : S31STwoBallSheetData Qv hLift S1 sep k Th D)
    (hDP : ∀ p ∈ D.disc.doublePoints,
      ∃ s t : Bool, p.1.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) ∧
        p.2.1 ∈ Metric.closedBall (TB.c_s t) (TB.R_s t)) :
    InjOn D.disc.core {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖} := by
  intro u hu v _ he
  by_contra hne
  obtain ⟨s,t,hs,ht⟩ := hDP (u,v) ⟨hne,he⟩
  exact not_lt_of_ge (show 1/2 ≤ ‖(u : Euc 2)‖ from hu)
    (mem_ball_zero_iff.mp (TB.hBall_half s hs))

/-- For a two-sheet localization, the existing pairing transport and
finite self-intersection transfer certify all five core fields at the
original control radius. -/
theorem cdx25B2_twoSheet_core_fields
    (TB : S31STwoBallSheetData Qv hLift S1 sep k Th D)
    (hOff : Function.Injective TB.o_s)
    (hDP : ∀ p ∈ D.disc.doublePoints,
      ∃ s t : Bool, p.1.1 ∈ Metric.closedBall (TB.c_s s) (TB.R_s s) ∧
        p.2.1 ∈ Metric.closedBall (TB.c_s t) (TB.R_s t)) :
    D.disc.doublePoints.Finite ∧
    Disjoint (D.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2})
      (D.disc.core '' {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖}) ∧
    (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1/2 ∧ ‖(v : Euc 2)‖ < 1/2) ∧
    (∀ m (u v : ClosedD2), D.disc.core u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
    (∀ m : Qv.Q.S.κ,
      Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        D.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D D.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
  obtain ⟨hFin,hHalf⟩ := cdx25B2_twoSheet_finDP_half_disj TB hOff hDP
  exact ⟨hFin,hHalf,s31s_twoBall_pairing_transport η_fill Qv hLift S1 sep k Th D TB⟩

#print axioms cdx25B2_twoSheet_finDP_half_disj
#print axioms cdx25B2_twoSheet_half_core_inj
#print axioms cdx25B2_twoSheet_core_fields
end Poincare4DModern.Core
