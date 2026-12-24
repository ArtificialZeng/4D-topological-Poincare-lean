import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_01_OuterCollarBInj4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact relative B-side replacement interface. The base-cap Whitney pairing
and every A-side parallel cap can be retained from an existing Sub2.4
certificate. Only the new B cores in the inner half require obstacle checks;
the compulsory outer framing is held fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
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
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

/- Closed obstacle clearance is inherited pointwise in the outer half and
is checked only in the inner half. -/
omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
private theorem cdxUltra25B_disj_patch_core
    {f g : ClosedD2 → M} {Z : Set M}
    (hOld : Disjoint (Set.range f) Z)
    (hOuter : ∀ u : ClosedD2, (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ → g u = f u)
    (hInner : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → g u ∉ Z) :
    Disjoint (Set.range g) Z := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ hZ
  by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
  · exact hInner u hu hZ
  · rw [hOuter u (not_lt.mp hu)] at hZ
    exact Set.disjoint_left.mp hOld ⟨u, rfl⟩ hZ

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
private theorem cdxUltra25B_disj_patch_open
    {f g : ClosedD2 → M} {Z : Set M}
    (hOld : Disjoint (f '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) Z)
    (hOuter : ∀ u : ClosedD2, (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ → g u = f u)
    (hInner : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → g u ∉ Z) :
    Disjoint (g '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) Z := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, huopen, rfl⟩ hZ
  by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
  · exact hInner u hu hZ
  · rw [hOuter u (not_lt.mp hu)] at hZ
    exact Set.disjoint_left.mp hOld ⟨u, huopen, rfl⟩ hZ


variable (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (C : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    SmoothCap4D (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
  (hCol : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (p : StandardHandle), x.2.1.isRight = true →
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (C x).disc.framing p = (extra05E_sub25_initCap sep x).disc.framing p)
  (hSmall : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), x.2.1.isRight = true →
    HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (C x).disc.framing))
  (hInnerOpen : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2), x.2.1.isRight = true →
    ‖(u : Euc 2)‖ < 1 / 2 →
    (C x).disc.core u ∉ extra05E_sub25_Zopen Qv S1)
  (hInnerCore : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2), x.2.1.isRight = true →
    ‖(u : Euc 2)‖ < 1 / 2 →
    (C x).disc.core u ∉ extra05E_sub25_Zcore sep x)

include hCol in
private theorem cdxUltra25B_relative_core_eq
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2)
    (hx : x.2.1.isRight = true) (hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖) :
    (C x).disc.core u = (extra05E_sub25_initCap sep x).disc.core u :=
  hCol x (u, ⟨0, mem_closedBall_self zero_le_one⟩) hx hu

/-- Replace only the B parallel caps, preserving all other Sub2.4 data
including the filled pairings and the exact A caps. -/
def cdxUltra25B_relative_replaceB :
    Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 :=
  { hG_eq := sep.hG_eq
    M_A1 := sep.M_A1
    M_B1 := sep.M_B1
    validMB1 := sep.validMB1
    hMA1_collar := sep.hMA1_collar
    hMA1_small := sep.hMA1_small
    hMA1_outerCollar := sep.hMA1_outerCollar
    hMA1_whitney := sep.hMA1_whitney
    hMA1_inner_clear_neckSlab := sep.hMA1_inner_clear_neckSlab
    hMA1_inner_clear_capBdy := sep.hMA1_inner_clear_capBdy
    hMA1_finDP := sep.hMA1_finDP
    hMB1_inner_clear_crescent := sep.hMB1_inner_clear_crescent
    hMB1_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
    hM1_clear_stage1Tor := sep.hM1_clear_stage1Tor
    hM1_clear_retBase := sep.hM1_clear_retBase
    hM1_clear_localFill_closed := sep.hM1_clear_localFill_closed
    hM1_hit_inner := sep.hM1_hit_inner
    hM1_hit_transv := sep.hM1_hit_transv
    C_parA := sep.C_parA
    C_parB := fun k j h => C ⟨k, ⟨.inr j, h⟩⟩
    hCpar_collar := fun k j h p hp => ⟨(sep.hCpar_collar k j h p hp).1,
      (hCol ⟨k, ⟨.inr j, h⟩⟩ p rfl hp).trans (sep.hCpar_collar k j h p hp).2⟩
    hCpar_small := fun k j h => ⟨(sep.hCpar_small k j h).1,
      hSmall ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    hCpar_disj_M1 := fun m k j h => ⟨(sep.hCpar_disj_M1 m k j h).1, by
      apply cdxUltra25B_disj_patch_core (sep.hCpar_disj_M1 m k j h).2
        (fun u hu => cdxUltra25B_relative_core_eq sep C hCol ⟨k, ⟨.inr j, h⟩⟩ u rfl hu)
      intro u hu hm
      exact hInnerCore ⟨k, ⟨.inr j, h⟩⟩ u rfl hu
        (Or.inr (mem_iUnion.mpr ⟨m, hm⟩))⟩
    hCpar_open_disj_ownStage1 := fun k j h => ⟨(sep.hCpar_open_disj_ownStage1 k j h).1, by
      apply cdxUltra25B_disj_patch_open (sep.hCpar_open_disj_ownStage1 k j h).2
        (fun u hu => cdxUltra25B_relative_core_eq sep C hCol ⟨k, ⟨.inr j, h⟩⟩ u rfl hu)
      intro u hu hm
      exact hInnerOpen ⟨k, ⟨.inr j, h⟩⟩ u rfl hu
        (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hm⟩)))⟩
    hCpar_clear_ext := fun k j h => ⟨(sep.hCpar_clear_ext k j h).1, by
      apply cdxUltra25B_disj_patch_core (sep.hCpar_clear_ext k j h).2
        (fun u hu => cdxUltra25B_relative_core_eq sep C hCol ⟨k, ⟨.inr j, h⟩⟩ u rfl hu)
      intro u hu hm
      exact hInnerCore ⟨k, ⟨.inr j, h⟩⟩ u rfl hu (Or.inl hm)⟩
    hCpar_open_clear_v0Stage4Obs := fun k j h => ⟨(sep.hCpar_open_clear_v0Stage4Obs k j h).1, by
      apply cdxUltra25B_disj_patch_open (sep.hCpar_open_clear_v0Stage4Obs k j h).2
        (fun u hu => cdxUltra25B_relative_core_eq sep C hCol ⟨k, ⟨.inr j, h⟩⟩ u rfl hu)
      intro u hu hm
      exact hInnerOpen ⟨k, ⟨.inr j, h⟩⟩ u rfl hu (Or.inl (Or.inr hm))⟩
    hCpar_open_clear_crescent := fun m k j h => ⟨(sep.hCpar_open_clear_crescent m k j h).1, by
      apply cdxUltra25B_disj_patch_open (sep.hCpar_open_clear_crescent m k j h).2
        (fun u hu => cdxUltra25B_relative_core_eq sep C hCol ⟨k, ⟨.inr j, h⟩⟩ u rfl hu)
      intro u hu hm
      exact hInnerOpen ⟨k, ⟨.inr j, h⟩⟩ u rfl hu (Or.inr (mem_iUnion.mpr ⟨m, hm⟩))⟩
    Z_fill_sep := sep.Z_fill_sep
    hZfill_closed := sep.hZfill_closed
    hZfill_disj := sep.hZfill_disj
    hM1_pair := sep.hM1_pair }


include hCol hSmall hInnerOpen hInnerCore in
/-- Preservation of base-cap witnesses under relative replacement. -/
theorem cdxUltra25B_relative_replaceB_base_eq :
    let R := cdxUltra25B_relative_replaceB sep C hCol hSmall hInnerOpen hInnerCore
    R.M_A1 = sep.M_A1 ∧ R.M_B1 = sep.M_B1 ∧ R.Z_fill_sep = sep.Z_fill_sep :=
  ⟨rfl,rfl,rfl⟩

include hCol hSmall hInnerOpen hInnerCore in
private theorem cdxUltra25B_relative_replaceB_init_eq
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.2.1.isRight = true) :
    extra05E_sub25_initCap (cdxUltra25B_relative_replaceB sep C hCol hSmall hInnerOpen hInnerCore) x = C x := by
  rcases x with ⟨k, ⟨j | j,h⟩⟩
  · simp at hx
  · rfl

include hCol hSmall hInnerOpen hInnerCore in
/-- A single relative B-cap repair yields a different admissible separator
with no B-side hits, keeping the original base caps and filling set. -/
theorem cdxUltra25B_exists_caseA_relative_B
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hInj : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (C x).disc.core u = (C y).disc.core v → (x,u) = (y,v))
    (hIO : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
      (C x).disc.core u ≠ (extra05E_sub25_initCap sep y).disc.core v) :
    ∃ sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      (sep'.M_A1 = sep.M_A1 ∧ sep'.M_B1 = sep.M_B1 ∧ sep'.Z_fill_sep = sep.Z_fill_sep) ∧
      ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
        (extra05E_sub25_initCap sep') P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep'),
      ∃ Sel : Extra05EPunctureSelection G,
        ∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false := by
  let R := cdxUltra25B_relative_replaceB sep C hCol hSmall hInnerOpen hInnerCore
  have hr (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.2.1.isRight = true) :
      extra05E_sub25_initCap R x = C x :=
    cdxUltra25B_relative_replaceB_init_eq sep C hCol hSmall hInnerOpen hInnerCore x hx
  have hB : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 R.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap R x).disc.core u =
        (extra05E_sub25_initCap R y).disc.core v → (x,u) = (y,v) := by
    apply (caseASep_initB_core_inj_iff_inner (sep := R)
      hFull.cornerChart_imgBall_pairwise_disjoint).mpr
    constructor
    · intro x y u v hx hy hu hv hEq
      rw [hr x hx,hr y hy] at hEq
      exact hInj x y u v hx hy hu hv hEq
    · intro x y u v hx hy hu hv hEq
      rw [hr x hx,hr y hy,cdxUltra25B_relative_core_eq sep C hCol y v hy hv] at hEq
      exact hIO x y u v hx hy hu hv hEq
  exact ⟨R, cdxUltra25B_relative_replaceB_base_eq sep C hCol hSmall hInnerOpen hInnerCore,
    cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB⟩

#print axioms cdxUltra25B_relative_replaceB
#print axioms cdxUltra25B_relative_replaceB_base_eq
#print axioms cdxUltra25B_exists_caseA_relative_B
end Poincare4DModern.Core
