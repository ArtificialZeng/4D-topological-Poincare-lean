import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_97_GuardedStepDInsert4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
set_option maxHeartbeats 4000000 in
theorem cdx24_stepD_finWhitney_corridor_sweep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (SC : S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) :
    ∀ (G : Set M), IsClosed G →
      (∀ i p, p ∈ parabLens2D →
        SC.f_core i p ∈ (⋃ k : Qv.Q.S.κ, Set.range (sub24_baseCap0 outCaps (k,true)).disc.core) →
        ∀ τ ∈ Icc (0 : ℝ) 1,
          SC.f_core i (parabGuidingArcDiffeo (p 0) (p 1) 0
            (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ G) →
      ∃ SD : S24CStepDFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par,
        ∀ i k p (v : ClosedD2), p ∈ parabLensInt2D →
          (SD.W i).wCore p = (sub24_baseCap0 outCaps (k,true)).disc.core v →
          ∃ c : ℝ, |p 0+c| < 1 ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
            (SD.W i).wCore (parabGuidingArcDiffeo (p 0) (p 1) c
              (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ G := by
  cdx24_sd_corridor_setup
  have hStep : ∀ (n : ℕ) (st : Cdx24GuardedStepDState B K_par G e n),
      ∃ st' : Cdx24GuardedStepDState B K_par G e (n + 1),
        ∀ i (hi : e i < n), st'.pack i (Nat.lt_succ_of_lt hi) = st.pack i hi := by
    intro n st
    by_cases hex : ∃ i₀ : B.Idx, e i₀ = n
    · obtain ⟨i₀, hi₀⟩ := hex
      cdx24_sd_corridor_newdisc
      cdx24_sd_corridor_insert
    · have hlt : ∀ j, e j < n + 1 → e j < n := fun j hj =>
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h => hex ⟨j, h⟩
      exact ⟨{
        pack := fun j hj => st.pack j (hlt j hj)
        hρ0 := fun j hj => st.hρ0 j _
        hρ1 := fun j hj => st.hρ1 j _
        hΦ_sm := fun j hj => st.hΦ_sm j _
        hΦ_inj := fun j hj => st.hΦ_inj j _
        hΦ_bij := fun j hj => st.hΦ_bij j _
        hCol_sub := fun j hj => st.hCol_sub j _
        hW_shell := fun j hj => st.hW_shell j _
        hF_eq := fun j hj => st.hF_eq j _
        hG_eq := fun j hj => st.hG_eq j _
        hOff_Farc := fun j hj => st.hOff_Farc j _
        hOff_Garc := fun j hj => st.hOff_Garc j _
        hFin_M0 := fun j hj => st.hFin_M0 j _
        hTr_M0 := fun j hj => st.hTr_M0 j _
        hNoDP_W_M0 := fun j hj => st.hNoDP_W_M0 j _
        hNoDP_M0_M0 := fun j hj => st.hNoDP_M0_M0 j _
        hNoCross_M0_M0 := fun j hj => st.hNoCross_M0_M0 j _
        hNoPar_M0 := fun j hj => st.hNoPar_M0 j _
        hFin_par := fun j hj => st.hFin_par j _
        hTr_par := fun j hj => st.hTr_par j _
        hNoDP_W_par := fun j hj => st.hNoDP_W_par j _
        hNoDP_par_par := fun j hj => st.hNoDP_par_par j _
        hFin_cross := fun i hi j hj => st.hFin_cross i _ j _
        hCross_int := fun i hi j hj => st.hCross_int i _ j _
        hTr_cross := fun i hi j hj => st.hTr_cross i _ j _
        hNoDP_cross := fun i hi j hj => st.hNoDP_cross i _ j _
        hNoM0_cross := fun i hi j hj => st.hNoM0_cross i _ j _
        hNoPar_cross := fun i hi j hj => st.hNoPar_cross i _ j _
        hCross_uniq := fun i hi p hp j₁ hj₁ q₁ j₂ hj₂ => st.hCross_uniq i _ p hp j₁ _ q₁ j₂ _
        hRoute := fun j hj => st.hRoute j _
        hFin_whit := fun j hj => st.hFin_whit j _
      }, fun _ _ => rfl⟩
  let st0 : Cdx24GuardedStepDState B K_par G e 0 := {
    pack := fun _ h => (Nat.not_lt_zero _ h).elim
    hρ0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hρ1 := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_sm := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_inj := fun _ h => (Nat.not_lt_zero _ h).elim
    hΦ_bij := fun _ h => (Nat.not_lt_zero _ h).elim
    hCol_sub := fun _ h => (Nat.not_lt_zero _ h).elim
    hW_shell := fun _ h => (Nat.not_lt_zero _ h).elim
    hF_eq := fun _ h => (Nat.not_lt_zero _ h).elim
    hG_eq := fun _ h => (Nat.not_lt_zero _ h).elim
    hOff_Farc := fun _ h => (Nat.not_lt_zero _ h).elim
    hOff_Garc := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_W_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_M0_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoCross_M0_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoPar_M0 := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_W_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_par_par := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hCross_int := fun _ h => (Nat.not_lt_zero _ h).elim
    hTr_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoDP_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoM0_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hNoPar_cross := fun _ h => (Nat.not_lt_zero _ h).elim
    hCross_uniq := fun _ h => (Nat.not_lt_zero _ h).elim
    hRoute := fun _ h => (Nat.not_lt_zero _ h).elim
    hFin_whit := fun _ h => (Nat.not_lt_zero _ h).elim
  }
  let stepFn : ∀ n : ℕ, Cdx24GuardedStepDState B K_par G e n :=
    Nat.rec st0 fun n st => Classical.choose (hStep n st)
  have hStep_eq : ∀ n i (hi : e i < n),
      (stepFn (n + 1)).pack i (Nat.lt_succ_of_lt hi) = (stepFn n).pack i hi :=
    fun n => Classical.choose_spec (hStep n (stepFn n))
  have hStab : ∀ (i : B.Idx) (m : ℕ) (hm : e i < m),
      (stepFn m).pack i hm = (stepFn (e i + 1)).pack i (Nat.lt_succ_self _) := by
    intro i m
    induction m with
    | zero => intro h; exact (Nat.not_lt_zero _ h).elim
    | succ m ih =>
      intro hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact (hStep_eq m i hlt).trans (ih hlt)
      · subst heq; rfl
  have hW_stab : ∀ (i : B.Idx) (m : ℕ) (hm : e i < m),
      ((stepFn m).pack i hm).2.2.wCore = ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).2.2.wCore :=
    fun i m hm => by rw [hStab i m hm]
  refine ⟨{
    ρ' := fun i => ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).1
    Φ' := fun i => ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).2.1
    W := fun i => ((stepFn (e i + 1)).pack i (Nat.lt_succ_self _)).2.2
    hρ'0 := fun i => (stepFn (e i + 1)).hρ0 i _
    hρ'1 := fun i => (stepFn (e i + 1)).hρ1 i _
    hΦ'_sm := fun i => (stepFn (e i + 1)).hΦ_sm i _
    hΦ'_inj := fun i => (stepFn (e i + 1)).hΦ_inj i _
    hΦ'_bij := fun i => (stepFn (e i + 1)).hΦ_bij i _
    hCol_sub := fun i => (stepFn (e i + 1)).hCol_sub i _
    hW_shell := fun i => (stepFn (e i + 1)).hW_shell i _
    hF_eq := fun i => (stepFn (e i + 1)).hF_eq i _
    hG_eq := fun i => (stepFn (e i + 1)).hG_eq i _
    hOff_Farc := fun i => (stepFn (e i + 1)).hOff_Farc i _
    hOff_Garc := fun i => (stepFn (e i + 1)).hOff_Garc i _
    hFin_M0 := fun i => (stepFn (e i + 1)).hFin_M0 i _
    hTr_M0 := fun i => (stepFn (e i + 1)).hTr_M0 i _
    hNoDP_W_M0 := fun i => (stepFn (e i + 1)).hNoDP_W_M0 i _
    hNoDP_M0_M0 := fun i => (stepFn (e i + 1)).hNoDP_M0_M0 i _
    hNoCross_M0_M0 := fun i => (stepFn (e i + 1)).hNoCross_M0_M0 i _
    hNoPar_M0 := fun i => (stepFn (e i + 1)).hNoPar_M0 i _
    hFin_par := fun i => (stepFn (e i + 1)).hFin_par i _
    hTr_par := fun i => (stepFn (e i + 1)).hTr_par i _
    hNoDP_W_par := fun i => (stepFn (e i + 1)).hNoDP_W_par i _
    hNoDP_par_par := fun i => (stepFn (e i + 1)).hNoDP_par_par i _
    hFin_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hFin_cross i hi j hj hij
    hCross_int := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hCross_int i hi j hj hij
    hTr_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hTr_cross i hi j hj hij
    hNoDP_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hNoDP_cross i hi j hj hij
    hNoM0_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hNoM0_cross i hi j hj hij
    hNoPar_cross := fun i j hij => by
      let m := max (e i) (e j) + 1
      have hi : e i < m := by omega
      have hj : e j < m := by omega
      simpa only [hW_stab i m hi, hW_stab j m hj] using (stepFn m).hNoPar_cross i hi j hj hij
    hCross_uniq := fun i p hp j₁ q₁ j₂ q₂ h1 h2 hq1 hq2 hE1 hE2 => by
      let m := max (e i) (max (e j₁) (e j₂)) + 1
      have hi : e i < m := by omega
      have hj1 : e j₁ < m := by omega
      have hj2 : e j₂ < m := by omega
      exact (stepFn m).hCross_uniq i hi p hp j₁ hj1 q₁ j₂ hj2 q₂ h1 h2 hq1 hq2
        (by rw [hW_stab i m hi, hW_stab j₁ m hj1]; exact hE1)
        (by rw [hW_stab i m hi, hW_stab j₂ m hj2]; exact hE2)
    hFin_whit := fun i => (stepFn (e i + 1)).hFin_whit i _
  },?_⟩
  intro i k p v hp he
  exact (stepFn (e i + 1)).hRoute i _ k p v hp he

end
#print axioms cdx24_stepD_finWhitney_corridor_sweep
end Poincare4DModern.Core
