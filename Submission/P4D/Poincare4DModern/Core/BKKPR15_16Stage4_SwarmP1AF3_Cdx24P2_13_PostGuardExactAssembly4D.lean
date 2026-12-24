import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_12_PostGuardBaseStep4D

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
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Static postselection of a guard. This is a sufficient geometric condition,
not a claim that every handoff admits such a set. The guard is allowed to meet
the exterior, including the upper transition slice. -/
structure Cdx24P2PostGuard
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) : Prop where
  closed : IsClosed K_par
  subShell : K_par ⊆ s24cParTorusShellUnion Qv
  retained : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_par
  localBall : ∀ l j, ¬ S1.isParTorus l j → Disjoint (s24cPunctureClosedBall S1 l j) K_par
  neck : ∀ l j, S1.isParTorus l j →
    Disjoint ((S1.t l).torusMap j '' cdx24Neck516Domain) K_par
  exterior : ∀ l j, S1.isParTorus l j →
    (S1.t l).torusMap j '' (modelPuncturedTorus4D \ cdx24Neck516Domain) ⊆ K_par

/-- Such a guard is genuinely postselected in the presence of a parallel
puncture: it cannot be a subset of the original predeclared extra obstacle. -/
theorem cdx24P2_postGuard_not_predeclared
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {K_par Z_extra : Set M}
    (hGuard : Cdx24P2PostGuard S1 K_par)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j) :
    ¬ K_par ⊆ Z_extra :=
  fun hs => cdx24P2_predeclared_guard_not_cover_exterior S1 hSplit l j hp
    ((hGuard.exterior l j hp).trans hs)

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The guarded parallel sweep follows from the static postselected guard
conditions. No independent parallel-sweep oracle is required. -/
theorem cdx24P2_guardedParStep_of_postGuard
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe : probe.Z_probe ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hGuard : Cdx24P2PostGuard S1 K_par) :
    Cdx24ParTorSweepStepGuarded η_fill Qv hLift S1 sph K_par := by
  intro l j hp p₀ ρ_c Φ_col hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_shell hSph_shell
    K_ext hK_cl hBase_sub hK_sub hK_sph hK_ret hK_tor f hf_cont hf_bdry hf_disj hf_shell
  have hK_big : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    intro y hy
    rcases hK_sub hy with (hb | ht) | hl
    · exact Or.inl (Or.inl (hb.imp_right fun h => hGuard.subShell h))
    · exact Or.inl (Or.inr ht)
    · exact Or.inr hl
  have hNeck : ∀ z ∈ modelPuncturedTorus4D,
      (S1.t l).torusMap j z ∈ f '' parabLens2D → z ∈ cdx24Neck516Domain := by
    intro z hz hx
    by_contra hn
    have hK : (S1.t l).torusMap j z ∈ K_par :=
      hGuard.exterior l j hp ⟨z,⟨hz,hn⟩,rfl⟩
    exact Set.disjoint_left.mp hf_disj hx (Or.inl (hBase_sub (Or.inl (Or.inr hK))))
  obtain ⟨f',hc,hb,hd,hs⟩ := cdx24P2_postGuard_parTor_neckOnly Qv hLift hFull oc probe S1
    hCar hProbe hCr hClear l j hp (hGuard.retained l) (hGuard.neck l j hp) (sph l) p₀
    hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_shell hSph_shell
    hK_cl hK_big hK_sph.symm hK_ret hK_tor hf_cont hf_bdry hf_disj
    (fun y hy => by obtain ⟨p,hp,rfl⟩ := hy; exact hf_shell p hp) hNeck
  exact ⟨f',hc,hb,hd,fun p hp => hs ⟨p,hp,rfl⟩⟩

theorem cdx24P2_stepC_oracle_of_postGuard
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe : probe.Z_probe ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hGuard : Cdx24P2PostGuard S1 K_par) :
    Cdx24StepCOracleSweep η_fill Qv hLift S1 sph K_par := by
  obtain ⟨ownProbe,hOwn⟩ := hClear.1.2.2.2
  have hCL := hClear.2
  exact {
    hKpar_cl := hGuard.closed
    hKpar_sub := hGuard.subShell
    hLoc_chart := hCL.hLoc_chart
    hLoc_pw := hCL.hLoc_pw
    hLoc_disj_baseObs := fun l j hn => by
      have h0 := sub24_stepC_hLoc_disj_baseObs_empty Qv hLift hCr S1 hClear.1.1 l j hn
      have he : s24cBaseObs Qv K_par = s24cBaseObs Qv ∅ ∪ K_par := by simp [s24cBaseObs]
      rw [he]
      exact h0.union_right (hGuard.localBall l j hn)
    hLoc_disj_foreign_stage1 := hCL.hLoc_disj_foreign_stage1
    hLoc_disj_own_parTor := hCL.hLoc_disj_own_parTor
    hBase_step := fun l p₀ _ _ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_sh hSph_sh
        _ hK_cl hBase_K hK_obs hSph_av hK_ret _ hf_c hf_b hf_d hf_s =>
      cdx24P2_hBase_step_of_postGuard Qv hLift oc probe ownProbe
        hCar hProbe hCr S1 hClear.1.1 hOwn sph l (hGuard.retained l)
        (hCL.hLoc_disj_ret l) p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
        hS1_sh hSph_sh hK_cl hBase_K hK_obs hSph_av hK_ret hf_c hf_b hf_d hf_s
    hParTor_step := cdx24P2_guardedParStep_of_postGuard hFull oc probe S1 hCar hProbe hCr hClear sph hGuard
  }

/-- Exact Round-1 separated caps from the static postselected guard.
All D/E/F stages run at this guard; the output has the literal V3 all-parameter
parallel-torus protection clause. -/
theorem cdx24P2_exact_sep_of_postGuard
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe : probe.Z_probe ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hGuard : Cdx24P2PostGuard S1 K_par)
    (hCover : Cdx24FullTorProtected S1 K_par)
    {Z_slab : Set M} (hZsl_cl : IsClosed Z_slab)
    (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨SC⟩ := cdx24_stepC_clear_all_sweep Qv hLift hFull oc S1 C0 B
    (cdx24P2_stepC_oracle_of_postGuard hFull oc probe S1 hCar hProbe hCr hClear sph hGuard)
  exact cdx24_exact_sep_of_protected_stepC hFull (extra05E_stage1Clear_mono_Z hCar hClear.1.1)
    hZsl_cl hZsl_disj B hGuard.closed hGuard.subShell hCover SC
end

#print axioms cdx24P2_postGuard_not_predeclared
#print axioms cdx24P2_guardedParStep_of_postGuard
#print axioms cdx24P2_stepC_oracle_of_postGuard
#print axioms cdx24P2_exact_sep_of_postGuard
end Poincare4DModern.Core
