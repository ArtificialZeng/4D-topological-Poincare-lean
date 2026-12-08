import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_99_StepCGuardedCorridor4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The vertical guide remains in the closed lens, including both boundary
arcs and the two corners. This is needed before smoothing, when a raw map may
hit a B cap at boundary parameters too. -/
theorem cdx24_raw_vertical_mem_lens {p : Euc 2} (hp : p ∈ parabLens2D)
    {τ : ℝ} (ht : τ ∈ Icc (0 : ℝ) 1) :
    parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ),τ]) ∈ parabLens2D := by
  have he : parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ),τ]) =
      WithLp.toLp 2 ![p 0, (p 0^2-1)+τ*(p 1-(p 0^2-1))] := by
    ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
  rw [he]
  have hL : 0 ≤ p 1-(p 0^2-1) := by linarith [hp.2.1]
  refine ⟨by simpa using hp.1,?_,?_⟩
  · change p 0^2-1 ≤ (p 0^2-1)+τ*(p 1-(p 0^2-1))
    nlinarith [ht.1]
  · change (p 0^2-1)+τ*(p 1-(p 0^2-1)) ≤ 1-p 0^2
    nlinarith [ht.2,hp.2.2]

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

/-- Independently choose the original body-clear filling on every collar
where the residual neck/base/local obstacle is already avoided. The actual
Step-C family can therefore be selected with complete guard clearance on
all those discs; it agrees with the supplied cleared family on the rest. -/
theorem cdx24_select_stepC_reuse_raw_clear
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hKsub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SC : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B K_par) :
    ∃ SC' : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B K_par,
      (∀ i, Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1) →
        SC'.f_core i = B.f_raw i ∧
        Disjoint (SC'.f_core i '' parabLens2D) (cdx24ExactClosedParGuardUnion Qv)) ∧
      (∀ i, ¬ Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1) →
        SC'.f_core i = SC.f_core i) := by
  let good : B.Idx → Prop := fun i => Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1)
  let f : B.Idx → Euc 2 → M := fun i => if good i then B.f_raw i else SC.f_core i
  have hgood (i : B.Idx) (hi : good i) : f i = B.f_raw i := ite_eq_left hi
  have hbad (i : B.Idx) (hi : ¬ good i) : f i = SC.f_core i := ite_eq_right hi
  have hObs : s24cStage1Obs Qv hLift S1 K_par ⊆
      s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    rw [cdx24_stage1Obs_eq_empty_union S1 K_par,cdx24_stage1Obs_eq_empty_union S1 (s24cParTorusShellUnion Qv)]
    exact Set.union_subset_union_right _ hKsub
  let SC' : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B K_par := {
    f_core := f
    hf_cont := fun i => by
      by_cases hi : good i
      · rw [hgood i hi]; exact B.hf_raw_cont i
      · rw [hbad i hi]; exact SC.hf_cont i
    hf_bdry := fun i p hp => by
      by_cases hi : good i
      · rw [hgood i hi]; exact B.hf_raw_bdry i p hp
      · rw [hbad i hi]; exact SC.hf_bdry i p hp
    hf_disj := fun i => by
      by_cases hi : good i
      · rw [hgood i hi]
        exact ((cdx24_bodyClear_fullShell_iff_residual S1 hSplit (B.hf_raw_disj_bodyNeckSlab i)).2 hi).mono_right hObs
      · rw [hbad i hi]; exact SC.hf_disj i
    hf_shell := fun i p hp => by
      by_cases hi : good i
      · rw [hgood i hi]
        have hR := (extra05_r1SlabClearRadius η_fill).pos
          (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))
        exact (B.hf_raw_shell i p hp).trans (by linarith)
      · rw [hbad i hi]; exact SC.hf_shell i p hp
  }
  refine ⟨SC',fun i hi => ⟨hgood i hi,?_⟩,fun i hi => hbad i hi⟩
  change Disjoint (f i '' parabLens2D) (cdx24ExactClosedParGuardUnion Qv)
  rw [hgood i hi]
  exact (B.hf_raw_disj_bodyNeckSlab i).mono_right (cdx24_exactGuard_sub_bodyAndNeckSlab hLift)

/-- It is enough to select guard-clear vertical routes for the repaired
raw discs. All already-clear discs use the raw filling and need no repair
condition whatsoever. Both classes are smoothed by the same Step-D sweep. -/
theorem cdx24_select_stepC_vertical_of_residual_routes
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hKsub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SC : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hRepair : ∀ i, ¬ Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1) →
      ∀ p, p ∈ parabLens2D →
      SC.f_core i p ∈ (⋃ k : Qv.Q.S.κ, Set.range (sub24_baseCap0 oc (k,true)).disc.core) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        SC.f_core i (parabGuidingArcDiffeo (p 0) (p 1) 0
          (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) :
    ∃ SC' : S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B K_par,
      ∀ i p, p ∈ parabLens2D →
      SC'.f_core i p ∈ (⋃ k : Qv.Q.S.κ, Set.range (sub24_baseCap0 oc (k,true)).disc.core) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        SC'.f_core i (parabGuidingArcDiffeo (p 0) (p 1) 0
          (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv := by
  obtain ⟨SC',hg,hb⟩ := cdx24_select_stepC_reuse_raw_clear hSplit hKsub SC
  refine ⟨SC',?_⟩
  intro i p hp hhit τ ht
  by_cases hi : Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1)
  · exact fun h => Set.disjoint_left.mp (hg i hi).2
      ⟨_,cdx24_raw_vertical_mem_lens hp ht,rfl⟩ h
  · rw [hb i hi] at hhit ⊢
    exact hRepair i hi p hp hhit τ ht

end
#print axioms cdx24_raw_vertical_mem_lens
#print axioms cdx24_select_stepC_reuse_raw_clear
#print axioms cdx24_select_stepC_vertical_of_residual_routes
end Poincare4DModern.Core
