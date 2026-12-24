import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D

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
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}

def cdx24P2RetainedNeckResidual (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ l, S1.B.swarmRetainedBase S1.ρ l) ∪ cdx24Neck516Union S1

/-- Only real retained-base or strict-neck contacts of the body-preserving
Pass-1 fill require further repair. The output is still the original
narrow-shell Step-C fill, not a weakened cap-validity bundle. -/
def Cdx24P2PostPass1Repair (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0) : Prop :=
  ∀ i : B.Idx, ∀ f₁ : Euc 2 → M,
    ContinuousOn f₁ parabLens2D →
    (∀ p ∈ parabLensBdry2D, f₁ p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
    Disjoint (f₁ '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1) →
    (∀ p ∈ parabLens2D,
      dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ p)) <
        (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) →
    ¬ Disjoint (f₁ '' parabLens2D) (cdx24P2RetainedNeckResidual S1) →
    ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv)) ∧
      Disjoint (f '' parabLens2D) (cdx24BodyClearResidual S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))))

theorem cdx24P2_narrowStepC_of_pass1_repair
    (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0)
    {Z_extra : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hRepair : Cdx24P2PostPass1Repair B)
    (f₁ : B.Idx → Euc 2 → M)
    (hc : ∀ i, ContinuousOn (f₁ i) parabLens2D)
    (hb : ∀ i p, p ∈ parabLensBdry2D →
      f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hd : ∀ i, Disjoint (f₁ i '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1))
    (hs : ∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift oc S1 Z_slab C0 B
      (sub24NarrowClosedShellUnion Qv)) := by
  have H : ∀ i : B.Idx, ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnion Qv)) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) := by
    intro i
    by_cases h : Disjoint (f₁ i '' parabLens2D) (cdx24P2RetainedNeckResidual S1)
    · have hBase := (hd i).mono_right ((s24cBaseObs_subset_bodyAndNeckSlab Qv hLift
        (sub24_narrowClosedShellUnion_sub_shell Qv)).trans Set.subset_union_left)
      have hR : Disjoint (f₁ i '' parabLens2D) (cdx24BodyClearResidual S1) := by
        rw [Set.disjoint_left]
        rintro y hy ((hl | hr) | hn)
        · exact Set.disjoint_left.mp (hd i) hy (Or.inr hl)
        · exact Set.disjoint_left.mp h hy (Or.inl hr)
        · exact Set.disjoint_left.mp h hy (Or.inr hn)
      refine ⟨f₁ i,hc i,hb i,(sub24_narrowShell_bodyClear_iff_residual Qv hLift S1 hKind hSplit hBase).2 hR,?_⟩
      intro p hp
      have hRpos := (extra05_r1SlabClearRadius η_fill).pos
        (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))
      exact (hs i p hp).trans (by linarith)
    · obtain ⟨f,hc',hb',hBase,hR,hs'⟩ := hRepair i (f₁ i) (hc i) (hb i) (hd i) (hs i) h
      exact ⟨f,hc',hb',(sub24_narrowShell_bodyClear_iff_residual Qv hLift S1 hKind hSplit hBase).2 hR,hs'⟩
  choose f hc' hb' hd' hs' using H
  exact ⟨{f_core := f, hf_cont := hc', hf_bdry := hb', hf_disj := hd', hf_shell := hs'}⟩

end


#print axioms cdx24P2_narrowStepC_of_pass1_repair
end Poincare4DModern.Core
