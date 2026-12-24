import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_34_SeamContactReduction4D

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

/-- Only the strict chord-radius neck of an actual parallel torus is relevant
to a body-clear filling; the complementary sector is in the original body. -/
def cdx24Neck516Domain : Set Euc4 :=
  {z ∈ modelPuncturedTorus4D | z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16}

def cdx24Neck516Union (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  ⋃ c : SwarmV5.SwarmStage1ParPunctureIdx S1, (S1.t c.1).torusMap c.2.1 '' cdx24Neck516Domain

def cdx24BodyClearResidual (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  s24cLocalFillUnion S1 ∪ (⋃ l, S1.B.swarmRetainedBase S1.ρ l) ∪ cdx24Neck516Union S1

lemma cdx24_lifted_fullTor_sub_bodyNeck
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ⊆
      extra05_bodyAndNeckSlabObs Qv := by
  intro x hx
  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,
    (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture hx⟩))

/-- Every actual parallel-torus contact of a body-clear set is in the strict
5/16 chord-radius neck, using the frozen V3 neck-split clause rather than
assuming an equality in the transition band. -/
theorem cdx24_bodyClear_parContact_neck516
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_extra X : Set M}
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (extra05_bodyAndNeckSlabObs Qv))
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hit : (S1.t k).torusMap j z ∈ X) :
    z ∈ cdx24Neck516Domain := by
  refine ⟨hz, ?_⟩
  have h := hSplit k j
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at h
    obtain ⟨Kn, _, _, hc⟩ := h
    by_contra hnot
    exact Set.disjoint_left.mp hX hit
      (cdx24_lifted_fullTor_sub_bodyNeck (Qv := Qv) (hLift := hLift) l sgn hα hρ0 hρ
        ((hc z hz).2 hnot))

theorem cdx24_bodyClearResidual_sub_stage1Obs
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) :
    cdx24BodyClearResidual S1 ⊆ s24cStage1Obs Qv hLift S1 K_par := by
  have hR (l : Qv.Q.S.κ) : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  rintro x ((hLoc | hRet) | hNeck)
  · exact Or.inr hLoc
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hRet
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hR l hl⟩))
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hNeck
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1, ?_⟩))
    rw [S1.stage1_thickening_eq c.1]
    exact Or.inr (Set.mem_iUnion.mpr ⟨c.2.1, Set.image_mono (show cdx24Neck516Domain ⊆ modelPuncturedTorus4D from
      fun _ h => h.1) hc⟩)

/-- Exact equivalence: any body-preserving clearing of local balls, retained
bases and the strict neck gives full-shell Step C. In particular, there is no
separate output hCoreDisjPar repair after a body-preserving construction. -/
theorem cdx24_bodyClear_fullShell_iff_residual
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_extra X : Set M}
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (extra05_bodyAndNeckSlabObs Qv)) :
    Disjoint X (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) ↔
      Disjoint X (cdx24BodyClearResidual S1) := by
  refine ⟨fun h => h.mono_right (cdx24_bodyClearResidual_sub_stage1Obs S1 _), ?_⟩
  intro hR
  rw [Set.disjoint_left]
  rintro y hy ((hBase | hT) | hLoc)
  · exact Set.disjoint_left.mp hX hy
      (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift Set.Subset.rfl hBase)
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
    rw [S1.stage1_thickening_eq k] at hk
    rcases hk with hRet | hTor
    · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hRet⟩)))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hTor
      by_cases hp : S1.isParTorus k j
      · obtain ⟨z, hz, rfl⟩ := hj
        exact Set.disjoint_left.mp hR hy (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, ⟨j, hp⟩⟩, z,
          cdx24_bodyClear_parContact_neck516 S1 hSplit hX k j hp hz hy, rfl⟩))
      · have hb := cdx24_localFill_torus_sub_closedBall S1 k j hp hj
        have hLoc : y ∈ s24cLocalFillUnion S1 := by
          refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
          cases hk : S1.kind k j with
          | parallelTorus => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
          | localFill => exact hb
        exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLoc))
  · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLoc))

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}

/-- For actual raw collars, only those whose raw discs meet the residual
neck/base/local obstacle require a new filling. All other discs may be
reused without any Stage-1 oracle or local-face condition. -/
theorem cdx24_stepC_fullShell_of_bodyClearResidual_repair
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hRepair : ∀ i : B.Idx,
      ¬ Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1) →
      ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv) ∧
        Disjoint (f '' parabLens2D) (cdx24BodyClearResidual S1) ∧
        (∀ p ∈ parabLens2D,
          dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
            (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
              (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))))) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (s24cParTorusShellUnion Qv)) := by
  have H : ∀ i : B.Idx, ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) ∧
        (∀ p ∈ parabLens2D,
          dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
            (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
              (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
    intro i
    by_cases h : Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1)
    · refine ⟨B.f_raw i, B.hf_raw_cont i, B.hf_raw_bdry i,
        (cdx24_bodyClear_fullShell_iff_residual S1 hSplit (B.hf_raw_disj_bodyNeckSlab i)).2 h, ?_⟩
      intro p hp
      have hR := (extra05_r1SlabClearRadius η_fill).pos
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
      exact (B.hf_raw_shell i p hp).trans (by linarith)
    · obtain ⟨f, hc, hb, hbody, hr, hs⟩ := hRepair i h
      exact ⟨f, hc, hb, (cdx24_bodyClear_fullShell_iff_residual S1 hSplit hbody).2 hr, hs⟩
  choose f hc hb hd hs using H
  exact ⟨{ f_core := f, hf_cont := hc, hf_bdry := hb, hf_disj := hd, hf_shell := hs }⟩

end
#print axioms cdx24_lifted_fullTor_sub_bodyNeck
#print axioms cdx24_bodyClear_parContact_neck516
#print axioms cdx24_bodyClearResidual_sub_stage1Obs
#print axioms cdx24_bodyClear_fullShell_iff_residual
#print axioms cdx24_stepC_fullShell_of_bodyClearResidual_repair
end Poincare4DModern.Core
