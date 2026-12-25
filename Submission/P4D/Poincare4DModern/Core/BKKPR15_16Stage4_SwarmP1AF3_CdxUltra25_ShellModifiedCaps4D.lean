import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The pre-gluing shell-cap geometry, abstracted to modified end charts.
Compactness, local finiteness, and separation of foreign finger arcs
follow from explicit map-level conditions. This is independent of
any particular global modified-plan structure.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private s2b_chord_mem_fullThick s2b_chord_dist_sq s2b_arc_pt_props
    s2b_isCompact_farDom s2b_punc_tor_lf s2b_cont_t_vec
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor ηsmall : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
  (F : S2BPuncIdx Sel → Bool → Euc4 → M)

/-- The compact pre-gluing cap carrier with the actual wide end chart. -/
def cdxUltra25_modifiedShellCap (p : S2BPuncIdx Sel) : Set M :=
  ⋃ sgn : Bool,
    (F p sgn '' (swarmFullThickTorus4D ∩
      {z : Euc4 | (Plan.r_H p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
     F p sgn '' (torusChordMap '' {w : Euc4 |
      ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4}))

private lemma cdxUltra25_modifiedShell_chordDom_sub (p : S2BPuncIdx Sel) :
    torusChordMap '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4} ⊆ swarmFullThickTorus4D := by
  rintro _ ⟨w,⟨h1,h2⟩,rfl⟩
  exact s2b_chord_mem_fullThick (h1.trans (by linarith only [(Plan.hrH p).2]))
    (h2.trans (by linarith only [(Plan.hrH p).2]))

theorem cdxUltra25_modifiedShellCap_compact
    (hCont : ∀ p s, ContinuousOn (F p s) swarmFullThickTorus4D)
    (p : S2BPuncIdx Sel) :
    IsCompact (cdxUltra25_modifiedShellCap Plan F p) := by
  have hbox_cpt : IsCompact {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4} := by
    refine (isCompact_closedBall (0 : Euc4) (Plan.r_H p)).of_isClosed_subset
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)) fun w ⟨h1,h2⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4ToEuc2Prod,mkEuc2,Real.norm_eq_abs]; ring
    nlinarith only [hsq,h1,h2,norm_nonneg w,norm_nonneg (euc4ToEuc2Prod w).1,
      norm_nonneg (euc4ToEuc2Prod w).2,(Plan.hrH p).1]
  have hch_cpt : IsCompact (torusChordMap '' {w : Euc4 |
      ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4}) :=
    hbox_cpt.image_of_continuousOn (contDiffOn_torusChordMap.continuousOn.mono fun w ⟨h1,_⟩ => by
      change ‖(euc4ToEuc2Prod w).1‖ < 2
      linarith only [h1,(Plan.hrH p).2])
  refine isCompact_iUnion fun sgn => ?_
  have hCont := hCont p sgn
  exact ((s2b_isCompact_farDom (Plan.r_H p / 2)).image_of_continuousOn
    (hCont.mono inter_subset_left)).union
    (hch_cpt.image_of_continuousOn (hCont.mono (cdxUltra25_modifiedShell_chordDom_sub Plan p)))

theorem cdxUltra25_modifiedShellCap_subset_full
    (hFlip : ∀ p s {θ φ v : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      F p false (torusThickMap θ φ (tgReflY2D (!s) v)) = F p s (torusThickMap θ φ v))
    (p : S2BPuncIdx Sel) :
    cdxUltra25_modifiedShellCap Plan F p ⊆ F p false '' swarmFullThickTorus4D := by
  intro x hx
  rcases mem_iUnion.mp hx with ⟨s,hx⟩
  have hFull : x ∈ F p s '' swarmFullThickTorus4D := by
    rcases hx with ⟨z,hz,he⟩ | ⟨z,hz,he⟩
    · exact ⟨z,hz.1,he⟩
    · exact ⟨z,cdxUltra25_modifiedShell_chordDom_sub Plan p hz,he⟩
  rcases hFull with ⟨_,⟨θ,φ,v,hθ,hφ,hv,rfl⟩,rfl⟩
  refine ⟨torusThickMap θ φ (tgReflY2D (!s) v),
    ⟨θ,φ,tgReflY2D (!s) v,hθ,hφ,by rw [tgReflY2D_norm]; exact hv,rfl⟩,?_⟩
  exact hFlip p s hθ hφ hv

theorem cdxUltra25_modifiedShellCap_locallyFinite
    (hAt0 : ∀ p, F p false (torusChordMap 0) = s2bPlanTEnd Plan p false (torusChordMap 0))
    (hFlip : ∀ p s {θ φ v : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      F p false (torusThickMap θ φ (tgReflY2D (!s) v)) = F p s (torusThickMap θ φ v))
    (hSmall : ∀ p, HasControlDiameter r ηsmall (F p false '' swarmFullThickTorus4D)) :
    LocallyFinite (cdxUltra25_modifiedShellCap Plan F) := by
  have hOld_lf := (s2b_punc_tor_lf Sel V).subset fun p => (s2b_shellCap_isCompact_and_sub_Utor Plan p).2
  refine s2b_lf_of_control_and_meet (η := ηsmall) P.continuous_r P.proper_r hOld_lf ?_ ?_
  · intro p
    let z := torusChordMap (0 : Euc4)
    have hNewOld : F p false z = s2bPlanTEnd Plan p false z := hAt0 p
    have hz : z ∈ torusChordMap '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4} := by
      have h0 : euc4ToEuc2Prod (0 : Euc4) = (0,0) := by
        apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
      refine ⟨0,⟨?_,?_⟩,rfl⟩
      · change ‖(euc4ToEuc2Prod (0:Euc4)).1‖ ≤ _
        rw [h0,norm_zero]; linarith only [(Plan.hrH p).1]
      · change ‖(euc4ToEuc2Prod (0:Euc4)).2‖ ≤ _
        rw [h0,norm_zero]; linarith only [(Plan.hrH p).1]
    refine ⟨F p false z,mem_iUnion.mpr ⟨false,?_⟩,?_⟩
    · exact Or.inr ⟨z,hz,rfl⟩
    · rw [hNewOld]
      exact mem_iUnion.mpr ⟨false,Or.inr ⟨z,hz,rfl⟩⟩
  · intro p
    exact (hSmall p).mono (cdxUltra25_modifiedShellCap_subset_full Plan F hFlip p)

theorem cdxUltra25_modifiedShellCap_union_closed
    (hCont : ∀ p s, ContinuousOn (F p s) swarmFullThickTorus4D)
    (hAt0 : ∀ p, F p false (torusChordMap 0) = s2bPlanTEnd Plan p false (torusChordMap 0))
    (hFlip : ∀ p s {θ φ v : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      F p false (torusThickMap θ φ (tgReflY2D (!s) v)) = F p s (torusThickMap θ φ v))
    (hSmall : ∀ p, HasControlDiameter r ηsmall (F p false '' swarmFullThickTorus4D)) :
    IsClosed (⋃ p, cdxUltra25_modifiedShellCap Plan F p) :=
  (cdxUltra25_modifiedShellCap_locallyFinite Plan F hAt0 hFlip hSmall).isClosed_iUnion
    fun p => (cdxUltra25_modifiedShellCap_compact Plan F hCont p).isClosed

theorem cdxUltra25_modifiedShellCap_disj_foreign_arc
    {Z : Set M}
    (hChanged : ∀ p s z, z ∈ swarmFullThickTorus4D → F p s z ≠ s2bPlanTEnd Plan p s z → F p s z ∈ Z)
    (hZArc : ∀ p, Disjoint Z (s2bFingerArc Plan p))
    {p q : S2BPuncIdx Sel} (hne : p ≠ q) :
    Disjoint (s2bFingerArc Plan p) (cdxUltra25_modifiedShellCap Plan F q) := by
  rw [Set.disjoint_left]
  intro pt hpt hq
  rcases mem_iUnion.mp hq with ⟨s,(⟨z,hz,he⟩ | ⟨z,hz,he⟩)⟩
  · by_cases hEq : F q s z = s2bPlanTEnd Plan q s z
    · exact Set.disjoint_left.mp (s2b_arc_disj_shellCap_ne Plan hne) hpt
        (mem_iUnion.mpr ⟨s,Or.inl ⟨z,hz,hEq.symm.trans he⟩⟩)
    · exact Set.disjoint_left.mp (hZArc p) (he ▸ hChanged q s z hz.1 hEq) hpt
  · by_cases hEq : F q s z = s2bPlanTEnd Plan q s z
    · exact Set.disjoint_left.mp (s2b_arc_disj_shellCap_ne Plan hne) hpt
        (mem_iUnion.mpr ⟨s,Or.inr ⟨z,hz,hEq.symm.trans he⟩⟩)
    · exact Set.disjoint_left.mp (hZArc p) (he ▸ hChanged q s z
        (cdxUltra25_modifiedShell_chordDom_sub Plan q hz) hEq) hpt

#print axioms cdxUltra25_modifiedShellCap_compact
#print axioms cdxUltra25_modifiedShellCap_subset_full
#print axioms cdxUltra25_modifiedShellCap_locallyFinite
#print axioms cdxUltra25_modifiedShellCap_union_closed
#print axioms cdxUltra25_modifiedShellCap_disj_foreign_arc

end Poincare4DModern.Core
