import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlanInterface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_22_WideCaseAGlueAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellModifiedCaps4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The actual pre-gluing wide shell caps form a compact, locally finite
family and avoid every other original finger arc, including arcs on
the same partner cap. The points changed by the wide correction are
separated from the closed union of generic cores and seams.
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
  {η η_cap η_pre2 η_sep η_tor η_branch : ControlRadius}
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
  (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B)

/-- Compact pre-gluing carrier with the actual wide end chart. -/
abbrev cdxUltra25_wideShellCap (p : S2BPuncIdx Sel) : Set M :=
  cdxUltra25_modifiedShellCap W.old (cdxUltra25_widePlanTEnd W.old) p

private lemma cdxUltra25_widePlan_flip :
    ∀ p s {θ φ v : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      cdxUltra25_widePlanTEnd W.old p false (torusThickMap θ φ (tgReflY2D (!s) v)) =
        cdxUltra25_widePlanTEnd W.old p s (torusThickMap θ φ v) := by
  intro p s θ φ v hθ hφ hv
  unfold cdxUltra25_widePlanTEnd
  simp only [Function.comp_apply]
  rw [cdxUltra25_widePinchedA_flip s hθ hφ hv]

theorem cdxUltra25_wideShellCap_compact (p : S2BPuncIdx Sel) :
    IsCompact (cdxUltra25_wideShellCap W p) :=
  cdxUltra25_modifiedShellCap_compact W.old _
    (fun q s => (W.regular q s).1.continuousOn.mono swarmFullThickTorus4D_subset_openDom) p

theorem cdxUltra25_wideShellCap_subset_full (p : S2BPuncIdx Sel) :
    cdxUltra25_wideShellCap W p ⊆ cdxUltra25_widePlanTEnd W.old p false '' swarmFullThickTorus4D :=
  cdxUltra25_modifiedShellCap_subset_full W.old _ (cdxUltra25_widePlan_flip W) p

theorem cdxUltra25_wideShellCap_locallyFinite
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    LocallyFinite (cdxUltra25_wideShellCap W) := by
  refine cdxUltra25_modifiedShellCap_locallyFinite (ηsmall := η) W.old _ ?_ (cdxUltra25_widePlan_flip W) ?_
  · intro p
    unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
    simp only [Function.comp_apply,hCaseA p]
    rw [cdxUltra25_widePinchedA_fixes_chord_ball (W.old.hp_params p) false (by simp : ‖(0:Euc4)‖ ≤ 1/4)]
  · intro p
    exact ((W.regular p false).2.2.2.2.1).mono (Set.image_mono swarmFullThickTorus4D_subset_openDom)

theorem cdxUltra25_wideShellCap_union_closed
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    IsClosed (⋃ p, cdxUltra25_wideShellCap W p) :=
  (cdxUltra25_wideShellCap_locallyFinite W hCaseA).isClosed_iUnion
    fun p => (cdxUltra25_wideShellCap_compact W p).isClosed

theorem cdxUltra25_wideShellCap_disj_foreign_arc
    {p q : S2BPuncIdx Sel} (hne : p ≠ q) :
    Disjoint (s2bFingerArc W.old p) (cdxUltra25_wideShellCap W q) := by
  refine cdxUltra25_modifiedShellCap_disj_foreign_arc W.old _ (Z := W.Z)
    (fun p s z hz hne => W.changed p s z (swarmFullThickTorus4D_subset_openDom hz) hne) ?_ hne
  intro p
  rw [Set.disjoint_left]
  intro pt hZ hpt
  obtain ⟨t,ht,rfl⟩ := hpt
  obtain ⟨_,u,_,_,he⟩ := s2b_arc_pt_props W.old p ht
  exact Set.disjoint_left.mp W.hZclear hZ
    (mem_iUnion.mpr ⟨(Sel.partner p.1 p.2).1,Or.inl ⟨u,he.symm⟩⟩)

#print axioms cdxUltra25_wideShellCap_compact
#print axioms cdxUltra25_wideShellCap_subset_full
#print axioms cdxUltra25_wideShellCap_locallyFinite
#print axioms cdxUltra25_wideShellCap_union_closed
#print axioms cdxUltra25_wideShellCap_disj_foreign_arc

end Poincare4DModern.Core
