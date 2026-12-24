import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_20_HighBandFramingClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Simultaneous finger-neck clearance of the changed shell band

The actual finger arcs of an existing S2BGlobalShellPlan lie on their
partner generic cap cores. The compact enlarged high-normal bands
therefore miss every arc simultaneously. All previous open neck
neighborhoods may be intersected with the complement of the enlarged
band, preserving their arc containment, openness, pairwise disjointness
and control diameter. The original guide-box construction can be run in
that shrunken room.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)

/-- The parametrized partner finger ray stays strictly inside the
partner cap's open disk. -/
theorem cdxUltra25_fingerArc_axis_open
    (p : S2BPuncIdx Sel) {t : ℝ}
    (ht : t ∈ Icc 0 (Plan.r_hit p - Plan.r_lo (Sel.partner p.1 p.2).1 / 2)) :
    Plan.H_y (Sel.partner p.1 p.2).1
      (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2)
        (rotAngle2D (Plan.τ_p p) torusAntiE0)
        (WithLp.toLp 2 ![t, 0])) ∈ OpenD2 := by
  set y := (Sel.partner p.1 p.2).1
  have hθn : ‖rotAngle2D (Plan.τ_p p) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hraw : s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
      (WithLp.toLp 2 ![t, 0]) = (Plan.r_lo y / 2 + t) • rotAngle2D (Plan.τ_p p) torusAntiE0 :=
    s2bRayAffFun_axis _ _ t
  have hrpos : 0 < Plan.r_lo y / 2 + t := by linarith only [Plan.hr_lo_ge y, ht.1]
  have hrle : Plan.r_lo y / 2 + t ≤ Plan.r_hit p := by linarith only [ht.2]
  have hn_raw : ‖s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
      (WithLp.toLp 2 ![t, 0])‖ = Plan.r_lo y / 2 + t := by
    rw [hraw, norm_smul, Real.norm_of_nonneg hrpos.le, hθn, mul_one]
  rw [mem_ball_zero_iff]
  by_cases hlt : Plan.r_lo y / 2 + t < Plan.r_1 y
  · exact (Plan.hH_lt y _ (hn_raw.symm ▸ hlt)).trans (Plan.hr_1_lt1 y)
  · push Not at hlt
    rw [(Plan.hH_out y _ (hn_raw.symm ▸ hlt)).1, hn_raw]
    exact hrle.trans_lt (Plan.hrhit_lt1 p)

/-- Every actual finger arc is contained in the core of its prescribed
generic partner cap, without restricting its shell type. -/
theorem cdxUltra25_fingerArc_subset_partner_core (p : S2BPuncIdx Sel) :
    s2bFingerArc Plan p ⊆ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
  rintro _ ⟨t, ht, rfl⟩
  let y := (Sel.partner p.1 p.2).1
  let u_euc := Plan.H_y y (s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
    (WithLp.toLp 2 ![t, 0]))
  let u : ClosedD2 := ⟨u_euc, Metric.ball_subset_closedBall (cdxUltra25_fingerArc_axis_open Plan p ht)⟩
  exact ⟨u, ((G.C y).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩

/-- Any already selected common high-band clearance can be used for all
finger arcs, so this step does not choose a new and incompatible margin. -/
theorem cdxUltra25_fingerArcs_clear_of_coreClear
    {Z : Set M} (hZclear : Disjoint Z (cdxUltra25_genericCoreSeamUnion G)) :
    ∀ p : S2BPuncIdx Sel, Disjoint (s2bFingerArc Plan p) Z := by
  intro p
  apply hZclear.symm.mono_left
  intro z hz
  exact mem_iUnion.mpr ⟨(Sel.partner p.1 p.2).1,
    Or.inl (cdxUltra25_fingerArc_subset_partner_core Plan p hz)⟩

/-- Closed, locally finite high-band neighborhoods may be selected
before neck gluing to avoid ALL actual finger arcs simultaneously. -/
theorem cdxUltra25_highBand_avoid_fingerArcs :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ,
      (∀ t, 0 < a t) ∧
      (∀ t, Metric.cthickening (a t) cdxUltra25_highBandTorus ⊆
        (S1.t t.1).torusOpenDom t.2.1) ∧
      let Z (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
        (S1.t t.1).torusMap t.2.1 '' Metric.cthickening (a t) cdxUltra25_highBandTorus
      (∀ t, IsCompact (Z t)) ∧ LocallyFinite Z ∧
      IsClosed (⋃ t, Z t) ∧ Disjoint (⋃ t, Z t) (cdxUltra25_genericCoreSeamUnion G) ∧
      ∀ p : S2BPuncIdx Sel, Disjoint (s2bFingerArc Plan p) (⋃ t, Z t) := by
  obtain ⟨a,ha,hdom,hcompact,hlf,hcl,hclear⟩ := cdxUltra25_highBand_closed_neighborhood_family G
  exact ⟨a,ha,hdom,hcompact,hlf,hcl,hclear,cdxUltra25_fingerArcs_clear_of_coreClear Plan hclear⟩

/-- Simultaneous relative shrinking preserves all old containment and
control constraints by subset, while excluding the complete high-band
union from the new neck neighborhoods. -/
theorem cdxUltra25_highBand_shrink_neck_nhds
    {Z : Set M} (hZclosed : IsClosed Z)
    (hZclear : Disjoint Z (cdxUltra25_genericCoreSeamUnion G))
    (U : S2BPuncIdx Sel → Set M)
    (hUopen : ∀ p, IsOpen (U p))
    (hUarc : ∀ p, s2bFingerArc Plan p ⊆ U p)
    (hUpw : Pairwise (Disjoint on U))
    (η_neck : ControlRadius)
    (hUsmall : ∀ p, HasControlDiameter r η_neck (U p)) :
    ∃ U' : S2BPuncIdx Sel → Set M,
      (∀ p, U' p = U p ∩ Zᶜ) ∧
      (∀ p, IsOpen (U' p)) ∧
      (∀ p, s2bFingerArc Plan p ⊆ U' p) ∧
      (∀ p, U' p ⊆ U p) ∧ Pairwise (Disjoint on U') ∧
      (∀ p, HasControlDiameter r η_neck (U' p)) ∧
      ∀ p, Disjoint (U' p) Z := by
  let U' (p : S2BPuncIdx Sel) := U p ∩ Zᶜ
  have hSub (p : S2BPuncIdx Sel) : U' p ⊆ U p := inter_subset_left
  have hArc := cdxUltra25_fingerArcs_clear_of_coreClear Plan hZclear
  refine ⟨U',fun p => rfl,fun p => (hUopen p).inter hZclosed.isOpen_compl,
    ?_,hSub,?_,fun p => (hUsmall p).mono (hSub p),?_⟩
  · intro p z hz
    exact ⟨hUarc p hz,fun h => Set.disjoint_left.mp (hArc p) hz h⟩
  · intro p q hpq
    exact (hUpw hpq).mono (hSub p) (hSub q)
  · intro p
    exact disjoint_left.mpr fun z hz hzZ => hz.2 hzZ

/-- The literal old guide-box theorem can be invoked in a shrunken neck
room disjoint from the high-band union. In particular it supplies a
positive-size guide box (not just its core arc) with the full changed
band excluded and keeps the old glued neck's bounds. -/
theorem cdxUltra25_old_glue_in_highBand_clear_room
    (p : S2BPuncIdx Sel) {Z U : Set M}
    (hZclosed : IsClosed Z)
    (hZclear : Disjoint Z (cdxUltra25_genericCoreSeamUnion G))
    (hUopen : IsOpen U) (hUarc : s2bFingerArc Plan p ⊆ U)
    {r_start_max ρ_max_in : ℝ} (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in) :
    let y := (Sel.partner p.1 p.2).1
    let L := Plan.r_hit p - Plan.r_lo y / 2
    ∃ (R_cap ε_cap : ℝ)
      (N : SwarmV5.SwarmGluedNeckFamily (s2bPlanΨ Plan p) (s2bPlanFStart G p)
        (s2bPlanTEnd Plan p) L R_cap ε_cap (Plan.r_H p)),
      0 < R_cap ∧ R_cap < Plan.R_Ψ p ∧ 0 < ε_cap ∧ ε_cap < Plan.ε_Ψ p ∧
      N.r ≤ r_start_max ∧ N.ρ_max ≤ ρ_max_in ∧
      N.K_neck ⊆ U ∧ Disjoint N.K_neck Z ∧
      (∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ R_cap →
        (euc4ToEuc2Prod w).2 0 ∈ Icc (-ε_cap) (L + ε_cap) →
        |(euc4ToEuc2Prod w).2 1| ≤ ε_cap →
        s2bPlanΨ Plan p w ∈ U ∧ s2bPlanΨ Plan p w ∉ Z) := by
  intro y L
  let t := s2bParBranchTorusIdx y
  let U' := U ∩ Zᶜ
  have hU'o : IsOpen U' := hUopen.inter hZclosed.isOpen_compl
  have hArcZ := cdxUltra25_fingerArcs_clear_of_coreClear Plan hZclear p
  have hArcU' : s2bFingerArc Plan p ⊆ U' := fun z hz =>
    ⟨hUarc hz,fun h => Set.disjoint_left.mp hArcZ hz h⟩
  obtain ⟨R_cap, ε_cap, N, hR0,hRlt,hε0,hεlt,hGr_le,hGρ_le,hKneck_Uneck,hBox_Uneck⟩ :=
    s2b_exists_glued_shell_finger_4d
      (V.hVinj_open t) (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t))
      (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz))
      subset_rfl (V.hVinj_inj t) (G.C y) (Plan.tr y)
      (by linarith only [Plan.hr_lo_ge y] : 0 < Plan.r_lo y / 2)
      (by linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y] : Plan.r_lo y / 2 < Plan.r_1 y)
      (Plan.hr1_rcol p) (Plan.hrcol_rhit p) (Plan.hrhit_lt1 p)
      (Plan.H_y y) (Plan.hH_cd y) (Plan.hHinv_cd y) (Plan.hH_out y)
      (Plan.hRΨ p).1 (Plan.hεΨ p).1 (Plan.hUΨ_open p) (Plan.hΨ_bij p) (Plan.hΨ_inj p)
      (Plan.hrH p).1 (Plan.hrH p).2 (Plan.hHs_cd p) (Plan.hHs0 p) (Plan.hHs_bij p)
      (Plan.hAs_bij p) (Plan.hHs_axis p) (Plan.hHs_lift p)
      (Plan.hp_params p) (Plan.hS_dom_V p) (Plan.hS_hit p false) (Plan.hS_ball_V p false)
      (Plan.hAe_bij p false) (Plan.hHe_axis p false) (Plan.hRay_hit_W p)
      (Plan.hCore_disj_far p false)
      hU'o (fun s hs => hArcU' ⟨s, hs, rfl⟩)
      (fun s hs => cdxUltra25_fingerArc_axis_open Plan p hs)
      hrs_max hρ_max_in
  refine ⟨R_cap,ε_cap,N,hR0,hRlt,hε0,hεlt,hGr_le,hGρ_le,
    hKneck_Uneck.trans inter_subset_left,?_,?_⟩
  · exact Set.disjoint_left.mpr fun z hz hzZ => (hKneck_Uneck hz).2 hzZ
  · intro w hw1 hw2 hw3
    exact (hBox_Uneck w hw1 hw2 hw3).1

#print axioms cdxUltra25_fingerArc_axis_open
#print axioms cdxUltra25_fingerArc_subset_partner_core
#print axioms cdxUltra25_fingerArcs_clear_of_coreClear
#print axioms cdxUltra25_highBand_avoid_fingerArcs
#print axioms cdxUltra25_highBand_shrink_neck_nhds
#print axioms cdxUltra25_old_glue_in_highBand_clear_room

end Poincare4DModern.Core
