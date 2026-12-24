import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67B_Stage1CentralKinkRoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_LocalPert4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A relative Whitney-family replacement keeps the actual Stage-3 disc,
dual and transverse-torus data fixed. The certificate below describes only
the changed Whitney maps and their protected band; it is not a new
replacement of the frozen Stage-4 invariant. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

structure CdxUltra25WhitneyReplacement (Qv : P1APreparedStage3Output_v5 η P) where
  W : ∀ k, CInfFramedDisc (Qv.Q.S.b_W k)
  sub : ∀ k, Set.range (W k).framing ⊆ Set.range (Qv.Q.S.whitney k).framing
  bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W k).extMap (handleToEuc4 p)) ∘ (W k).extMap) (handleToEuc4 p))
  dp_open : ∀ k (u v : ClosedD2), u ≠ v → (W k).core u = (W k).core v →
    (u : Euc2) ∈ OpenD2 ∧ (v : Euc2) ∈ OpenD2
  dp_fin : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (W k).core p.1 = (W k).core p.2}.Finite
  tr : ∀ k l (u v : ClosedD2), (k,u) ≠ (l,v) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W k)) (discCoreMap4D (W l)) u.1 v.1
  nt : ∀ k l m (u v w : ClosedD2), (k,u) ≠ (l,v) → (k,u) ≠ (m,w) → (l,v) ≠ (m,w) →
    (W k).core u = (W l).core v → (W k).core u ≠ (W m).core w
  badCentral : ∀ k l (u v : ClosedD2), (k,u) ≠ (l,v) →
    (W k).core u = (W l).core v → ‖(u : Euc2)‖ < 1/2
  band : Qv.Q.S.κ → ℝ
  band_ge : ∀ k, Qv.Q.bandStart k ≤ band k
  band_lt : ∀ k, band k < 1/2
  band_eq : ∀ k (p : StandardHandle), band k ≤ ‖(p.1 : Euc2)‖ →
    (W k).framing p = (Qv.Q.S.whitney k).framing p
  inner_germ : ∀ k (u : ClosedD2), ‖(u : Euc2)‖ < Qv.Q.bandStart k →
    discCoreMap4D (Qv.Q.S.whitney k) =ᶠ[𝓝 u.1] discCoreMap4D (W k)
  changed_clear : ∀ k (u : ClosedD2), (W k).core u ≠ (Qv.Q.S.whitney k).core u →
    (∀ l, (W k).core u ∉ (Qv.Q.transverseSurface l).carrier) ∧
    (∀ l, (W k).core u ∉ Set.range (Qv.Q.torusPuncture l).framing) ∧
    (∀ l, (W k).core u ∉ Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
    (∀ l, (W k).core u ≠ Qv.Q.q l) ∧
    (∀ p : StandardHandle, band k ≤ ‖(p.1 : Euc2)‖ →
      (W k).core u ≠ (Qv.Q.S.whitney k).framing p)

namespace CdxUltra25WhitneyReplacement

variable {Qv : P1APreparedStage3Output_v5 η P} (R : CdxUltra25WhitneyReplacement Qv)

/-- Only the Whitney maps and their proofs are replaced in the actual Stage-3
output. All other fields are carried literally by structure update. -/
abbrev stage3 : Stage3CleanDualOutput P (stage4PieceRadius_A3 η) :=
  { Qv.Q.S with
    whitney := R.W
    whitney_small := fun k => (Qv.Q.S.whitney_small k).mono (R.sub k)
    whitney_lf := Qv.Q.S.whitney_lf.subset R.sub
    whitney_bij_fderiv := R.bij
    whitney_dp_open := R.dp_open
    whitney_finite_dp := R.dp_fin }

private lemma inner_core_eq (k : Qv.Q.S.κ) (u : ClosedD2)
    (hu : ‖(u : Euc2)‖ < Qv.Q.bandStart k) :
    (R.W k).core u = (Qv.Q.S.whitney k).core u := by
  have h := (R.inner_germ k u hu).self_of_nhds
  rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core] at h
  exact h.symm

private lemma new_private (k : Qv.Q.S.κ) :
    ∃ x : ClosedD2, (R.W k).core x = Qv.Q.q k ∧ 0 < ‖(x : Euc2)‖ ∧
      ‖(x : Euc2)‖ < Qv.Q.bandStart k ∧
      ∀ l y, (R.W l).core y = Qv.Q.q k → (l,y) = (k,x) := by
  obtain ⟨x,hx,hxpos,hxband,huni⟩ := Qv.Q.private_hit_room k
  refine ⟨x,(R.inner_core_eq k x hxband).trans hx,hxpos,hxband,?_⟩
  intro l y h
  by_cases he : (R.W l).core y = (Qv.Q.S.whitney l).core y
  · exact huni l y (he.symm.trans h)
  · exact ((R.changed_clear l y he).2.2.2.1 k h).elim

private lemma core_no_transverse (k : Qv.Q.S.κ) (u : ClosedD2)
    (l : Qv.Q.S.κ) (h : (R.W k).core u ∈ (Qv.Q.transverseSurface l).carrier) :
    (R.W k).core u = (Qv.Q.S.whitney k).core u := by
  by_contra hn
  exact (R.changed_clear k u hn).1 l h

private lemma core_no_puncture (k : Qv.Q.S.κ) (u : ClosedD2)
    (l : Qv.Q.S.κ) (h : (R.W k).core u ∈ Set.range (Qv.Q.torusPuncture l).framing) :
    (R.W k).core u = (Qv.Q.S.whitney k).core u := by
  by_contra hn
  exact (R.changed_clear k u hn).2.1 l h

private lemma core_no_collar (k : Qv.Q.S.κ) (u : ClosedD2)
    (l : Qv.Q.S.κ) (h : (R.W k).core u ∈ Set.range (Qv.Q.S.outerCollar l).collarMap) :
    (R.W k).core u = (Qv.Q.S.whitney k).core u := by
  by_contra hn
  exact (R.changed_clear k u hn).2.2.1 l h

/-- Exact prepared piece, including the private transverse hit, the band
injectivity, and every old cap and collar certificate. -/
def piece : P1APreparedStage3Output_piece_v5 η P where
  S := R.stage3
  pushTubes := {
    tube := fun i =>
      let T := Qv.Q.pushTubes.tube i
      ⟨T.base,T.base_open,T.base_subset,T.radius,T.radius_gt_one,T.map,T.isOpenEmbedding,
        T.extends_framing,T.fixed_on_axis,T.small⟩
    pairwise_disjoint := Qv.Q.pushTubes.pairwise_disjoint
    covers := Qv.Q.pushTubes.covers
    avoids_inner_half := Qv.Q.pushTubes.avoids_inner_half }
  charts := {
    moving_sheet := Qv.Q.charts.moving_sheet
    moving_frontier := Qv.Q.charts.moving_frontier
    collisions_covered := Qv.Q.charts.collisions_covered
    stationary_sheet := Qv.Q.charts.stationary_sheet
    stationary_injective := Qv.Q.charts.stationary_injective }
  excision := Qv.Q.excision
  q := Qv.Q.q
  q_core k := by
    obtain ⟨x,hx,_,_,_⟩ := R.new_private k
    exact ⟨x,hx⟩
  q_clean k l hkl := by
    obtain ⟨x,_,_,_,huniq⟩ := R.new_private k
    rintro ⟨y,hy⟩
    exact hkl (congrArg Prod.fst (huniq l y hy)).symm
  collarDomain := Qv.Q.collarDomain
  collarExt := Qv.Q.collarExt
  collarDomain_open := Qv.Q.collarDomain_open
  collarDomain_contains := Qv.Q.collarDomain_contains
  collarExt_smooth := Qv.Q.collarExt_smooth
  collarExt_regular := Qv.Q.collarExt_regular
  collarExt_eq := Qv.Q.collarExt_eq
  inner_match k p hp := by
    change (Qv.Q.S.outerCollar k).collarMap p = (R.W k).framing (preparedInnerHandle p hp)
    rw [R.band_eq]
    · exact Qv.Q.inner_match k p hp
    · change R.band k ≤ ‖(2 : ℝ) • (p.1.1 : Euc2)‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h := p.2
      change (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ at h
      linarith [R.band_lt k]
  cornerSide := Qv.Q.cornerSide
  cornerChart := Qv.Q.cornerChart
  clifford := Qv.Q.clifford
  clifford_torus := Qv.Q.clifford_torus
  clifford_capA := Qv.Q.clifford_capA
  clifford_capB := Qv.Q.clifford_capB
  b_Sigma := Qv.Q.b_Sigma
  transverseSurface := Qv.Q.transverseSurface
  genus_one := Qv.Q.genus_one
  torusPuncture := Qv.Q.torusPuncture
  puncture_core_embedding := Qv.Q.puncture_core_embedding
  puncture_core_in_torus := Qv.Q.puncture_core_in_torus
  body_eq := Qv.Q.body_eq
  puncture_avoids_whitney k := by
    rw [disjoint_left]
    intro m hm h
    obtain ⟨l,x,hx⟩ := mem_iUnion.mp h
    change (R.W l).core x = m at hx
    have he := R.core_no_puncture l x k (hx.symm ▸ hm)
    exact disjoint_left.mp (Qv.Q.puncture_avoids_whitney k) hm (mem_iUnion.mpr ⟨l,x,he.symm.trans hx⟩)
  puncture_avoids_basis := Qv.Q.puncture_avoids_basis
  body_chart := Qv.Q.body_chart
  puncture_chart := Qv.Q.puncture_chart
  transverse_small := Qv.Q.transverse_small
  transverse_lf := Qv.Q.transverse_lf
  body_pw := Qv.Q.body_pw
  body_hit k := by
    ext m
    constructor
    · rintro ⟨hm,x,hx⟩
      change (R.W k).core x = m at hx
      have he := R.core_no_transverse k x k
        (Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset (hx.symm ▸ hm))))
      rw [← Qv.Q.body_hit k]
      exact ⟨hm,x,he.symm.trans hx⟩
    · intro hm
      have hbase : m ∈ (Qv.Q.transverseSurface k).body.coreSurface ∩ Set.range (Qv.Q.S.whitney k).core := by
        rwa [Qv.Q.body_hit k]
      have hmq := Set.mem_singleton_iff.mp hm
      obtain ⟨x,hx,_,_,_⟩ := R.new_private k
      exact ⟨hbase.1,x,hx.trans hmq.symm⟩
  body_off_diag k l hkl := by
    rw [disjoint_left]
    rintro m hm ⟨x,hx⟩
    change (R.W l).core x = m at hx
    have he := R.core_no_transverse l x k
      (Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset (hx.symm ▸ hm))))
    exact disjoint_left.mp (Qv.Q.body_off_diag k l hkl) hm ⟨x,he.symm.trans hx⟩
  body_transverse k := by
    obtain ⟨x,hx,hq,htr⟩ := Qv.Q.body_transverse k
    obtain ⟨v,_,_,hv,huni⟩ := Qv.Q.private_hit_room k
    have hxv : x = v := congrArg Prod.snd (huni k x hx)
    subst v
    refine ⟨x,(R.inner_core_eq k x hv).trans hx,hq,?_⟩
    exact isManifoldTransverseAt_congr_eventuallyEq (R.inner_germ k x hv)
      (Filter.EventuallyEq.rfl) htr
  meridian := Qv.Q.meridian
  meridian_radius := Qv.Q.meridian_radius
  meridian_normal := Qv.Q.meridian_normal
  meridian_radius_near := Qv.Q.meridian_radius_near
  meridian_normal_near := Qv.Q.meridian_normal_near
  meridian_core_eq := Qv.Q.meridian_core_eq
  meridian_unique_sheet_hit := Qv.Q.meridian_unique_sheet_hit
  meridian_tubed := Qv.Q.meridian_tubed
  meridian_dual_tube := Qv.Q.meridian_dual_tube
  meridian_tubed_clear := Qv.Q.meridian_tubed_clear
  final_cap_whitney_clear k j := by
    rw [disjoint_left]
    intro m hm h
    obtain ⟨l,x,hx⟩ := mem_iUnion.mp h
    change (R.W l).core x = m at hx
    have hSub : m ∈ (Qv.Q.transverseSurface k).carrier := by
      cases j with
      | inl i => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hm⟩))
      | inr i => exact Or.inr (mem_iUnion.mpr ⟨i,hm⟩)
    have he := R.core_no_transverse l x k (hx.symm ▸ hSub)
    exact disjoint_left.mp (Qv.Q.final_cap_whitney_clear k j) hm
      (mem_iUnion.mpr ⟨l,x,he.symm.trans hx⟩)
  transverse_outer_clear := Qv.Q.transverse_outer_clear
  caps_alg_trivial_distinct := Qv.Q.caps_alg_trivial_distinct
  caps_self_trivial := Qv.Q.caps_self_trivial
  central_core_clear k u hu := by
    intro h
    have he := R.core_no_collar k u k (image_subset_range _ _ h)
    exact Qv.Q.central_core_clear k u hu (he ▸ h)
  foreign_core_clear k l hkl := by
    rw [disjoint_left]
    rintro m ⟨u,hu⟩ hm
    change (R.W k).core u = m at hu
    have he := R.core_no_collar k u l (hu.symm ▸ hm)
    exact disjoint_left.mp (Qv.Q.foreign_core_clear k l hkl) ⟨u,he.symm.trans hu⟩ hm
  bandStart := R.band
  bandStart_pos k := (Qv.Q.bandStart_pos k).trans_le (R.band_ge k)
  bandStart_lt_half := R.band_lt
  band_regular_injective k p q hp hq hn he := by
    change (R.W k).framing p = (R.W k).framing q at he
    change (p.2 : Euc2) = 0 ∨ R.band k ≤ ‖(p.1 : Euc2)‖ at hp
    change (q.2 : Euc2) = 0 ∨ R.band k ≤ ‖(q.1 : Euc2)‖ at hq
    have hfr (p : StandardHandle) (hp : (p.2 : Euc2) = 0 ∨ R.band k ≤ ‖(p.1 : Euc2)‖)
        (q : StandardHandle) (hq : R.band k ≤ ‖(q.1 : Euc2)‖)
        (he : (R.W k).framing p = (R.W k).framing q) :
        (R.W k).framing p = (Qv.Q.S.whitney k).framing p := by
      rcases hp with hp | hp
      · have hz : p.2 = ⟨0,mem_closedBall_self zero_le_one⟩ := Subtype.ext hp
        have hc : (R.W k).core p.1 = (R.W k).framing p := by rw [← Prod.eta p,hz]; rfl
        have hc' : (Qv.Q.S.whitney k).core p.1 = (Qv.Q.S.whitney k).framing p := by rw [← Prod.eta p,hz]; rfl
        by_contra hn'
        have hncore : (R.W k).core p.1 ≠ (Qv.Q.S.whitney k).core p.1 := by rwa [hc,hc']
        exact (R.changed_clear k p.1 hncore).2.2.2.2 q hq (hc.trans (he.trans (R.band_eq k q hq)))
      · exact R.band_eq k p hp
    have hOld : (Qv.Q.S.whitney k).framing p = (Qv.Q.S.whitney k).framing q := by
      rcases hn with hn | hn
      · have hp' := hp.resolve_left hn
        rw [← R.band_eq k p hp',← hfr q hq p hp' he.symm]
        exact he
      · have hq' := hq.resolve_left hn
        rw [← R.band_eq k q hq',← hfr p hp q hq' he]
        exact he
    exact Qv.Q.band_regular_injective k p q
      (hp.imp_right ((R.band_ge k).trans ·))
      (hq.imp_right ((R.band_ge k).trans ·)) hn hOld
  band_own_clear k p hp hlt := by
    change R.band k ≤ ‖(p.1 : Euc2)‖ at hp
    change (R.W k).framing p ∉ _
    rw [R.band_eq k p hp]
    exact Qv.Q.band_own_clear k p ((R.band_ge k).trans hp) hlt
  band_foreign_clear k l hkl p hp := by
    change R.band k ≤ ‖(p.1 : Euc2)‖ at hp
    change (R.W k).framing p ∉ _
    rw [R.band_eq k p hp]
    exact Qv.Q.band_foreign_clear k l hkl p ((R.band_ge k).trans hp)
  private_hit_room k := by
    obtain ⟨x,hx,hpos,hroom,huni⟩ := R.new_private k
    exact ⟨x,hx,hpos,hroom.trans_le (R.band_ge k),huni⟩
  transverse_model := Qv.Q.transverse_model
  transverse_model_eq := Qv.Q.transverse_model_eq
  transverse_cap_smooth := Qv.Q.transverse_cap_smooth
  transverse_full_collar_clear := Qv.Q.transverse_full_collar_clear

/-- The full prepared witness, preserving the literal old cap maps and
clifford models. The only changed geometric objects are the Whitney discs. -/
def prepared : P1APreparedStage3Output_v5 η P :=
  { Qv with
    Q := R.piece
    crossGeneric_v4 := ⟨R.tr,R.nt⟩
    badCentral := fun k u ⟨l,v,hne,hEq⟩ => R.badCentral k l u v hne hEq
    body_foreign_whitney_clear := by
      intro k l hkl
      rw [disjoint_left]
      rintro m hm ⟨u,hu⟩
      change (R.W l).core u = m at hu
      have he := R.core_no_transverse l u k (Or.inl (Or.inl (hu.symm ▸ hm)))
      exact disjoint_left.mp (Qv.body_foreign_whitney_clear k l hkl) hm ⟨u,he.symm.trans hu⟩
    body_own_whitney_model := by
      intro k m hm
      rcases hm with ⟨⟨u,hu⟩,hm⟩
      change (R.W k).core u = m at hu
      have he : (R.W k).core u = (Qv.Q.S.whitney k).core u := by
        rcases hm with h | h
        · exact R.core_no_transverse k u k (Or.inl (Or.inl (hu.symm ▸ h)))
        · exact R.core_no_puncture k u k (hu.symm ▸ h)
      exact Qv.body_own_whitney_model k ⟨⟨u,he.symm.trans hu⟩,hm⟩ }

theorem lift (hLift : SwarmCliffordModelLiftEq_v5 Qv) : SwarmCliffordModelLiftEq_v5 R.prepared :=
  ⟨hLift.body_thickening_eq,hLift.puncture_framing_eq,hLift.basisA_map_eq,hLift.basisB_map_eq⟩

theorem full {hLift : SwarmCliffordModelLiftEq_v5 Qv} (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    SwarmP1AStage3ExtraFull η P R.prepared (R.lift hLift) :=
  ⟨hFull.capA_matches_model_collar,hFull.cap_inner_disj_own_body,hFull.cornerChart_imgBall_pairwise_disjoint,
    hFull.cornerChart_lf,hFull.cap_outer_meridian_disj⟩

theorem core_hit (k l : Qv.Q.S.κ) (u v : ClosedD2)
    (h : (R.W k).core u = (R.W l).core v) :
    (R.prepared.Q.S.whitney k).core u = (R.prepared.Q.S.whitney l).core v := h

end CdxUltra25WhitneyReplacement

#print axioms CdxUltra25WhitneyReplacement.stage3
#print axioms CdxUltra25WhitneyReplacement.piece
#print axioms CdxUltra25WhitneyReplacement.prepared
#print axioms CdxUltra25WhitneyReplacement.lift
#print axioms CdxUltra25WhitneyReplacement.full
#print axioms CdxUltra25WhitneyReplacement.core_hit

end Poincare4DModern.Core
