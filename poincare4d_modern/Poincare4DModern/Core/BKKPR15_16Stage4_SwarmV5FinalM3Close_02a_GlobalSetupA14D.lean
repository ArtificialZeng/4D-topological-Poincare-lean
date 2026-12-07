import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Close_02a0_SignsAndPairTolA14D

/-!
# AGY #72 — Frontier #2 M3 Closer Part 02a: Unconditional Global Setup Witness (`SwarmV5FinalM3Close_02a_GlobalSetupA14D`)

Assembles `swarmV5FinalM3Close_exists_setup_A1` unconditionally for every
`(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)` from `02a0`'s per-pair stability and `η_fill`
fill-upgrade tolerances, `A1_06B`'s global Voronoi arc plan, `03B`'s 2D pushed-segment dodging
diffeomorphism, and `01`'s per-cap piping family.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section GlobalSetupWitnessA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

set_option maxHeartbeats 800000 in
/-- **UNCONDITIONAL Global Setup, Dodging, Arc Plan & Piped-Cap Construction (`swarmV5FinalM3Close_exists_setup_A1`)**:
Valid for EVERY `(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)` with ZERO extra hypotheses! -/
theorem swarmV5FinalM3Close_exists_setup_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    Nonempty (SwarmV5FinalM3CloseSetup_A1 fb pre m2) := by
  classical
  have hObs_cl := swarmV5FinalM3Close_isClosed_bodyObstacle_v4 fb
  -- Core intersection finiteness helpers
  have hSss_fin : ∀ l₁ l₂ : fb.B.S3.S.κ,
      {p : SphereS2 × SphereS2 | (l₁, p.1) ≠ (l₂, p.2) ∧
        (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}.Finite := fun l₁ l₂ => by
    by_cases h : l₁ = l₂
    · subst h
      exact (swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l₁).sphere
        (fun y₁ y₂ hne hEq => swarmV5FinalM3Close_sym_sym_local_sign_ne m2 l₁ l₁ y₁ y₂
          (fun he => hne (Prod.mk.inj he).2) hEq) zero_lt_one).1.subset
        fun p hp => ⟨fun h1 => hp.1 (by rw [h1]), hp.2⟩
    · exact (swarmW10_twoSphere_constPushoff_stability_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
        (fun y₁ y₂ hEq => swarmV5FinalM3Close_sym_sym_local_sign_ne m2 l₁ l₂ y₁ y₂
          (fun he => h (Prod.mk.inj he).1) hEq) zero_lt_one).1.subset fun p hp => hp.2
  have hSsu_fin : ∀ (l k : fb.B.S3.S.κ) (b : Bool),
      {p : SphereS2 × ClosedD2 | (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}.Finite :=
    fun l k b => by
      have hf := (swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
        (swarmV5FinalUDisc fb k b) (swarmV5FinalM3SymObs_A1 m2 l)
        (fun x u h => by
          have h' : (m2.sym l).sphere.core u = swarmV5FinalUCore fb k b x :=
            h.symm.trans (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) x)
          linarith [(swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 h').2])
        (fun x u h => swarmV5FinalM3Close_U_sym_local_sign_ne m2 l k b x u
          ((ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) x).symm.trans h)) zero_lt_one).1
      exact (hf.image Prod.swap).subset fun p hp =>
        ⟨(p.2, p.1), (ContinuousMap.congr_fun (swarmV5FinalUDisc_core fb k b) p.2).trans hp.symm, rfl⟩
  -- Step A: `d_pole l > 0` separating `symHitPole` from all core hits on `sym l`
  have hdp_ex : ∀ l : fb.B.S3.S.κ, ∃ d : ℝ, 0 < d ∧
      (∀ l' (p : {p : SphereS2 × SphereS2 | (l, p.1) ≠ (l', p.2) ∧
          (m2.sym l).sphere.core p.1 = (m2.sym l').sphere.core p.2}), d ≤ dist p.1.1 symHitPole) ∧
      (∀ k b (p : {p : SphereS2 × ClosedD2 |
          (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}), d ≤ dist p.1.1 symHitPole) := fun l => by
    let _ : Fintype (swarmV5FinalM3CloseNearS_A1 m2 l) := (swarmV5FinalM3Close_nearS_finite_A1 m2 l).fintype
    let _ : Fintype (swarmV5FinalM3CloseNearU_A1 m2 l) := (swarmV5FinalM3Close_nearU_finite_A1 m2 l).fintype
    let _ (l' : swarmV5FinalM3CloseNearS_A1 m2 l) : Fintype {p : SphereS2 × SphereS2 |
        (l, p.1) ≠ (l'.1, p.2) ∧ (m2.sym l).sphere.core p.1 = (m2.sym l'.1).sphere.core p.2} :=
      (hSss_fin l l'.1).fintype
    let _ (kb : swarmV5FinalM3CloseNearU_A1 m2 l) : Fintype {p : SphereS2 × ClosedD2 |
        (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb kb.1.1 kb.1.2 p.2} :=
      (hSsu_fin l kb.1.1 kb.1.2).fintype
    obtain ⟨d1, hd1_pos, _, hd1_all⟩ := swarmV5Seal_finset_fold_min_pos 1
      (fun a : Σ l' : swarmV5FinalM3CloseNearS_A1 m2 l,
          {p : SphereS2 × SphereS2 | (l, p.1) ≠ (l'.1, p.2) ∧
            (m2.sym l).sphere.core p.1 = (m2.sym l'.1).sphere.core p.2} =>
        dist a.2.1.1 symHitPole)
      zero_lt_one (fun a => dist_pos.mpr fun h =>
        swarmV5FinalM3_A1_sym_hit_pole_avoid_sym m2 (h ▸ a.2.2.1) (h ▸ a.2.2.2))
    obtain ⟨d2, hd2_pos, hd2_le, hd2_all⟩ := swarmV5Seal_finset_fold_min_pos d1
      (fun a : Σ kb : swarmV5FinalM3CloseNearU_A1 m2 l,
          {p : SphereS2 × ClosedD2 | (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb kb.1.1 kb.1.2 p.2} =>
        dist a.2.1.1 symHitPole)
      hd1_pos (fun a => dist_pos.mpr (swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 a.2.2).1)
    refine ⟨d2, hd2_pos, fun l' p => ?_, fun k b p => ?_⟩
    · have hm : l' ∈ swarmV5FinalM3CloseNearS_A1 m2 l :=
        ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
          (m2.sym l').sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩⟩
      exact hd2_le.trans (hd1_all ⟨⟨l', hm⟩, p⟩)
    · have hm : (k, b) ∈ swarmV5FinalM3CloseNearU_A1 m2 l :=
        ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
          ⟨p.1.2, p.2.symm⟩⟩
      exact hd2_all ⟨⟨(k, b), hm⟩, p⟩
  choose d_pole hd_pole_pos hdp_ss hdp_su using hdp_ex
  have hdp_ss_r : ∀ l₁ l₂ (p : {p : SphereS2 × SphereS2 | (l₁, p.1) ≠ (l₂, p.2) ∧
      (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}), d_pole l₂ ≤ dist p.1.2 symHitPole :=
    fun l₁ l₂ p => hdp_ss l₂ l₁ ⟨(p.1.2, p.1.1), p.2.1.symm, p.2.2.symm⟩
  -- Step B: fixed dodge balls `ball h.1.2.1.1 (ρ_dodge k b h)` & separation `d_dodge k b`
  have hdg_ex : ∀ k b, ∃ (ρ : swarmV5FinalM3HitsOnU_A1 m2 k b → ℝ) (d_dg : ℝ),
      (∀ h, 0 < ρ h) ∧ 0 < d_dg ∧
      (∀ h, Metric.closedBall h.1.2.1.1 (ρ h) ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
      Pairwise (fun h₁ h₂ => Disjoint (Metric.ball h₁.1.2.1.1 (ρ h₁)) (Metric.ball h₂.1.2.1.1 (ρ h₂))) ∧
      (∀ h (z : ClosedD2), z.1 ∈ Metric.ball h.1.2.1.1 (ρ h) →
        swarmV5FinalUCore fb k b z ∉ fb.B.S3.pkg.bodyObstacle_v4) ∧
      (∀ h (z : ClosedD2), z.1 ∈ Metric.closedBall h.1.2.1.1 (ρ h) → z ∉ swarmV5FinalUSegSet fb k b) ∧
      (∀ l (p : {p : SphereS2 × ClosedD2 | (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2})
          (h : swarmV5FinalM3HitsOnU_A1 m2 k b), ρ h + d_dg ≤ ‖p.1.2.1 - h.1.2.1.1‖) := fun k b => by
    let H := swarmV5FinalM3HitsOnU_A1 m2 k b
    let _ : Fintype H := (swarmV5FinalM3_A1_hits_on_U_finite m2 k b).fintype
    let KS := {l : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3CloseNearU_A1 m2 l}
    let _ : Fintype KS := (swarmV5FinalM3Close_nearSymOfU_finite_A1 m2 k b).fintype
    let _ (l : KS) : Fintype {p : SphereS2 × ClosedD2 |
        (m2.sym l.1).sphere.core p.1 = swarmV5FinalUCore fb k b p.2} := (hSsu_fin l.1 k b).fintype
    have hX_inj : Function.Injective (fun h : H => h.1.2.1.1) := fun h₁ h₂ heq => by
      apply Subtype.ext
      have hx : h₁.1.2.1 = h₂.1.2.1 := Subtype.ext heq
      have hly : (h₁.1.1, h₁.1.2.2) = (h₂.1.1, h₂.1.2.2) := by
        by_contra hne
        exact m2.cap_avoid_W'_dp k b h₁.1.2.1 h₁.1.1 h₂.1.1 h₁.1.2.2 h₂.1.2.2 hne
          (h₁.2.symm.trans (hx ▸ h₂.2)) h₁.2
      exact Prod.ext (Prod.mk.inj hly).1 (Prod.ext hx (Prod.mk.inj hly).2)
    have hseg_cl : IsClosed (Subtype.val '' swarmV5FinalUSegSet fb k b : Set (Euc 2)) :=
      ((swarmV5FinalM3_isCompact_USegSet fb k b).image continuous_subtype_val).isClosed
    have hper : ∀ h : H, ∃ r₀ : ℝ, 0 < r₀ ∧
        Metric.closedBall h.1.2.1.1 r₀ ⊆ Metric.ball (0 : Euc 2) (1 / 2) ∧
        (∀ h' : H, h' ≠ h → r₀ < dist h.1.2.1.1 h'.1.2.1.1 / 2) ∧
        (∀ z : ClosedD2, z.1 ∈ Metric.ball h.1.2.1.1 r₀ →
          swarmV5FinalUCore fb k b z ∉ fb.B.S3.pkg.bodyObstacle_v4) ∧
        (∀ z : ClosedD2, z.1 ∈ Metric.closedBall h.1.2.1.1 r₀ → z ∉ swarmV5FinalUSegSet fb k b) ∧
        (∀ a : Σ l : KS, {p : SphereS2 × ClosedD2 |
            (m2.sym l.1).sphere.core p.1 = swarmV5FinalUCore fb k b p.2},
          r₀ ≤ ‖a.2.1.2.1 - h.1.2.1.1‖ / 2) := fun h => by
      have hh_lt : ‖h.1.2.1.1‖ < 1 / 2 := m2.cap_whitney_hit_lt_half k h.1.1 b h.1.2.1 h.1.2.2 h.2
      obtain ⟨r_obs, hro_pos, hro_sub⟩ := Metric.isOpen_iff.mp
        (hObs_cl.isOpen_compl.preimage (swarmV5FinalUCore fb k b).continuous) h.1.2.1
        (swarmV5FinalM3_A1_hit_avoid_bodyObs m2 h.2)
      obtain ⟨r_seg, hrs_pos, hrs_sub⟩ := Metric.isOpen_iff.mp hseg_cl.isOpen_compl h.1.2.1.1
        (by rintro ⟨z, hz, hze⟩; exact m2.W'_avoid_U_segs k h.1.1 b z hz
              ⟨h.1.2.2, ((congrArg _ (Subtype.ext hze)).trans h.2).symm⟩)
      let init := min ((1 / 2 - ‖h.1.2.1.1‖) / 2) (min r_obs (r_seg / 2))
      obtain ⟨r1, hr1_pos, hr1_le, hr1_H⟩ := swarmV5Seal_finset_fold_min_pos init
        (fun h' : {h' : H // h' ≠ h} => dist h.1.2.1.1 h'.1.1.2.1.1 / 3)
        (lt_min (by linarith) (lt_min hro_pos (half_pos hrs_pos)))
        (fun h' => by have := dist_pos.mpr fun he => h'.2 (hX_inj he.symm); linarith)
      obtain ⟨r2, hr2_pos, hr2_le, hr2_S⟩ := swarmV5Seal_finset_fold_min_pos r1
        (fun a : Σ l : KS, {p : SphereS2 × ClosedD2 |
            (m2.sym l.1).sphere.core p.1 = swarmV5FinalUCore fb k b p.2} =>
          ‖a.2.1.2.1 - h.1.2.1.1‖ / 2)
        hr1_pos (fun a => half_pos (norm_sub_pos_iff.mpr fun he =>
          swarmV5FinalM3_A1_cap_avoid_sym_W'_inter m2 k h.1.1 a.1.1 b h.1.2.1 h.1.2.2 a.2.1.1
            h.2 ((congrArg _ (Subtype.ext he)).symm.trans a.2.2.symm)))
      have hr2_init : r2 ≤ init := hr2_le.trans hr1_le
      refine ⟨r2, hr2_pos, fun u hu => mem_ball_zero_iff.mpr (by
          have h1 : ‖u - h.1.2.1.1‖ ≤ r2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          have htri : ‖u‖ ≤ ‖h.1.2.1.1‖ + ‖u - h.1.2.1.1‖ := by
            simpa using norm_add_le h.1.2.1.1 (u - h.1.2.1.1)
          linarith [hr2_init.trans (min_le_left _ _)]),
        fun h' hh' => (hr2_le.trans (hr1_H ⟨h', hh'⟩)).trans_lt (by
          have := dist_pos.mpr fun he => hh' (hX_inj he.symm); linarith),
        fun z hz => hro_sub ((Metric.mem_ball.mp hz).trans_le
          (hr2_init.trans ((min_le_right _ _).trans (min_le_left _ _)))),
        fun z hz hmem => hrs_sub ((Metric.mem_closedBall.mp hz).trans_lt
          ((hr2_init.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hrs_pos)))
          ⟨z, hmem, rfl⟩, hr2_S⟩
    choose ρ hρ_pos hρ_half hρ_sep hρ_obs hρ_seg hρ_su using hper
    obtain ⟨d_dg, hddg_pos, _, hddg_all⟩ := swarmV5Seal_finset_fold_min_pos 1
      (fun q : H × Σ l : KS, {p : SphereS2 × ClosedD2 |
          (m2.sym l.1).sphere.core p.1 = swarmV5FinalUCore fb k b p.2} =>
        ‖q.2.2.1.2.1 - q.1.1.2.1.1‖ / 2)
      zero_lt_one (fun q => half_pos (norm_sub_pos_iff.mpr fun he =>
        swarmV5FinalM3_A1_cap_avoid_sym_W'_inter m2 k q.1.1.1 q.2.1.1 b q.1.1.2.1 q.1.1.2.2 q.2.2.1.1
          q.1.2 ((congrArg _ (Subtype.ext he)).symm.trans q.2.2.2.symm)))
    refine ⟨ρ, d_dg, hρ_pos, hddg_pos, hρ_half, fun h₁ h₂ hne => ?_, hρ_obs, hρ_seg, fun l p h => ?_⟩
    · dsimp only; rw [Set.disjoint_left]; intro u hu1 hu2
      have d1 := Metric.mem_ball.mp hu1; have d2 := Metric.mem_ball.mp hu2
      have s1 := hρ_sep h₁ h₂ hne.symm; have s2 := hρ_sep h₂ h₁ hne
      rw [dist_comm h₂.1.2.1.1] at s2
      have htri := dist_triangle h₁.1.2.1.1 u h₂.1.2.1.1
      rw [dist_comm h₁.1.2.1.1 u] at htri; linarith
    · have hl : l ∈ KS := ⟨(m2.sym l).sphere.core p.1.1,
        (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      linarith [hρ_su h ⟨⟨l, hl⟩, p⟩, hddg_all (h, ⟨⟨l, hl⟩, p⟩)]
  choose ρ_dodge d_dodge hρdg_pos hddg_pos hdg_half hdg_pw hdg_obs hdg_seg hdg_su using hdg_ex
  let W_dodge : fb.B.S3.S.κ → Bool → Set ClosedD2 := fun k b =>
    {z : ClosedD2 | ∃ h : swarmV5FinalM3HitsOnU_A1 m2 k b, z.1 ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h)}
  have hWdg_av : ∀ k b, Disjoint (swarmV5FinalUCore fb k b '' W_dodge k b) fb.B.S3.pkg.bodyObstacle_v4 := by
    intro k b; rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h, hz⟩, rfl⟩; exact hdg_obs k b h z hz
  -- Step C: per-pair SS and per-triple SU stability + fill-upgrade tolerances
  choose δp_ss ε_ss hδpss_pos hεss_pos hss_spec using fun l₁ l₂ =>
    swarmV5FinalM3Close_ss_pair_tol_A1 fb pre m2 l₁ l₂ (hd_pole_pos l₁) (hd_pole_pos l₂)
      (hdp_ss l₁ l₂) (hdp_ss_r l₁ l₂)
  choose δp_su ε_su hδpsu_pos hεsu_pos hsu_spec using fun l k b =>
    swarmV5FinalM3Close_su_pair_tol_A1 fb pre m2 l k b (hd_pole_pos l) (hddg_pos k b)
      (W_dodge k b) (hWdg_av k b) (ρ_dodge k b) (hdp_su l k b) (hdg_su k b l)
  -- Step D: fold into finite per-sphere `(ε_tol l, δ_pole l)` and build `plan`
  have htol_ex : ∀ l : fb.B.S3.S.κ, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ε ≤ ε_ss l l ∧ δ ≤ δp_ss l l ∧ δ ≤ d_pole l / 4 ∧
      (∀ l' ∈ swarmV5FinalM3CloseNearS_A1 m2 l,
        ε ≤ min (ε_ss l l') (ε_ss l' l) ∧ δ ≤ min (δp_ss l l') (δp_ss l' l)) ∧
      (∀ kb ∈ swarmV5FinalM3CloseNearU_A1 m2 l,
        ε ≤ ε_su l kb.1 kb.2 ∧ δ ≤ δp_su l kb.1 kb.2) := fun l => by
    let _ : Fintype (swarmV5FinalM3CloseNearS_A1 m2 l) := (swarmV5FinalM3Close_nearS_finite_A1 m2 l).fintype
    let _ : Fintype (swarmV5FinalM3CloseNearU_A1 m2 l) := (swarmV5FinalM3Close_nearU_finite_A1 m2 l).fintype
    obtain ⟨ε1, hε1_pos, hε1_le, hε1_s⟩ := swarmV5Seal_finset_fold_min_pos (ε_ss l l)
      (fun l' : swarmV5FinalM3CloseNearS_A1 m2 l => min (ε_ss l l'.1) (ε_ss l'.1 l))
      (hεss_pos l l) (fun l' => lt_min (hεss_pos l l'.1) (hεss_pos l'.1 l))
    obtain ⟨ε2, hε2_pos, hε2_le, hε2_u⟩ := swarmV5Seal_finset_fold_min_pos ε1
      (fun kb : swarmV5FinalM3CloseNearU_A1 m2 l => ε_su l kb.1.1 kb.1.2)
      hε1_pos (fun kb => hεsu_pos l kb.1.1 kb.1.2)
    obtain ⟨δ1, hδ1_pos, hδ1_le, hδ1_s⟩ := swarmV5Seal_finset_fold_min_pos
      (min (δp_ss l l) (d_pole l / 4))
      (fun l' : swarmV5FinalM3CloseNearS_A1 m2 l => min (δp_ss l l'.1) (δp_ss l'.1 l))
      (lt_min (hδpss_pos l l) (by positivity [hd_pole_pos l]))
      (fun l' => lt_min (hδpss_pos l l'.1) (hδpss_pos l'.1 l))
    obtain ⟨δ2, hδ2_pos, hδ2_le, hδ2_u⟩ := swarmV5Seal_finset_fold_min_pos δ1
      (fun kb : swarmV5FinalM3CloseNearU_A1 m2 l => δp_su l kb.1.1 kb.1.2)
      hδ1_pos (fun kb => hδpsu_pos l kb.1.1 kb.1.2)
    exact ⟨ε2, δ2, hε2_pos, hδ2_pos, hε2_le.trans hε1_le,
      hδ2_le.trans (hδ1_le.trans (min_le_left _ _)),
      hδ2_le.trans (hδ1_le.trans (min_le_right _ _)),
      fun l' hl' => ⟨hε2_le.trans (hε1_s ⟨l', hl'⟩), hδ2_le.trans (hδ1_s ⟨l', hl'⟩)⟩,
      fun kb hkb => ⟨hε2_u ⟨kb, hkb⟩, hδ2_u ⟨kb, hkb⟩⟩⟩
  choose ε_tol δ_pole hεt_pos hδp_pos hε_self hδ_self _ htol_S htol_U using htol_ex
  obtain ⟨plan⟩ := swarmV5FinalM3_A1_exists_global_arc_plan fb pre m2 ε_tol δ_pole hεt_pos hδp_pos
  -- Fix pushed SU involutions BEFORE constructing segment-dodging diffeomorphisms `ψ k b`
  have hsu_fixed : ∀ (l k : fb.B.S3.S.κ) (b : Bool) (hW : swarmV5FinalM3HitsOnW'_A1 m2 l),
      let v := plan.vOff l hW; let u_g := plan.u_g l hW
      let G := (m2.sym l).sphere; let U := swarmV5FinalUCore fb k b
      let UMap := discCoreMap4D (swarmV5FinalUDisc fb k b)
      let S_v := {q : SphereS2 × ClosedD2 | G.parallelPushoff v q.1 = U q.2}
      S_v.Finite ∧ ∃ inv : S_v → S_v,
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q : S_v, d_pole l / 2 ≤ dist q.1.1 u_g ∧
          (∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, ρ_dodge k b h < ‖q.1.2.1 - h.1.2.1.1‖) ∧
          ‖q.1.2.1‖ < 1 / 2 ∧
          manifoldTransverseSign4D P.orient
            (fun ξ => G.extMap (sphereLocalParam4D q.1.1 ξ, v.1)) UMap
            (sphereLocalCoord4D q.1.1) q.1.2.1 ≠ 0) ∧
        (∀ q : S_v,
          decide (0 < manifoldTransverseSign4D P.orient
            (fun ξ => G.extMap (sphereLocalParam4D (inv q).1.1 ξ, v.1)) UMap
            (sphereLocalCoord4D (inv q).1.1) (inv q).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (fun ξ => G.extMap (sphereLocalParam4D q.1.1 ξ, v.1)) UMap
            (sphereLocalCoord4D q.1.1) q.1.2.1))) ∧
        (∀ (q : S_v) (flip_b : Bool) (f g : C(ClosedD2, M)) (x₁ x₂ : ClosedD2) (w₁ w₂ : Euc 2)
          (ψ : C(ClosedD2, ClosedD2)) (hf₁ : f x₁ = g q.1.2) (hf₂ : f x₂ = g (inv q).1.2),
          swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁) = q.1.1 →
          swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂) = (inv q).1.1 →
          ψ q.1.2 = q.1.2 → ψ (inv q).1.2 = (inv q).1.2 →
          (∀ z : ClosedD2, ψ z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψ z) s ∈ W_dodge k b) →
          (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
              (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg q.1.2 (inv q).1.2 t.1 t.2.1 t.2.2) =
            U (ψ (closedD2SegPath q.1.2 (inv q).1.2 t))) →
          ∃ D₁ : C(ClosedD2, M),
            (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
              whitneySegLoop f g x₁ x₂ q.1.2 (inv q).1.2 hf₁ hf₂ z) ∧
            Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D₁)) := fun l k b hW => by
    by_cases hmem : (k, b) ∈ swarmV5FinalM3CloseNearU_A1 m2 l
    · exact hsu_spec l k b (plan.vOff l hW) (plan.u_g l hW)
        ((plan.vOff_lt l hW).trans_le ((min_le_left _ _).trans (htol_U l (k, b) hmem).1))
        ((plan.u_g_close l hW).trans_le (htol_U l (k, b) hmem).2)
    · have hempty : ∀ q : {q : SphereS2 × ClosedD2 |
          (m2.sym l).sphere.parallelPushoff (plan.vOff l hW) q.1 = swarmV5FinalUCore fb k b q.2}, False :=
        fun q => hmem ⟨_, ⟨(q.1.1, plan.vOff l hW), rfl⟩, ⟨q.1.2, q.2.symm⟩⟩
      exact ⟨Set.finite_empty.subset fun q hq => (hempty ⟨q, hq⟩).elim,
        fun q => (hempty q).elim, fun q => (hempty q).elim, fun q => (hempty q).elim,
        fun q => (hempty q).elim, fun q => (hempty q).elim, fun q => (hempty q).elim⟩
  let hsu_fin := fun l k b hW => (hsu_fixed l k b hW).1
  choose inv_su hinv_su_inv hinv_su_ne hinv_su_pr hinv_su_sgn hinv_su_fill using
    fun l k b hW => (hsu_fixed l k b hW).2
  -- Step E: choose `ψ k b` inside fixed `ball h.1.2.1.1 (ρ_dodge k b h)` dodging all pushed SU segments
  have hdodge_kb : ∀ k b, ∃ (ψ : Euc 2 ≃ₜ Euc 2) (ρ_cm : ClosedD2 → ℝ),
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      (∀ u : Euc 2, (∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, ρ_dodge k b h ≤ ‖u - h.1.2.1.1‖) →
        ψ u = u ∧ ψ.symm u = u) ∧
      (∀ (h : swarmV5FinalM3HitsOnU_A1 m2 k b) (u : Euc 2),
        u ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h) →
        ψ u ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h) ∧ ψ.symm u ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h)) ∧
      (∀ x, 0 < ρ_cm x) ∧
      (∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b,
        Metric.closedBall (ψ.symm h.1.2.1.1) (ρ_cm h.1.2.1) ⊆ Metric.ball h.1.2.1.1 (ρ_dodge k b h)) ∧
      (∀ (l : fb.B.S3.S.κ) (hW : swarmV5FinalM3HitsOnW'_A1 m2 l)
        (q : {q : SphereS2 × ClosedD2 |
          (m2.sym l).sphere.parallelPushoff (plan.vOff l hW) q.1 = swarmV5FinalUCore fb k b q.2})
        (h : swarmV5FinalM3HitsOnU_A1 m2 k b) (t : Set.Icc (0 : ℝ) 1),
        ρ_cm h.1.2.1 ≤ ‖(closedD2SegPath q.1.2 (inv_su l k b hW q).1.2 t).1 - ψ.symm h.1.2.1.1‖) := by
    intro k b
    let H := swarmV5FinalM3HitsOnU_A1 m2 k b
    let _ : Fintype H := (swarmV5FinalM3_A1_hits_on_U_finite m2 k b).fintype
    let eH : Fin (Fintype.card H) ≃ H := (Fintype.equivFin H).symm
    let KS := {l : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3CloseNearU_A1 m2 l}
    let _ : Fintype KS := (swarmV5FinalM3Close_nearSymOfU_finite_A1 m2 k b).fintype
    let _ (l : KS) : Fintype (swarmV5FinalM3HitsOnW'_A1 m2 l.1) :=
      (swarmV5FinalM3_A1_hits_on_W'_finite m2 l.1).fintype
    let _ (l : KS) (hW : swarmV5FinalM3HitsOnW'_A1 m2 l.1) : Fintype
        {q : SphereS2 × ClosedD2 |
          (m2.sym l.1).sphere.parallelPushoff (plan.vOff l.1 hW) q.1 = swarmV5FinalUCore fb k b q.2} :=
      (hsu_fin l.1 k b hW).fintype
    let SegIdx := Σ (l : KS) (hW : swarmV5FinalM3HitsOnW'_A1 m2 l.1),
      {q : SphereS2 × ClosedD2 |
        (m2.sym l.1).sphere.parallelPushoff (plan.vOff l.1 hW) q.1 = swarmV5FinalUCore fb k b q.2}
    let eS : Fin (Fintype.card SegIdx) ≃ SegIdx := (Fintype.equivFin SegIdx).symm
    let segs : Fin (Fintype.card SegIdx) → Euc 2 × Euc 2 := fun j =>
      ((eS j).2.2.1.2.1, (inv_su (eS j).1.1 k b (eS j).2.1 (eS j).2.2).1.2.1)
    obtain ⟨ψ, hψ_cd, hψ_inv, hψ_out, hψ_in, hψ_dodge⟩ :=
      swarmV5FinalM3_exists_dodge_diffeo (fun i => (eH i).1.2.1.1) (fun i => ρ_dodge k b (eH i))
        (fun i => hρdg_pos k b (eH i)) (fun i j hij => hdg_pw k b fun he => hij (eH.injective he)) segs
    have hcm_h : ∀ i : Fin (Fintype.card H), ∃ r_c : ℝ, 0 < r_c ∧
        r_c ≤ ρ_dodge k b (eH i) / 2 ∧
        ∀ j : Fin (Fintype.card SegIdx), ∀ t : Set.Icc (0 : ℝ) 1,
          r_c ≤ ‖((1 - t.1) • (segs j).1 + t.1 • (segs j).2) - ψ.symm (eH i).1.2.1.1‖ := fun i => by
      have hd_j : ∀ j : Fin (Fintype.card SegIdx),
          0 < Metric.infDist (ψ.symm (eH i).1.2.1.1)
            (Set.range fun t : Set.Icc (0 : ℝ) 1 => (1 - t.1) • (segs j).1 + t.1 • (segs j).2) := fun j => by
        let fseg : Set.Icc (0 : ℝ) 1 → Euc 2 := fun t => (1 - t.1) • (segs j).1 + t.1 • (segs j).2
        have hf_c : Continuous fseg :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        exact ((isCompact_range hf_c).isClosed.notMem_iff_infDist_pos
          ⟨fseg ⟨0, left_mem_Icc.mpr zero_le_one⟩, _, rfl⟩).mp
          (by rintro ⟨t, ht⟩; exact (hψ_dodge i).2 j t.1 ht.symm)
      obtain ⟨rc, hrc_pos, hrc_le, hrc_all⟩ := swarmV5Seal_finset_fold_min_pos
        (ρ_dodge k b (eH i) / 2)
        (fun j : Fin (Fintype.card SegIdx) =>
          Metric.infDist (ψ.symm (eH i).1.2.1.1)
            (Set.range fun t : Set.Icc (0 : ℝ) 1 => (1 - t.1) • (segs j).1 + t.1 • (segs j).2))
        (half_pos (hρdg_pos k b (eH i))) hd_j
      refine ⟨rc, hrc_pos, hrc_le, fun j t => (hrc_all j).trans ?_⟩
      have hle : Metric.infDist (ψ.symm (eH i).1.2.1.1)
          (Set.range fun s : Set.Icc (0 : ℝ) 1 => (1 - s.1) • (segs j).1 + s.1 • (segs j).2) ≤
          dist (ψ.symm (eH i).1.2.1.1) ((1 - t.1) • (segs j).1 + t.1 • (segs j).2) :=
        Metric.infDist_le_dist_of_mem ⟨t, rfl⟩
      rw [dist_comm, dist_eq_norm] at hle; exact hle
    choose rc hrc_pos hrc_le hrc_seg using hcm_h
    have hX_inj : ∀ h₁ h₂ : H, h₁.1.2.1 = h₂.1.2.1 → h₁ = h₂ := fun h₁ h₂ hx => by
      apply Subtype.ext
      have hly : (h₁.1.1, h₁.1.2.2) = (h₂.1.1, h₂.1.2.2) := by
        by_contra hne
        exact m2.cap_avoid_W'_dp k b h₁.1.2.1 h₁.1.1 h₂.1.1 h₁.1.2.2 h₂.1.2.2 hne
          (h₁.2.symm.trans (hx ▸ h₂.2)) h₁.2
      exact Prod.ext (Prod.mk.inj hly).1 (Prod.ext hx (Prod.mk.inj hly).2)
    let ρ_cm : ClosedD2 → ℝ := fun x =>
      if h : ∃ i : Fin (Fintype.card H), (eH i).1.2.1 = x then rc h.choose else 1
    have hρcm_at : ∀ i, ρ_cm (eH i).1.2.1 = rc i := fun i => by
      have hex : ∃ j : Fin (Fintype.card H), (eH j).1.2.1 = (eH i).1.2.1 := ⟨i, rfl⟩
      simp only [ρ_cm, hex, ↓reduceDIte]
      exact congrArg rc (eH.injective (hX_inj _ _ hex.choose_spec))
    refine ⟨ψ, ρ_cm, hψ_cd, hψ_inv,
      fun u hu => hψ_out u fun i => hu (eH i),
      fun h u hu => by simpa using hψ_in (eH.symm h) u (by simpa using hu),
      fun x => by dsimp only [ρ_cm]; split_ifs with h; exact hrc_pos h.choose; exact zero_lt_one,
      fun h u hu => ?_, fun l hW q h t => ?_⟩
    · set i := eH.symm h
      have hhi : eH i = h := eH.apply_symm_apply h
      rw [← hhi] at hu ⊢; rw [hρcm_at i] at hu
      have hd1 : dist u (ψ.symm (eH i).1.2.1.1) ≤ ρ_dodge k b (eH i) / 2 :=
        (Metric.mem_closedBall.mp hu).trans (hrc_le i)
      have hd2 : dist (ψ.symm (eH i).1.2.1.1) (eH i).1.2.1.1 < ρ_dodge k b (eH i) / 4 :=
        Metric.mem_ball.mp (hψ_dodge i).1
      exact Metric.mem_ball.mpr ((dist_triangle u _ _).trans_lt (by linarith [hρdg_pos k b (eH i)]))
    · have hl : l ∈ KS := ⟨_, ⟨(q.1.1, plan.vOff l hW), rfl⟩, ⟨q.1.2, q.2.symm⟩⟩
      let j := eS.symm ⟨⟨l, hl⟩, hW, q⟩
      set i := eH.symm h
      have hhi : eH i = h := eH.apply_symm_apply h
      rw [← hhi, hρcm_at i]
      have hsj : segs j = (q.1.2.1, (inv_su l k b hW q).1.2.1) := by
        dsimp only [segs, j]; rw [eS.apply_symm_apply]
      simpa [closedD2SegPath, closedD2Seg, hsj] using hrc_seg i j t
  choose ψ ρ_cm hψ_cd hψ_inv hψ_out hψ_in hρcm_pos hρcm_sub hρcm_seg using hdodge_kb
  let dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2 :=
    { ψ := ψ
      ψ_cd := fun k b => ⟨hψ_cd k b, hψ_inv k b⟩
      ψ_fix_outer := fun k b u hu => hψ_out k b u fun h => by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hu (mem_ball_zero_iff.mp (hdg_half k b h
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le))))
      ρ_cap_max := ρ_cm
      ρ_cap_max_pos := hρcm_pos
      ρ_loc_max := fun l => d_pole l / 8
      ρ_loc_max_pos := fun l => by linarith [hd_pole_pos l] }
  -- Step F: pipe all caps
  let cap := swarmV5FinalM3Close_piped_caps_family_A1 fb pre m2 plan dodge
  refine ⟨{
    d_pole := d_pole, d_pole_pos := hd_pole_pos, ε_tol := ε_tol, δ_pole := δ_pole,
    ρ_dodge := ρ_dodge, ρ_dodge_pos := hρdg_pos, dodge_sub_half := hdg_half,
    dodge_avoid_USeg := hdg_seg, plan := plan, dodge := dodge,
    ψ_fix_outside := hψ_out, ψ_maps_ball := hψ_in, ρ_loc_le := fun _ => le_rfl,
    cap := cap,
    exc_sub_dodge := fun k b h =>
      (Metric.closedBall_subset_closedBall ((cap k b).ρ_lt_max h).le).trans (hρcm_sub k b h),
    su_pair := fun l k b hW => by
      refine ⟨inv_su l k b hW, hinv_su_inv l k b hW, hinv_su_ne l k b hW,
        hinv_su_pr l k b hW, hinv_su_sgn l k b hW,
        fun q h t => ((cap k b).ρ_lt_max h).trans_le (hρcm_seg k b l hW q h t),
        fun q flip_b f g x₁ x₂ w₁ w₂ hf₁ hf₂ hw₁ hw₂ hf hg => ?_⟩
      let ψD : C(ClosedD2, ClosedD2) :=
        ⟨fun z => ⟨dodge.ψ k b z.1, dodge.maps_closedD2 k b z⟩,
         ((hψ_cd k b).continuous.comp continuous_subtype_val).subtype_mk _⟩
      exact hinv_su_fill l k b hW q flip_b f g x₁ x₂ w₁ w₂ ψD hf₁ hf₂ hw₁ hw₂
        (Subtype.ext (hψ_out k b q.1.2.1 (fun h => ((hinv_su_pr l k b hW q).2.1 h).le)).1)
        (Subtype.ext (hψ_out k b (inv_su l k b hW q).1.2.1
          (fun h => ((hinv_su_pr l k b hW (inv_su l k b hW q)).2.1 h).le)).1)
        (fun z => by
          by_cases hall : ∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b, ρ_dodge k b h ≤ ‖z.1 - h.1.2.1.1‖
          · exact Or.inl (Subtype.ext (hψ_out k b z.1 hall).1)
          · push Not at hall; obtain ⟨h, hlt⟩ := hall
            have hz : z.1 ∈ Metric.ball h.1.2.1.1 (ρ_dodge k b h) := by
              simpa [Metric.mem_ball, dist_eq_norm] using hlt
            refine Or.inr fun s => ⟨h, convex_ball h.1.2.1.1 (ρ_dodge k b h) hz
              (hψ_in k b h z.1 hz).1 (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 s.1)⟩)
        hf hg,
    ss_pair := fun l₁ l₂ hW₁ hW₂ => by
      by_cases hmem : l₂ ∈ swarmV5FinalM3CloseNearS_A1 m2 l₁
      · have hmem' : l₁ ∈ swarmV5FinalM3CloseNearS_A1 m2 l₂ := hmem.mono fun _ h => ⟨h.2, h.1⟩
        let sameTag : Bool := decide ((⟨l₁, hW₁⟩ : Σ l, swarmV5FinalM3HitsOnW'_A1 m2 l) = ⟨l₂, hW₂⟩)
        have hT : sameTag = true → l₁ = l₂ ∧ plan.vOff l₁ hW₁ = plan.vOff l₂ hW₂ := fun ht => by
          have he := of_decide_eq_true ht; cases he; exact ⟨rfl, rfl⟩
        have hF : sameTag = false → l₁ ≠ l₂ ∨ plan.vOff l₁ hW₁ ≠ plan.vOff l₂ hW₂ := fun hf => by
          by_cases hll : l₁ = l₂
          · subst hll; right; intro hv
            have hw := plan.vOff_inj l₁ hv; subst hw
            simp [sameTag] at hf
          · exact Or.inl hll
        have hv₁ : ‖(plan.vOff l₁ hW₁).1‖ < ε_ss l₁ l₂ :=
          (plan.vOff_lt l₁ hW₁).trans_le ((min_le_left _ _).trans ((htol_S l₁ l₂ hmem).1.trans (min_le_left _ _)))
        have hv₂ : ‖(plan.vOff l₂ hW₂).1‖ < ε_ss l₁ l₂ :=
          (plan.vOff_lt l₂ hW₂).trans_le ((min_le_left _ _).trans ((htol_S l₂ l₁ hmem').1.trans (min_le_right _ _)))
        have hu₁ : dist (plan.u_g l₁ hW₁) symHitPole < δp_ss l₁ l₂ :=
          (plan.u_g_close l₁ hW₁).trans_le ((htol_S l₁ l₂ hmem).2.trans (min_le_left _ _))
        have hu₂ : dist (plan.u_g l₂ hW₂) symHitPole < δp_ss l₁ l₂ :=
          (plan.u_g_close l₂ hW₂).trans_le ((htol_S l₂ l₁ hmem').2.trans (min_le_right _ _))
        obtain ⟨inv, hinv_i, hinv_n, hinv_p, hinv_s, hinv_f⟩ :=
          hss_spec l₁ l₂ (plan.vOff l₁ hW₁) (plan.vOff l₂ hW₂) (plan.u_g l₁ hW₁) (plan.u_g l₂ hW₂)
            sameTag hT hF hv₁ hv₂ hu₁ hu₂
        let eqS : {q : SphereS2 × SphereS2 |
            ((⟨l₁, hW₁⟩ : Σ l, swarmV5FinalM3HitsOnW'_A1 m2 l), q.1) ≠ (⟨l₂, hW₂⟩, q.2) ∧
            (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.1 =
              (m2.sym l₂).sphere.parallelPushoff (plan.vOff l₂ hW₂) q.2} ≃
          {q : SphereS2 × SphereS2 | (sameTag = true → q.1 ≠ q.2) ∧
            (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.1 =
              (m2.sym l₂).sphere.parallelPushoff (plan.vOff l₂ hW₂) q.2} :=
          Equiv.subtypeEquivRight fun q =>
            ⟨fun ⟨hne, heq⟩ => ⟨fun ht hq => hne (Prod.ext (of_decide_eq_true ht) hq), heq⟩,
             fun ⟨himp, heq⟩ => ⟨fun hp => himp (decide_eq_true (Prod.mk.inj hp).1) (Prod.mk.inj hp).2, heq⟩⟩
        exact ⟨fun q => eqS.symm (inv (eqS q)),
          fun q => by simp [hinv_i (eqS q)],
          fun q h => hinv_n (eqS q) (eqS.symm.injective (by simpa using h)),
          fun q => hinv_p (eqS q), fun q => hinv_s (eqS q),
          fun q fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂ hw₁ hw₂ hz₁ hz₂ hf hg =>
            hinv_f (eqS q) fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂ hw₁ hw₂ hz₁ hz₂ hf hg⟩
      · have hempty : ∀ q : {q : SphereS2 × SphereS2 |
            ((⟨l₁, hW₁⟩ : Σ l, swarmV5FinalM3HitsOnW'_A1 m2 l), q.1) ≠ (⟨l₂, hW₂⟩, q.2) ∧
            (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.1 =
              (m2.sym l₂).sphere.parallelPushoff (plan.vOff l₂ hW₂) q.2}, False :=
          fun q => hmem ⟨_, ⟨(q.1.1, plan.vOff l₁ hW₁), rfl⟩, ⟨(q.1.2, plan.vOff l₂ hW₂), q.2.2.symm⟩⟩
        exact ⟨fun q => (hempty q).elim, fun q => (hempty q).elim, fun q => (hempty q).elim,
          fun q => (hempty q).elim, fun q => (hempty q).elim, fun q => (hempty q).elim⟩ }⟩

end GlobalSetupWitnessA1

#print axioms swarmV5FinalM3Close_exists_setup_A1

end Poincare4DModern.Core
