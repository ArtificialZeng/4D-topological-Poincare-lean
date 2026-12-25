import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_53_BoundedTubeRadius4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
namespace SwarmV5
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private S1BuiltNeck s1nParPuncSet s1n_build_single_glued_neck s1n_cast_heq s1n_central_core_disj_own_collar s1n_eq_rec_apply s1n_exists_outer_bands s1n_isClosed_caps_union s1n_isClosed_outerCollars_union s1n_isCompact_parPuncSet s1n_locallyFinite_reindex s1n_parPuncSet_mono s1n_parTorus_mid_sub_parPuncSet s1n_parTorus_punctured_disj_whitney s1n_tgReflY2D_zero s1n_thin_ge_band s1n_thin_lt_band
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

structure Cdx24P2BuiltNeck
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {k l : Qv.Q.S.κ} (j : Fin (swarmS1Choice Qv k).g)
    {α ρ_par : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (Φ : Euc 2 ≃ₜ Euc 2) (V_arc : Set M)
    (otherT : List (Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
      SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
      SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ')) where
  r_H : ℝ
  R_cap : ℝ
  ε_cap : ℝ
  hrH_pos : 0 < r_H
  hrH_le_rad : r_H ≤ (swarmS1Choice Qv k).radiusMax j
  G : SwarmGluedNeckFamily
        (fun p : Euc4 => (Qv.Q.S.whitney l).extMap
          (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod p).2, (euc4ToEuc2Prod p).1)))
        (fun w : Euc4 => (Qv.Q.S.whitney k).extMap
          (euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) + w))
        (fun s => (swarmLiftParTorus Qv hLift l s hα hρ0 hρ).torusMap)
        1 R_cap ε_cap r_H
  htor_ext_open_and_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ G.ρ_max →
    ∀ z ∈ torusThickOpenDom ∩ (swarmLiftParTorus Qv hLift l G.sgnV1 hα hρ0 hρ).torusOpenDom,
      (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      z ∈ G.torusOpenDom ρ' ∧
      G.torusMap ρ' z = (swarmLiftParTorus Qv hLift l G.sgnV1 hα hρ0 hρ).torusMap z
  himg_split_516 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ G.ρ_max →
    ∀ z ∈ modelPuncturedTorus4D,
      (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
        G.torusMap ρ' z ∈ G.K_neck) ∧
      (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
        G.torusMap ρ' z ∈
          (swarmLiftParTorus Qv hLift l G.sgnV1 hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
  hr_le_half_rad : G.r ≤ (swarmS1Choice Qv k).radiusMax j / 2
  hK_sub_V : G.K_neck ⊆ interior V_arc
  hK_near_γ : ∀ x ∈ G.K_neck,
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      let a := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0))
      dist (r x) (r a) < stage4PieceRadius_A3 η (r x) ∧
      dist (r a) (r x) < stage4PieceRadius_A3 η (r a)
  hK_disj_foreign_tor : ∀ m, m ≠ l → Disjoint G.K_neck (Qv.swarmClosedTorusCarrier m)
  hK_disj_other_far : ∀ e ∈ otherT,
    Disjoint G.K_neck (e.2.2.2.2.2.1.torusMap '' s1nParPuncSet (3 / 8)) ∧
    Disjoint G.K_neck (e.2.2.2.2.2.2.torusMap '' s1nParPuncSet (3 / 8))
  hK_disj_other_coreChord : ∀ e ∈ otherT,
    Disjoint G.K_neck (e.2.2.2.2.2.1.torusMap '' (torusChordMap ''
      {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ (euc4ToEuc2Prod w).2 = 0}))
  hK_disj_other_W : ∀ m, m ≠ k → Disjoint G.K_neck (Set.range (Qv.Q.S.whitney m).core)
  hK_disj_own_W_far :
    Disjoint G.K_neck
      ((Qv.Q.S.whitney k).core '' {x : ClosedD2 | r_H / 2 ≤ ‖(x : Euc 2) - (swarmS1Choice Qv k).u j‖})

theorem cdx24P2_build_single_glued_neck
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {k l : Qv.Q.S.κ} (j : Fin (swarmS1Choice Qv k).g) (j_p : Fin (swarmS1Choice Qv l).g)
    (hne_p : (⟨k, j⟩ : SwarmS1PIdx Qv) ≠ ⟨l, j_p⟩)
    (hhit_p : (Qv.Q.S.whitney k).core (swarmS1PuncPt Qv ⟨k, j⟩) =
      (Qv.Q.S.whitney l).core (swarmS1PuncPt Qv ⟨l, j_p⟩))
    {α ρ_par : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    {z_end : ClosedD2}
    (hhit_end : (Qv.Q.S.whitney l).core z_end =
      (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap (torusChordMap 0))
    (htr_end : IsManifoldTransverseAt 4
      (fun q : Euc 2 => (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap
        (torusChordMap (euc2ProdToEuc4 (q, 0))))
      (discCoreMap4D (Qv.Q.S.whitney l)) 0 z_end.1)
    {Φ : Euc 2 ≃ₜ Euc 2} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bij : ∀ s : Euc 2, Function.Bijective (fderiv ℝ Φ s))
    {ε_strip : ℝ} (hεs : 0 < ε_strip)
    (hΦ0 : Φ 0 = (swarmS1Choice Qv l).u j_p)
    (hΦ1 : Φ (WithLp.toLp 2 ![(1 : ℝ), 0]) = z_end.1)
    (hStrip_in : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (1 + ε_strip) → |s 1| ≤ ε_strip →
      Φ s ∈ OpenD2)
    (hStrip_no_other_u : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (1 + ε_strip) → |s 1| ≤ ε_strip →
      ∀ j' : Fin (swarmS1Choice Qv l).g, j' ≠ j_p → Φ s ≠ (swarmS1Choice Qv l).u j')
    {V_arc : Set M}
    (hγ_in_V : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) ∈ interior V_arc)
    (otherT : List (Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
      SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
      SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ'))
    (hγ_no_other_center : ∀ e ∈ otherT, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) ≠
        e.2.2.2.2.2.1.torusMap (torusChordMap 0)) :
    Nonempty (Cdx24P2BuiltNeck Qv hLift j hα hρ0 hρ Φ V_arc otherT) := by
  obtain ⟨⟨r_H,R_cap,ε_cap,hrH_pos,hrH_le_rad,G,htor_ext_open_and_eq,himg_split_516,
    hr_le_half_rad,hK_sub_V,hK_near_γ,hK_disj_foreign_tor,hK_disj_other_far,
    hK_disj_other_coreChord,hK_disj_other_W,hK_disj_own_W_far⟩⟩ :=
    s1n_build_single_glued_neck Qv hLift j j_p hne_p hhit_p hα hρ0 hρ
      hhit_end htr_end hΦ_cd hΦ_bij hεs hΦ0 hΦ1 hStrip_in hStrip_no_other_u
      hγ_in_V otherT hγ_no_other_center
  exact ⟨⟨r_H,R_cap,ε_cap,hrH_pos,hrH_le_rad,G,htor_ext_open_and_eq,himg_split_516,
    hr_le_half_rad,hK_sub_V,hK_near_γ,hK_disj_foreign_tor,hK_disj_other_far,
    hK_disj_other_coreChord,hK_disj_other_W,hK_disj_own_W_far⟩⟩

end
#print axioms cdx24P2_build_single_glued_neck

/- Native Stage-1 proof fragment 1: the protected selection is verified in module 46. -/
set_option hygiene false in
macro "cdx24P2_raw_stage_1" : tactic => `(tactic| (
    classical
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    -- Step 1: Partition all punctures into kept (`.localFill`) and tubed (`.parallelTorus`), and
    -- enumerate the finite incoming tubed fiber on each target guide label `l`.
    obtain ⟨plan⟩ := exists_swarmS1PuncturePlan Qv
    let TIdx := SwarmS1TubedIdx plan
    let lOf (t : TIdx) : Qv.Q.S.κ := plan.targetLabel t
    have hfib_fin : ∀ l : Qv.Q.S.κ, ∃ (n : ℕ), Nonempty (Fin n ≃ {t : TIdx // lOf t = l}) := fun l => by
      have : Finite {t : TIdx // lOf t = l} := (plan.tubed_fiber_finite l).to_subtype
      exact ⟨Nat.card {t : TIdx // lOf t = l}, ⟨(Finite.equivFin _).symm⟩⟩
    choose nFib heFib_ne using hfib_fin
    let eFib (l : Qv.Q.S.κ) : Fin (nFib l) ≃ {t : TIdx // lOf t = l} := Classical.choice (heFib_ne l)
    let rOf (t : TIdx) : Fin (nFib (lOf t)) := (eFib (lOf t)).symm ⟨t, rfl⟩
    have heFib_rOf : ∀ t : TIdx, (eFib (lOf t) (rOf t)).1 = t := fun t =>
      congrArg Subtype.val ((eFib (lOf t)).apply_symm_apply ⟨t, rfl⟩)
    -- Step 2: Transverse parallel-torus hit curve `z_of l` on each `W_l.core`.
    have hhit_all := fun l => swarmS1_whitney_hits_parTorus_transverse Qv hLift l
    choose xHit αMax zOf hαMax_pos hαMax_le hxHit_eq hxHit_pos hxHit_band hxHit_uniq hzOf0 hzOf_prop
      using hhit_all
    -- Step 3: Simultaneous pairwise-disjoint parallel torus bands per label `l`.
    have ha_pos : ∀ l : Qv.Q.S.κ, 0 < min (α_cap l) (αMax l) :=
      fun l => lt_min (hα_cap l) (hαMax_pos l)
    obtain ⟨αBand, wBand, hwBand_pos, hαBand, hParSep⟩ :=
      swarm_exists_simultaneous_parallel_tori Qv hLift nFib (fun l => min (α_cap l) (αMax l)) ha_pos
    let ρPar (l : Qv.Q.S.κ) : ℝ := min (wBand l) (min (ρ_cap l) (1 / 32))
    have hρPar_pos : ∀ l, 0 < ρPar l := fun l => lt_min (hwBand_pos l) (lt_min (hρ_cap l) (by norm_num))
    have hρPar_le_w : ∀ l, ρPar l ≤ wBand l := fun l => min_le_left _ _
    have hρPar_le_cap : ∀ l, ρPar l ≤ ρ_cap l := fun l => (min_le_right _ _).trans (min_le_left _ _)
    have hρPar_le_32 : ∀ l, ρPar l ≤ 1 / 32 := fun l => (min_le_right _ _).trans (min_le_right _ _)
    have hαBand_16 : ∀ l (r : Fin (nFib l)), |αBand l r| ≤ 1 / 16 := fun l r => by
      rw [abs_of_pos (hαBand l r).1]; linarith [(hαBand l r).2.2.1]
    have hαBand_Ioc : ∀ l (r : Fin (nFib l)), αBand l r ∈ Set.Ioc 0 (αMax l) := fun l r =>
      ⟨(hαBand l r).1, (hαBand l r).2.1.trans (min_le_right _ _)⟩
    have hPar_pw : ∀ (s : ∀ l, Fin (nFib l) → Bool),
        Pairwise fun a b : Σ l, Fin (nFib l) =>
          Disjoint
            ((swarmLiftParTorus Qv hLift a.1 (s a.1 a.2) (hαBand_16 a.1 a.2)
                (hρPar_pos a.1) (hρPar_le_32 a.1)).torusMap '' swarmFullThickTorus4D)
            ((swarmLiftParTorus Qv hLift b.1 (s b.1 b.2) (hαBand_16 b.1 b.2)
                (hρPar_pos b.1) (hρPar_le_32 b.1)).torusMap '' swarmFullThickTorus4D) := fun s => by
      obtain ⟨hα', hρ', t', hpw⟩ := hParSep s (fun l _ => ρPar l) (fun l _ => hρPar_pos l)
        (fun l _ => hρPar_le_w l)
      intro a b hab
      have heqT : ∀ (c : Σ l, Fin (nFib l)),
          (t' c.1 c.2).torusMap = (swarmLiftParTorus Qv hLift c.1 (s c.1 c.2)
            (hαBand_16 c.1 c.2) (hρPar_pos c.1) (hρPar_le_32 c.1)).torusMap := fun c =>
        funext fun z => ((t' c.1 c.2).torusMap_eq z).trans
          ((swarmLiftParTorus Qv hLift c.1 (s c.1 c.2) _ _ _).torusMap_eq z).symm
      have h := hpw hab
      dsimp only at h
      rwa [heqT a, heqT b] at h
    -- Step 4: Guide radius `R_guide l < 1 / 2` dominating `bandStart l` and all `‖u j‖ + radiusMax j`.
    have hRg_ex (l : Qv.Q.S.κ) : ∃ R : ℝ, 0 < R ∧ Qv.Q.bandStart l < R ∧ R < 1 / 2 ∧
        ∀ j : Fin (swarmS1Choice Qv l).g, ‖(swarmS1Choice Qv l).u j‖ + (swarmS1Choice Qv l).radiusMax j < R := by
      let Cl := swarmS1Choice Qv l
      have hne : (Finset.univ : Finset (Fin Cl.g)).Nonempty :=
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Cl.hg⟩, Finset.mem_univ _⟩
      let M0 : ℝ := max (Qv.Q.bandStart l) (Finset.univ.sup' hne fun j => ‖Cl.u j‖ + Cl.radiusMax j)
      have hM0_lt : M0 < 1 / 2 := max_lt (Qv.Q.bandStart_lt_half l)
        ((Finset.sup'_lt_iff hne).mpr fun j _ => Cl.half j)
      have hM0_ge : Qv.Q.bandStart l ≤ M0 := le_max_left _ _
      refine ⟨(M0 + 1 / 2) / 2, by linarith [Qv.Q.bandStart_pos l], by linarith, by linarith, fun j => ?_⟩
      have hj : ‖Cl.u j‖ + Cl.radiusMax j ≤ M0 :=
        (Finset.le_sup' (fun j => ‖Cl.u j‖ + Cl.radiusMax j) (Finset.mem_univ j)).trans (le_max_right _ _)
      linarith
    choose R_guide hRg_pos hRg_band hRg_half hRg_u using hRg_ex
    -- Step 5: Full-width outer bands `a_band k ∈ (max (R_guide k) (a_min k), 1 / 2)`.
    obtain ⟨a_band, hab_room, hab_pw, hab_tor, hab_caps, hab_foreign⟩ :=
      s1n_exists_outer_bands Qv hLift (fun k => max (R_guide k) (a_min k))
        (fun k => max_lt (hRg_half k) (ha_min k))
    have hab_gt_Rg : ∀ k, R_guide k < a_band k := fun k => (le_max_left _ _).trans_lt (hab_room k).1
    have hab_gt_amin : ∀ k, a_min k < a_band k := fun k => (le_max_right _ _).trans_lt (hab_room k).1
    have hab_gt_bs : ∀ k, Qv.Q.bandStart k < a_band k := fun k => (hRg_band k).trans (hab_gt_Rg k)
    have hab_lt_half : ∀ k, a_band k < 1 / 2 := fun k => (hab_room k).2
    -- Step 6: Disjoint smooth 2D guide strips `Φ_l r` inside `ball 0 (R_guide l)` on every label `l`.
    let jpOf (l : Qv.Q.S.κ) (r : Fin (nFib l)) : Fin (swarmS1Choice Qv l).g :=
      (eFib l r).2 ▸ (plan.partner (eFib l r).1.1 (eFib l r).1.2).2
    have hjp_eq : ∀ (l : Qv.Q.S.κ) (r : Fin (nFib l)),
        plan.partner (eFib l r).1.1 (eFib l r).1.2 = ⟨l, jpOf l r⟩ := fun l r => by
      have hl : (plan.partner (eFib l r).1.1 (eFib l r).1.2).1 = l := (eFib l r).2
      refine Sigma.ext hl ?_
      exact s1n_cast_heq (β := fun k => Fin (swarmS1Choice Qv k).g) (eFib l r).2
        (plan.partner (eFib l r).1.1 (eFib l r).1.2).2
    have hjp_inj : ∀ l, Function.Injective (jpOf l) := fun l r₁ r₂ hEq => by
      have hp : plan.partner (eFib l r₁).1.1 (eFib l r₁).1.2 =
          plan.partner (eFib l r₂).1.1 (eFib l r₂).1.2 := by
        rw [hjp_eq l r₁, hjp_eq l r₂, hEq]
      exact (eFib l).injective (Subtype.ext (Subtype.ext (plan.partner_inj _ _ _ _ hp)))
    have hstrips (l : Qv.Q.S.κ) :
        ∃ (Φ : Fin (nFib l) → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ),
          0 < ε ∧
          (∀ r, ContDiff ℝ ∞ (Φ r) ∧ ContDiff ℝ ∞ (Φ r).symm) ∧
          (∀ r s, Function.Bijective (fderiv ℝ (Φ r) s)) ∧
          (∀ r, Φ r 0 = (swarmS1Choice Qv l).u (jpOf l r) ∧
            Φ r (WithLp.toLp 2 ![(1 : ℝ), 0]) = (zOf l (αBand l r)).1) ∧
          (∀ r (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
            Φ r s ∈ Metric.ball (0 : Euc 2) (R_guide l) ∧
            Φ r s ≠ (xHit l).1 ∧
            ∀ j' : Fin (swarmS1Choice Qv l).g, j' ≠ jpOf l r → Φ r s ≠ (swarmS1Choice Qv l).u j') ∧
          (∀ r (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
            Φ r s ≠ (x_excl l).1) ∧
          Pairwise fun r₁ r₂ => Disjoint
            (Φ r₁ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
            (Φ r₂ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε}) := by
      let Cl := swarmS1Choice Qv l
      let aPt : Fin (nFib l) → Euc 2 := fun r => Cl.u (jpOf l r)
      let bPt : Fin (nFib l) → Euc 2 := fun r => (zOf l (αBand l r)).1
      let Zold : Set (Euc 2) := {(xHit l).1} ∪
        (Cl.u '' {j : Fin Cl.g | j ∉ Set.range (jpOf l)})
      let Zl : Set (Euc 2) := Zold ∪ {(x_excl l).1}
      have hZl_fin : Zl.Finite :=
        ((Set.finite_singleton _).union ((Set.toFinite _).image Cl.u)).union (Set.finite_singleton _)
      have htc0 : torusChordMap 0 ∈ swarmFullThickTorus4D := by
        have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
          apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
        unfold torusChordMap; rw [h0p]
        exact ⟨chordS1 0, chordS1 0, 0, norm_chordS1 (by norm_num), norm_chordS1 (by norm_num),
          by simp, rfl⟩
      have hABexcl (r : Fin (nFib l)) : aPt r ≠ (x_excl l).1 ∧ bPt r ≠ (x_excl l).1 := by
        constructor
        · intro he
          have hc := hExcl_rad l (jpOf l r)
          change Cl.radiusMax (jpOf l r) < ‖(x_excl l).1 - aPt r‖ at hc
          rw [← he,sub_self,norm_zero] at hc
          exact (not_lt_of_ge (Cl.radiusMax_pos _).le) hc
        · intro he
          have hEq : zOf l (αBand l r) = x_excl l := Subtype.ext he
          have hhit := ((hzOf_prop l _ (hαBand_Ioc l r)).2.2.2 (ρPar l) (hρPar_pos l)
            (hρPar_le_32 l) (hαBand_16 l r)).1
          have hmem : (Qv.Q.S.whitney l).core (zOf l (αBand l r)) ∈ sub24NarrowClosedShellUnion Qv := by
            rw [hhit]
            exact sub24_lifted_parTorus_subset_narrowClosedShellUnion Qv hLift l false
              (hαBand l r).1 (hαBand l r).2.2.1 (hρPar_pos l)
              ((hρPar_le_w l).trans (hαBand l r).2.2.2) ⟨_,htc0,rfl⟩
          exact hExcl_shell l (hEq ▸ hmem)
      have hOld (r : Fin (nFib l)) : aPt r ∉ Zold ∧ bPt r ∉ Zold := by
        constructor
        · rintro (hx | ⟨j, hj, hju⟩)
          · have hcl := Cl.private_hit_clear (xHit l) (hxHit_eq l) (jpOf l r)
            change Cl.radiusMax (jpOf l r) < ‖(xHit l).1 - aPt r‖ at hcl
            rw [← hx, sub_self, norm_zero] at hcl
            linarith [Cl.radiusMax_pos (jpOf l r)]
          · exact hj ⟨r, (swarmS1_u_injective Qv l hju).symm⟩
        · rintro (hx | ⟨j, _, hju⟩)
          · exact (hzOf_prop l _ (hαBand_Ioc l r)).2.1 (Subtype.ext hx)
          · exact (hzOf_prop l _ (hαBand_Ioc l r)).2.2.1 j hju.symm
      have hABZ (r : Fin (nFib l)) : aPt r ∉ Zl ∧ bPt r ∉ Zl := by
        constructor
        · rintro (h | h)
          · exact (hOld r).1 h
          · exact (hABexcl r).1 (Set.mem_singleton_iff.mp h)
        · rintro (h | h)
          · exact (hOld r).2 h
          · exact (hABexcl r).2 (Set.mem_singleton_iff.mp h)
      obtain ⟨Φ, ε, hε, hcd, hbij, hend, hin, hpw⟩ := swarmNeckGlue_exists_disjoint_2d_strips_in_ball (hRg_pos l)
        (nFib l) aPt bPt hZl_fin
        (fun r => ⟨mem_ball_zero_iff.mpr (by linarith [hRg_u l (jpOf l r), Cl.radiusMax_pos (jpOf l r)]),
          mem_ball_zero_iff.mpr ((hzOf_prop l _ (hαBand_Ioc l r)).1.trans (hRg_band l))⟩)
        hABZ
        (fun r₁ r₂ hEq => (hzOf_prop l _ (hαBand_Ioc l r₂)).2.2.1 (jpOf l r₁) hEq.symm)
        (fun r₁ r₂ hne => ⟨fun h => hne (hjp_inj l (swarmS1_u_injective Qv l h)), fun h => by
          have hz : zOf l (αBand l r₁) = zOf l (αBand l r₂) := Subtype.ext h
          have hc1 := ((hzOf_prop l _ (hαBand_Ioc l r₁)).2.2.2 (ρPar l) (hρPar_pos l)
            (hρPar_le_32 l) (hαBand_16 l r₁)).1
          have hc2 := ((hzOf_prop l _ (hαBand_Ioc l r₂)).2.2.2 (ρPar l) (hρPar_pos l)
            (hρPar_le_32 l) (hαBand_16 l r₂)).1
          have htc0 : torusChordMap 0 ∈ swarmFullThickTorus4D := by
            have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
              apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
            unfold torusChordMap; rw [h0p]
            exact ⟨chordS1 0, chordS1 0, 0, norm_chordS1 (by norm_num), norm_chordS1 (by norm_num),
              by simp, rfl⟩
          exact Set.disjoint_left.mp
            (hPar_pw (fun _ _ => false) (show (⟨l, r₁⟩ : Σ l, Fin (nFib l)) ≠ ⟨l, r₂⟩ from
              fun he => hne (by cases he; rfl)))
            ⟨_, htc0, rfl⟩ ⟨_, htc0, hc2.symm.trans ((congrArg _ hz).symm.trans hc1)⟩⟩)
      refine ⟨Φ, ε, hε, hcd, hbij, hend, (fun r s hs0 hs1 => ?_),
        (fun r s hs0 hs1 h => (hin r s hs0 hs1).2 (Or.inr (Set.mem_singleton_iff.mpr h))), hpw⟩
      obtain ⟨hball, hnotZ⟩ := hin r s hs0 hs1
      refine ⟨hball, fun hx => hnotZ (Or.inl (Or.inl hx)), fun j' hj' hEq => ?_⟩
      by_cases hmem : j' ∈ Set.range (jpOf l)
      · rcases hmem with ⟨r', hr'⟩
        have hne_rr' : r ≠ r' := fun h => hj' (by rw [← hr', h])
        have h0in : (0 : Euc 2) ∈ {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε} :=
          ⟨by simp; constructor <;> linarith, by simp; linarith⟩
        have h0eq : Φ r' 0 = Cl.u (jpOf l r') := (hend r').1
        exact Set.disjoint_left.mp (hpw hne_rr') ⟨s, ⟨hs0, hs1⟩, rfl⟩
          ⟨0, h0in, h0eq.trans (by rw [hr', ← hEq])⟩
      · exact hnotZ (Or.inl (Or.inr ⟨j', hmem, hEq.symm⟩))
    choose ΦStrip εStrip hεStrip_pos hΦStrip_cd hΦStrip_bij hΦStrip_end hΦStrip_in hΦStrip_excl hΦStrip_pw
      using hstrips
    -- Step 7: Compact pairwise-disjoint locally-finite neighborhoods `V_arc t` of the guide arcs `γ t`.
    let segPt (t : TIdx) (u : ℝ) : Euc 2 := ΦStrip (lOf t) (rOf t) (WithLp.toLp 2 ![u, 0])
    let segM (t : TIdx) (u : ℝ) : M := (Qv.Q.S.whitney (lOf t)).extMap (euc2ProdToEuc4 (segPt t u, 0))
    let γArc (t : TIdx) : Set M := segM t '' Set.Icc (0 : ℝ) 1
    have hseg_core : ∀ (t : TIdx) {u : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 →
        ∃ x : ClosedD2, x.1 = segPt t u ∧ ‖(x : Euc 2)‖ < R_guide (lOf t) ∧
          segM t u = (Qv.Q.S.whitney (lOf t)).core x ∧
          x.1 ≠ (xHit (lOf t)).1 ∧
          ∀ j', j' ≠ jpOf (lOf t) (rOf t) → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j' := fun t u hu => by
      have hin := hΦStrip_in (lOf t) (rOf t) (WithLp.toLp 2 ![u, 0])
        (by simp; constructor <;> linarith [hu.1, hu.2, hεStrip_pos (lOf t)])
        (by simp; linarith [hεStrip_pos (lOf t)])
      have hn : ‖segPt t u‖ < R_guide (lOf t) := mem_ball_zero_iff.mp hin.1
      let x : ClosedD2 := ⟨segPt t u, mem_closedBall_zero_iff.mpr (by linarith [hRg_half (lOf t)])⟩
      exact ⟨x, rfl, hn, (Qv.Q.S.whitney (lOf t)).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩),
        hin.2.1, hin.2.2⟩
    let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
      Set.range (Qv.capSmooth m c).disc.framing
    let Z_col : Set M := ⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap
    let Z_band : Set M := ⋃ m : Qv.Q.S.κ, (Qv.Q.S.whitney m).framing '' {p : StandardHandle | a_band m ≤ ‖(p.1 : Euc 2)‖}
    have hZband_cl : IsClosed Z_band :=
      (Qv.Q.S.whitney_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m =>
        ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
          (Qv.Q.S.whitney m).framing.continuous).isClosed
    let K_arc : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_col ∪ Z_caps ∪ Z_band ∪ Z_neck
    have hKarc_cl : IsClosed K_arc :=
      (((Qv.Q.S.isClosed_obstacleW.union (s1n_isClosed_outerCollars_union Qv)).union
        (s1n_isClosed_caps_union Qv)).union hZband_cl).union hZ_closed
    have hγ_sub_W : ∀ t : TIdx, γArc t ⊆ Set.range (Qv.Q.S.whitney (lOf t)).core := by
      rintro t _ ⟨u, hu, rfl⟩
      obtain ⟨x, _, _, hx, _, _⟩ := hseg_core t hu
      exact ⟨x, hx.symm⟩
    have hγ_cpt : ∀ t : TIdx, IsCompact (γArc t) := fun t => by
      refine isCompact_Icc.image ((Qv.Q.S.whitney (lOf t)).contMDiff_extMap.continuous.comp ?_)
      refine euc2ProdToEuc4CLM.continuous.comp (((ΦStrip (lOf t) (rOf t)).continuous.comp ?_).prodMk continuous_const)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const)
    have hγ_disj_K : ∀ t : TIdx, Disjoint (γArc t) K_arc := fun t => by
      rw [Set.disjoint_left]
      rintro y ⟨u, hu, rfl⟩ hmem
      obtain ⟨x, hx, hxn, hx_eq, hx_noq, hx_nou⟩ := hseg_core t hu
      rw [hx_eq] at hmem
      rcases hmem with (((h1 | h2) | h3) | h4) | h5
      · exact Set.disjoint_left.mp (Qv.Q.S.whitney (lOf t)).disjoint_K
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ h1
      · rcases Set.mem_iUnion.mp h2 with ⟨m, hm⟩
        by_cases hml : m = lOf t
        · rw [hml] at hm
          exact s1n_central_core_disj_own_collar Qv (lOf t) (hxn.trans (hRg_half (lOf t))) hm
        · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear (lOf t) m (Ne.symm hml)) ⟨x, rfl⟩ hm
      · rcases Set.mem_iUnion₂.mp h3 with ⟨m, c, hc⟩
        rw [Qv.capSmooth_eq m c] at hc
        exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear m c) hc
          (Set.mem_iUnion.mpr ⟨lOf t, ⟨x, rfl⟩⟩)
      · rcases Set.mem_iUnion.mp h4 with ⟨m, p, hpa, hp⟩
        by_cases hml : m = lOf t
        · rw [hml] at hpa hp
          change a_band (lOf t) ≤ ‖(p.1 : Euc 2)‖ at hpa
          have hne_xp : x ≠ p.1 := fun h => by rw [h] at hxn; linarith [hab_gt_Rg (lOf t)]
          by_cases hpv : (p.2 : Euc 2) = 0
          · have hpc : (Qv.Q.S.whitney (lOf t)).framing p = (Qv.Q.S.whitney (lOf t)).core p.1 :=
              congrArg _ (Prod.ext rfl (Subtype.ext hpv))
            obtain ⟨j', hj'⟩ := (swarmS1Choice Qv (lOf t)).hits p.1
              ⟨lOf t, x, fun h => hne_xp (congrArg Prod.snd h).symm, hpc.symm.trans hp⟩
            have hlt := hRg_u (lOf t) j'
            rw [hj'] at hlt
            linarith [(swarmS1Choice Qv (lOf t)).radiusMax_pos j', hab_gt_Rg (lOf t)]
          · exact hne_xp (congrArg Prod.fst (Qv.Q.band_regular_injective (lOf t)
              (x, ⟨0, mem_closedBall_self zero_le_one⟩) p (Or.inl rfl)
              (Or.inr ((hab_gt_bs (lOf t)).le.trans hpa)) (Or.inr hpv) hp.symm))
        · exact Set.disjoint_left.mp (hab_foreign m (lOf t) hml) ⟨p, hpa, hp⟩ ⟨x, rfl⟩
      · exact hZ_clear (lOf t) x (hxn.trans (hRg_half (lOf t)))
          (fun hq => hx_noq (congrArg Subtype.val (congrArg Prod.snd (hxHit_uniq (lOf t) (lOf t) x hq))))
          (fun he => by
            have hNot := hΦStrip_excl (lOf t) (rOf t) (WithLp.toLp 2 ![u,0])
              (by simp; constructor <;> linarith [hu.1,hu.2,hεStrip_pos (lOf t)])
              (by simp; linarith [hεStrip_pos (lOf t)])
            exact hNot (hx.symm.trans (congrArg Subtype.val he))) h5
    have hγ_pw : Pairwise (Disjoint on γArc) := fun t₁ t₂ hne => by
      change Disjoint (γArc t₁) (γArc t₂)
      rw [Set.disjoint_left]
      rintro y ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      obtain ⟨x₁, hx₁, _, he₁, _, hnou₁⟩ := hseg_core t₁ hu₁
      obtain ⟨x₂, hx₂, _, he₂, _, hnou₂⟩ := hseg_core t₂ hu₂
      have hkept_x : ∀ (t : TIdx) (x : ClosedD2),
          (∀ j', j' ≠ jpOf (lOf t) (rOf t) → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j') →
          ∀ j', plan.isTubed ⟨lOf t, j'⟩ = true → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j' := by
        intro t x hnou j' htub
        refine hnou j' fun h => ?_
        have hp : plan.partner t.1 t.2 = ⟨lOf t, jpOf (lOf t) (rOf t)⟩ := by
          have := hjp_eq (lOf t) (rOf t)
          simpa only [heFib_rOf t] using this
        have hk : plan.isTubed ⟨lOf t, jpOf (lOf t) (rOf t)⟩ = false := hp ▸ plan.partner_kept t.1 t.2
        rw [h, hk] at htub; exact Bool.false_ne_true htub
      have hsame := plan.kept_core_inj (lOf t₁) (lOf t₂) x₁ x₂
        (hkept_x t₁ x₁ hnou₁) (hkept_x t₂ x₂ hnou₂) (he₁.symm.trans (hEq.symm.trans he₂))
      have hl : lOf t₁ = lOf t₂ := congrArg Prod.fst hsame
      have hx_val : segPt t₁ u₁ = segPt t₂ u₂ :=
        hx₁.symm.trans ((congrArg Subtype.val (congrArg Prod.snd hsame)).trans hx₂)
      have hr_ne : (hl ▸ rOf t₁ : Fin (nFib (lOf t₂))) ≠ rOf t₂ := by
        intro hr
        have h1 : (eFib (lOf t₂) (hl ▸ rOf t₁)).1 = t₁ :=
          (s1n_eq_rec_apply (fun l r => (eFib l r).1) hl (rOf t₁)).trans (heFib_rOf t₁)
        exact hne (h1.symm.trans (by rw [hr]; exact heFib_rOf t₂))
      have hcast_seg : segPt t₁ u₁ = ΦStrip (lOf t₂) (hl ▸ rOf t₁) (WithLp.toLp 2 ![u₁, 0]) :=
        (s1n_eq_rec_apply (fun l r => ΦStrip l r (WithLp.toLp 2 ![u₁, 0])) hl (rOf t₁)).symm
      exact Set.disjoint_left.mp (hΦStrip_pw (lOf t₂) hr_ne)
        ⟨WithLp.toLp 2 ![u₁, 0], ⟨by simp; constructor <;> linarith [hu₁.1, hu₁.2, hεStrip_pos (lOf t₂)],
          by simp; linarith [hεStrip_pos (lOf t₂)]⟩, hcast_seg.symm⟩
        ⟨WithLp.toLp 2 ![u₂, 0], ⟨by simp; constructor <;> linarith [hu₂.1, hu₂.2, hεStrip_pos (lOf t₂)],
          by simp; linarith [hεStrip_pos (lOf t₂)]⟩, hx_val.symm⟩
    have hγ_lf : LocallyFinite γArc :=
      (s1n_locallyFinite_reindex Qv.Q.S.whitney_lf plan.tubed_fiber_finite).subset fun t =>
        (hγ_sub_W t).trans (by rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    obtain ⟨V_arc, hV_cpt, hγ_V, hV_K, hV_pw, hV_lf, _⟩ :=
      exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r hKarc_cl
        hγ_cpt hγ_disj_K hγ_pw hγ_lf
        (fun t => hasControlDiameter_mono_radius
          (fun s => chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η)
            (N₁ := 3) (N₂ := 5) (by omega) (by omega) (by omega) s)
          ((Qv.Q.S.whitney_small (lOf t)).mono
            ((hγ_sub_W t).trans (by rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))))
    -- Step 8: Build the single glued neck `BN t` for every tubed puncture `t : TIdx`.
    let mkOtherEntry (l : Qv.Q.S.κ) (r' : Fin (nFib l)) :
        Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
          SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
          SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ' :=
      ⟨αBand l r', ρPar l, hαBand_16 l r', hρPar_pos l, hρPar_le_32 l,
        swarmLiftParTorus Qv hLift l false (hαBand_16 l r') (hρPar_pos l) (hρPar_le_32 l),
        swarmLiftParTorus Qv hLift l true (hαBand_16 l r') (hρPar_pos l) (hρPar_le_32 l)⟩
    let otherT (t : TIdx) :=
      ((List.finRange (nFib (lOf t))).filter (· ≠ rOf t)).map (mkOtherEntry (lOf t))
    have hBN_ex (t : TIdx) :
        Nonempty (Cdx24P2BoundedBuiltNeck Qv hLift t.1.2 (hαBand_16 (lOf t) (rOf t))
          (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) (ΦStrip (lOf t) (rOf t)) (V_arc t) (otherT t) (δ_local_cap t.1.1 t.1.2)) := by
      have hpt_eq : plan.partner t.1 t.2 = ⟨lOf t, jpOf (lOf t) (rOf t)⟩ := by
        have := hjp_eq (lOf t) (rOf t)
        simpa only [heFib_rOf t] using this
      have hzp := (hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) (rOf t))).2.2.2
        (ρPar (lOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) (hαBand_16 (lOf t) (rOf t))
      refine cdx24P2_build_single_bounded_neck Qv hLift t.1.2 (jpOf (lOf t) (rOf t))
          (δ_local_cap t.1.1 t.1.2) (hδ_local t.1.1 t.1.2)
        (fun h => plan.partner_ne t.1 t.2 (hpt_eq.trans h.symm))
        ((plan.partner_hit t.1 t.2).trans (by rw [hpt_eq]))
        (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
        hzp.1 hzp.2
        (hΦStrip_cd (lOf t) (rOf t)).1 (hΦStrip_bij (lOf t) (rOf t)) (hεStrip_pos (lOf t))
        (hΦStrip_end (lOf t) (rOf t)).1 (hΦStrip_end (lOf t) (rOf t)).2
        (fun s hs0 hs1 => Metric.ball_subset_ball (by linarith [hRg_half (lOf t)])
          (hΦStrip_in (lOf t) (rOf t) s hs0 hs1).1)
        (fun s hs0 hs1 => (hΦStrip_in (lOf t) (rOf t) s hs0 hs1).2.2)
        (fun u hu => hγ_V t ⟨u, hu, rfl⟩)
        (otherT t)
        (fun e he u hu hEq => by
          rw [List.mem_map] at he
          rcases he with ⟨r', hr', rfl⟩
          have hne_r : r' ≠ rOf t := of_decide_eq_true (List.mem_filter.mp hr').2
          obtain ⟨x, hx, _, he_x, _, hnou⟩ := hseg_core t hu
          have hce := ((hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) r')).2.2.2
            (ρPar (lOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) (hαBand_16 (lOf t) r')).1
          have hcore_eq : (Qv.Q.S.whitney (lOf t)).core x =
              (Qv.Q.S.whitney (lOf t)).core (zOf (lOf t) (αBand (lOf t) r')) :=
            he_x.symm.trans (hEq.trans hce.symm)
          have hkept1 : ∀ j', plan.isTubed ⟨lOf t, j'⟩ = true → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j' := by
            intro j' htub; refine hnou j' fun h => ?_
            have hk : plan.isTubed ⟨lOf t, jpOf (lOf t) (rOf t)⟩ = false := hpt_eq ▸ plan.partner_kept t.1 t.2
            rw [h, hk] at htub; exact Bool.false_ne_true htub
          have hkept2 : ∀ j', plan.isTubed ⟨lOf t, j'⟩ = true →
              (zOf (lOf t) (αBand (lOf t) r')).1 ≠ (swarmS1Choice Qv (lOf t)).u j' := fun j' _ =>
            (hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) r')).2.2.1 j'
          have hx_z : x.1 = (zOf (lOf t) (αBand (lOf t) r')).1 :=
            congrArg Subtype.val (congrArg Prod.snd (plan.kept_core_inj _ _ _ _ hkept1 hkept2 hcore_eq))
          have h1in : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ {s : Euc 2 |
              s 0 ∈ Set.Icc (-εStrip (lOf t)) (1 + εStrip (lOf t)) ∧ |s 1| ≤ εStrip (lOf t)} :=
            ⟨by simp; constructor <;> linarith [hεStrip_pos (lOf t)], by simp; linarith [hεStrip_pos (lOf t)]⟩
          exact Set.disjoint_left.mp (hΦStrip_pw (lOf t) hne_r.symm)
            ⟨WithLp.toLp 2 ![u, 0], ⟨by simp; constructor <;> linarith [hu.1, hu.2, hεStrip_pos (lOf t)],
              by simp; linarith [hεStrip_pos (lOf t)]⟩, rfl⟩
            ⟨WithLp.toLp 2 ![1, 0], h1in, (hΦStrip_end (lOf t) r').2.trans (hx_z.symm.trans hx)⟩)
    let BN (t : TIdx) := Classical.choice (hBN_ex t)
    -- Step 9: Fix puncture sizes `δ k j` and build `B` with injectivity on ALL of `swarmS1KeptDom`!
    let δ (k : Qv.Q.S.κ) : (swarmS1Choice Qv k).Sizes :=
      ⟨fun j => if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.r
                else min ((swarmS1Choice Qv k).radiusMax j / 2) (δ_local_cap k j),
       fun j => by
         dsimp only
         split_ifs with h
         · exact ⟨(BN ⟨⟨k, j⟩, h⟩).G.hr_pos,
             (BN ⟨⟨k, j⟩, h⟩).hr_le_half_rad.trans (by linarith [(swarmS1Choice Qv k).radiusMax_pos j])⟩
         · exact ⟨lt_min (half_pos ((swarmS1Choice Qv k).radiusMax_pos j)) (hδ_local k j),
             (min_le_left _ _).trans (by linarith [(swarmS1Choice Qv k).radiusMax_pos j])⟩⟩
    obtain ⟨B, hBa_ge, hBρ_le, hKept⟩ :=
      swarmS1_separatedBaseFamilies_with_kept Qv plan δ a_band hab_gt_bs hab_lt_half
        hab_foreign hab_pw ρ_min_cap hρ_min_cap
  ))

end SwarmV5
end Poincare4DModern.Core



