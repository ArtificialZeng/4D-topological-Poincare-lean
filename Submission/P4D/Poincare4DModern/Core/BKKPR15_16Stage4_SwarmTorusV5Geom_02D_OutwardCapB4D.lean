import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02C_CapBPushOut4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v5_canon` Geometric Closer — Module 02D: Generic Cap-Diffeo Splicer & Outward B-Cap Repair
(`BKKPR15_16Stage4_SwarmTorusV5Geom_02D_OutwardCapB4D`)

1. **`exists_v5geom_splice_cap_with_diffeo`**: Reusable smooth splicer that applies a global
   `Φ : SmoothDiffeo4D M` to the inner half `{‖p.1‖ ≤ 1/2}` of ANY `C_thin : SmoothCap4D b` while
   keeping `{1/2 ≤ ‖p.1‖ ≤ 1}` verbatim, whenever `C_thin '' {1/2 ≤ ‖p.1‖ ≤ 3/5}` avoids a closed
   set `F_cl` outside which `Φ = id`.
2. **`exists_v5geom_capB_outward_pushOut`**: Complete outward B-cap repair pushing `Qv.capSmooth k B`
   off `(Qv.Q.transverseSurface k).body.thickening` AND off EVERY `SwarmV5.swarmLiftParTorus Qv hLift k`,
   keeping `swarmModelMeridianB` verbatim on `{1/2 ≤ ‖p.1‖}`, and fixing any closed `Z_fix` disjoint
   from `D_thick k ∪ torusPuncture k`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Geom

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Reusable Smooth Cap-Diffeomorphism Splicer -/

omit [SecondCountableTopology M] in
/-- **Reusable Smooth Cap-Diffeo Splicer (`exists_v5geom_splice_cap_with_diffeo`)**:
Given `C_thin : SmoothCap4D b`, `Φ : SmoothDiffeo4D M`, and closed `F_cl ⊆ M` with `Φ = id` outside
`F_cl` such that `C_thin` avoids `F_cl` on `{1/2 ≤ ‖p.1‖ ≤ 3/5}` and `Φ '' (C_thin '' {‖p.1‖ ≤ 1/2})`
avoids `K` and `Set.range b.map`, splices `Φ ∘ C_thin` on `{‖p.1‖ ≤ 1/2}` with verbatim `C_thin` on
`{1/2 ≤ ‖p.1‖ ≤ 1}` into a genuine `SmoothCap4D b`! -/
theorem exists_v5geom_splice_cap_with_diffeo
    {b : FramedDiskBoundary M K} (C_thin : SmoothCap4D b) (Φ : SmoothDiffeo4D M)
    {F_cl : Set M} (hF_cl : IsClosed F_cl) (hΦ_off : ∀ x ∉ F_cl, Φ x = x)
    (hStrip : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ 3 / 5 →
      C_thin.disc.framing p ∉ F_cl)
    (hK_in : Disjoint (Φ '' (C_thin.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})) K)
    (hBdy_in : Disjoint (Φ '' (C_thin.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}))
      (Set.range b.map)) :
    ∃ C_out : SmoothCap4D b,
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → C_out.disc.framing p = C_thin.disc.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 / 2 → C_out.disc.framing p = Φ (C_thin.disc.framing p)) := by
  have hR12 : ∃ R₁ R₂ : ℝ, 1 < R₁ ∧ R₁ < R₂ ∧
      ∀ z : Euc4, 1 / 2 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 3 / 5 → ‖euc4SndCLM z‖ ≤ R₂ →
        C_thin.disc.extMap z ∉ F_cl := by
    let Box : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 3 / 5 ∧ ‖euc4SndCLM z‖ ≤ 2}
    have hBox_cpt : IsCompact Box := by
      have hcl : IsClosed Box :=
        (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
          ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))
      refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), hz.2.1, hz.2.2]
    let S_bad : Set Euc4 := {z : Euc4 | z ∈ Box ∧ C_thin.disc.extMap z ∈ F_cl}
    have hSbad_cpt : IsCompact S_bad :=
      hBox_cpt.of_isClosed_subset
        (hBox_cpt.isClosed.inter (hF_cl.preimage C_thin.disc.contMDiff_extMap.continuous))
        fun _ hz => hz.1
    by_cases hne : S_bad.Nonempty
    · obtain ⟨zm, hzm, hmin⟩ := hSbad_cpt.exists_isMinOn hne euc4SndCLM.continuous.norm.continuousOn
      have hzm_gt1 : 1 < ‖euc4SndCLM zm‖ := by
        refine lt_of_not_ge fun hle1 => ?_
        let p : StandardHandle :=
          (⟨euc4FstCLM zm, mem_closedBall_zero_iff.mpr (by linarith [hzm.1.2.1])⟩,
           ⟨euc4SndCLM zm, mem_closedBall_zero_iff.mpr hle1⟩)
        have hzm_eq : handleToEuc4 p = zm := euc2ProdToEuc4_euc4ToEuc2Prod zm
        have hex : C_thin.disc.extMap zm = C_thin.disc.framing p := by
          rw [← hzm_eq, C_thin.disc.extMap_eq p]
        exact hStrip p hzm.1.1 hzm.1.2.1 (hex ▸ hzm.2)
      let R₁ : ℝ := 1 + (‖euc4SndCLM zm‖ - 1) / 3
      let R₂ : ℝ := 1 + 2 * (‖euc4SndCLM zm‖ - 1) / 3
      refine ⟨R₁, R₂, by dsimp only [R₁]; linarith, by dsimp only [R₁, R₂]; linarith, fun z h1 h2 h3 hF => ?_⟩
      have hzBox : z ∈ Box := ⟨h1, h2, by dsimp only [R₂] at h3; linarith [hzm.1.2.2]⟩
      have hle : ‖euc4SndCLM zm‖ ≤ ‖euc4SndCLM z‖ := hmin ⟨hzBox, hF⟩
      dsimp only [R₂] at h3; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨5 / 4, 3 / 2, by norm_num, by norm_num, fun z h1 h2 h3 hF => ?_⟩
      have : z ∈ S_bad := ⟨⟨h1, h2, by linarith⟩, hF⟩
      rw [hne] at this; exact this
  obtain ⟨R₁, R₂, hR1_gt1, hR1_lt_R2, hNoF⟩ := hR12
  have hR1_pos : 0 < R₁ := by linarith
  have hR2_pos : 0 < R₂ := by linarith
  let clampMap : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, v5geomClamp2D R₁ R₂ (euc4SndCLM z))
  have hclamp_cd : ContDiff ℝ ∞ clampMap :=
    contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk ((contDiff_v5geomClamp2D hR2_pos).comp euc4SndCLM.contDiff))
  have hclamp_eq_id : ∀ z : Euc4, ‖euc4SndCLM z‖ ≤ R₁ → clampMap z = z := fun z hz => by
    dsimp only [clampMap]; rw [v5geomClamp2D_eq_self hR1_pos hR1_lt_R2 hz]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  let F_clamp : Euc4 → M := fun z => C_thin.disc.extMap (clampMap z)
  have hFclamp_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_clamp :=
    C_thin.disc.contMDiff_extMap.comp hclamp_cd.contMDiff
  have hΦ_eq_strip : ∀ z : Euc4, 1 / 2 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 3 / 5 →
      Φ (F_clamp z) = F_clamp z := fun z h1 h2 =>
    hΦ_off (F_clamp z) (hNoF (clampMap z)
      (by simpa [clampMap, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h1)
      (by simpa [clampMap, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h2)
      (by simpa [clampMap, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using
        norm_v5geomClamp2D_le hR1_pos hR1_lt_R2 (euc4SndCLM z)))
  let extOut : Euc4 → M := fun z => if ‖euc4FstCLM z‖ ≤ 5 / 9 then Φ (F_clamp z) else F_clamp z
  have hextOut_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extOut := by
    intro z
    by_cases hz : ‖euc4FstCLM z‖ < 5 / 9
    · exact (Φ.contMDiff_fwd.comp hFclamp_sm z).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hz)
          fun w hw => ite_eq_left_iff.mpr fun h => absurd (le_of_lt hw) h)
    · by_cases hz2 : 5 / 9 < ‖euc4FstCLM z‖
      · exact (hFclamp_sm z).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hz2)
            fun w hw => ite_eq_right_iff.mpr fun h => absurd h (not_le_of_gt hw))
      · have hz_ge : 5 / 9 ≤ ‖euc4FstCLM z‖ := not_lt.mp hz
        have hz_le : ‖euc4FstCLM z‖ ≤ 5 / 9 := not_lt.mp hz2
        have hmid : 1 / 2 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 3 / 5 := ⟨by linarith, by linarith⟩
        have hopen : IsOpen {w : Euc4 | 1 / 2 < ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ < 3 / 5} :=
          (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
            (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
        exact (hFclamp_sm z).congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hmid) fun w hw => by
          dsimp only [extOut]; split_ifs
          · exact hΦ_eq_strip w hw.1.le hw.2.le
          · rfl)
  have hfst_h : ∀ p : StandardHandle, euc4FstCLM (handleToEuc4 p) = p.1.1 := fun p => by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsnd_h : ∀ p : StandardHandle, euc4SndCLM (handleToEuc4 p) = p.2.1 := fun p => by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hcl_h : ∀ p : StandardHandle, clampMap (handleToEuc4 p) = handleToEuc4 p := fun p =>
    hclamp_eq_id _ (by rw [hsnd_h p]; linarith [mem_closedBall_zero_iff.mp p.2.2])
  have hext_le : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 5 / 9 →
      extOut (handleToEuc4 p) = Φ (C_thin.disc.framing p) := fun p hp => by
    dsimp only [extOut, F_clamp]; split_ifs with h
    · rw [hcl_h p, C_thin.disc.extMap_eq p]
    · exact absurd (by rw [hfst_h p]; exact hp) h
  have hext_ge : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      extOut (handleToEuc4 p) = C_thin.disc.framing p := fun p hp => by
    have hFc : F_clamp (handleToEuc4 p) = C_thin.disc.framing p := by
      dsimp only [F_clamp]; rw [hcl_h p, C_thin.disc.extMap_eq p]
    dsimp only [extOut]; split_ifs with hle
    · have hle' : ‖(p.1 : Euc 2)‖ ≤ 5 / 9 := by rwa [hfst_h p] at hle
      rw [hΦ_eq_strip (handleToEuc4 p) (by rw [hfst_h p]; exact hp) (by rw [hfst_h p]; linarith), hFc]
    · exact hFc
  have hcont_h : Continuous handleToEuc4 :=
    contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  refine ⟨
    { disc :=
        { framing :=
            { toFun := fun p => extOut (handleToEuc4 p)
              continuous_toFun := hextOut_sm.continuous.comp hcont_h }
          agrees_boundary := fun p => by
            have hp1 : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by
              have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2; linarith
            exact (hext_ge p.1 hp1).trans (C_thin.disc.agrees_boundary p)
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
            · change extOut (handleToEuc4 p) ∈ K at hK
              rw [hext_le p (by linarith)] at hK
              exact Set.disjoint_left.mp hK_in ⟨C_thin.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩ hK
            · push Not at hp
              change extOut (handleToEuc4 p) ∈ K at hK
              rw [hext_ge p hp.le] at hK
              exact Set.disjoint_left.mp C_thin.disc.disjoint_K ⟨p, rfl⟩ hK
          locally_injective := fun p => by
            obtain ⟨U, hU_nhds, hU_inj⟩ := C_thin.disc.locally_injective p
            by_cases hp : ‖(p.1 : Euc 2)‖ < 5 / 9
            · refine ⟨U ∩ {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 5 / 9},
                Filter.inter_mem hU_nhds
                  ((isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const).mem_nhds hp),
                fun q₁ hq₁ q₂ hq₂ hEq => hU_inj hq₁.1 hq₂.1 (Φ.injective ?_)⟩
              have h1 := hext_le q₁ hq₁.2.le; have h2 := hext_le q₂ hq₂.2.le
              simpa [h1, h2] using hEq
            · have hp_gt : (1 / 2 : ℝ) < ‖(p.1 : Euc 2)‖ := by linarith
              refine ⟨U ∩ {q : StandardHandle | (1 / 2 : ℝ) < ‖(q.1 : Euc 2)‖},
                Filter.inter_mem hU_nhds
                  ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst).norm).mem_nhds hp_gt),
                fun q₁ hq₁ q₂ hq₂ hEq => hU_inj hq₁.1 hq₂.1 ?_⟩
              have h1 := hext_ge q₁ hq₁.2.le; have h2 := hext_ge q₂ hq₂.2.le
              simpa [h1, h2] using hEq
          extMap := extOut
          contMDiff_extMap := hextOut_sm
          extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => by
        have hV2_open : IsOpen {w : Euc4 | ‖euc4SndCLM w‖ < R₁} := isOpen_lt euc4SndCLM.continuous.norm continuous_const
        have hp_V2 : handleToEuc4 p ∈ {w : Euc4 | ‖euc4SndCLM w‖ < R₁} := by
          change ‖euc4SndCLM (handleToEuc4 p)‖ < R₁; rw [hsnd_h p]; linarith [mem_closedBall_zero_iff.mp p.2.2]
        by_cases hp : ‖(p.1 : Euc 2)‖ < 5 / 9
        · have hev : extOut =ᶠ[𝓝 (handleToEuc4 p)] fun w => Φ (C_thin.disc.extMap w) :=
            Filter.eventually_of_mem
              (((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter hV2_open).mem_nhds
                ⟨by change ‖euc4FstCLM (handleToEuc4 p)‖ < 5 / 9; rw [hfst_h p]; exact hp, hp_V2⟩)
              fun w hw => by
                dsimp only [extOut, F_clamp]; split_ifs with h
                · rw [hclamp_eq_id w hw.2.le]
                · exact absurd hw.1.le h
          have hch : (chartAt Euc4 (extOut (handleToEuc4 p)) ∘ extOut) =ᶠ[𝓝 (handleToEuc4 p)]
              (chartAt Euc4 (Φ (C_thin.disc.extMap (handleToEuc4 p))) ∘ fun w => Φ (C_thin.disc.extMap w)) := by
            rw [hev.self_of_nhds]; exact hev.mono fun w hw => congrArg (chartAt Euc4 _) hw
          rw [hch.fderiv_eq]
          exact Φ.bijective_fderiv_comp (C_thin.disc.contMDiff_extMap _) (C_thin.bij_fderiv p)
        · have hp_gt : (1 / 2 : ℝ) < ‖(p.1 : Euc 2)‖ := by linarith
          have hev : extOut =ᶠ[𝓝 (handleToEuc4 p)] C_thin.disc.extMap :=
            Filter.eventually_of_mem
              (((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter hV2_open).mem_nhds
                ⟨by change 1 / 2 < ‖euc4FstCLM (handleToEuc4 p)‖; rw [hfst_h p]; exact hp_gt, hp_V2⟩)
              fun w hw => by
                dsimp only [extOut]; split_ifs with hle
                · rw [hΦ_eq_strip w hw.1.le (by linarith)]; dsimp only [F_clamp]; rw [hclamp_eq_id w hw.2.le]
                · dsimp only [F_clamp]; rw [hclamp_eq_id w hw.2.le]
          have hch : (chartAt Euc4 (extOut (handleToEuc4 p)) ∘ extOut) =ᶠ[𝓝 (handleToEuc4 p)]
              (chartAt Euc4 (C_thin.disc.extMap (handleToEuc4 p)) ∘ C_thin.disc.extMap) := by
            rw [hev.self_of_nhds]; exact hev.mono fun w hw => congrArg (chartAt Euc4 _) hw
          rw [hch.fderiv_eq]
          exact C_thin.bij_fderiv p
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hb
        by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
        · change extOut (handleToEuc4 p) ∈ Set.range b.map at hb
          rw [hext_le p (by linarith)] at hb
          exact Set.disjoint_left.mp hBdy_in ⟨C_thin.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩ hb
        · push Not at hp
          change extOut (handleToEuc4 p) ∈ Set.range b.map at hb
          rw [hext_ge p hp.le] at hb
          exact Set.disjoint_left.mp C_thin.open_disj_bdy ⟨p, hpOpen, rfl⟩ hb },
    hext_ge, fun p hp => hext_le p (by linarith)⟩

/-! ## Section 2: Outward B-Cap Repair -/

/-- Helper: `swarmModelMeridianB.framing p ∈ Metric.ball 0 4` for all `p : StandardHandle`. -/
lemma swarmModelMeridianB_subset_ball4 (p : StandardHandle) :
    swarmModelMeridianB.framing p ∈ Metric.ball (0 : Euc4) 4 := by
  obtain ⟨h1, h2⟩ := swarmModelMeridianB_norms p
  have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
  have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hR1 : ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ ≤ 2 := by rw [h1]; linarith
  have hR2 : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ ≤ 2 := by rw [h2]; nlinarith [norm_nonneg (p.1 : Euc 2)]
  rw [mem_ball_zero_iff]
  have hsq : ‖swarmModelMeridianB.framing p‖ ^ 2 =
      ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ ^ 2 + ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (swarmModelMeridianB.framing p),
    norm_nonneg (euc4FstCLM (swarmModelMeridianB.framing p)),
    norm_nonneg (euc4SndCLM (swarmModelMeridianB.framing p))]

/-- Canonical B-cap index of the genus-1 transverse surface at `k`. -/
abbrev v5geomCapBIdx
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    PreparedCapIndex (Qv.Q.transverseSurface k) :=
  Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)

/-- Step 1 of outward B-cap repair: thin `Qv.capSmooth k (v5geomCapBIdx Qv k)` off `(Qv.Q.clifford k).torus`
keeping `{1/2 ≤ ‖p.1‖}` and the 2D core verbatim! -/
lemma exists_v5geom_capB_thin_off_torus
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    ∃ C_thin : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5geomCapBIdx Qv k)),
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        C_thin.disc.framing p = (Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.framing p) ∧
      Disjoint (Set.range C_thin.disc.framing) (Qv.Q.clifford k).torus ∧
      Set.range C_thin.disc.framing ⊆ Set.range (Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.framing ∧
      (∀ u : ClosedD2, C_thin.disc.core u = (Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.core u) := by
  let jB := v5geomCapBIdx Qv k
  let C_B := Qv.capSmooth k jB
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hInj4 := C.scaledEmbed_injOn hR4.le
  have hCB_collar_tor : Disjoint (C_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (Qv.Q.clifford k).torus := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hT
    rw [Qv.Q.clifford_torus k] at hT; rcases hT with ⟨w, hwCT, hwEq⟩
    have hfr : C_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) :=
      (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) p).trans (Qv.capB_matches_model_collar k p hp)
    rw [hfr] at hwEq
    have hEq := hInj4 (Metric.ball_subset_closedBall (swarmModelMeridianB_subset_ball4 p))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v5geom_cliffordTorus_subset_ball2 hwCT))) hwEq.symm
    have hge := swarmModelMeridianB_cliffRhoSq_ge p
    rw [hEq, v5geom_cliffordTorus_rho0 hwCT] at hge; norm_num at hge
  have hCB_core_tor : Disjoint (Set.range C_B.disc.core) (Qv.Q.clifford k).torus := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hT
    by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · exact Set.disjoint_left.mp hCB_collar_tor ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hT
    · push Not at hu
      have hcore_eq : C_B.disc.core u =
          ((Qv.Q.transverseSurface k).capB ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)).core u :=
        congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hnot_body : C_B.disc.core u ∉ (Qv.Q.transverseSurface k).body.coreSurface := by
        rw [hcore_eq]
        exact Set.disjoint_left.mp ((Qv.Q.transverseSurface k).capB_int_disjoint_core _)
          ⟨u, show ‖(u : Euc 2)‖ < 1 by linarith, rfl⟩
      rw [Qv.Q.body_eq k] at hnot_body
      have hpunc_mem : C_B.disc.core u ∈ (Qv.Q.torusPuncture k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} := by
        by_contra hnot; exact hnot_body ⟨hT, hnot⟩
      rcases hpunc_mem with ⟨x, _, hxEq⟩
      exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k jB)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) _).symm⟩
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxEq⟩
  obtain ⟨C_thin, h1, h2, h3, h4, _⟩ :=
    C_B.exists_thinHalfCollar_avoids_closed_v5 (v5geom_isClosed_clifford_torus Qv k) hCB_collar_tor hCB_core_tor
  exact ⟨C_thin, h1, h2, h3, h4⟩

/-- Bundled output of the outward B-cap push-out repair at index `k`, avoiding a closed set `Z_fix`. -/
structure V5GeomOutwardCapBData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) (Z_fix : Set M) where
  delta : ℝ
  diffeo : SmoothDiffeo4D M
  capThin : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5geomCapBIdx Qv k))
  capOut : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5geomCapBIdx Qv k))
  delta_pos : 0 < delta
  delta_le : delta ≤ 1 / 16
  nhd_disj : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
    {z : Euc4 | cliffRhoSq z < (cliffR0 + delta) ^ 2}) (Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F')
  diffeo_supp : ∀ x ∉ (Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | cliffRhoSq z < (cliffR0 + delta) ^ 2}, diffeo x = x
  diffeo_fix_Z : ∀ x ∈ Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F', diffeo x = x
  diffeo_fix_torus : ∀ x ∈ (Qv.Q.clifford k).torus, diffeo x = x
  diffeo_fix_punc : ∀ x ∈ Set.range (Qv.Q.torusPuncture k).framing, diffeo x = x
  diffeo_fix_whitney : ∀ x ∈ Set.range (Qv.Q.S.whitney k).core, diffeo x = x
  thin_sub : Set.range capThin.disc.framing ⊆ Set.range (Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.framing
  thin_core : ∀ u : ClosedD2, capThin.disc.core u = (Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.core u
  out_agrees_half : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    capOut.disc.framing p = (Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.framing p
  out_eq_inner : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 / 2 →
    capOut.disc.framing p = diffeo (capThin.disc.framing p)
  out_open_disj_body : Disjoint (capOut.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (Qv.Q.transverseSurface k).body.thickening
  out_open_disj_par : ∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
    Disjoint (capOut.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)

/-- **Outward B-Cap Push-Out (`exists_v5geom_capB_outward_pushOut`)**:
Given any closed `Z_fix ⊆ M` disjoint from `D_thick k ∪ Set.range (Qv.Q.torusPuncture k).framing`,
inhabits `V5GeomOutwardCapBData Qv hLift k Z_fix`! -/
theorem exists_v5geom_capB_outward_pushOut
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_fix : Set M} (hZ_cl : IsClosed Z_fix)
    (hZ_disj : Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪
      Set.range (Qv.Q.torusPuncture k).framing) Z_fix) :
    Nonempty (V5GeomOutwardCapBData Qv hLift k Z_fix) := by
  let jB := v5geomCapBIdx Qv k
  let C_B := Qv.capSmooth k jB
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hInj4 := C.scaledEmbed_injOn hR4.le
  have hthin_ex := exists_v5geom_capB_thin_off_torus Qv k
  rcases hthin_ex with ⟨C_thin, hthin_half, hthin_tor, hthin_sub, hthin_core⟩
  have hδ_ex := exists_delta_clifford_nhd_disj_closed Qv hLift k
    (hZ_cl.union (v5geom_isClosed_stage3WhitneyObstacle Qv.Q.S))
    (Disjoint.union_right hZ_disj (Disjoint.union_left (Qv.Q.transverseSurface k).body.disjoint_K
      (Qv.Q.torusPuncture k).disjoint_K))
  rcases hδ_ex with ⟨δ, hδ0, hδ16, hδ_disj⟩
  let X_in : Set M := C_thin.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2}
  have hXin_cpt : IsCompact X_in := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
      C_thin.disc.framing.continuous
  have hCB_sub_rng : Set.range C_B.disc.framing = Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) := by
    rw [Qv.capSmooth_eq k jB]
  have hXin_sub_CB : X_in ⊆ Set.range C_B.disc.framing := (Set.image_subset_range _ _).trans hthin_sub
  have hΦ_ex := exists_v5geom_clifford_radial_pushOut_manifold Qv hLift k hXin_cpt
    (hthin_tor.mono_left (Set.image_subset_range _ _))
    ((Qv.cap_puncture_clear k k jB).mono_left (hXin_sub_CB.trans hCB_sub_rng.subset))
    ((Qv.Q.final_cap_whitney_clear k jB).mono (hXin_sub_CB.trans hCB_sub_rng.subset)
      (Set.subset_iUnion (fun l => Set.range (Qv.Q.S.whitney l).core) k))
    hδ0 hδ16
  rcases hΦ_ex with ⟨Φ, hΦ_supp, hΦ_tor, hΦ_punc, hΦ_whit, _, hΦ_body, hΦ_par⟩
  let F_cl : Set M := C.scaledEmbed '' {w : Euc4 | cliffRhoSq w ≤ (cliffR0 + δ) ^ 2}
  have hFcl_sub2 : {w : Euc4 | cliffRhoSq w ≤ (cliffR0 + δ) ^ 2} ⊆ Metric.ball (0 : Euc4) 2 := fun w hw =>
    (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16]) hw).2.2.2.2
  have hFcl_cl : IsClosed F_cl :=
    (((isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      (isClosed_le continuous_cliffRhoSq continuous_const)
      fun w hw => Metric.ball_subset_closedBall (hFcl_sub2 hw)).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
          fun w hw => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hFcl_sub2 hw))).isClosed
  have hΦ_fix_ZO : ∀ x ∈ Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F', Φ x = x := fun x hx =>
    hΦ_supp x fun hmem => Set.disjoint_left.mp hδ_disj hmem hx
  have hK_in : Disjoint (Φ '' X_in) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨p, _, rfl⟩, rfl⟩ hK
    have hfix : Φ (C_thin.disc.framing p) = C_thin.disc.framing p :=
      Φ.injective (hΦ_fix_ZO _ (Or.inr hK))
    rw [hfix] at hK; exact Set.disjoint_left.mp C_thin.disc.disjoint_K ⟨p, rfl⟩ hK
  have hStrip : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ 3 / 5 →
      C_thin.disc.framing p ∉ F_cl := by
    intro p h1 h2 ⟨w, hw_rho, hwEq⟩
    have hfr : C_thin.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) :=
      (hthin_half p h1).trans ((congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) p).trans
        (Qv.capB_matches_model_collar k p h1))
    rw [hfr] at hwEq
    have hEq := hInj4 (Metric.ball_subset_closedBall (swarmModelMeridianB_subset_ball4 p))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hFcl_sub2 hw_rho)))
      hwEq.symm
    have hgt := swarmModelMeridianB_cliffRhoSq_inner_gt (p := p) h2
    have hle_w : cliffRhoSq w ≤ (cliffR0 + δ) ^ 2 := hw_rho
    have hlt_10 : (cliffR0 + δ) ^ 2 < 1 / 10 := by nlinarith [cliffR0_pos, cliffR0_lt_16]
    rw [hEq] at hgt; linarith
  have hbB_sub : Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) jB).map ⊆
      (Qv.Q.transverseSurface k).body.thickening :=
    (Qv.Q.transverseSurface k).body.basisB_subset ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hCout_ex := exists_v5geom_splice_cap_with_diffeo C_thin Φ hFcl_cl
    (fun x hx => hΦ_supp x fun ⟨w, hw, hwEq⟩ => hx ⟨w, show cliffRhoSq w ≤ (cliffR0 + δ) ^ 2 from le_of_lt hw, hwEq⟩)
    hStrip hK_in (hΦ_body.mono_right hbB_sub)
  rcases hCout_ex with ⟨C_out, hout_ge, hout_le⟩
  have hout_CB : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → C_out.disc.framing p = C_B.disc.framing p :=
    fun p hp => (hout_ge p hp).trans (hthin_half p hp)
  have hOut_open_body : Disjoint (C_out.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hD
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hout_le p hp] at hD
      exact Set.disjoint_left.mp hΦ_body ⟨C_thin.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩ hD
    · push Not at hp
      rw [hout_CB p hp.le, hLift.body_thickening_eq k] at hD; rcases hD with ⟨w, hwD, hwEq⟩
      have hfr : C_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) :=
        (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) p).trans (Qv.capB_matches_model_collar k p hp.le)
      rw [hfr] at hwEq
      have hEq := hInj4 (Metric.ball_subset_closedBall (swarmModelMeridianB_subset_ball4 p))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelStage_thickening_subset_ball2 hwD))) hwEq.symm
      have hgt := swarmModelMeridianB_cliffRhoSq_gt hpOpen
      have hle := swarmModelStage_thickening_cliffRhoSq_le hwD
      rw [hEq] at hgt; linarith
  have hOut_open_par : ∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) := by
    intro sgn α ρ hα hρ0 hρ; rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hP
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [hout_le p hp] at hP
      exact Set.disjoint_left.mp (hΦ_par sgn hα hρ0 hρ) ⟨C_thin.disc.framing p, ⟨p, hp, rfl⟩, rfl⟩ hP
    · push Not at hp
      rcases (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).subset_body_union_puncture hP with hB | hPu
      · exact Set.disjoint_left.mp hOut_open_body ⟨p, hpOpen, rfl⟩ hB
      · rw [hout_CB p hp.le] at hPu
        exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k jB)
          ⟨p, (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) p).symm⟩ hPu
  exact ⟨{
    delta := δ
    diffeo := Φ
    capThin := C_thin
    capOut := C_out
    delta_pos := hδ0
    delta_le := hδ16
    nhd_disj := hδ_disj
    diffeo_supp := hΦ_supp
    diffeo_fix_Z := hΦ_fix_ZO
    diffeo_fix_torus := hΦ_tor
    diffeo_fix_punc := hΦ_punc
    diffeo_fix_whitney := hΦ_whit
    thin_sub := hthin_sub
    thin_core := hthin_core
    out_agrees_half := hout_CB
    out_eq_inner := hout_le
    out_open_disj_body := hOut_open_body
    out_open_disj_par := hOut_open_par
  }⟩

end SwarmV5Geom

end Poincare4DModern.Core
