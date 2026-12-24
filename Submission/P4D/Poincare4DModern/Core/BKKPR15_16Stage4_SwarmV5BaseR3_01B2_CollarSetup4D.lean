import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_01B1_CollarHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Base R3 — Module 01B2: Collar/Corner Setup Parameterized by Any Clean Cross Family

Constructs a `SwarmW12CollarCornerSetup A` preserving an arbitrary input
`C : SwarmW04H2CleanCrossFamily A` (`setup.C = C`). Applying this to the double-fine
clean cross family from `SwarmV5BaseR3_01A_FineCleanCross4D` feeds directly into
`SwarmV5BaseR3_01_FineStage3QNF4D` without rebuilding `A`.

## Main Declaration
- `swarmV5BaseR3_exists_collarCornerSetup_of_clean`

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section BaseR3CollarSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Parameterized unconditional existence of `SwarmW12CollarCornerSetup A` atop any `C`**. -/
theorem swarmV5BaseR3_exists_collarCornerSetup_of_clean
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (C : SwarmW04H2CleanCrossFamily A) :
    ∃ setup : SwarmW12CollarCornerSetup A, setup.C = C := by
  classical
  have : CompactSpace StandardHandle := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    infer_instance
  let F := C.F
  -- Step 1: Pre-Clifford `fam_big` and core `G'–G'` filling data `Gfill` in `M \ O_big`
  let fb := swarmW10_build_close2Family_of_wholeFamily F
    (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  let fam_big := fb.1
  obtain ⟨hD_big, _, _, hρ_big, hΦ_big, hW_big, _, _⟩ := fb.2
  obtain ⟨Gfill⟩ := swarmW10_exists_coreG'FillingData A fam_big
  obtain ⟨D_ne_fine, D_self_fine, Z_fine, hD_ne_f_bdy, hD_self_f_bdy, hD_ne_f_sm, hD_self_f_sm,
    hZf_cl, hZf_av, hD_ne_f_sub, hD_self_f_sub⟩ :=
    swarmV5BaseR3_exists_fine_core_fillings A fam_big Gfill
  -- Step 2: Collar nesting radii `r_sub k` into `fam_big`
  have hr_sub_ex : ∀ k : F.D.κ, ∃ r_sub : ℝ, 0 < r_sub ∧
      Metric.thickening r_sub parabLensBdry4D ⊆
        close2CollarEmbed (fam_big.item (hD_big.symm ▸ k)).r_e '' boostAnnulusBox := fun k =>
    swarmW10_exists_thickening_subset_bigCollarHalf
      (fam_big.item (hD_big.symm ▸ k)).hr_e_pos (fam_big.item (hD_big.symm ▸ k)).hr_e_le
  choose r_sub hr_sub_pos hr_sub_incl using hr_sub_ex
  -- Step 3: Pullback & foreign-lens margins on `C`
  obtain ⟨ρ_inj, δ_own, δ_for, hρi0, hρit, hρij, hδo0, hδol, hδf0, hδfl, hpb, hfd⟩ :=
    swarmV5BaseR3_exists_margins C
  -- Step 4: Per-pair base `Close2CollarCornerItem`
  have hitem0_ex : ∀ k : F.D.κ,
      Nonempty (Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k)) := fun k => by
    let r₀ : ℝ := min (F.ρ_cl k / 4) (1 / 4)
    have hr₀0 : 0 < r₀ := lt_min (by linarith [F.ρ_cl_pos k]) (by norm_num)
    have hr₀4 : r₀ ≤ 1 / 4 := min_le_right _ _
    have hOpen_cl : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      (boostParabOpen_subset_thickening hr₀0 hr₀4 (by norm_num) le_rfl).trans
        (Metric.thickening_mono (by have := min_le_left (F.ρ_cl k / 4) (1 / 4 : ℝ); linarith) _)
    exact exists_close2CollarCornerItem F.D k (F.orient k) (F.W k)
      (F.N_small k) (F.N_avoid k) (F.ρ_c_pos k) (F.ρ_c_lt k)
      (F.Φ_smooth k) (F.Φ_inj k) (F.Φ_bij k) (F.Φ_sub k) (F.Φ_F k) (F.Φ_G k)
      hr₀0 hr₀4 (hOpen_cl.trans (Metric.thickening_mono (F.ρ_cl_le k) _))
      (fun x hx => F.clean_sheets k x (hOpen_cl hx))
  let item0 : ∀ k, Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k) :=
    fun k => Classical.choice (hitem0_ex k)
  -- Step 5: Corner-chart scale `ε_Z k` avoiding closed `Gfill.Z_core ∪ Z_fine`
  have hεZ_ex : ∀ k : F.D.κ, ∃ εZ : ℝ, 0 < εZ ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ min εZ (1 / 64) →
        ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
          F.Φ_col k (close2CornerEmbedUnit true (ε • z)) ∉ Gfill.Z_core ∪ Z_fine := by
    intro k
    let p0 : Euc4 := mkEuc4 0 1 0 0
    have hp0_b : p0 ∈ parabLensBdry4D := ⟨rfl, rfl, by simp [p0, mkEuc4], Or.inl (by simp [p0, mkEuc4])⟩
    have hp0_notZ : F.Φ_col k p0 ∉ Gfill.Z_core ∪ Z_fine := by
      have hmem : F.Φ_col k p0 ∈ Gfill.O_big := by
        rw [Gfill.O_big_def]
        dsimp only [p0]
        rw [show (1 : ℝ) = if true then 1 else -1 from rfl, swarmV5BaseR3_corner_pt_eq F k true]
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, _, rfl⟩))
      rintro (hz | hz)
      · exact Set.disjoint_left.mp Gfill.Z_core_avoid_O_big hz hmem
      · exact Set.disjoint_left.mp hZf_av hz hmem
    have hV_open : IsOpen (Metric.thickening (F.ρ_c k) parabLensBdry4D ∩
        F.Φ_col k ⁻¹' (Gfill.Z_core ∪ Z_fine)ᶜ) :=
      (F.Φ_smooth k).continuousOn.isOpen_inter_preimage
        Metric.isOpen_thickening (Gfill.Z_core_closed.union hZf_cl).isOpen_compl
    have hp0_V : p0 ∈ Metric.thickening (F.ρ_c k) parabLensBdry4D ∩
        F.Φ_col k ⁻¹' (Gfill.Z_core ∪ Z_fine)ᶜ :=
      ⟨Metric.self_subset_thickening (F.ρ_c_pos k) parabLensBdry4D hp0_b, hp0_notZ⟩
    have hcont : ContinuousAt (close2CornerEmbedUnit true) 0 :=
      (contDiffOn_close2CornerEmbedUnit true).continuousOn.continuousAt
        (isOpen_close2CornerUnitDom.mem_nhds
          (ball_half_subset_close2CornerUnitDom (mem_ball_self (by norm_num))))
    have hnhds : close2CornerEmbedUnit true ⁻¹'
        (Metric.thickening (F.ρ_c k) parabLensBdry4D ∩
          F.Φ_col k ⁻¹' (Gfill.Z_core ∪ Z_fine)ᶜ) ∈ 𝓝 (0 : Euc4) :=
      hcont.preimage_mem_nhds (by rw [close2CornerEmbedUnit_zero]; exact hV_open.mem_nhds hp0_V)
    obtain ⟨ρZ, hρZ_pos, hρZ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ρZ / 5, by positivity, fun ε hε0 hεle z hz4 => ?_⟩
    have hεz_mem : ε • z ∈ Metric.ball (0 : Euc4) ρZ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have hz' := mem_closedBall_zero_iff.mp hz4
      have hε1 : ε ≤ ρZ / 5 := hεle.trans (min_le_left _ _)
      nlinarith [norm_nonneg z]
    exact (hρZ_sub hεz_mem).2
  choose εZ hεZ_pos hεZ_spec using hεZ_ex
  -- Step 6: Shrunk corner charts `itemC k`
  let ε_max (k : F.D.κ) : ℝ :=
    min (ρ_inj k / 16) (min (εZ k) (min (C.r_top k / 16) (min (δ_own k / 16) (min (δ_for k / 16)
      (min (F.ρ_cl k / 16) (min (F.c k / 16) (min (F.ρ_c k / 16)
        (min (F.D.stripMargin k false / 8) (F.D.stripMargin k true / 8)))))))))
  have hε_max_pos : ∀ k, 0 < ε_max k := fun k =>
    lt_min (by linarith [hρi0 k]) (lt_min (hεZ_pos k) (lt_min (by linarith [C.hrtop_pos k])
      (lt_min (by linarith [hδo0 k]) (lt_min (by linarith [hδf0 k])
        (lt_min (by linarith [F.ρ_cl_pos k]) (lt_min (by linarith [F.c_pos k])
          (lt_min (by linarith [F.ρ_c_pos k])
            (lt_min (by linarith [F.D.stripMargin_pos k false])
              (by linarith [F.D.stripMargin_pos k true])))))))))
  have hitemC_ex : ∀ k, ∃ ic : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k),
      ic.ε_c ≤ ε_max k := fun k => by
    obtain ⟨ic, hε, _⟩ := swarmW10_shrink_close2CollarCornerItem F k (item0 k)
      (hε_max_pos k) zero_lt_one
    exact ⟨ic, hε.trans (min_le_right _ _)⟩
  choose itemC hitemC_le using hitemC_ex
  -- Step 7: Strip-ellipse widths `δ_s k side` avoiding `Gfill.x₀` and meridian A/B hits
  have hδs_ex : ∀ (k : F.D.κ) (side : Bool), ∃ d : ℝ,
      0 < d ∧ d < F.D.stripMargin k side / 2 ∧
      (side = false → d < (itemC k).ε_c * swarmMeridianNormalA 1) ∧
      (side = true → d < (itemC k).ε_c * swarmMeridianNormalB 1) ∧
      (Gfill.x₀ (pairArcIndex A F.D.pair (k, side))).1 ∉
        ((Homeomorph.addRight (mkEuc2 0 (F.D.stripY k side))).trans (F.D.stripMap k side)) ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + d ∧ |w 1| ≤ d} := by
    intro k side
    let Ψ : Euc 2 ≃ₜ Euc 2 :=
      (Homeomorph.addRight (mkEuc2 0 (F.D.stripY k side))).trans (F.D.stripMap k side)
    let i := pairArcIndex A F.D.pair (k, side)
    have hx₀_off : ¬(|(Ψ.symm (Gfill.x₀ i).1) 0| ≤ 1 / 4 ∧ (Ψ.symm (Gfill.x₀ i).1) 1 = 0) := by
      rintro ⟨hw0, hw1⟩
      let w := Ψ.symm (Gfill.x₀ i).1
      have hΨw : Ψ w = (Gfill.x₀ i).1 := Ψ.apply_symm_apply _
      have hΨ_app : Ψ w = F.D.stripMap k side (mkEuc2 (w 0) (F.D.stripY k side + w 1)) := by
        change F.D.stripMap k side (w + mkEuc2 0 (F.D.stripY k side)) = _
        congr 1; ext j; fin_cases j <;> simp [mkEuc2, add_comm]
      have hmem_Nk : (A.F i).core (Gfill.x₀ i) ∈ F.N k := by
        cases side
        · have hG := F.Φ_G k 0 (4 * w 0) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [F.ρ_c_pos k])
            (by rw [abs_zero]; positivity [F.ρ_c_pos k])
          have hpar_b : parabSheetG (WithLp.toLp 2 ![0, 4 * w 0]) ∈ parabLensBdry4D := by
            refine ⟨by simp [parabSheetG], by simp [parabSheetG], ?_, Or.inr (by simp [parabSheetG])⟩
            change |4 * w 0| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
          have heq_base : F.D.secondStripBase k (WithLp.toLp 2 ![0, 4 * w 0]) = (Gfill.x₀ i).1 := by
            rw [← hΨw, hΨ_app, hw1, add_zero]
            exact congrArg (F.D.stripMap k false) (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2])
          have hcore_eq : F.Φ_col k (parabSheetG (WithLp.toLp 2 ![0, 4 * w 0])) =
              (A.F i).core (Gfill.x₀ i) := by
            rw [hG]
            have hz : (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0, 0, 0] : Euc4) =
                euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 4 * w 0], 0) := by
              ext j; fin_cases j <;> rfl
            unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
            rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [show (F.D.pair k).secondDisc = i from rfl, heq_base]
            exact (A.F i).extMap_eq (Gfill.x₀ i, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← hcore_eq]
          exact interior_subset (F.Φ_sub k ⟨_, Metric.self_subset_thickening (F.ρ_c_pos k) _ hpar_b, rfl⟩)
        · have hF := F.Φ_F k (4 * w 0) 0 (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [F.ρ_c_pos k])
            (by rw [abs_zero]; positivity [F.ρ_c_pos k])
          have hpar_b : parabSheetF (WithLp.toLp 2 ![4 * w 0, 0]) ∈ parabLensBdry4D := by
            refine ⟨by simp [parabSheetF], by simp [parabSheetF], ?_, Or.inl (by simp [parabSheetF])⟩
            change |4 * w 0| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
          have hfl : flipEuc2 (F.orient k) (WithLp.toLp 2 ![4 * w 0, (0 : ℝ)]) =
              WithLp.toLp 2 ![4 * w 0, (0 : ℝ)] := by
            cases F.orient k <;> (ext j; fin_cases j <;> simp [flipEuc2])
          have heq_base : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![4 * w 0, 0])) =
              (Gfill.x₀ i).1 := by
            rw [hfl, ← hΨw, hΨ_app, hw1, add_zero]
            exact congrArg (F.D.stripMap k true) (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2])
          have hcore_eq : F.Φ_col k (parabSheetF (WithLp.toLp 2 ![4 * w 0, 0])) =
              (A.F i).core (Gfill.x₀ i) := by
            rw [hF]
            have hz : (WithLp.toLp 2 ![4 * w 0, (0 : ℝ), 0, 0] : Euc4) =
                euc2ProdToEuc4 (WithLp.toLp 2 ![4 * w 0, (0 : ℝ)], 0) := by
              ext j; fin_cases j <;> rfl
            unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
              stage3StripBaseLift
            rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [show (F.D.pair k).firstDisc = i from rfl, heq_base]
            exact (A.F i).extMap_eq (Gfill.x₀ i, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← hcore_eq]
          exact interior_subset (F.Φ_sub k ⟨_, Metric.self_subset_thickening (F.ρ_c_pos k) _ hpar_b, rfl⟩)
      exact Set.disjoint_left.mp (F.N_avoid k) hmem_Nk
        (Or.inr (mem_iUnion.mpr ⟨i, Gfill.u₀ i, (Gfill.hit₀ i).symm⟩))
    obtain ⟨d0, hd0_pos, hd0_lt, hd0_av⟩ := swarmW10_exists_strip_delta_avoid_finite
      Ψ (F.D.stripMargin_pos k side) (Set.finite_singleton (Gfill.x₀ i).1)
      (fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact hx₀_off)
    let bound : ℝ := if side then (itemC k).ε_c * swarmMeridianNormalB 1 / 2
      else (itemC k).ε_c * swarmMeridianNormalA 1 / 2
    have hbound_pos : 0 < bound := by
      cases side
      · exact div_pos (mul_pos (itemC k).hε_c_pos swarmV5BaseR3_meridianNormalA_pos.2.2.1) (by norm_num)
      · exact div_pos (mul_pos (itemC k).hε_c_pos swarmV5BaseR3_meridianNormalB_pos.2.2.1) (by norm_num)
    let d := min d0 bound
    refine ⟨d, lt_min hd0_pos hbound_pos, lt_of_le_of_lt (min_le_left _ _) hd0_lt,
      fun hs => lt_of_le_of_lt (min_le_right _ _) (by
        simp only [bound, hs, Bool.false_eq_true, ↓reduceIte]
        linarith [mul_pos (itemC k).hε_c_pos swarmV5BaseR3_meridianNormalA_pos.2.2.1]),
      fun hs => lt_of_le_of_lt (min_le_right _ _) (by
        simp only [bound, hs, ↓reduceIte]
        linarith [mul_pos (itemC k).hε_c_pos swarmV5BaseR3_meridianNormalB_pos.2.2.1]),
      fun hmem => hd0_av _ (mem_singleton _) ?_⟩
    obtain ⟨w, ⟨hw0, hw1⟩, hEq⟩ := hmem
    exact ⟨w, ⟨hw0.trans (by linarith [min_le_left d0 bound]),
      hw1.trans (min_le_left d0 bound)⟩, hEq⟩
  choose δ_s hδs_pos hδs_lt hδs_mA hδs_mB hδs_dual using hδs_ex
  -- Step 8: Model meridian/tubNhd thickening separation `δ_model k` + safe twist radius `ρ_tw_safe k`
  have htw_ex : ∀ k : F.D.κ, ∃ (δ_mod ρt : ℝ),
      0 < δ_mod ∧ 0 < ρt ∧ ρt ≤ ρ_inj k ∧
      Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) ''
          DiffTop.cliffordTubularNhd 1) ∧
      Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) ''
          Set.range swarmModelMeridianA.framing) ∧
      Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) ''
          Set.range swarmModelMeridianB.framing) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening δ_mod parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (δ_own k) parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (δ_for k) parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (F.ρ_cl k) parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρt parabLensBdry4D,
        topTwistDiffeo (-(F.W k).m) (topTwistDiffeo (F.W k).m z) = z) := by
    intro k
    let φ : Euc4 → Euc4 := fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)
    have hφ_cont : ContinuousOn φ (Metric.closedBall (0 : Euc4) 4) :=
      (contDiffOn_close2CornerEmbedUnit true).continuousOn.comp
        (continuous_const_smul (itemC k).ε_c).continuousOn
        (fun z hz => ball_half_subset_close2CornerUnitDom
          (scaled_closedBall4_subset_ball_half (itemC k).hε_c_pos
            (by linarith [(itemC k).hε_c_le]) hz))
    have hA_sub4 : Set.range swarmModelMeridianA.framing ⊆ Metric.closedBall (0 : Euc4) 4 :=
      swarmModelMeridianA_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall)
    have hB_sub4 : Set.range swarmModelMeridianB.framing ⊆ Metric.closedBall (0 : Euc4) 4 :=
      swarmModelMeridianB_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall)
    have hKA_cpt : IsCompact (φ '' Set.range swarmModelMeridianA.framing) :=
      (isCompact_range swarmModelMeridianA.framing.continuous).image_of_continuousOn
        (hφ_cont.mono hA_sub4)
    have hKB_cpt : IsCompact (φ '' Set.range swarmModelMeridianB.framing) :=
      (isCompact_range swarmModelMeridianB.framing.continuous).image_of_continuousOn
        (hφ_cont.mono hB_sub4)
    have hsub_compl : parabLensBdry4D ⊆ (φ '' Set.range swarmModelMeridianA.framing ∪
        φ '' Set.range swarmModelMeridianB.framing)ᶜ := by
      intro q hq hmem
      rcases hmem with ⟨_, ⟨p, rfl⟩, hEq⟩ | ⟨_, ⟨p, rfl⟩, hEq⟩
      · have h0 := congrArg (fun x : Euc4 => x 0) hEq
        change (itemC k).ε_c * (swarmModelMeridianA.framing p) 3 = q 0 at h0
        rw [hq.1] at h0
        linarith [mul_pos (itemC k).hε_c_pos (swarmModelMeridianA_framing_pos p).2]
      · have h3 := congrArg (fun x : Euc4 => x 3) hEq
        change (itemC k).ε_c * (swarmModelMeridianB.framing p) 1 = q 3 at h3
        rw [hq.2.1] at h3
        linarith [mul_pos (itemC k).hε_c_pos (swarmModelMeridianB_framing_pos p).2]
    obtain ⟨δ_mer, hδ_mer0, hδ_mer_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open
      (hKA_cpt.union hKB_cpt).isClosed.isOpen_compl hsub_compl
    let δ_mod : ℝ := min δ_mer ((itemC k).ε_c / 16)
    have hδ_mod0 : 0 < δ_mod := lt_min hδ_mer0 (by linarith [(itemC k).hε_c_pos])
    have hdisj_tub : Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        (φ '' DiffTop.cliffordTubularNhd 1) := by
      have ht := (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (itemC k).hε_c_pos
        (by linarith [(itemC k).hε_c_le]) (r_e := δ_mod)
        (lt_of_le_of_lt (min_le_right _ _) (by linarith [(itemC k).hε_c_pos]))).symm
      exact ht.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact ⟨(itemC k).ε_c • z, ⟨z, hz, rfl⟩, rfl⟩)
    have hdisj_A : Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        (φ '' Set.range swarmModelMeridianA.framing) :=
      Set.disjoint_left.mpr fun x hx hA =>
        hδ_mer_sub (Metric.thickening_mono (min_le_left _ _) _ hx) (Or.inl hA)
    have hdisj_B : Disjoint (Metric.thickening δ_mod parabLensBdry4D)
        (φ '' Set.range swarmModelMeridianB.framing) :=
      Set.disjoint_left.mpr fun x hx hB =>
        hδ_mer_sub (Metric.thickening_mono (min_le_left _ _) _ hx) (Or.inr hB)
    let δs : ℝ := min δ_mod (min (δ_own k) (min (δ_for k) (min (F.ρ_cl k) (1 / 8))))
    have hδs0 : 0 < δs := lt_min hδ_mod0 (lt_min (hδo0 k) (lt_min (hδf0 k)
      (lt_min (F.ρ_cl_pos k) (by norm_num))))
    have hδs4 : δs < 1 / 4 := lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))) (by norm_num)
    obtain ⟨ρ0, hρ0_pos, _, hm, hi, _⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m hδs0 hδs4
    let ρt : ℝ := min ρ0 (ρ_inj k)
    refine ⟨δ_mod, ρt, hδ_mod0, lt_min hρ0_pos (hρi0 k), min_le_right _ _,
      hdisj_tub, hdisj_A, hdisj_B,
      fun z hz => Metric.thickening_mono (min_le_left _ _) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => Metric.thickening_mono
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => Metric.thickening_mono
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))) _
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) _ hz, rfl⟩),
      fun z hz => hi z (Metric.thickening_mono (min_le_left _ _) _ hz)⟩
  choose δ_mod ρ_tw_safe hδ_mod0 hρt0 hρt_inj hdisj_tub hdisj_A hdisj_B
    htw_mod htw_own htw_for htw_cl htw_inv using htw_ex
  -- Step 9: Shrunk outer collars `itemR k`
  let r_sq (k : F.D.κ) (s : Bool) : ℝ :=
    Real.sqrt ((δ_s k s) ^ 3 / (2 * (1 / 4 + δ_s k s)))
  have hr_sq_pos : ∀ k s, 0 < r_sq k s := fun k s =>
    Real.sqrt_pos.mpr (div_pos (pow_pos (hδs_pos k s) 3) (by linarith [hδs_pos k s]))
  let r_max (k : F.D.κ) : ℝ :=
    min ((itemC k).ε_c / 16) (min (r_sub k) (min (C.r_top k) (min (ρ_tw_safe k)
      (min (F.ρ_c k / 8) (min (F.D.stripMargin k false / 4) (min (F.D.stripMargin k true / 4)
        (min (δ_s k false / 2) (min (δ_s k true / 2)
          (min (r_sq k false) (r_sq k true))))))))))
  have hr_max_pos : ∀ k, 0 < r_max k := fun k =>
    lt_min (by linarith [(itemC k).hε_c_pos]) (lt_min (hr_sub_pos k)
      (lt_min (C.hrtop_pos k) (lt_min (hρt0 k) (lt_min (by linarith [F.ρ_c_pos k])
        (lt_min (by linarith [F.D.stripMargin_pos k false])
          (lt_min (by linarith [F.D.stripMargin_pos k true])
            (lt_min (by linarith [hδs_pos k false]) (lt_min (by linarith [hδs_pos k true])
              (lt_min (hr_sq_pos k false) (hr_sq_pos k true))))))))))
  have hitemR_ex : ∀ k, ∃ ir : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k),
      ir.r_e ≤ r_max k := fun k => by
    obtain ⟨ir, _, hr⟩ := swarmW10_shrink_close2CollarCornerItem F k (item0 k)
      zero_lt_one (hr_max_pos k)
    exact ⟨ir, hr.trans (min_le_right _ _)⟩
  choose itemR hitemR_le using hitemR_ex
  have h16ε_ρcl : ∀ k, 16 * (itemC k).ε_c ≤ F.ρ_cl k := fun k => by
    have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))))
    linarith
  have hre_tw : ∀ k, (itemR k).r_e ≤ ρ_tw_safe k := fun k =>
    (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hcol_disj_aux : ∀ (k : F.D.κ) (S_mod : Set Euc4),
      S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
      Disjoint (Metric.thickening (δ_mod k) parabLensBdry4D)
        ((fun z => close2CornerEmbedUnit true ((itemC k).ε_c • z)) '' S_mod) →
      Disjoint ((itemR k).collarExt '' close2CollarDomain)
        ((itemC k).cornerChart.chart.scaledEmbed '' S_mod) := by
    intro k S_mod hS4 hdisj
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hEq⟩
    rw [(itemR k).collarExt_def x, (itemC k).corner_scaledEmbed_eq z (hS4 hz)] at hEq
    have hx_th : close2CollarEmbed (itemR k).r_e x ∈
        Metric.thickening (ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (hre_tw k) _
        (close2CollarEmbed_mem_thickening (itemR k).hr_e_pos (itemR k).hr_e_le hx)
    have hbd := close2CornerEmbedUnit_scaled_bounds true (itemC k).hε_c_pos (itemC k).hε_c_le
      (Metric.closedBall_subset_closedBall (by norm_num) (hS4 hz))
    have hinj := F.Φ_inj k
      (Metric.thickening_mono (F.ρ_cl_le k) _ (htw_cl k hx_th))
      (Metric.thickening_mono ((h16ε_ρcl k).trans (F.ρ_cl_le k)) _ hbd.2.1) hEq.symm
    exact Set.disjoint_left.mp hdisj (htw_mod k hx_th) ⟨z, hz, hinj.symm⟩
  refine ⟨{
    C := C
    fam_big := fam_big
    Gfill := Gfill
    itemC := itemC
    itemR := itemR
    excision := swarmV5BaseR3_build_excision_gen F.N F.ρ_c F.Φ_col F.W F.N_lf F.N_pw F.N_small
      itemR η_fill (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill)
    ρ_inj := ρ_inj
    δ_own := δ_own
    δ_for := δ_for
    ρ_tw_safe := ρ_tw_safe
    δ_s := δ_s
    hρ_inj_pos := hρi0
    hρ_inj_le_top := hρit
    htw_inj_big := hρij
    htw_safe_own := htw_own
    htw_safe_for := htw_for
    htw_safe_cl := htw_cl
    htw_safe_inv := htw_inv
    hρ_tw_le_inj := hρt_inj
    hOwn_pullback := hpb
    hFor_disj := hfd
    h16ε_le_rtop := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))); linarith
    h16ε_le_ρinj := fun k => by
      have h := (hitemC_le k).trans (min_le_left _ _); linarith
    h16ε_le_own := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))); linarith
    h16ε_le_for := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))); linarith
    h16ε_le_ρcl := h16ε_ρcl
    h16ε_le_c := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))); linarith
    h2ε_lt_ρc := fun k => by
      have h := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))); linarith [F.ρ_c_pos k]
    h2ε_lt_margin := fun k side => by
      have htail := (hitemC_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
      cases side
      · linarith [htail.trans (min_le_left _ _), F.D.stripMargin_pos k false]
      · linarith [htail.trans (min_le_right _ _), F.D.stripMargin_pos k true]
    D_ne_fine := D_ne_fine
    D_self_fine := D_self_fine
    D_ne_fine_bdy := hD_ne_f_bdy
    D_self_fine_bdy := hD_self_f_bdy
    D_ne_fine_sm := hD_ne_f_sm
    D_self_fine_sm := hD_self_f_sm
    Z_fine := Z_fine
    Z_fine_closed := hZf_cl
    Z_fine_avoid_O_big := hZf_av
    D_ne_fine_sub := hD_ne_f_sub
    D_self_fine_sub := hD_self_f_sub
    hcorner_avoid_Zcore := fun k => by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz4, rfl⟩ hZ
      rw [(itemC k).corner_scaledEmbed_eq z hz4] at hZ
      exact hεZ_spec k (itemC k).ε_c (itemC k).hε_c_pos
        (le_min ((hitemC_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (itemC k).hε_c_le) z hz4 (Or.inl hZ)
    hcorner_avoid_Zfine := fun k => by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz4, rfl⟩ hZ
      rw [(itemC k).corner_scaledEmbed_eq z hz4] at hZ
      exact hεZ_spec k (itemC k).ε_c (itemC k).hε_c_pos
        (le_min ((hitemC_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (itemC k).hε_c_le) z hz4 (Or.inr hZ)
    hr_e_lt_corner := fun k => by
      have h := (hitemR_le k).trans (min_le_left _ _); linarith [(itemC k).hε_c_pos]
    hr_e_le_rtop := fun k =>
      (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hr_e_le_tw := hre_tw
    hr_e_lt_ρc := fun k => by
      have h := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      linarith [F.ρ_c_pos k]
    hr_e_lt_margin := fun k side => by
      have htail := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      cases side
      · linarith [htail.trans (min_le_left _ _), F.D.stripMargin_pos k false]
      · linarith [htail.trans ((min_le_right _ _).trans (min_le_left _ _)),
          F.D.stripMargin_pos k true]
    hcol_sub_big := fun k => by
      rintro _ ⟨p, hp, rfl⟩
      rw [Gfill.O_big_def]
      right; refine mem_iUnion.mpr ⟨hD_big.symm ▸ k, ?_⟩
      rw [← (itemR k).collarExt_eq p, (itemR k).collarExt_def]
      have hr_le : (itemR k).r_e ≤ r_sub k :=
        (hitemR_le k).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hmem_th : close2CollarEmbed (itemR k).r_e (handleToEuc4 p.1) ∈
          Metric.thickening (r_sub k) parabLensBdry4D :=
        Metric.thickening_mono hr_le _
          (close2CollarEmbed_mem_thickening (itemR k).hr_e_pos (itemR k).hr_e_le
            (outerCollarAnnulus_mem_close2CollarDomain p))
      obtain ⟨y, hy_box, hy_eq⟩ := hr_sub_incl k hmem_th
      let q : outerCollarAnnulus :=
        ⟨(⟨(euc4ToEuc2Prod y).1, mem_closedBall_zero_iff.mpr hy_box.2.1⟩,
          ⟨(euc4ToEuc2Prod y).2, mem_closedBall_zero_iff.mpr hy_box.2.2⟩),
          by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod y).1‖; linarith only [hy_box.1]⟩
      refine ⟨q, hy_box.1, ?_⟩
      have hm_eq : (fam_big.W (hD_big.symm ▸ k)).m = (F.W k).m := by
        have h : ∀ {ρ₁ ρ₂ : ℝ} {Φ₁ Φ₂ : Euc4 → M}
            {W₁ : FramedWhitneyDiscOnCollar4D r
              (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
              (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ₁ Φ₁}
            {W₂ : FramedWhitneyDiscOnCollar4D r
              (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
              (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ₂ Φ₂},
            ρ₁ = ρ₂ → Φ₁ = Φ₂ → HEq W₁ W₂ → W₁.m = W₂.m := by
          intro _ _ _ _ _ _ hρ hΦ hW; subst hρ; subst hΦ; cases hW; rfl
        exact h (hρ_big k) (hΦ_big k) (hW_big k)
      rw [← (fam_big.item (hD_big.symm ▸ k)).collarExt_eq q,
          (fam_big.item (hD_big.symm ▸ k)).collarExt_def,
          show handleToEuc4 q.1 = y from euc2ProdToEuc4_euc4ToEuc2Prod y,
          hy_eq, hm_eq]
      exact congrFun (hΦ_big k) _
    hcollar_disj_tubNhd := fun k => hcol_disj_aux k (DiffTop.cliffordTubularNhd 1)
      (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)
      (hdisj_tub k)
    hcollar_disj_merA := fun k => hcol_disj_aux k (Set.range swarmModelMeridianA.framing)
      (swarmModelMeridianA_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall))
      (hdisj_A k)
    hcollar_disj_merB := fun k => hcol_disj_aux k (Set.range swarmModelMeridianB.framing)
      (swarmModelMeridianB_framing_subset_ball2.trans
        ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall))
      (hdisj_B k)
    hδ_s_pos := hδs_pos
    hδ_s_lt := hδs_lt
    hr_1 := fun k side => by
      have htail := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))))
      cases side
      · exact htail.trans (min_le_left _ _)
      · exact htail.trans ((min_le_right _ _).trans (min_le_left _ _))
    hr_2 := fun k side => by
      have htail := (hitemR_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))))))))
      have hle_rt : (itemR k).r_e ≤ r_sq k side := by
        cases side
        · exact htail.trans (min_le_left _ _)
        · exact htail.trans (min_le_right _ _)
      have hnn : 0 ≤ (δ_s k side) ^ 3 / (2 * (1 / 4 + δ_s k side)) :=
        (div_pos (pow_pos (hδs_pos k side) 3) (by linarith [hδs_pos k side])).le
      calc ((itemR k).r_e) ^ 2 ≤ (r_sq k side) ^ 2 :=
            sq_le_sq' (by linarith [(itemR k).hr_e_pos, hr_sq_pos k side]) hle_rt
        _ = (δ_s k side) ^ 3 / (2 * (1 / 4 + δ_s k side)) := Real.sq_sqrt hnn
    hδ_s_lt_merA := fun k => hδs_mA k false rfl
    hδ_s_lt_merB := fun k => hδs_mB k true rfl
    hδ_s_avoid_dual_raw := hδs_dual
  }, rfl⟩

end BaseR3CollarSetup

end Poincare4DModern.Core
