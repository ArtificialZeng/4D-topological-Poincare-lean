import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadExtAndFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Assembly of the bounded-spread Morse cobordism

The handle layers are transported to the capped cylinder and glued across a regular strip.
The final package keeps the original bottom marking and the floor grading of the critical
points.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer.BoundedSpreadAssembly

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

private lemma reverse_collinear_neg {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurveBS X.neg γ a b) :
    IsPosCollinearCurveBS X (fun t => γ (a + b - t)) a b := by
  refine ⟨hγ.1.comp (continuous_const.sub continuous_id).continuousOn (fun t ht => ?_), fun t ht => ?_⟩
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have ht' : a + b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨c, hc, hd⟩ := hγ.2 (a + b - t) ht'
    refine ⟨c, hc, fun e he hsrc => ?_⟩
    have hd_sub : HasDerivAt (fun τ : ℝ => a + b - τ) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (a + b)
    have hcomp := (hd e he hsrc).scomp t hd_sub
    have hcv_neg : chartVec e X.neg.toFun (e (γ (a + b - t))) =
        -chartVec e X.toFun (e (γ (a + b - t))) := by
      unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
      rw [e.left_inv hsrc, map_smul, map_smul, neg_one_smul]
    rw [hcv_neg, smul_neg, neg_one_smul, neg_neg] at hcomp
    exact hcomp

set_option maxHeartbeats 2300000 in
/-- Assemble the marked cobordism from an extended ascent field with uniform spread. -/
private theorem assemble_boundedSpreadCobordismPackage_5d
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C_col : BoundedSpreadPure23Collar5D S)
    {L : ℝ} (hL : 0 ≤ L)
    (X_ext : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU; SmoothVectorField 5 (CappedExt U))
    (hspread : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU;
      ∀ s t, s ≤ t → ∀ γ : ℝ → CappedExt U, IsPosCollinearCurveBS X_ext γ s t →
        |rExt S (γ t) - rExt S (γ s)| ≤ L)
    (hX_nn : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU; ∀ z, 0 ≤ X_ext.lieDeriv (FExt S C_col) z)
    (hX_pos : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU;
      ∀ z, 0 < X_ext.lieDeriv (FExt S C_col) z ↔ ¬ IsCriticalPt 5 (FExt S C_col) z)
    (hcrit_to_int : letI := CappedExt.chartedSpace hU;
      ∀ z : CappedExt U, IsCriticalPt 5 (FExt S C_col) z →
        ∃ w : CappedInterior U, z = CappedExt.iotaInt U w ∧ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w)
    (hcrit_int : letI := CappedExt.chartedSpace hU;
      ∀ w : CappedInterior U, IsCriticalPt 5 (FExt S C_col) (CappedExt.iotaInt U w) ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ z : CappedExt U, ∃ N : ℕ, rExt S z < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    (hgap : ∀ k, slabCut k + (2 * L + 1 / 4) ≤ slabCut (k + 1))
    (hfree : ∀ (w : CappedInterior U), IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      ∀ k, δ_wall k < |S.r_sm w.1 - slabCut k|) :
    Nonempty (BoundedSpreadCobordismPackage5D S) := by
  classical
  let _ : ChartedSpace Euc5 (CappedExt U) := CappedExt.chartedSpace hU
  let _ : IsManifold (𝓘(ℝ, Euc5)) ∞ (CappedExt U) := CappedExt.isManifold hU
  have hrF_sm := contMDiff_rExt_and_FExt S C_col
  have hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) := hrF_sm.1
  have hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C_col) := hrF_sm.2
  have hPure23 := S.hPure23
  have hSameLevel := S.hSameLevel
  have hneg : ∀ s t, s ≤ t → ∀ γ : ℝ → CappedExt U, IsPosCollinearCurveBS X_ext.neg γ s t →
      |rExt S (γ t) - rExt S (γ s)| ≤ L := by
    intro s t hst γ hγ
    have h := hspread s t hst (fun u => γ (s + t - u)) (reverse_collinear_neg hγ)
    change |rExt S (γ (s + t - t)) - rExt S (γ (s + t - s))| ≤ L at h
    rw [show s + t - t = s by ring, show s + t - s = t by ring, abs_sub_comm] at h
    exact h
  have hfin (B : ℝ) :
      {z : CappedExt U | rExt S z ≤ B ∧ IsCriticalPt 5 (FExt S C_col) z}.Finite := by
    apply ((S.crit_in_sublevel_finite B).image (CappedExt.iotaInt U)).subset
    intro z hz
    obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hz.2
    exact ⟨w, ⟨hw, by simpa only [rExt_iotaInt] using hz.1⟩, rfl⟩
  -- Helper: transport any `C^∞` Morse chart of `S.F_self` on `CappedInterior U` to `CappedExt U`!
  have hmorse_chart_ext : ∀ (z : CappedExt U) (idx : ℕ),
      IsCriticalPt 5 (FExt S C_col) z →
      (∀ w : CappedInterior U, z = CappedExt.iotaInt U w → (S.critIdx w).1 = idx) →
      ∃ φ : OpenPartialHomeomorph (CappedExt U) Euc5,
        z ∈ φ.source ∧ φ z = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, FExt S C_col (φ.symm y) = FExt S C_col z + morseQuad idx 5 y := by
    intro z idx hcz hidx
    obtain ⟨w, rfl, hcw⟩ := hcrit_to_int z hcz
    obtain ⟨k, hk_le, φ, hw_src, hφw, hφ_sm, hφs_sm, hφ_quad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse w hcw
    have hk_eq : k = idx := by
      have h1 := S.critIdx_unique w hcw k hk_le φ hw_src hφw (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hφ_quad
      rw [h1, hidx w rfl]
    subst hk_eq
    have hopen_src : IsOpen (CappedExt.iotaInt U '' φ.source) := by
      have hpre : CappedExt.iotaInt U '' φ.source =
          Subtype.val '' ((fun z : extInt U => CappedExt.iotaIntInv U z.1 z.2) ⁻¹' φ.source) := by
        ext z'; constructor
        · rintro ⟨w', hw', rfl⟩
          exact ⟨⟨CappedExt.iotaInt U w', w'.2⟩,
            by change CappedExt.iotaIntInv U (CappedExt.iotaInt U w') w'.2 ∈ φ.source; rwa [CappedExt.iotaIntInv_iotaInt],
            rfl⟩
        · rintro ⟨⟨z', hz'⟩, hmem, rfl⟩
          exact ⟨CappedExt.iotaIntInv U z' hz', hmem, CappedExt.iotaInt_iotaIntInv U z' hz'⟩
      rw [hpre]
      have hcont_inv : Continuous (fun z : extInt U => CappedExt.iotaIntInv U z.1 z.2) :=
        (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
          (((CappedExt.continuous_snd U).comp continuous_subtype_val).subtype_mk _)).subtype_mk _ |>.subtype_mk _
      exact (isOpen_extInt U).isOpenMap_subtype_val _ (φ.open_source.preimage hcont_inv)
    let φ' : OpenPartialHomeomorph (CappedExt U) Euc5 :=
      { toFun := fun z' => if h : 0 < z'.val.2 ∧ z'.val.2 < 1 then φ (CappedExt.iotaIntInv U z' h) else 0
        invFun := fun y => CappedExt.iotaInt U (φ.symm y)
        source := CappedExt.iotaInt U '' φ.source
        target := φ.target
        map_source' := by
          rintro _ ⟨w', hw', rfl⟩
          have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
          rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt]
          exact φ.map_source hw'
        map_target' := fun y hy => ⟨φ.symm y, φ.map_target hy, rfl⟩
        left_inv' := by
          rintro _ ⟨w', hw', rfl⟩
          have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
          rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt, φ.left_inv hw']
        right_inv' := fun y hy => by
          have hφy_ext : 0 < (CappedExt.iotaInt U (φ.symm y)).val.2 ∧ (CappedExt.iotaInt U (φ.symm y)).val.2 < 1 := (φ.symm y).2
          rw [dite_eq_left hφy_ext, CappedExt.iotaIntInv_iotaInt, φ.right_inv hy]
        open_source := hopen_src
        open_target := φ.open_target
        continuousOn_toFun := by
          intro z' hz'
          rcases hz' with ⟨w', hw', rfl⟩
          let f : CappedExt U → CappedInterior U := fun z₀ =>
            if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then CappedExt.iotaIntInv U z₀ h else w'
          have hfw : f (CappedExt.iotaInt U w') = w' := by
            have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
            dsimp only [f]; rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt]
          have hf_cont : ContinuousAt f (CappedExt.iotaInt U w') :=
            (CappedExt.contMDiffAt_iotaIntInv hU f (CappedExt.iotaInt U w') w'.2 fun z₀ hz₀ => by
              have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
              dsimp only [f]; rw [dite_eq_left hz₀']).continuousAt
          have hφ_cont : ContinuousAt φ (f (CappedExt.iotaInt U w')) := by
            rw [hfw]; exact (φ.continuousOn w' hw').continuousAt (φ.open_source.mem_nhds hw')
          refine ((hφ_cont.comp hf_cont).congr ?_).continuousWithinAt
          filter_upwards [(isOpen_extInt U).mem_nhds w'.2] with z₀ hz₀
          have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
          change φ (f z₀) = if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then φ (CappedExt.iotaIntInv U z₀ h) else 0
          dsimp only [f]; rw [dite_eq_left hz₀', dite_eq_left hz₀']
        continuousOn_invFun := (CappedExt.continuous_iotaInt U).comp_continuousOn φ.continuousOn_symm }
    refine ⟨φ', ⟨w, hw_src, rfl⟩, ?_, ?_, ?_, ?_⟩
    · have hw_ext : 0 < (CappedExt.iotaInt U w).val.2 ∧ (CappedExt.iotaInt U w).val.2 < 1 := w.2
      change (if h : 0 < (CappedExt.iotaInt U w).val.2 ∧ (CappedExt.iotaInt U w).val.2 < 1 then _ else _) = 0
      rw [dite_eq_left hw_ext, CappedExt.iotaIntInv_iotaInt, hφw]
    · intro z' hz'
      rcases hz' with ⟨w', hw', rfl⟩
      let f : CappedExt U → CappedInterior U := fun z₀ =>
        if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then CappedExt.iotaIntInv U z₀ h else w'
      have hf_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ f (CappedExt.iotaInt U w') :=
        CappedExt.contMDiffAt_iotaIntInv hU f (CappedExt.iotaInt U w') w'.2 fun z₀ hz₀ => by
          have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
          dsimp only [f]; rw [dite_eq_left hz₀']
      have hφ_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ (f (CappedExt.iotaInt U w')) := by
        have hfw : f (CappedExt.iotaInt U w') = w' := by
          have hw'_ext : 0 < (CappedExt.iotaInt U w').val.2 ∧ (CappedExt.iotaInt U w').val.2 < 1 := w'.2
          dsimp only [f]; rw [dite_eq_left hw'_ext, CappedExt.iotaIntInv_iotaInt]
        rw [hfw]; exact hφ_sm.contMDiffAt (φ.open_source.mem_nhds hw')
      exact ((hφ_at.comp (CappedExt.iotaInt U w') hf_at).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extInt U).mem_nhds w'.2] with z₀ hz₀
        have hz₀' : 0 < z₀.val.2 ∧ z₀.val.2 < 1 := hz₀
        change (if h : 0 < z₀.val.2 ∧ z₀.val.2 < 1 then φ (CappedExt.iotaIntInv U z₀ h) else 0) = φ (f z₀)
        dsimp only [f]; rw [dite_eq_left hz₀', dite_eq_left hz₀'])).contMDiffWithinAt
    · exact (CappedExt.contMDiff_iotaInt hU).comp_contMDiffOn hφs_sm
    · intro y hy
      change FExt S C_col (CappedExt.iotaInt U (φ.symm y)) = _
      rw [FExt_iotaInt, FExt_iotaInt]
      exact hφ_quad y hy
  -- Step 1: Pure 2-handle strip `[-1/2, 9/4]` (`v = 2`) on `CappedExt U`!
  have hreg_94 : ∀ z : CappedExt U, FExt S C_col z = 9 / 4 → ¬ IsCriticalPt 5 (FExt S C_col) z := fun z hF hc => by
    obtain ⟨w, rfl, hcw⟩ := hcrit_to_int z hc
    rw [FExt_iotaInt] at hF
    have hval := hSameLevel w hcw
    rcases hPure23 w hcw with h | h <;> rw [h] at hval <;> norm_num at hval <;> linarith
  have hreg_52 : ∀ z : CappedExt U, FExt S C_col z = 5 / 2 → ¬ IsCriticalPt 5 (FExt S C_col) z := fun z hF hc => by
    obtain ⟨w, rfl, hcw⟩ := hcrit_to_int z hc
    rw [FExt_iotaInt] at hF
    exact S.regular_five_levels 2 w (by rw [hF]; norm_num) hcw
  have hregular {a b : ℝ} (ha : 2 < a) (hb : b < 3) (z : CappedExt U)
      (hza : a ≤ FExt S C_col z) (hzb : FExt S C_col z ≤ b) :
      0 < X_ext.lieDeriv (FExt S C_col) z := by
    refine (hX_pos z).mpr fun hc => ?_
    obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hc
    rw [FExt_iotaInt] at hza hzb
    have hval := hSameLevel w hw
    rcases hPure23 w hw with h | h <;> rw [h] at hval <;> norm_num at hval <;> linarith
  obtain ⟨D_lo, hD_lo⟩ := exists_boundedSpread_adapted_morse2_strip_5d hF_sm hr_sm
    hslab_mono hslab_unbdd hδ_pos hL hspread
    (a := -1 / 2) (v := 2) (b := 9 / 4) (by norm_num) (by norm_num)
    hX_nn (fun z => (hX_pos z).mpr)
    (fun z _ hzb hcz => by
      obtain ⟨w, rfl, hcw⟩ := hcrit_to_int z hcz
      rw [FExt_iotaInt] at hzb ⊢
      have hval := hSameLevel w hcw
      rcases hPure23 w hcw with h2 | h3
      · rw [h2] at hval; norm_num at hval; exact hval
      · rw [h3] at hval; norm_num at hval; linarith)
    (fun z _ _ hcz k => by
      obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hcz
      simpa only [rExt_iotaInt] using hfree w hw k)
    (fun B => (hfin B).subset fun _ hz => ⟨hz.1, hz.2.2.2⟩)
    (fun z _ hzb hcz => hmorse_chart_ext z 2 hcz fun w hw => by
      subst hw; rw [FExt_iotaInt] at hzb
      have hcw := (hcrit_int w).mp hcz
      have hval := hSameLevel w hcw
      rcases hPure23 w hcw with h2 | h3
      · exact h2
      · rw [h3] at hval; norm_num at hval; linarith)
  obtain ⟨O_lo⟩ := exists_boundedSpread_morse_obstacle_flow_5d hF_sm hr_sm.continuous
    hslab_mono hslab_unbdd hδ_pos
    (fun B => isCompact_ext_sublevel S C_col le_rfl (by norm_num) B) D_lo
    (by simpa only [hD_lo] using hgap)
  obtain ⟨T_lo⟩ := exists_morse2_trajectories_data_5d hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos
    (by norm_num) (by norm_num) hreg_94 D_lo O_lo
  obtain ⟨P_lo⟩ := exists_lower2HandleLayer_of_morse2Trajectories_5d hF_sm hr_sm hslab_mono hslab_unbdd
    hδ_pos (by norm_num) (by norm_num) (fun k => isCompact_ext_sublevel S C_col le_rfl (by norm_num) (slabCut k))
    D_lo O_lo T_lo
  obtain ⟨S_col⟩ := exists_boundedSpread_regularStrip_5d hF_sm hr_sm.continuous
    (a := 9 / 4) (b := 5 / 2) (by norm_num) hL X_ext hspread
    (fun B => isCompact_ext_sublevel S C_col (by norm_num) (by norm_num) B)
    (hregular (by norm_num) (by norm_num))
  obtain ⟨S_ucol⟩ := exists_boundedSpread_regularStrip_5d hF_sm hr_sm.continuous
    (a := 5 / 2) (b := 21 / 8) (by norm_num) hL X_ext hspread
    (fun B => isCompact_ext_sublevel S C_col (by norm_num) (by norm_num) B)
    (hregular (by norm_num) (by norm_num))
  obtain ⟨P_hi⟩ := exists_boundedSpread_upper3HandleLayer_5d hF_sm hr_sm hslab_mono hslab_unbdd
    hδ_pos hL hgap hneg (a := 5 / 2) (v := 3) (b := 11 / 2) (by norm_num) (by norm_num)
    (fun B => isCompact_ext_sublevel S C_col (by norm_num) le_rfl B) hX_nn
    (fun z => (hX_pos z).mpr)
    (fun z hza _ hcz => by
      obtain ⟨w, rfl, hcw⟩ := hcrit_to_int z hcz
      rw [FExt_iotaInt] at hza ⊢
      have hval := hSameLevel w hcw
      rcases hPure23 w hcw with h2 | h3
      · rw [h2] at hval; norm_num at hval; linarith
      · rw [h3] at hval; norm_num at hval; exact hval)
    (fun z _ _ hcz k => by
      obtain ⟨w, rfl, hw⟩ := hcrit_to_int z hcz
      simpa only [rExt_iotaInt] using hfree w hw k)
    (fun B => (hfin B).subset fun _ hz => ⟨hz.1, hz.2.2.2⟩)
    (fun z hza _ hcz => hmorse_chart_ext z 3 hcz fun w hw => by
      subst hw; rw [FExt_iotaInt] at hza
      have hcw := (hcrit_int w).mp hcz
      have hval := hSameLevel w hcw
      rcases hPure23 w hcw with h2 | h3
      · rw [h2] at hval; norm_num at hval; linarith
      · exact h3)
  have hmem_slabCrit : ∀ (j : Fin 6) (w : CappedInterior U),
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → S.critIdx w = j →
      ∃! n : ℕ, w ∈ S.slabCritSet j n := fun _ w hw hj =>
    ⟨⌊max 0 (S.r_sm w.1)⌋₊, ⟨hw, hj, rfl⟩, fun _ hn => hn.2.2.symm⟩
  have hslabCrit_mem : ∀ (j : Fin 6) (n : ℕ) (w : CappedInterior U),
      w ∈ S.slabCritSet j n → IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = j :=
    fun _ _ _ hw => ⟨hw.1, hw.2.1⟩
  have hgrade (j : Fin 6) (n : ℕ) (w : CappedInterior U) (hw : w ∈ S.slabCritSet j n) :
      |S.r_sm w.1 - (n : ℝ)| ≤ 1 := by
    have h₁ := Nat.floor_le (le_max_left 0 (S.r_sm w.1))
    have h₂ := Nat.lt_floor_add_one (max 0 (S.r_sm w.1))
    rw [hw.2.2] at h₁ h₂
    rw [abs_le]
    constructor
    · by_cases h : S.r_sm w.1 ≤ 0
      · rw [max_eq_left h] at h₁
        linarith [S.r_sm_gt_neg_eighth w.1, Nat.cast_nonneg (α := ℝ) n]
      · rw [max_eq_right (le_of_not_ge h)] at h₁
        linarith
    · linarith [le_max_right (0 : ℝ) (S.r_sm w.1)]
  let idx2ToFun : (Σ n : ℕ, Fin (S.slabCount 2 n)) → CritInStrip5D (FExt S C_col) (-1 / 2) (9 / 4) := fun i =>
    let w : CappedInterior U := ((S.slabCritSet_finite 2 i.1).toFinset.equivFin.symm i.2).1
    have hw_mem : w ∈ S.slabCritSet 2 i.1 :=
      (S.slabCritSet_finite 2 i.1).mem_toFinset.mp ((S.slabCritSet_finite 2 i.1).toFinset.equivFin.symm i.2).2
    have hcw : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := (hslabCrit_mem 2 i.1 w hw_mem).1
    have hidx : S.critIdx w = 2 := (hslabCrit_mem 2 i.1 w hw_mem).2
    have hFw : S.F_self w.1 = 2 := by rw [hSameLevel w hcw, hidx]; norm_num
    ⟨CappedExt.iotaInt U w, by rw [FExt_iotaInt, hFw]; norm_num, by rw [FExt_iotaInt, hFw]; norm_num,
      (hcrit_int w).mpr hcw⟩
  have hidx2_bij : Function.Bijective idx2ToFun := by
    constructor
    · intro i₁ i₂ hEq
      have hw_eq : ((S.slabCritSet_finite 2 i₁.1).toFinset.equivFin.symm i₁.2).1 =
          ((S.slabCritSet_finite 2 i₂.1).toFinset.equivFin.symm i₂.2).1 :=
        CappedExt.iotaInt_injective U (congrArg Subtype.val hEq)
      have hm1 := (S.slabCritSet_finite 2 i₁.1).mem_toFinset.mp ((S.slabCritSet_finite 2 i₁.1).toFinset.equivFin.symm i₁.2).2
      have hm2 := (S.slabCritSet_finite 2 i₂.1).mem_toFinset.mp ((S.slabCritSet_finite 2 i₂.1).toFinset.equivFin.symm i₂.2).2
      have hcw : IsCriticalPt 5 (S.F_self ∘ Subtype.val) ((S.slabCritSet_finite 2 i₁.1).toFinset.equivFin.symm i₁.2).1 :=
        (hslabCrit_mem 2 i₁.1 _ hm1).1
      have hidx : S.critIdx ((S.slabCritSet_finite 2 i₁.1).toFinset.equivFin.symm i₁.2).1 = 2 :=
        (hslabCrit_mem 2 i₁.1 _ hm1).2
      obtain ⟨n, _, hn_uniq⟩ := hmem_slabCrit 2 _ hcw hidx
      have hn1 : i₁.1 = n := hn_uniq i₁.1 hm1
      have hn2 : i₂.1 = n := hn_uniq i₂.1 (hw_eq ▸ hm2)
      have hn_eq : i₁.1 = i₂.1 := hn1.trans hn2.symm
      rcases i₁ with ⟨n₁, a₁⟩; rcases i₂ with ⟨n₂, a₂⟩; dsimp only at hn_eq; subst hn_eq
      congr 1
      exact ((S.slabCritSet_finite 2 n₁).toFinset.equivFin.symm).injective (Subtype.ext hw_eq)
    · intro p
      obtain ⟨w, hw_eq, hcw⟩ := hcrit_to_int p.1 p.2.2.2
      have hFw := p.2.2.1; rw [hw_eq, FExt_iotaInt] at hFw
      have hidx : S.critIdx w = 2 := by
        have hval := hSameLevel w hcw
        rcases hPure23 w hcw with h2 | h3
        · exact Fin.ext h2
        · rw [h3] at hval; norm_num at hval; linarith
      obtain ⟨n, hn_mem, _⟩ := hmem_slabCrit 2 w hcw hidx
      let a : Fin (S.slabCount 2 n) :=
        (S.slabCritSet_finite 2 n).toFinset.equivFin ⟨w, (S.slabCritSet_finite 2 n).mem_toFinset.mpr hn_mem⟩
      refine ⟨⟨n, a⟩, Subtype.ext ?_⟩
      change CappedExt.iotaInt U ((S.slabCritSet_finite 2 n).toFinset.equivFin.symm a).1 = p.1
      rw [(S.slabCritSet_finite 2 n).toFinset.equivFin.symm_apply_apply]; exact hw_eq.symm
  let eIdx2 : (Σ n : ℕ, Fin (S.slabCount 2 n)) ≃ CritInStrip5D (FExt S C_col) (-1 / 2) (9 / 4) :=
    Equiv.ofBijective idx2ToFun hidx2_bij
  let idx3ToFun : (Σ m : ℕ, Fin (S.slabCount 3 m)) → CritInStrip5D (FExt S C_col) (5 / 2) (11 / 2) := fun j =>
    let w : CappedInterior U := ((S.slabCritSet_finite 3 j.1).toFinset.equivFin.symm j.2).1
    have hw_mem : w ∈ S.slabCritSet 3 j.1 :=
      (S.slabCritSet_finite 3 j.1).mem_toFinset.mp ((S.slabCritSet_finite 3 j.1).toFinset.equivFin.symm j.2).2
    have hcw : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := (hslabCrit_mem 3 j.1 w hw_mem).1
    have hidx : S.critIdx w = 3 := (hslabCrit_mem 3 j.1 w hw_mem).2
    have hFw : S.F_self w.1 = 3 := by rw [hSameLevel w hcw, hidx]; norm_num
    ⟨CappedExt.iotaInt U w, by rw [FExt_iotaInt, hFw]; norm_num, by rw [FExt_iotaInt, hFw]; norm_num,
      (hcrit_int w).mpr hcw⟩
  have hidx3_bij : Function.Bijective idx3ToFun := by
    constructor
    · intro j₁ j₂ hEq
      have hw_eq : ((S.slabCritSet_finite 3 j₁.1).toFinset.equivFin.symm j₁.2).1 =
          ((S.slabCritSet_finite 3 j₂.1).toFinset.equivFin.symm j₂.2).1 :=
        CappedExt.iotaInt_injective U (congrArg Subtype.val hEq)
      have hm1 := (S.slabCritSet_finite 3 j₁.1).mem_toFinset.mp ((S.slabCritSet_finite 3 j₁.1).toFinset.equivFin.symm j₁.2).2
      have hm2 := (S.slabCritSet_finite 3 j₂.1).mem_toFinset.mp ((S.slabCritSet_finite 3 j₂.1).toFinset.equivFin.symm j₂.2).2
      have hcw : IsCriticalPt 5 (S.F_self ∘ Subtype.val) ((S.slabCritSet_finite 3 j₁.1).toFinset.equivFin.symm j₁.2).1 :=
        (hslabCrit_mem 3 j₁.1 _ hm1).1
      have hidx : S.critIdx ((S.slabCritSet_finite 3 j₁.1).toFinset.equivFin.symm j₁.2).1 = 3 :=
        (hslabCrit_mem 3 j₁.1 _ hm1).2
      obtain ⟨n, _, hn_uniq⟩ := hmem_slabCrit 3 _ hcw hidx
      have hn_eq : j₁.1 = j₂.1 := (hn_uniq j₁.1 hm1).trans (hn_uniq j₂.1 (hw_eq ▸ hm2)).symm
      rcases j₁ with ⟨n₁, a₁⟩; rcases j₂ with ⟨n₂, a₂⟩; dsimp only at hn_eq; subst hn_eq
      congr 1
      exact ((S.slabCritSet_finite 3 n₁).toFinset.equivFin.symm).injective (Subtype.ext hw_eq)
    · intro p
      obtain ⟨w, hw_eq, hcw⟩ := hcrit_to_int p.1 p.2.2.2
      have hFw := p.2.1; rw [hw_eq, FExt_iotaInt] at hFw
      have hidx : S.critIdx w = 3 := by
        have hval := hSameLevel w hcw
        rcases hPure23 w hcw with h2 | h3
        · rw [h2] at hval; norm_num at hval; linarith
        · exact Fin.ext h3
      obtain ⟨n, hn_mem, _⟩ := hmem_slabCrit 3 w hcw hidx
      let a : Fin (S.slabCount 3 n) :=
        (S.slabCritSet_finite 3 n).toFinset.equivFin ⟨w, (S.slabCritSet_finite 3 n).mem_toFinset.mpr hn_mem⟩
      refine ⟨⟨n, a⟩, Subtype.ext ?_⟩
      change CappedExt.iotaInt U ((S.slabCritSet_finite 3 n).toFinset.equivFin.symm a).1 = p.1
      rw [(S.slabCritSet_finite 3 n).toFinset.equivFin.symm_apply_apply]; exact hw_eq.symm
  let eIdx3 : (Σ m : ℕ, Fin (S.slabCount 3 m)) ≃ CritInStrip5D (FExt S C_col) (5 / 2) (11 / 2) :=
    Equiv.ofBijective idx3ToFun hidx3_bij
  -- Step 5: Level identifications & smooth 4-manifold diffeomorphisms onto `M_mid = {w // S.F_self w.1 = 5/2}`!
  let M_mid := {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  let _ : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_level_five_halves)).1
  let _ : ChartedSpace Euc4 {z : CappedExt U // FExt S C_col z = 9 / 4} :=
    regularLevelChartedSpace hF_sm hreg_94
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {z : CappedExt U // FExt S C_col z = 9 / 4} :=
    (regular_level_is_smooth_4manifold hF_sm hreg_94).1
  let _ : ChartedSpace Euc4 {z : CappedExt U // FExt S C_col z = 5 / 2} :=
    regularLevelChartedSpace hF_sm hreg_52
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {z : CappedExt U // FExt S C_col z = 5 / 2} :=
    (regular_level_is_smooth_4manifold hF_sm hreg_52).1
  let eMid : {z : CappedExt U // FExt S C_col z = 5 / 2} ≃ₜ M_mid :=
    extInteriorLevelEquiv S C_col (by norm_num) (by norm_num)
  have heMid_sm := extInteriorLevelEquiv_contMDiff S C_col (by norm_num : (-1 / 2 : ℝ) < 5 / 2)
    (by norm_num : (5 / 2 : ℝ) < 11 / 2) (fun w hw => S.regular_five_levels 2 w (by norm_num; exact hw)) hreg_52
  let e94Mid : {z : CappedExt U // FExt S C_col z = 9 / 4} ≃ₜ M_mid :=
    S_col.levelHomeo.trans eMid
  have he94Mid_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e94Mid :=
    heMid_sm.1.comp S_col.levelHomeo_contMDiff
  have he94Mid_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e94Mid.symm :=
    S_col.levelHomeo_symm_contMDiff.comp heMid_sm.2
  let eBot : {z : CappedExt U // FExt S C_col z = -1 / 2} ≃ₜ P := extBotLevelEquiv S C_col
  let eTop : {z : CappedExt U // FExt S C_col z = 11 / 2} ≃ₜ (⟨U, hU⟩ : TopologicalSpace.Opens P) :=
    extTopLevelEquiv S C_col
  let eCyl := cappedCylinderEquivExtStrip S C_col
  -- Helper subtype-strip homeomorphisms between `CappedCylinder U` subsets and `CappedExt U` subsets!
  let lowerSet : Set (CappedCylinder U) := {w | S.F_self w ≤ 9 / 4}
  let collarSet : Set (CappedCylinder U) := {w | 9 / 4 ≤ S.F_self w ∧ S.F_self w ≤ 5 / 2}
  let upperSet : Set (CappedCylinder U) := {w | 5 / 2 ≤ S.F_self w}
  have hF_ext_eq : ∀ w : CappedCylinder U, FExt S C_col (eCyl w).1 = S.F_self w :=
    fun w => (cappedCylinderEquivExtStrip_F_and_r S C_col w).1
  have hr_ext_eq : ∀ w : CappedCylinder U, rExt S (eCyl w).1 = S.r_sm w :=
    fun w => (cappedCylinderEquivExtStrip_F_and_r S C_col w).2
  have hF_cyl_bounds : ∀ w : CappedCylinder U, (-1 / 2 : ℝ) ≤ S.F_self w ∧ S.F_self w ≤ 11 / 2 := fun w => by
    rw [← hF_ext_eq w]; exact (eCyl w).2
  let eLoW : {z : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C_col z ∧ FExt S C_col z ≤ 9 / 4} ≃ₜ lowerSet :=
    { toFun := fun z => ⟨eCyl.symm ⟨z.1, z.2.1, z.2.2.trans (by norm_num)⟩, by
        have h1 := hF_ext_eq (eCyl.symm ⟨z.1, z.2.1, z.2.2.trans (by norm_num)⟩)
        rw [show (eCyl (eCyl.symm ⟨z.1, z.2.1, z.2.2.trans (by norm_num)⟩)).1 = z.1 from
          congrArg Subtype.val (eCyl.apply_symm_apply _)] at h1
        change S.F_self _ ≤ 9 / 4; rw [← h1]; exact z.2.2⟩
      invFun := fun w => ⟨(eCyl w.1).1, (eCyl w.1).2.1, by rw [hF_ext_eq]; exact w.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (eCyl (eCyl.symm _)).1 = z.1
        exact congrArg (Subtype.val : {w : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C_col w ∧ FExt S C_col w ≤ 11 / 2} → CappedExt U)
          (eCyl.apply_symm_apply _)
      right_inv := fun w => Subtype.ext (eCyl.symm_apply_apply w.1)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact eCyl.symm.continuous.comp (by apply Continuous.subtype_mk; exact continuous_subtype_val)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (eCyl.continuous.comp continuous_subtype_val) }
  let eColW : {z : CappedExt U // FExt S C_col z ∈ Set.Icc (9 / 4 : ℝ) (5 / 2)} ≃ₜ collarSet :=
    { toFun := fun z => ⟨eCyl.symm ⟨z.1, (by norm_num : (-1 / 2 : ℝ) ≤ 9 / 4).trans z.2.1,
        z.2.2.trans (by norm_num)⟩, by
        have h1 := hF_ext_eq (eCyl.symm ⟨z.1, (by norm_num : (-1 / 2 : ℝ) ≤ 9 / 4).trans z.2.1,
          z.2.2.trans (by norm_num)⟩)
        rw [show (eCyl (eCyl.symm _)).1 = z.1 from congrArg Subtype.val (eCyl.apply_symm_apply _)] at h1
        change 9 / 4 ≤ S.F_self _ ∧ S.F_self _ ≤ 5 / 2; rw [← h1]; exact z.2⟩
      invFun := fun w => ⟨(eCyl w.1).1, by rw [hF_ext_eq]; exact w.2.1, by rw [hF_ext_eq]; exact w.2.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (eCyl (eCyl.symm _)).1 = z.1
        exact congrArg (Subtype.val : {w : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C_col w ∧ FExt S C_col w ≤ 11 / 2} → CappedExt U)
          (eCyl.apply_symm_apply _)
      right_inv := fun w => Subtype.ext (eCyl.symm_apply_apply w.1)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact eCyl.symm.continuous.comp (by apply Continuous.subtype_mk; exact continuous_subtype_val)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (eCyl.continuous.comp continuous_subtype_val) }
  let eHiW : {z : CappedExt U // (5 / 2 : ℝ) ≤ FExt S C_col z ∧ FExt S C_col z ≤ 11 / 2} ≃ₜ upperSet :=
    { toFun := fun z => ⟨eCyl.symm ⟨z.1, (by norm_num : (-1 / 2 : ℝ) ≤ 5 / 2).trans z.2.1, z.2.2⟩, by
        have h1 := hF_ext_eq (eCyl.symm ⟨z.1, (by norm_num : (-1 / 2 : ℝ) ≤ 5 / 2).trans z.2.1, z.2.2⟩)
        rw [show (eCyl (eCyl.symm _)).1 = z.1 from congrArg Subtype.val (eCyl.apply_symm_apply _)] at h1
        change 5 / 2 ≤ S.F_self _; rw [← h1]; exact z.2.1⟩
      invFun := fun w => ⟨(eCyl w.1).1, by rw [hF_ext_eq]; exact w.2, (eCyl w.1).2.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (eCyl (eCyl.symm _)).1 = z.1
        exact congrArg (Subtype.val : {w : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C_col w ∧ FExt S C_col w ≤ 11 / 2} → CappedExt U)
          (eCyl.apply_symm_apply _)
      right_inv := fun w => Subtype.ext (eCyl.symm_apply_apply w.1)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact eCyl.symm.continuous.comp (by apply Continuous.subtype_mk; exact continuous_subtype_val)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (eCyl.continuous.comp continuous_subtype_val) }
  -- Step 6: Build `C : CobordismMiddleCollar` and `U_bot : UpperBottomCollar C`!
  let colHomeo : collarSet ≃ₜ (M_mid × unitInterval) :=
    (eColW.symm.trans S_col.stripHomeo).trans (e94Mid.prodCongr (Homeomorph.refl unitInterval))
  let C_mid : CobordismMiddleCollar (CappedCylinder U) M_mid :=
    { lower := lowerSet
      collar := collarSet
      upper := upperSet
      isClosed_lower := isClosed_le S.F_self_continuous continuous_const
      isClosed_collar := (isClosed_le continuous_const S.F_self_continuous).inter
        (isClosed_le S.F_self_continuous continuous_const)
      isClosed_upper := isClosed_le continuous_const S.F_self_continuous
      cover := by
        ext w; simp only [Set.mem_union, Set.mem_univ, iff_true, lowerSet, collarSet, upperSet, Set.mem_ofPred_eq]
        by_cases h1 : S.F_self w ≤ 9 / 4
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : S.F_self w ≤ 5 / 2
          · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (le_of_not_ge h2)
      disjoint_lower_upper := Set.disjoint_left.mpr fun w h1 h2 => by
        change S.F_self w ≤ 9 / 4 at h1; change 5 / 2 ≤ S.F_self w at h2; linarith
      collarHomeo := colHomeo
      inter_lower_collar := fun x => by
        change S.F_self x.1 ≤ 9 / 4 ↔ (S_col.stripHomeo (eColW.symm x)).2 = 0
        rw [Subtype.ext_iff, S_col.stripHomeo_snd]
        change S.F_self x.1 ≤ 9 / 4 ↔ (FExt S C_col (eCyl x.1).1 - 9 / 4) / (5 / 2 - 9 / 4) = 0
        rw [hF_ext_eq x.1, div_eq_zero_iff]
        constructor
        · intro hle; left; linarith [x.2.1]
        · rintro (h0 | hden)
          · linarith
          · norm_num at hden
      inter_upper_collar := fun x => by
        change 5 / 2 ≤ S.F_self x.1 ↔ (S_col.stripHomeo (eColW.symm x)).2 = 1
        rw [S_col.stripHomeo_top_iff]
        change 5 / 2 ≤ S.F_self x.1 ↔ FExt S C_col (eCyl x.1).1 = 5 / 2
        rw [hF_ext_eq x.1]
        constructor <;> intro h <;> linarith [x.2.2] }
  let uColSet : Set C_mid.upper := {w : C_mid.upper | S.F_self w.1 ≤ 21 / 8}
  let uCoreSet : Set C_mid.upper := {w : C_mid.upper | 21 / 8 ≤ S.F_self w.1}
  let eUColW : {z : CappedExt U // FExt S C_col z ∈ Set.Icc (5 / 2 : ℝ) (21 / 8)} ≃ₜ uColSet :=
    { toFun := fun z =>
        let w := eCyl.symm ⟨z.1, (by norm_num : (-1 / 2 : ℝ) ≤ 5 / 2).trans z.2.1, z.2.2.trans (by norm_num)⟩
        have hF : S.F_self w = FExt S C_col z.1 := by
          rw [← hF_ext_eq w, show (eCyl w).1 = z.1 from congrArg Subtype.val (eCyl.apply_symm_apply _)]
        ⟨⟨w, by change 5 / 2 ≤ S.F_self w; rw [hF]; exact z.2.1⟩, by change S.F_self w ≤ 21 / 8; rw [hF]; exact z.2.2⟩
      invFun := fun w => ⟨(eCyl w.1.1).1, by rw [hF_ext_eq]; exact w.1.2, by rw [hF_ext_eq]; exact w.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        change (eCyl (eCyl.symm _)).1 = z.1
        exact congrArg (Subtype.val : {w : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C_col w ∧ FExt S C_col w ≤ 11 / 2} → CappedExt U)
          (eCyl.apply_symm_apply _)
      right_inv := fun w => Subtype.ext (Subtype.ext (eCyl.symm_apply_apply w.1.1))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact eCyl.symm.continuous.comp (by apply Continuous.subtype_mk; exact continuous_subtype_val)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (eCyl.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) }
  let uColHomeo : uColSet ≃ₜ (M_mid × unitInterval) :=
    (eUColW.symm.trans S_ucol.stripHomeo).trans (eMid.prodCongr (Homeomorph.refl unitInterval))
  have hcol_symm_one : ∀ m : M_mid, (C_mid.collarHomeo.symm (m, 1)).1 = m.1.1 := fun m => by
    apply eCyl.injective; apply Subtype.ext
    change (eCyl (eCyl.symm _)).1 = (eCyl m.1.1).1
    rw [show (eCyl (eCyl.symm _)).1 = (S_col.stripHomeo.symm (S_col.levelHomeo.symm (eMid.symm m), 1)).1 from
      congrArg Subtype.val (eCyl.apply_symm_apply _)]
    rw [S_col.stripHomeo_symm_val]
    have h1 : S_col.Φ (5 / 2 - 9 / 4) (S_col.levelHomeo.symm (eMid.symm m)).1 =
        (S_col.levelHomeo (S_col.levelHomeo.symm (eMid.symm m))).1 :=
      (S_col.levelHomeo_val (S_col.levelHomeo.symm (eMid.symm m))).symm
    change S_col.Φ ((1 : ℝ) * (5 / 2 - 9 / 4)) (S_col.levelHomeo.symm (eMid.symm m)).1 = (eCyl m.1.1).1
    rw [show (1 : ℝ) * (5 / 2 - 9 / 4) = 5 / 2 - 9 / 4 by ring, h1, S_col.levelHomeo.apply_symm_apply]
    exact CappedExt.ext rfl
  have huCol_symm_zero : ∀ m : M_mid, ((uColHomeo.symm (m, 0)).1 : C_mid.upper).1 = m.1.1 := fun m => by
    apply eCyl.injective; apply Subtype.ext
    change (eCyl (eCyl.symm _)).1 = (eCyl m.1.1).1
    rw [show (eCyl (eCyl.symm _)).1 = (S_ucol.stripHomeo.symm (eMid.symm m, 0)).1 from
      congrArg Subtype.val (eCyl.apply_symm_apply _)]
    rw [S_ucol.stripHomeo_symm_val]
    change S_ucol.Φ ((0 : ℝ) * (21 / 8 - 5 / 2)) (eMid.symm m).1 = (eCyl m.1.1).1
    rw [zero_mul, S_ucol.Φ_zero (eMid.symm m).1 (by rw [(eMid.symm m).2]) (by rw [(eMid.symm m).2]; norm_num)]
    exact CappedExt.ext rfl
  let U_bot : UpperBottomCollar C_mid :=
    { uCol := uColSet
      uCore := uCoreSet
      isClosed_uCol := isClosed_le (S.F_self_continuous.comp continuous_subtype_val) continuous_const
      isClosed_uCore := isClosed_le continuous_const (S.F_self_continuous.comp continuous_subtype_val)
      cover_upper := by
        ext w; simp only [Set.mem_union, Set.mem_univ, iff_true, uColSet, uCoreSet, Set.mem_ofPred_eq]
        exact le_total (S.F_self w.1) (21 / 8)
      uColHomeo := uColHomeo
      inter_collar_uCol := fun x hx => by
        have hF52 : S.F_self x.1 = 5 / 2 := le_antisymm x.2.2 hx
        have hu : (⟨x.1, hx⟩ : C_mid.upper) ∈ uColSet := by change S.F_self x.1 ≤ 21 / 8; linarith
        refine ⟨hu, ?_⟩
        have hx_m : (C_mid.collarHomeo x).2 = 1 := (C_mid.inter_upper_collar x).mp hx
        have hx_eq : x.1 = ((C_mid.collarHomeo x).1 : M_mid).1.1 := by
          have h1 := hcol_symm_one (C_mid.collarHomeo x).1
          rw [← hx_m, Prod.mk.eta, C_mid.collarHomeo.symm_apply_apply] at h1
          exact h1
        apply uColHomeo.symm.injective
        rw [uColHomeo.symm_apply_apply]
        apply Subtype.ext; apply Subtype.ext
        exact hx_eq.trans (huCol_symm_zero (C_mid.collarHomeo x).1).symm
      uCol_zero_mem_collar := fun m => (huCol_symm_zero m).trans (hcol_symm_one m).symm
      inter_uCol_uCore := fun y => by
        change 21 / 8 ≤ S.F_self y.1.1 ↔ (S_ucol.stripHomeo (eUColW.symm y)).2 = 1
        rw [S_ucol.stripHomeo_top_iff]
        change 21 / 8 ≤ S.F_self y.1.1 ↔ FExt S C_col (eCyl y.1.1).1 = 21 / 8
        rw [hF_ext_eq y.1.1]
        have hy2 : S.F_self y.1.1 ≤ 21 / 8 := y.2
        constructor <;> intro h <;> linarith
      collar_disjoint_uCore := fun x hx hcore => by
        change 21 / 8 ≤ S.F_self x.1 at hcore
        linarith [x.2.2] }
  -- Step 7: Transport `P_lo` and `P_hi` onto `(C_mid.lower, P, M_mid)` and `(C_mid.upper, M_mid, U_open)`!
  let eColLoSet : (eLoW '' P_lo.lo.collarLo) ≃ₜ P_lo.lo.collarLo :=
    { toFun := fun x => ⟨eLoW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eLoW.symm_apply_apply]⟩
      invFun := fun y => ⟨eLoW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eLoW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eLoW.symm_apply_apply y.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eLoW.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eLoW.continuous.comp continuous_subtype_val }
  let eH2Set : ∀ i : Σ n : ℕ, Fin (S.slabCount 2 n), (eLoW '' P_lo.lo.H2 (eIdx2 i)) ≃ₜ P_lo.lo.H2 (eIdx2 i) := fun i =>
    { toFun := fun x => ⟨eLoW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eLoW.symm_apply_apply]⟩
      invFun := fun y => ⟨eLoW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eLoW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eLoW.symm_apply_apply y.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eLoW.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eLoW.continuous.comp continuous_subtype_val }
  let eASet : ∀ i : Σ n : ℕ, Fin (S.slabCount 2 n), P_lo.lo.A (eIdx2 i) ≃ₜ (eBot '' P_lo.lo.A (eIdx2 i)) := fun i =>
    { toFun := fun x => ⟨eBot x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eBot.symm y.1, by rcases y.2 with ⟨z, hz, hEq⟩; rwa [← hEq, eBot.symm_apply_apply]⟩
      left_inv := fun x => Subtype.ext (eBot.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eBot.apply_symm_apply y.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eBot.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eBot.symm.continuous.comp continuous_subtype_val }
  let lo_cob : Lower2HandleCobordism5D C_mid.lower P M_mid (Σ n : ℕ, Fin (S.slabCount 2 n)) :=
    { collarLo := eLoW '' P_lo.lo.collarLo
      isClosed_collarLo := eLoW.isClosedMap _ P_lo.lo.isClosed_collarLo
      collarLoHomeo := (eColLoSet.trans P_lo.lo.collarLoHomeo).trans (eBot.prodCongr (Homeomorph.refl _))
      H2 := fun i => eLoW '' P_lo.lo.H2 (eIdx2 i)
      isClosed_H2 := fun i => eLoW.isClosedMap _ (P_lo.lo.isClosed_H2 (eIdx2 i))
      disjoint_H2 := fun i₁ i₂ hne =>
        Set.disjoint_image_of_injective eLoW.injective (P_lo.lo.disjoint_H2 (eIdx2.injective.ne hne))
      locallyFinite_H2 := fun w => by
        obtain ⟨O, hO, hOfin⟩ := P_lo.lo.locallyFinite_H2 (eLoW.symm w)
        refine ⟨eLoW.symm ⁻¹' O, eLoW.symm.continuous.continuousAt.preimage_mem_nhds hO,
          (hOfin.preimage eIdx2.injective.injOn).subset fun i hi => ?_⟩
        rcases hi with ⟨x, ⟨y, hy, rfl⟩, hxO⟩; exact ⟨y, hy, by simpa using hxO⟩
      h2Chart := fun i => (eH2Set i).trans (P_lo.lo.h2Chart (eIdx2 i))
      cover_lo := by
        ext w; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
        have hm : eLoW.symm w ∈ P_lo.lo.collarLo ∪ ⋃ p, P_lo.lo.H2 p := P_lo.lo.cover_lo.symm ▸ Set.mem_univ _
        rcases hm with hc | hH
        · exact Or.inl ⟨eLoW.symm w, hc, eLoW.apply_symm_apply w⟩
        · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hH
          exact Or.inr ⟨eIdx2.symm p, eLoW.symm w, by rwa [eIdx2.apply_symm_apply], eLoW.apply_symm_apply w⟩
      A := fun i => eBot '' P_lo.lo.A (eIdx2 i)
      isClosed_A := fun i => eBot.isClosedMap _ (P_lo.lo.isClosed_A (eIdx2 i))
      disjoint_A := fun i₁ i₂ hne =>
        Set.disjoint_image_of_injective eBot.injective (P_lo.lo.disjoint_A (eIdx2.injective.ne hne))
      locallyFinite_A := fun x => by
        obtain ⟨O, hO, hOfin⟩ := P_lo.lo.locallyFinite_A (eBot.symm x)
        refine ⟨eBot.symm ⁻¹' O, eBot.symm.continuous.continuousAt.preimage_mem_nhds hO,
          (hOfin.preimage eIdx2.injective.injOn).subset fun i hi => ?_⟩
        rcases hi with ⟨z, ⟨y, hy, rfl⟩, hzO⟩; exact ⟨y, hy, by simpa using hzO⟩
      attach2 := fun i => (P_lo.lo.attach2 (eIdx2 i)).trans (eASet i)
      h2_attach_eq := fun i q => by
        change eLoW ((P_lo.lo.h2Chart (eIdx2 i)).symm ⟨q.1, q.2.1⟩).1 =
          eLoW (P_lo.lo.collarLoHomeo.symm (eBot.symm (eBot (P_lo.lo.attach2 (eIdx2 i) q).1), ⟨1 / 3, by norm_num, le_rfl⟩)).1
        rw [eBot.symm_apply_apply]
        exact congrArg eLoW (P_lo.lo.h2_attach_eq (eIdx2 i) q)
      topEmb := fun m => eLoW (P_lo.lo.topEmb (e94Mid.symm m))
      continuous_topEmb := eLoW.continuous.comp (P_lo.lo.continuous_topEmb.comp e94Mid.symm.continuous)
      belt2 := fun i q => e94Mid (P_lo.lo.belt2 (eIdx2 i) q)
      continuous_belt2 := fun i => e94Mid.continuous.comp (P_lo.lo.continuous_belt2 (eIdx2 i))
      topEmb_belt2 := fun i q => by
        change eLoW (P_lo.lo.topEmb (e94Mid.symm (e94Mid (P_lo.lo.belt2 (eIdx2 i) q)))) =
          eLoW ((P_lo.lo.h2Chart (eIdx2 i)).symm ⟨q.1, q.2.1⟩).1
        rw [e94Mid.symm_apply_apply]
        exact congrArg eLoW (P_lo.lo.topEmb_belt2 (eIdx2 i) q) }
  let eColHiSet : (eHiW '' P_hi.hi.collarHi) ≃ₜ P_hi.hi.collarHi :=
    { toFun := fun x => ⟨eHiW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eHiW.symm_apply_apply]⟩
      invFun := fun y => ⟨eHiW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eHiW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eHiW.symm_apply_apply y.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eHiW.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eHiW.continuous.comp continuous_subtype_val }
  let eH3Set : ∀ j : Σ m : ℕ, Fin (S.slabCount 3 m), (eHiW '' P_hi.hi.H3 (eIdx3 j)) ≃ₜ P_hi.hi.H3 (eIdx3 j) := fun j =>
    { toFun := fun x => ⟨eHiW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eHiW.symm_apply_apply]⟩
      invFun := fun y => ⟨eHiW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eHiW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eHiW.symm_apply_apply y.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eHiW.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eHiW.continuous.comp continuous_subtype_val }
  let eCSet : ∀ j : Σ m : ℕ, Fin (S.slabCount 3 m), P_hi.hi.C (eIdx3 j) ≃ₜ (eMid '' P_hi.hi.C (eIdx3 j)) := fun j =>
    { toFun := fun x => ⟨eMid x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eMid.symm y.1, by rcases y.2 with ⟨z, hz, hEq⟩; rwa [← hEq, eMid.symm_apply_apply]⟩
      left_inv := fun x => Subtype.ext (eMid.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eMid.apply_symm_apply y.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eMid.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eMid.symm.continuous.comp continuous_subtype_val }
  let hi_cob : Upper3HandleCobordism5D C_mid.upper M_mid (⟨U, hU⟩ : TopologicalSpace.Opens P) (Σ m : ℕ, Fin (S.slabCount 3 m)) :=
    { collarHi := eHiW '' P_hi.hi.collarHi
      isClosed_collarHi := eHiW.isClosedMap _ P_hi.hi.isClosed_collarHi
      collarHiHomeo := (eColHiSet.trans P_hi.hi.collarHiHomeo).trans (eTop.prodCongr (Homeomorph.refl unitInterval))
      H3 := fun j => eHiW '' P_hi.hi.H3 (eIdx3 j)
      isClosed_H3 := fun j => eHiW.isClosedMap _ (P_hi.hi.isClosed_H3 (eIdx3 j))
      disjoint_H3 := fun j₁ j₂ hne =>
        Set.disjoint_image_of_injective eHiW.injective (P_hi.hi.disjoint_H3 (eIdx3.injective.ne hne))
      locallyFinite_H3 := fun w => by
        obtain ⟨O, hO, hOfin⟩ := P_hi.hi.locallyFinite_H3 (eHiW.symm w)
        refine ⟨eHiW.symm ⁻¹' O, eHiW.symm.continuous.continuousAt.preimage_mem_nhds hO,
          (hOfin.preimage eIdx3.injective.injOn).subset fun j hj => ?_⟩
        rcases hj with ⟨x, ⟨y, hy, rfl⟩, hxO⟩; exact ⟨y, hy, by simpa using hxO⟩
      h3Chart := fun j => (eH3Set j).trans (P_hi.hi.h3Chart (eIdx3 j))
      cover_hi := by
        ext w; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
        have hm : eHiW.symm w ∈ P_hi.hi.collarHi ∪ ⋃ p, P_hi.hi.H3 p := P_hi.hi.cover_hi.symm ▸ Set.mem_univ _
        rcases hm with hc | hH
        · exact Or.inl ⟨eHiW.symm w, hc, eHiW.apply_symm_apply w⟩
        · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hH
          exact Or.inr ⟨eIdx3.symm p, eHiW.symm w, by rwa [eIdx3.apply_symm_apply], eHiW.apply_symm_apply w⟩
      C := fun j => eMid '' P_hi.hi.C (eIdx3 j)
      isClosed_C := fun j => eMid.isClosedMap _ (P_hi.hi.isClosed_C (eIdx3 j))
      disjoint_C := fun j₁ j₂ hne =>
        Set.disjoint_image_of_injective eMid.injective (P_hi.hi.disjoint_C (eIdx3.injective.ne hne))
      locallyFinite_C := fun m => by
        obtain ⟨O, hO, hOfin⟩ := P_hi.hi.locallyFinite_C (eMid.symm m)
        refine ⟨eMid.symm ⁻¹' O, eMid.symm.continuous.continuousAt.preimage_mem_nhds hO,
          (hOfin.preimage eIdx3.injective.injOn).subset fun j hj => ?_⟩
        rcases hj with ⟨z, ⟨y, hy, rfl⟩, hzO⟩; exact ⟨y, hy, by simpa using hzO⟩
      attach3 := fun j => (P_hi.hi.attach3 (eIdx3 j)).trans (eCSet j)
      botEmb := fun m => eHiW (P_hi.hi.botEmb (eMid.symm m))
      continuous_botEmb := eHiW.continuous.comp (P_hi.hi.continuous_botEmb.comp eMid.symm.continuous)
      botEmb_attach3 := fun j q => by
        change eHiW (P_hi.hi.botEmb (eMid.symm (eMid (P_hi.hi.attach3 (eIdx3 j) q).1))) =
          eHiW ((P_hi.hi.h3Chart (eIdx3 j)).symm ⟨q.1, q.2.1⟩).1
        rw [eMid.symm_apply_apply]
        exact congrArg eHiW (P_hi.hi.botEmb_attach3 (eIdx3 j) q) }
  -- Step 8: Transport `loFlow`, `hiBelt3`, `hiFlow`, `loTube`, `hiTube`, `beltAnn`, `attAnn`!
  have hDomLoA_iff : ∀ x : P,
      x ∈ ((⋃ i, (fun q : ModelA2 => (lo_cob.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set P) ↔
      eBot.symm x ∈ ((⋃ p, T_lo.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set {z : CappedExt U // FExt S C_col z = -1 / 2}) := fun x => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnotB, hEq⟩
      refine ⟨eIdx2 i, q, hnotB, ?_⟩
      change T_lo.attach2Map (eIdx2 i) q = eBot.symm x
      rw [← P_lo.attach2_val, ← hEq]; exact (eBot.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotB, hEq⟩
      refine ⟨eIdx2.symm p, q, hnotB, ?_⟩
      change eBot (P_lo.lo.attach2 (eIdx2 (eIdx2.symm p)) q).1 = x
      rw [eIdx2.apply_symm_apply, P_lo.attach2_val, hEq, eBot.apply_symm_apply]
  have hDomLoB_iff : ∀ m : M_mid,
      m ∈ ((⋃ i, lo_cob.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) ↔
      e94Mid.symm m ∈ ((⋃ p, T_lo.belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set {z : CappedExt U // FExt S C_col z = 9 / 4}) := fun m => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnotA, hEq⟩
      refine ⟨eIdx2 i, q, hnotA, ?_⟩
      rw [← P_lo.belt2_eq]; change P_lo.lo.belt2 (eIdx2 i) q = e94Mid.symm m
      rw [← hEq]; exact (e94Mid.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotA, hEq⟩
      refine ⟨eIdx2.symm p, q, hnotA, ?_⟩
      change e94Mid (P_lo.lo.belt2 (eIdx2 (eIdx2.symm p)) q) = m
      rw [eIdx2.apply_symm_apply, P_lo.belt2_eq, hEq, e94Mid.apply_symm_apply]
  let eDomLoA : ((⋃ i, (fun q : ModelA2 => (lo_cob.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set P) ≃ₜ
      ((⋃ p, T_lo.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set {z : CappedExt U // FExt S C_col z = -1 / 2}) :=
    { toFun := fun x => ⟨eBot.symm x.1, (hDomLoA_iff x.1).mp x.2⟩
      invFun := fun x => ⟨eBot x.1, (hDomLoA_iff (eBot x.1)).mpr (by rw [eBot.symm_apply_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (eBot.apply_symm_apply x.1)
      right_inv := fun x => Subtype.ext (eBot.symm_apply_apply x.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eBot.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eBot.continuous.comp continuous_subtype_val }
  let eDomLoB : ((⋃ p, T_lo.belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set {z : CappedExt U // FExt S C_col z = 9 / 4}) ≃ₜ
      ((⋃ i, lo_cob.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) :=
    { toFun := fun m => ⟨e94Mid m.1, (hDomLoB_iff (e94Mid m.1)).mpr (by rw [e94Mid.symm_apply_apply]; exact m.2)⟩
      invFun := fun m => ⟨e94Mid.symm m.1, (hDomLoB_iff m.1).mp m.2⟩
      left_inv := fun m => Subtype.ext (e94Mid.symm_apply_apply m.1)
      right_inv := fun m => Subtype.ext (e94Mid.apply_symm_apply m.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact e94Mid.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact e94Mid.symm.continuous.comp continuous_subtype_val }
  let loFlow := (eDomLoA.trans T_lo.loFlow).trans eDomLoB
  let hiBelt3 : (Σ m : ℕ, Fin (S.slabCount 3 m)) → ModelBelt3 → (⟨U, hU⟩ : TopologicalSpace.Opens P) :=
    fun j q => eTop (P_hi.hiBelt3 (eIdx3 j) q)
  have hDomHiA_iff : ∀ m : M_mid,
      m ∈ ((⋃ j, (fun q : ModelAttach3 => (hi_cob.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ↔
      eMid.symm m ∈ ((⋃ p, (fun q : ModelAttach3 => (P_hi.hi.attach3 p q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ :
        Set {z : CappedExt U // FExt S C_col z = 5 / 2}) := fun m => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnotB, hEq⟩
      refine ⟨eIdx3 j, q, hnotB, ?_⟩
      change (P_hi.hi.attach3 (eIdx3 j) q).1 = eMid.symm m
      rw [← hEq]; exact (eMid.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotB, hEq⟩
      refine ⟨eIdx3.symm p, q, hnotB, ?_⟩
      change eMid (P_hi.hi.attach3 (eIdx3 (eIdx3.symm p)) q).1 = m
      rw [eIdx3.apply_symm_apply, hEq, eMid.apply_symm_apply]
  have hDomHiB_iff : ∀ u : (⟨U, hU⟩ : TopologicalSpace.Opens P),
      u ∈ ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set (⟨U, hU⟩ : TopologicalSpace.Opens P)) ↔
      eTop.symm u ∈ ((⋃ p, P_hi.hiBelt3 p '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ :
        Set {z : CappedExt U // FExt S C_col z = 11 / 2}) := fun u => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnotA, hEq⟩
      refine ⟨eIdx3 j, q, hnotA, ?_⟩
      change P_hi.hiBelt3 (eIdx3 j) q = eTop.symm u
      rw [← hEq]; exact (eTop.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotA, hEq⟩
      refine ⟨eIdx3.symm p, q, hnotA, ?_⟩
      change eTop (P_hi.hiBelt3 (eIdx3 (eIdx3.symm p)) q) = u
      rw [eIdx3.apply_symm_apply, hEq, eTop.apply_symm_apply]
  let eDomHiA : ((⋃ j, (fun q : ModelAttach3 => (hi_cob.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ≃ₜ
      ((⋃ p, (fun q : ModelAttach3 => (P_hi.hi.attach3 p q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ :
        Set {z : CappedExt U // FExt S C_col z = 5 / 2}) :=
    { toFun := fun m => ⟨eMid.symm m.1, (hDomHiA_iff m.1).mp m.2⟩
      invFun := fun m => ⟨eMid m.1, (hDomHiA_iff (eMid m.1)).mpr (by rw [eMid.symm_apply_apply]; exact m.2)⟩
      left_inv := fun m => Subtype.ext (eMid.apply_symm_apply m.1)
      right_inv := fun m => Subtype.ext (eMid.symm_apply_apply m.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eMid.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eMid.continuous.comp continuous_subtype_val }
  let eDomHiB : ((⋃ p, P_hi.hiBelt3 p '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ :
        Set {z : CappedExt U // FExt S C_col z = 11 / 2}) ≃ₜ
      ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set (⟨U, hU⟩ : TopologicalSpace.Opens P)) :=
    { toFun := fun u => ⟨eTop u.1, (hDomHiB_iff (eTop u.1)).mpr (by rw [eTop.symm_apply_apply]; exact u.2)⟩
      invFun := fun u => ⟨eTop.symm u.1, (hDomHiB_iff u.1).mp u.2⟩
      left_inv := fun u => Subtype.ext (eTop.symm_apply_apply u.1)
      right_inv := fun u => Subtype.ext (eTop.apply_symm_apply u.1)
      continuous_toFun := by apply Continuous.subtype_mk; exact eTop.continuous.comp continuous_subtype_val
      continuous_invFun := by apply Continuous.subtype_mk; exact eTop.symm.continuous.comp continuous_subtype_val }
  let hiFlow := (eDomHiA.trans P_hi.hiFlow).trans eDomHiB
  let loTube : (Σ n : ℕ, Fin (S.slabCount 2 n)) → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → M_mid :=
    fun i p => e94Mid (T_lo.loTube (eIdx2 i) p)
  let hiTube : (Σ m : ℕ, Fin (S.slabCount 3 m)) → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid :=
    fun j p => eMid (P_hi.hiTube (eIdx3 j) p)
  let beltAnn : (Σ n : ℕ, Fin (S.slabCount 2 n)) → AnnularCInfFramedSphere M_mid ∅ :=
    fun i => (T_lo.beltAnn (eIdx2 i)).compDiffeo e94Mid he94Mid_sm
  let attAnn : (Σ m : ℕ, Fin (S.slabCount 3 m)) → AnnularCInfFramedSphere M_mid ∅ :=
    fun j => (P_hi.attAnn (eIdx3 j)).compDiffeo eMid heMid_sm.1
  -- Step 9: Assemble `R : Regular23HandleCobordism5D`!
  let R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (S.slabCount 2 n)) (Σ m : ℕ, Fin (S.slabCount 3 m)) :=
    { C := C_mid
      U_bot := U_bot
      lo := lo_cob
      hi := hi_cob
      lo_top_eq := fun m => by
        apply eCyl.injective; apply Subtype.ext
        change (eCyl (eCyl.symm _)).1 = (eCyl (eCyl.symm _)).1
        rw [show (eCyl (eCyl.symm _)).1 = (P_lo.lo.topEmb (e94Mid.symm m)).1 from congrArg Subtype.val (eCyl.apply_symm_apply _),
          show (eCyl (eCyl.symm _)).1 = (S_col.stripHomeo.symm (S_col.levelHomeo.symm (eMid.symm m), 0)).1 from
            congrArg Subtype.val (eCyl.apply_symm_apply _),
          P_lo.topEmb_val, S_col.stripHomeo_symm_val]
        change (S_col.levelHomeo.symm (eMid.symm m)).1 =
          S_col.Φ ((0 : ℝ) * (5 / 2 - 9 / 4)) (S_col.levelHomeo.symm (eMid.symm m)).1
        rw [zero_mul, S_col.Φ_zero _ (by rw [(S_col.levelHomeo.symm (eMid.symm m)).2])
          (by rw [(S_col.levelHomeo.symm (eMid.symm m)).2]; norm_num)]
      hi_bot_eq := fun m => by
        apply Subtype.ext
        rw [huCol_symm_zero m]
        apply eCyl.injective; apply Subtype.ext
        change (eCyl (eCyl.symm _)).1 = (eCyl m.1.1).1
        rw [show (eCyl (eCyl.symm _)).1 = (P_hi.hi.botEmb (eMid.symm m)).1 from congrArg Subtype.val (eCyl.apply_symm_apply _),
          P_hi.botEmb_val]
        exact CappedExt.ext rfl
      loFlow := loFlow
      loFlow_collar := fun m => by
        change (eLoW (P_lo.lo.topEmb (e94Mid.symm (e94Mid (T_lo.loFlow (eDomLoA m)).1)))).1 =
          (eLoW (P_lo.lo.collarLoHomeo.symm (eBot.symm m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1).1
        rw [e94Mid.symm_apply_apply]
        exact congrArg (fun z => (eLoW z).1) (P_lo.loFlow_collar (eDomLoA m))
      loFlow_corner := fun i q hB hm => by
        change e94Mid (T_lo.loFlow (eDomLoA ⟨eBot (P_lo.lo.attach2 (eIdx2 i) q).1, hm⟩)).1 =
          e94Mid (P_lo.lo.belt2 (eIdx2 i) ⟨q.1, hB⟩)
        apply congrArg e94Mid
        rw [P_lo.belt2_eq]
        have heq_a : eDomLoA ⟨eBot (P_lo.lo.attach2 (eIdx2 i) q).1, hm⟩ =
            ⟨T_lo.attach2Map (eIdx2 i) q, by
              have h := (hDomLoA_iff _).mp hm
              change eBot.symm (eBot (P_lo.lo.attach2 (eIdx2 i) q).1) ∈ _ at h
              rwa [eBot.symm_apply_apply, P_lo.attach2_val] at h⟩ :=
          Subtype.ext (by
            have h1 : eBot.symm (eBot (P_lo.lo.attach2 (eIdx2 i) q).1) = T_lo.attach2Map (eIdx2 i) q := by
              rw [eBot.symm_apply_apply, P_lo.attach2_val]
            exact h1)
        rw [heq_a]
        exact T_lo.loFlow_corner (eIdx2 i) q hB _
      lo_inter_collar_H2 := fun i x t q hEq => by
        have hEq' : (P_lo.lo.collarLoHomeo.symm (eBot.symm x, t)).1 = ((P_lo.lo.h2Chart (eIdx2 i)).symm q).1 :=
          eLoW.injective hEq
        obtain ⟨hA, ht, hx_eq⟩ := P_lo.lo_inter_collar_H2 (eIdx2 i) (eBot.symm x) t q hEq'
        refine ⟨hA, ht, ?_⟩
        change x = eBot (P_lo.lo.attach2 (eIdx2 i) ⟨q.1, hA⟩).1
        rw [← hx_eq, eBot.apply_symm_apply]
      lo_inter_top_collar := fun x t m hEq => by
        have hEq' : (P_lo.lo.collarLoHomeo.symm (eBot.symm x, t)).1 = P_lo.lo.topEmb (e94Mid.symm m) :=
          eLoW.injective hEq
        obtain ⟨ht, hx_dom, hm_eq⟩ := P_lo.lo_inter_top_collar (eBot.symm x) t (e94Mid.symm m) hEq'
        refine ⟨ht, (hDomLoA_iff x).mpr hx_dom, ?_⟩
        change m = e94Mid (T_lo.loFlow ⟨eBot.symm x, hx_dom⟩).1
        rw [← hm_eq, e94Mid.apply_symm_apply]
      lo_inter_top_H2 := fun i m q hEq => by
        have hEq' : P_lo.lo.topEmb (e94Mid.symm m) = ((P_lo.lo.h2Chart (eIdx2 i)).symm q).1 :=
          eLoW.injective hEq
        obtain ⟨hB, hm_eq⟩ := P_lo.lo_inter_top_H2 (eIdx2 i) (e94Mid.symm m) q hEq'
        refine ⟨hB, ?_⟩
        change m = e94Mid (P_lo.lo.belt2 (eIdx2 i) ⟨q.1, hB⟩)
        rw [← hm_eq, e94Mid.apply_symm_apply]
      hiBelt3 := hiBelt3
      continuous_hiBelt3 := fun j => eTop.continuous.comp (P_hi.continuous_hiBelt3 (eIdx3 j))
      injective_hiBelt3 := fun j q₁ q₂ h => P_hi.injective_hiBelt3 (eIdx3 j) (eTop.injective h)
      disjoint_hiBelt3 := fun j₁ j₂ hne => by
        change Disjoint _ _; rw [Set.disjoint_left]; rintro u ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
        exact Set.disjoint_left.mp (P_hi.disjoint_hiBelt3 (eIdx3.injective.ne hne)) ⟨q₁, rfl⟩ ⟨q₂, eTop.injective hEq⟩
      locallyFinite_hiBelt3 := fun u => by
        obtain ⟨O, hO, hOfin⟩ := P_hi.locallyFinite_hiBelt3 (eTop.symm u)
        refine ⟨eTop.symm ⁻¹' O, eTop.symm.continuous.continuousAt.preimage_mem_nhds hO,
          (hOfin.preimage eIdx3.injective.injOn).subset fun j hj => ?_⟩
        rcases hj with ⟨z, ⟨q, rfl⟩, hzO⟩; exact ⟨P_hi.hiBelt3 (eIdx3 j) q, ⟨q, rfl⟩, by simpa [hiBelt3] using hzO⟩
      hiBelt3_collar := fun j q => by
        change eHiW (P_hi.hi.collarHiHomeo.symm (eTop.symm (eTop (P_hi.hiBelt3 (eIdx3 j) q)), 0)).1 =
          eHiW ((P_hi.hi.h3Chart (eIdx3 j)).symm ⟨q.1, q.2.1⟩).1
        rw [eTop.symm_apply_apply]
        exact congrArg eHiW (P_hi.hiBelt3_collar (eIdx3 j) q)
      hiFlow := hiFlow
      hiFlow_collar := fun m => by
        change eHiW (P_hi.hi.collarHiHomeo.symm (eTop.symm (eTop (P_hi.hiFlow (eDomHiA m)).1), 0)).1 =
          eHiW (P_hi.hi.botEmb (eMid.symm m.1))
        rw [eTop.symm_apply_apply]
        exact congrArg eHiW (P_hi.hiFlow_collar (eDomHiA m))
      hiFlow_corner := fun j q hB hm => by
        change eTop (P_hi.hiFlow (eDomHiA ⟨eMid (P_hi.hi.attach3 (eIdx3 j) q).1, hm⟩)).1 =
          eTop (P_hi.hiBelt3 (eIdx3 j) ⟨q.1, hB⟩)
        apply congrArg eTop
        have heq_a : eDomHiA ⟨eMid (P_hi.hi.attach3 (eIdx3 j) q).1, hm⟩ =
            ⟨(P_hi.hi.attach3 (eIdx3 j) q).1, by
              have h := (hDomHiA_iff _).mp hm
              change eMid.symm (eMid (P_hi.hi.attach3 (eIdx3 j) q).1) ∈ _ at h
              rwa [eMid.symm_apply_apply] at h⟩ :=
          Subtype.ext (eMid.symm_apply_apply _)
        rw [heq_a]
        exact P_hi.hiFlow_corner (eIdx3 j) q hB _
      hi_inter_collar_H3 := fun j u s q hEq => by
        have hEq' : (P_hi.hi.collarHiHomeo.symm (eTop.symm u, s)).1 = ((P_hi.hi.h3Chart (eIdx3 j)).symm q).1 :=
          eHiW.injective hEq
        obtain ⟨hB, hs, hu_eq⟩ := P_hi.hi_inter_collar_H3 (eIdx3 j) (eTop.symm u) s q hEq'
        refine ⟨hB, hs, ?_⟩
        change u = eTop (P_hi.hiBelt3 (eIdx3 j) ⟨q.1, hB⟩)
        rw [← hu_eq, eTop.apply_symm_apply]
      hi_inter_bot_collar := fun m u s hEq => by
        have hEq' : P_hi.hi.botEmb (eMid.symm m) = (P_hi.hi.collarHiHomeo.symm (eTop.symm u, s)).1 :=
          eHiW.injective hEq
        obtain ⟨hs, hm_dom, hu_eq⟩ := P_hi.hi_inter_bot_collar (eMid.symm m) (eTop.symm u) s hEq'
        refine ⟨hs, (hDomHiA_iff m).mpr hm_dom, ?_⟩
        change u = eTop (P_hi.hiFlow ⟨eMid.symm m, hm_dom⟩).1
        rw [← hu_eq, eTop.apply_symm_apply]
      hi_inter_bot_H3 := fun j m q hEq => by
        have hEq' : P_hi.hi.botEmb (eMid.symm m) = ((P_hi.hi.h3Chart (eIdx3 j)).symm q).1 :=
          eHiW.injective hEq
        obtain ⟨hA, hm_eq⟩ := P_hi.hi_inter_bot_H3 (eIdx3 j) (eMid.symm m) q hEq'
        refine ⟨hA, ?_⟩
        change m = eMid (P_hi.hi.attach3 (eIdx3 j) ⟨q.1, hA⟩).1
        rw [← hm_eq, eMid.apply_symm_apply]
      loTube := loTube
      continuous_loTube := fun i => e94Mid.continuous.comp (T_lo.continuous_loTube (eIdx2 i))
      injective_loTube := fun i p₁ p₂ h => T_lo.injective_loTube (eIdx2 i) (e94Mid.injective h)
      disjoint_loTube := fun i₁ i₂ hne => by
        change Disjoint _ _; rw [Set.disjoint_left]; rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
        exact Set.disjoint_left.mp (T_lo.disjoint_loTube (eIdx2.injective.ne hne)) ⟨p₁, rfl⟩ ⟨p₂, e94Mid.injective hEq⟩
      locallyFinite_loTube := fun m => by
        obtain ⟨O, hO, hOfin⟩ := T_lo.locallyFinite_loTube (e94Mid.symm m)
        refine ⟨e94Mid.symm ⁻¹' O, e94Mid.symm.continuous.continuousAt.preimage_mem_nhds hO,
          (hOfin.preimage eIdx2.injective.injOn).subset fun i hi => ?_⟩
        rcases hi with ⟨z, ⟨p, rfl⟩, hzO⟩; exact ⟨T_lo.loTube (eIdx2 i) p, ⟨p, rfl⟩, by simpa [loTube] using hzO⟩
      lo_r₀ := fun _ => 1
      lo_r₀_pos := fun _ => one_pos
      loBelt_eq_loTube := fun i q => by
        change e94Mid (P_lo.lo.belt2 (eIdx2 i) q) = e94Mid (T_lo.loTube (eIdx2 i) _)
        rw [P_lo.belt2_eq]; exact congrArg e94Mid (T_lo.belt2Map_eq_loTube (eIdx2 i) q)
      hiTube := hiTube
      continuous_hiTube := fun j => eMid.continuous.comp (P_hi.continuous_hiTube (eIdx3 j))
      injective_hiTube := fun j p₁ p₂ h => P_hi.injective_hiTube (eIdx3 j) (eMid.injective h)
      disjoint_hiTube := fun j₁ j₂ hne => by
        change Disjoint _ _; rw [Set.disjoint_left]; rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
        exact Set.disjoint_left.mp (P_hi.disjoint_hiTube (eIdx3.injective.ne hne)) ⟨p₁, rfl⟩ ⟨p₂, eMid.injective hEq⟩
      locallyFinite_hiTube := fun m => by
        obtain ⟨O, hO, hOfin⟩ := P_hi.locallyFinite_hiTube (eMid.symm m)
        refine ⟨eMid.symm ⁻¹' O, eMid.symm.continuous.continuousAt.preimage_mem_nhds hO,
          (hOfin.preimage eIdx3.injective.injOn).subset fun j hj => ?_⟩
        rcases hj with ⟨z, ⟨p, rfl⟩, hzO⟩; exact ⟨P_hi.hiTube (eIdx3 j) p, ⟨p, rfl⟩, by simpa [hiTube] using hzO⟩
      hi_r₀ := fun _ => 1
      hi_r₀_pos := fun _ => one_pos
      hiAtt_eq_hiTube := fun j q => by
        change eMid (P_hi.hi.attach3 (eIdx3 j) q).1 = eMid (P_hi.hiTube (eIdx3 j) _)
        exact congrArg eMid (P_hi.hiAtt_eq_hiTube (eIdx3 j) q) }
  -- Step 10: Verify `Regular23SlabControl5D S.Wctrl R` (with `K = 8`) and ALL annular sphere properties!
  have hbot_eq : ∀ x : P, (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x := fun x => by
    apply eCyl.injective; apply Subtype.ext
    change (eCyl (eCyl.symm _)).1 = (eCyl (cappedBottom U x)).1
    rw [show (eCyl (eCyl.symm _)).1 = (P_lo.lo.collarLoHomeo.symm (eBot.symm x, ⟨0, le_rfl, by norm_num⟩)).1.1 from
      congrArg Subtype.val (eCyl.apply_symm_apply _), P_lo.collarLo_bot_val]
    exact CappedExt.ext rfl
  have hloTube_eq_pf : ∀ (i : Σ n : ℕ, Fin (S.slabCount 2 n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltAnn i).framing (θ, ⟨(1 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2; linarith⟩) := fun i u θ => by
    let v : ClosedD2 := ⟨(1 / 2 : ℝ) • u.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2; linarith⟩
    change e94Mid (T_lo.loTube (eIdx2 i) (u, θ)) = e94Mid ((T_lo.beltAnn (eIdx2 i)).framing (θ, v))
    exact congrArg e94Mid ((T_lo.loTube_eq_beltAnn (eIdx2 i) u θ).trans ((T_lo.beltAnn (eIdx2 i)).extMap_eq θ v))
  have hhiTube_eq_pf : ∀ (j : Σ m : ℕ, Fin (S.slabCount 3 m)) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, w) = (attAnn j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩) := fun j θ w => by
    let v : ClosedD2 := ⟨(1 / 2 : ℝ) • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2; linarith⟩
    change eMid (P_hi.hiTube (eIdx3 j) (θ, w)) = eMid ((P_hi.attAnn (eIdx3 j)).framing (θ, v))
    exact congrArg eMid ((P_hi.hiTube_eq_attAnn (eIdx3 j) θ w).trans ((P_hi.attAnn (eIdx3 j)).extMap_eq θ v))
  let K := ⌈4 * L + 4⌉₊
  have hK : 4 * L + 4 ≤ (K : ℝ) := Nat.le_ceil _
  let ctrl : Regular23SlabControl5D S.Wctrl R :=
    { K := K
      bot_eq := hbot_eq
      collarLo_ctrl := fun x t => by
        have hd := P_lo.collarLo_spread (eBot.symm x) t
        rw [hD_lo] at hd
        have h' : |S.r_sm (R.lo.collarLoHomeo.symm (x, t)).1.1 - S.r_sm (cappedBottom U x)| ≤
            2 * L + 1 / 4 := by
          rw [← hr_ext_eq, ← hr_ext_eq (cappedBottom U x)]
          rw [show (eCyl (R.lo.collarLoHomeo.symm (x, t)).1.1).1 =
            (P_lo.lo.collarLoHomeo.symm (eBot.symm x, t)).1.1 from congrArg Subtype.val (eCyl.apply_symm_apply _)]
          exact hd
        linarith [S.control_diff_le _ _ h']
      h2_ctrl := fun i q => by
        rcases i with ⟨n, a⟩
        let p := eIdx2 ⟨n, a⟩
        let y := ((R.lo.h2Chart ⟨n, a⟩).symm q).1.1
        let w := ((S.slabCritSet_finite 2 n).toFinset.equivFin.symm a).1
        have hy_r : S.r_sm y = rExt S ((P_lo.lo.h2Chart p).symm q).1.1 := by
          rw [← hr_ext_eq y]
          exact congrArg (rExt S) (congrArg Subtype.val (eCyl.apply_symm_apply _))
        have hw : w ∈ S.slabCritSet 2 n :=
          (S.slabCritSet_finite 2 n).mem_toFinset.mp ((S.slabCritSet_finite 2 n).toFinset.equivFin.symm a).2
        have hpr : rExt S p.1 = S.r_sm w.1 := rExt_iotaInt S _
        have hd := P_lo.h2_spread p q
        rw [hD_lo, ← hy_r, hpr] at hd
        change |(S.Wctrl.r y).1 - (n : ℝ)| ≤ (K : ℝ)
        have hc : |(S.Wctrl.r y).1 - S.r_sm y| ≤ 1 / 8 := by
          rw [abs_sub_comm]
          exact (S.r_sm_close y).le
        have hg : |S.r_sm y - (n : ℝ)| ≤ 2 * L + 1 / 4 + 1 / 8 + 1 :=
          (abs_sub_le _ (S.r_sm w.1) _).trans (add_le_add hd (hgrade 2 n w hw))
        calc
          _ ≤ |(S.Wctrl.r y).1 - S.r_sm y| + |S.r_sm y - (n : ℝ)| :=
            abs_sub_le _ (S.r_sm y) _
          _ ≤ (1 / 8 : ℝ) + (2 * L + 1 / 4 + 1 / 8 + 1) := add_le_add hc hg
          _ ≤ (K : ℝ) := by linarith
      collarMid_ctrl := fun m t => by
        let x₀ := S_col.levelHomeo.symm (eMid.symm m)
        let τ : ℝ := (t : ℝ) * (5 / 2 - 9 / 4)
        have hx₀_F : FExt S C_col x₀.1 = 9 / 4 := x₀.2
        have hτ_lo : (9 / 4 : ℝ) ≤ FExt S C_col x₀.1 + τ := by rw [hx₀_F]; dsimp only [τ]; nlinarith [t.2.1]
        have hτ_hi : FExt S C_col x₀.1 + τ ≤ 5 / 2 := by rw [hx₀_F]; dsimp only [τ]; nlinarith [t.2.2]
        have hbase_r : rExt S x₀.1 = S.r_sm (R.lo.topEmb m).1 := by
          rw [← hr_ext_eq (R.lo.topEmb m).1]
          have h1 := congrArg Subtype.val (eCyl.apply_symm_apply ⟨(P_lo.lo.topEmb (e94Mid.symm m)).1,
            (P_lo.lo.topEmb (e94Mid.symm m)).2.1, (P_lo.lo.topEmb (e94Mid.symm m)).2.2.trans (by norm_num)⟩)
          change rExt S _ = rExt S (eCyl (eCyl.symm _)).1
          rw [h1, P_lo.topEmb_val]; rfl
        have hpt_r : S.r_sm (R.C.collarHomeo.symm (m, t)).1 = rExt S (S_col.Φ τ x₀.1) := by
          rw [← hr_ext_eq]
          have h1 : (eCyl (R.C.collarHomeo.symm (m, t)).1).1 = (S_col.stripHomeo.symm (x₀, t)).1 :=
            congrArg (Subtype.val : {w : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C_col w ∧ FExt S C_col w ≤ 11 / 2} → CappedExt U)
              (eCyl.apply_symm_apply _)
          rw [h1, S_col.stripHomeo_symm_val x₀ t]
        have hd := S_col.Φ_spread x₀.1 τ (by linarith) (by linarith) hτ_lo hτ_hi
        rw [← hpt_r, hbase_r] at hd
        linarith [S.control_diff_le _ _ hd]
      h3_ctrl := fun j q => by
        let p := eIdx3 j
        let y := ((R.hi.h3Chart j).symm q).1.1
        let w := ((S.slabCritSet_finite 3 j.1).toFinset.equivFin.symm j.2).1
        have hy_r : S.r_sm y = rExt S ((P_hi.hi.h3Chart p).symm q).1.1 := by
          rw [← hr_ext_eq y]
          exact congrArg (rExt S) (congrArg Subtype.val (eCyl.apply_symm_apply _))
        have hw : w ∈ S.slabCritSet 3 j.1 :=
          (S.slabCritSet_finite 3 j.1).mem_toFinset.mp ((S.slabCritSet_finite 3 j.1).toFinset.equivFin.symm j.2).2
        have hpr : rExt S p.1 = S.r_sm w.1 := rExt_iotaInt S _
        have hd := P_hi.h3_spread p q
        rw [← hy_r, hpr] at hd
        change |(S.Wctrl.r y).1 - (j.1 : ℝ)| ≤ (K : ℝ)
        have hc : |(S.Wctrl.r y).1 - S.r_sm y| ≤ 1 / 8 := by
          rw [abs_sub_comm]
          exact (S.r_sm_close y).le
        have hg : |S.r_sm y - (j.1 : ℝ)| ≤ 2 * L + 1 / 4 + 1 / 8 + 1 :=
          (abs_sub_le _ (S.r_sm w.1) _).trans (add_le_add hd (hgrade 3 j.1 w hw))
        calc
          _ ≤ |(S.Wctrl.r y).1 - S.r_sm y| + |S.r_sm y - (j.1 : ℝ)| :=
            abs_sub_le _ (S.r_sm y) _
          _ ≤ (1 / 8 : ℝ) + (2 * L + 1 / 4 + 1 / 8 + 1) := add_le_add hc hg
          _ ≤ (K : ℝ) := by linarith
      collarHi_ctrl := fun u t => by
        have hd (s : unitInterval) :
            |S.r_sm (R.hi.collarHiHomeo.symm (u, s)).1.1 - rExt S (eTop.symm u).1| ≤ 2 * L + 1 / 4 := by
          rw [← hr_ext_eq, show (eCyl (R.hi.collarHiHomeo.symm (u, s)).1.1).1 =
            (P_hi.hi.collarHiHomeo.symm (eTop.symm u, s)).1.1 from congrArg Subtype.val (eCyl.apply_symm_apply _)]
          exact P_hi.collarHi_spread (eTop.symm u) s
        have hd' : |S.r_sm (R.hi.collarHiHomeo.symm (u, t)).1.1 -
            S.r_sm (R.hi.collarHiHomeo.symm (u, 0)).1.1| ≤ 4 * L + 1 / 2 := by
          have ht := abs_le.mp (hd t)
          have h0 := abs_le.mp (hd 0)
          rw [abs_le]
          constructor <;> linarith
        linarith [S.control_diff_le _ _ hd'] }
  refine ⟨{
    R := R
    ctrl := ctrl
    beltAnn := beltAnn
    attAnn := attAnn
    hloTube_eq := hloTube_eq_pf
    hhiTube_eq := hhiTube_eq_pf
    hS_inj := fun i p₁ p₂ hEq => by
      let u₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₁.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp p₁.2.2]⟩
      let u₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₂.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp p₂.2.2]⟩
      have h1 : R.loTube i (u₁, p₁.1) = (beltAnn i).framing p₁ := by
        rw [hloTube_eq_pf i u₁ p₁.1]; congr 1
        exact Prod.ext rfl (Subtype.ext (by change (1 / 2 : ℝ) • ((2 : ℝ) • p₁.2.1) = p₁.2.1; rw [smul_smul]; norm_num))
      have h2 : R.loTube i (u₂, p₂.1) = (beltAnn i).framing p₂ := by
        rw [hloTube_eq_pf i u₂ p₂.1]; congr 1
        exact Prod.ext rfl (Subtype.ext (by change (1 / 2 : ℝ) • ((2 : ℝ) • p₂.2.1) = p₂.2.1; rw [smul_smul]; norm_num))
      have hpair := R.injective_loTube i (h1.trans (hEq.trans h2.symm))
      have hu : (2 : ℝ) • p₁.2.1 = (2 : ℝ) • p₂.2.1 := congrArg (fun z => z.1.1) hpair
      have hv : p₁.2.1 = p₂.2.1 := smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) hu
      exact Prod.ext (congrArg (Prod.snd : (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → unitSphere 3) hpair) (Subtype.ext hv)
    hT_inj := fun j p₁ p₂ hEq => by
      let w₁ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₁.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp p₁.2.2]⟩
      let w₂ : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • p₂.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [mem_closedBall_zero_iff.mp p₂.2.2]⟩
      have h1 : R.hiTube j (p₁.1, w₁) = (attAnn j).framing p₁ := by
        rw [hhiTube_eq_pf j p₁.1 w₁]; congr 1
        exact Prod.ext rfl (Subtype.ext (by change (1 / 2 : ℝ) • ((2 : ℝ) • p₁.2.1) = p₁.2.1; rw [smul_smul]; norm_num))
      have h2 : R.hiTube j (p₂.1, w₂) = (attAnn j).framing p₂ := by
        rw [hhiTube_eq_pf j p₂.1 w₂]; congr 1
        exact Prod.ext rfl (Subtype.ext (by change (1 / 2 : ℝ) • ((2 : ℝ) • p₂.2.1) = p₂.2.1; rw [smul_smul]; norm_num))
      have hpair := R.injective_hiTube j (h1.trans (hEq.trans h2.symm))
      have hw : (2 : ℝ) • p₁.2.1 = (2 : ℝ) • p₂.2.1 := congrArg (fun z => z.2.1) hpair
      have hv : p₁.2.1 = p₂.2.1 := smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) hw
      exact Prod.ext (congrArg (Prod.fst : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → unitSphere 3) hpair) (Subtype.ext hv)
    hS_open := fun i => isOpen_scaledAnnularFraming_of_regular23 R beltAnn hloTube_eq_pf i
    hS_bij := fun i θ => (T_lo.beltAnn (eIdx2 i)).compDiffeo_bijective_fderiv e94Mid he94Mid_sm he94Mid_symm_sm θ
      (T_lo.beltAnn_bijective_fderiv (eIdx2 i) θ)
    hT_bij := fun j θ => (P_hi.attAnn (eIdx3 j)).compDiffeo_bijective_fderiv eMid heMid_sm.1 heMid_sm.2 θ
      (P_hi.attAnn_bijective_fderiv (eIdx3 j) θ)
    hmid_emb := hcol_symm_one
    bot_eq := hbot_eq }⟩

/-- A uniformly bounded-spread ascent field on the extended cylinder supplies
the marked, controlled pure-2/3 cobordism package. -/
theorem exists_boundedSpreadCobordismPackage_of_extended_field_5d
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ)
    (C_col : BoundedSpreadPure23Collar5D S)
    {L : ℝ} (hL : 0 ≤ L)
    (X_ext : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU; SmoothVectorField 5 (CappedExt U))
    (hspread : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU;
      ∀ s t, s ≤ t → ∀ γ : ℝ → CappedExt U, IsPosCollinearCurveBS X_ext γ s t →
        |rExt S (γ t) - rExt S (γ s)| ≤ L)
    (hX_nn : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU; ∀ z, 0 ≤ X_ext.lieDeriv (FExt S C_col) z)
    (hX_pos : letI := CappedExt.chartedSpace hU; letI := CappedExt.isManifold hU;
      ∀ z, 0 < X_ext.lieDeriv (FExt S C_col) z ↔ ¬ IsCriticalPt 5 (FExt S C_col) z) :
    Nonempty (BoundedSpreadCobordismPackage5D S) := by
  let _ : ChartedSpace Euc5 (CappedExt U) := CappedExt.chartedSpace hU
  let _ : IsManifold (𝓘(ℝ, Euc5)) ∞ (CappedExt U) := CappedExt.isManifold hU
  obtain ⟨hto, hiff⟩ := FExt_critical_points S C_col
  let crit : Set (CappedExt U) := {z | IsCriticalPt 5 (FExt S C_col) z}
  have hfin (B : ℝ) : {z ∈ crit | rExt S z ≤ B}.Finite := by
    apply ((S.crit_in_sublevel_finite B).image (CappedExt.iotaInt U)).subset
    intro z hz
    obtain ⟨w, rfl, hw⟩ := hto z hz.1
    exact ⟨w, ⟨hw, by simpa only [rExt_iotaInt] using hz.2⟩, rfl⟩
  obtain ⟨cut, buffer, hmono, hunbdd, hbuf, hgap, hfree⟩ :=
    exists_buffered_radius_cuts (rExt S) crit hfin (L := 2 * L + 1 / 4) (by positivity)
  apply assemble_boundedSpreadCobordismPackage_5d S C_col hL X_ext hspread hX_nn hX_pos
    hto hiff (slabCut := cut) (δ_wall := buffer) hmono hunbdd hbuf hgap
  intro w hw k
  simpa only [rExt_iotaInt] using hfree (CappedExt.iotaInt U w) ((hiff w).mpr hw) k

end Poincare4DModern.Outer.BoundedSpreadAssembly

#print axioms Poincare4DModern.Outer.BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_extended_field_5d
