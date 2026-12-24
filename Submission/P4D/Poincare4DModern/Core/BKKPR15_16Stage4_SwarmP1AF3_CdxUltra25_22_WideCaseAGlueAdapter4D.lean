import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_ChangedRegionFramingClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The widened Case-A shell can be supplied to the generic glued-neck theorem.
The old matched end data are preserved over the whole endpoint chord ball,
the framing-sign identity is preserved, and old far-box separation is
preserved provided its box avoids the changed high-normal region.
The theorem is an exact local construction with the matched-start and
matched-end hypotheses explicit; it is not the global Sub2.5 factory.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25_widePinchedA_fixes_chord_ball
    {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : ‖z‖ ≤ 1/4) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusChordMap z) =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (torusChordMap z) := by
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hq : ‖q‖ ≤ 1/4 := (norm_fst_euc4ToEuc2Prod_le z).trans hz
  have hv : ‖v‖ ≤ 1 := (norm_snd_euc4ToEuc2Prod_le z).trans (hz.trans (by norm_num))
  have hq0 : |q 0| ≤ 1/4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq
  have hq1 : |q 1| ≤ 1/4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq
  unfold torusChordMap
  apply cdxUltra25_widePinchedA_fixes_puncture_band hp sgn
    (norm_chordS1 (hq0.trans (by norm_num)))
    (norm_chordS1 (hq1.trans (by norm_num))) hv
  have hsq := norm_sq_chordS1_sub_e0 (hq1.trans (by norm_num : (1/4:ℝ) ≤ 2))
  rw [← sq_abs (q 1)] at hsq
  nlinarith [norm_nonneg (chordS1 (q 1)-torusBaseE0), abs_nonneg (q 1)]

theorem cdxUltra25_widePinchedA_flip {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (sgn : Bool) {θ Φ w : Euc 2} (hθ : ‖θ‖ = 1) (hΦ : ‖Φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 false
      (torusThickMap θ Φ (tgReflY2D (!sgn) w)) =
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ Φ w) := by
  unfold cdxUltra25_widePinchedA
  simp only [Function.comp_apply]
  rw [s2bShellPinched_flip false τ φ s ε_s ε_t0 ε_t1 sgn hθ hΦ hw]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
/-- If the old and new far charts differ, the new point belongs to the
closed high-normal band margin. Thus an old box avoids the new far chart
whenever it separately avoids that margin. -/
theorem cdxUltra25_wideFar_disj_of_old_and_highBand
    (G_y : Euc4 → M) {τ φ s ε_s ε_t0 ε_t1 a : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hτ : |τ|+(5/4:ℝ)*ε_t1 ≤ 1/16) (ha : ε_s ≤ a)
    {D : Set Euc4} (hD : D ⊆ swarmParTorusOpenDom) {B : Set M}
    (hOld : Disjoint B ((G_y ∘ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn) '' D))
    (hHigh : Disjoint B (G_y '' Metric.cthickening a cdxUltra25_highBandTorus)) :
    Disjoint B ((G_y ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) '' D) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨z,hz,rfl⟩
  by_cases heq : cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z =
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z
  · exact Set.disjoint_left.mp hOld hx ⟨z,hz,congrArg G_y heq.symm⟩
  · exact Set.disjoint_left.mp hHigh hx
      ⟨_,cdxUltra25_widePinchedA_changed_mem_highBand hp sgn hτ ha (hD hz) heq,rfl⟩

/-- A genuine local glued-neck family for the wide replacement, using the
same endpoint map and guide box which would work for the old shell.
The new chart must be regular and injective (provided by the wide-shell
chart results), and the guide box must avoid the high-band margin. -/
theorem cdxUltra25_wideCaseA_glue_of_old_end
    {L R_cap ε_cap r_H r_start_max ρ_max_in : ℝ}
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap)
    (hrH : 0 < r_H) (hrH_le : r_H ≤ 1/4)
    (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ w ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ w) ∘ Ψ) w))
    (hΨ_inj : Set.InjOn Ψ U_Ψ)
    (hbox_sub : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ U_Ψ)
    {F_start : Euc4 → M} {H_start : Euc4 → Euc4}
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)) (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHs_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H, H_start w ∈ U_Ψ ∧ Ψ (H_start w) = F_start w)
    (G_y : Euc4 → M) {τ φ s ε_s ε_t0 ε_t1 a : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ|+(5/4:ℝ)*ε_t1 ≤ 1/16) (ha : ε_s ≤ a)
    (hT_cd : ∀ b : Bool, ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
      (G_y ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 b) swarmParTorusOpenDom)
    (hT_bij : ∀ (b : Bool) z, z ∈ swarmParTorusOpenDom →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G_y (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 b z)) ∘
        (G_y ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 b)) z))
    (hT_inj : ∀ b : Bool, Set.InjOn (G_y ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 b) swarmFullThickTorus4D)
    {H_end : Euc4 → Euc4}
    (hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)) (hHe0 : H_end 0 = 0)
    (hHe_bij : Function.Bijective (fderiv ℝ H_end 0))
    (hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHe_lift_old : ∀ w ∈ Metric.ball (0 : Euc4) r_H,
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w ∈ U_Ψ ∧
      Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w) =
        G_y (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 false (torusChordMap w)))
    (hBox_disj_far_old : ∀ b : Bool, Disjoint
      (Ψ '' {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap})
      ((G_y ∘ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 b) '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (r_H / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})))
    (hBox_disj_high : Disjoint
      (Ψ '' {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap})
      (G_y '' Metric.cthickening a cdxUltra25_highBandTorus)) :
    ∃ G : SwarmV5.SwarmGluedNeckFamily Ψ F_start
      (fun b => G_y ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 b) L R_cap ε_cap r_H,
      G.r ≤ r_start_max ∧ G.ρ_max ≤ ρ_max_in := by
  refine SwarmV5.exists_glued_neck_torus_chart_4d hL hRcap hεcap hrH
    (hrH_le.trans (by norm_num)) hrs_max hρ_max_in hUΨ_open hΨ_cd hΨ_bij hΨ_inj hbox_sub
    hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHs_lift
    (fun _ => isOpen_swarmParTorusOpenDom) (fun _ => swarmFullThickTorus4D_subset_openDom)
    hT_cd hT_bij hT_inj ?_ hHe_cd hHe0 hHe_bij hAe_bij hHe_axis ?_ ?_
  · intro b θ Φ w hθ hΦ hw
    exact congrArg G_y (cdxUltra25_widePinchedA_flip b hθ hΦ hw)
  · intro w hw
    have h₁ := hHe_lift_old w hw
    have h₂ := cdxUltra25_widePinchedA_fixes_chord_ball hp false
      ((mem_ball_zero_iff.mp hw).le.trans hrH_le)
    exact ⟨h₁.1, h₁.2.trans (congrArg G_y h₂.symm)⟩
  · intro b
    exact cdxUltra25_wideFar_disj_of_old_and_highBand G_y hp b hτ ha
      (inter_subset_left.trans swarmFullThickTorus4D_subset_openDom)
      (hBox_disj_far_old b) hBox_disj_high

#print axioms cdxUltra25_widePinchedA_fixes_chord_ball
#print axioms cdxUltra25_widePinchedA_flip
#print axioms cdxUltra25_wideFar_disj_of_old_and_highBand
#print axioms cdxUltra25_wideCaseA_glue_of_old_end

end Poincare4DModern.Core
