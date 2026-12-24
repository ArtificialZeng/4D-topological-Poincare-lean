/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C1_SinglePatchReframe4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_06_RealWallChartRegularityAndInjOn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C2: Multi-Patch Reframing & Constant-`(θ, θ₀, e)` Shifted Real-Wall Chart
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C2_MultiPatchAndShiftedChart4D`)

Compact (`≤ 20 KB`) slice 2 of `SwFinal_GroupA0C`:
1. `swFinalA0C_multiPatch_localReframe_exactOutside`: `Fin m` disjoint-ball exact-outside reframing.
2. `swFinalA0CShiftedRealWallChart` & `swFinalA0C_shiftedRealWallChart_regular_embedding`:
   constant-`(θ, θ₀, e)` shifted-normal real-wall chart embedding inheriting regularity and `InjOn`
   from `Sub24Seal_06.sub24Seal06_realWallChart_regular_embedding`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section MultiPatchReframe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swFinalA0C2_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swFinalA0C2_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swFinalA0C2_fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  swFinalA0C2_fst _ _

/-- **Multi-Patch Exact-Outside Localized Normal-Bundle Reframing (`swFinalA0C_multiPatch_localReframe_exactOutside`)**. -/
theorem swFinalA0C_multiPatch_localReframe_exactOutside
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {E_punc : Set (Euc 2)} (hEpunc_cl : IsClosed E_punc)
    (hC_inj : Set.InjOn C.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc}))
    {R_bdy : ℝ} (hRb1 : R_bdy < 1)
    {wall Z_avoid : Set M} (hwall_cl : IsClosed wall) (hZ_cl : IsClosed Z_avoid)
    (m : ℕ) (c : Fin m → Euc 2) (D R_mid R_out R_un : Fin m → ℝ)
    (hD0 : ∀ i, 0 < D i) (hDR : ∀ i, D i < R_mid i)
    (hRo : ∀ i, R_mid i < R_out i) (hRun : ∀ i, R_out i < R_un i)
    (hR_in : ∀ i, ‖c i‖ + R_un i < R_bdy) (hSub_punc : ∀ i, Metric.closedBall (c i) (R_un i) ⊆ E_punc)
    (hc_disj : Pairwise fun i j : Fin m => R_un i + R_un j < ‖c i - c j‖)
    (U_wall : Fin m → Set Euc4) (F_wall : Fin m → Euc4 → M)
    (hUw_open : ∀ i, IsOpen (U_wall i))
    (hFw_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_wall i) (U_wall i))
    (hFw_bij : ∀ i, ∀ z ∈ U_wall i, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall i z) ∘ F_wall i) z))
    (hFw_inj : ∀ i, Set.InjOn (F_wall i) (U_wall i))
    (hcore_in : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i → euc2ProdToEuc4 (u, 0) ∈ U_wall i)
    (hcore_eq : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      F_wall i (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)))
    (hwall_collar : ∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → C.disc.core u ∉ wall)
    (hZ_core : ∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_out i) → C.disc.core u ∉ Z_avoid) :
    ∃ (C' : SmoothCap4D b) (sgn_n ε' : Fin m → ℝ),
      (∀ i, sgn_n i = 1 ∨ sgn_n i = -1) ∧ (∀ i, 0 < ε' i ∧ ε' i ≤ 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall i (euc2ProdToEuc4 (u.1, WithLp.toLp 2 ![sgn_n i * (ε' i * v.1 0), ε' i * v.1 1]))) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_out i) → ∀ v : ClosedD2, C'.disc.framing (u, v) ∉ Z_avoid) ∧
      (∀ u : ClosedD2, (∀ i : Fin m, R_mid i ≤ ‖u.1 - c i‖) → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_un i ≤ ‖euc4FstCLM z - c i‖) → C'.disc.extMap z = C.disc.extMap z) ∧
      Set.InjOn C'.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc}) := by
  induction m with
  | zero =>
    exact ⟨C, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => rfl, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun _ _ v => ⟨v, rfl⟩, fun _ _ => rfl, hC_inj⟩
  | succ m ih =>
    let cs : Fin m → Fin (m + 1) := Fin.castSucc
    obtain ⟨Cp, sp, εp, hsp, hεp, hcp, hap, hcolp, hZp, houtp, hexp, hinjp⟩ :=
      ih (c ∘ cs) (D ∘ cs) (R_mid ∘ cs) (R_out ∘ cs) (R_un ∘ cs)
        (fun j => hD0 (cs j)) (fun j => hDR (cs j)) (fun j => hRo (cs j)) (fun j => hRun (cs j))
        (fun j => hR_in (cs j)) (fun j => hSub_punc (cs j))
        (fun j₁ j₂ hne => hc_disj (fun h => hne (Fin.castSucc_injective m h)))
        (U_wall ∘ cs) (F_wall ∘ cs) (fun j => hUw_open (cs j)) (fun j => hFw_cd (cs j))
        (fun j => hFw_bij (cs j)) (fun j => hFw_inj (cs j)) (fun j => hcore_in (cs j))
        (fun j => hcore_eq (cs j)) (fun j => hwall_collar (cs j)) (fun j => hZ_core (cs j))
    let last : Fin (m + 1) := Fin.last m
    have hj_sep (j : Fin m) (u : Euc 2) (hu : ‖u - c (cs j)‖ ≤ R_out (cs j)) : R_un last ≤ ‖u - c last‖ := by
      have htri := norm_add_le (c (cs j) - u) (u - c last)
      rw [sub_add_sub_cancel, norm_sub_rev (c (cs j)) u] at htri
      linarith [hc_disj (Fin.castSucc_ne_last j), hRun (cs j)]
    have hlast_core_eq (u : Euc 2) (hu : ‖u - c last‖ < R_out last) :
        F_wall last (euc2ProdToEuc4 (u, 0)) = Cp.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
      have hu1 : ‖u‖ < 1 := by
        have htri := norm_add_le (u - c last) (c last); rw [sub_add_cancel] at htri; linarith [hRun last, hR_in last]
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
      have h1 : Cp.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
        change Cp.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) =
          C.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [Cp.disc.extMap_eq, C.disc.extMap_eq]; exact hcp uD
      rw [h1]; exact hcore_eq last u hu
    obtain ⟨C', sl, εl, hsl, hεl0, hεl1, hcl, hal, hcoll, hZl, houtl, hexl, hinjl⟩ :=
      swFinalA0C_singlePatch_localReframe_exactOutside hL_cl Cp hEpunc_cl hinjp
        (hD0 last) (hDR last) (hRo last) (hRun last) (hR_in last) hRb1 (hSub_punc last)
        (hUw_open last) (hFw_cd last) (hFw_bij last) (hFw_inj last) (hcore_in last) hlast_core_eq
        hwall_cl hZ_cl (fun u hu => by rw [hcp u]; exact hwall_collar last u hu)
        (fun u hu => by rw [hcp u]; exact hZ_core last u hu)
    let sgn' : Fin (m + 1) → ℝ := Fin.lastCases sl sp
    let ε' : Fin (m + 1) → ℝ := Fin.lastCases εl εp
    have hfr_out (u : ClosedD2) (hu : R_un last ≤ ‖u.1 - c last‖) (v : ClosedD2) :
        C'.disc.framing (u, v) = Cp.disc.framing (u, v) := by
      rw [← C'.disc.extMap_eq, ← Cp.disc.extMap_eq]; exact hexl _ (by rw [swFinalA0C2_fst_handle]; exact hu)
    refine ⟨C', sgn', ε',
      fun i => Fin.lastCases (by simpa [sgn'] using hsl) (fun j => by simpa [sgn'] using hsp j) i,
      fun i => Fin.lastCases (by simpa [ε'] using And.intro hεl0 hεl1) (fun j => by simpa [ε'] using hεp j) i,
      fun u => (hcl u).trans (hcp u), ?_, ?_, ?_, ?_, ?_, hinjl⟩
    · intro i; refine Fin.lastCases (by simpa [sgn', ε', last] using hal) (fun j u hu v => ?_) i
      rw [hfr_out u (hj_sep j u.1 ((by simpa [mem_closedBall, dist_eq_norm] using hu : ‖u.1 - c (cs j)‖ ≤ D (cs j)).trans
        ((hDR (cs j)).le.trans (hRo (cs j)).le))) v]; simpa [sgn', ε', cs] using hap j u hu v
    · intro i; refine Fin.lastCases hcoll (fun j u hu v => ?_) i
      rw [hfr_out u (hj_sep j u.1 ((by simpa [mem_closedBall, dist_eq_norm] using hu.1 : ‖u.1 - c (cs j)‖ ≤ R_mid (cs j)).trans
        (hRo (cs j)).le)) v]; exact hcolp j u hu v
    · intro i; refine Fin.lastCases hZl (fun j u hu v => ?_) i
      rw [hfr_out u (hj_sep j u.1 (by simpa [mem_closedBall, dist_eq_norm] using hu)) v]; exact hZp j u hu v
    · intro u hge v; obtain ⟨v₁, hv₁⟩ := houtl u (hge last) v; obtain ⟨v₂, hv₂⟩ := houtp u (fun j => hge (cs j)) v₁
      exact ⟨v₂, hv₁.trans hv₂⟩
    · intro z hge; rw [hexl z (hge last), hexp z fun j => hge (cs j)]

end MultiPatchReframe

section ShiftedRealWallChart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Constant-`(θ, θ₀, e)` shifted-normal real-wall chart embedding. -/
def swFinalA0CShiftedRealWallChart
    (Qv : P1APreparedStage3Output_v5 η P) (l_y : Qv.Q.S.κ)
    (θ θ₀ e ε_n : ℝ) (ru ww g₀ g₁ : Euc 2 → ℝ) (z : Euc4) : M :=
  let u := euc4FstCLM z; let n := euc4SndCLM z
  swCaseAAltRealWallChart Qv l_y θ θ₀ e (WithLp.toLp 2 ![ru u, ww u, g₀ u + ε_n * n 0, g₁ u + ε_n * n 1])

/-- Regularity and injectivity of `swFinalA0CShiftedRealWallChart` from `Sub24Seal_06`. -/
theorem swFinalA0C_shiftedRealWallChart_regular_embedding
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (l_y : Qv.Q.S.κ) {θ θ₀ e ε_n r_n : ℝ}
    (hθ : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he : |e| ≤ 1 / 4) (hεn0 : 0 < ε_n) (hrn0 : 0 < r_n)
    {U_2 : Set (Euc 2)} (hU2_open : IsOpen U_2) (ru ww g₀ g₁ : Euc 2 → ℝ)
    (hΦ2_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => (WithLp.toLp 2 ![ru u, ww u] : Euc 2)) U_2)
    (hΦ2_bij : ∀ u ∈ U_2, Function.Bijective (fderiv ℝ (fun u : Euc 2 => (WithLp.toLp 2 ![ru u, ww u] : Euc 2)) u))
    (hΦ2_inj : Set.InjOn (fun u : Euc 2 => (WithLp.toLp 2 ![ru u, ww u] : Euc 2)) U_2)
    (hg₀_cd : ContDiffOn ℝ ∞ g₀ U_2) (hg₁_cd : ContDiffOn ℝ ∞ g₁ U_2)
    (hbox : ∀ u ∈ U_2, 0 < ru u ∧ ru u < 3 / 2 ∧ |ww u| < 2 ∧
      |g₀ u| + ε_n * r_n < 3 / 2 ∧ |g₁ u| + ε_n * r_n < 3 / 2) :
    let U_4 : Set Euc4 := {z : Euc4 | euc4FstCLM z ∈ U_2 ∧ ‖euc4SndCLM z‖ < r_n}
    let F := swFinalA0CShiftedRealWallChart Qv l_y θ θ₀ e ε_n ru ww g₀ g₁
    IsOpen U_4 ∧ ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_4 ∧
    (∀ z ∈ U_4, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
    Set.InjOn F U_4 ∧ (∀ u ∈ U_2, euc2ProdToEuc4 (u, 0) ∈ U_4) := by
  intro U_4 F
  have hU4_open : IsOpen U_4 :=
    (hU2_open.preimage euc4FstCLM.continuous).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  let Φ₂ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![ru u, ww u]
  let Ψ : Euc4 → Euc4 := fun z =>
    let u := euc4FstCLM z; let n := euc4SndCLM z
    WithLp.toLp 2 ![ru u, ww u, g₀ u + ε_n * n 0, g₁ u + ε_n * n 1]
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ U_4 := by
    have hcu : ∀ f : Euc 2 → ℝ, ContDiffOn ℝ ∞ f U_2 → ContDiffOn ℝ ∞ (fun z : Euc4 => f (euc4FstCLM z)) U_4 :=
      fun f hf => hf.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz.1
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact hcu ru ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hΦ2_cd)
    · exact hcu ww ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hΦ2_cd)
    · exact (hcu g₀ hg₀_cd).add (contDiffOn_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn)
    · exact (hcu g₁ hg₁_cd).add (contDiffOn_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn)
  have hΨ_box : ∀ z ∈ U_4, Ψ z ∈ sub24Seal06WallBox := fun z hz => by
    obtain ⟨hru0, hru32, hww2, hg0b, hg1b⟩ := hbox (euc4FstCLM z) hz.1
    have hn0 : |euc4SndCLM z 0| < r_n := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans_lt hz.2
    have hn1 : |euc4SndCLM z 1| < r_n := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans_lt hz.2
    refine ⟨hru0, hru32, hww2, ?_, ?_⟩
    · change |g₀ (euc4FstCLM z) + ε_n * euc4SndCLM z 0| < 3 / 2
      have h1 := abs_add_le (g₀ (euc4FstCLM z)) (ε_n * euc4SndCLM z 0); rw [abs_mul, abs_of_pos hεn0] at h1; nlinarith
    · change |g₁ (euc4FstCLM z) + ε_n * euc4SndCLM z 1| < 3 / 2
      have h1 := abs_add_le (g₁ (euc4FstCLM z)) (ε_n * euc4SndCLM z 1); rw [abs_mul, abs_of_pos hεn0] at h1; nlinarith
  have hΨ_inj : Set.InjOn Ψ U_4 := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hu : euc4FstCLM z₁ = euc4FstCLM z₂ := hΦ2_inj hz₁.1 hz₂.1 (by
      ext i; fin_cases i
      · exact congrArg (fun w : Euc4 => w 0) hEq
      · exact congrArg (fun w : Euc4 => w 1) hEq)
    have h2 : g₀ (euc4FstCLM z₁) + ε_n * euc4SndCLM z₁ 0 = g₀ (euc4FstCLM z₂) + ε_n * euc4SndCLM z₂ 0 :=
      congrArg (fun w : Euc4 => w 2) hEq
    have h3 : g₁ (euc4FstCLM z₁) + ε_n * euc4SndCLM z₁ 1 = g₁ (euc4FstCLM z₂) + ε_n * euc4SndCLM z₂ 1 :=
      congrArg (fun w : Euc4 => w 3) hEq
    rw [hu] at h2 h3
    have hn : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      ext i; fin_cases i
      · exact mul_left_cancel₀ hεn0.ne' (add_left_cancel h2)
      · exact mul_left_cancel₀ hεn0.ne' (add_left_cancel h3)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu hn)
  have hΨ_bij : ∀ z ∈ U_4, Function.Bijective (fderiv ℝ Ψ z) := fun z hz => by
    have hΨ_at : DifferentiableAt ℝ Ψ z := (hΨ_cd.contDiffAt (hU4_open.mem_nhds hz)).differentiableAt (by simp)
    have hΦ_at : DifferentiableAt ℝ Φ₂ (euc4FstCLM z) := (hΦ2_cd.contDiffAt (hU2_open.mem_nhds hz.1)).differentiableAt (by simp)
    have hinj : Function.Injective (fderiv ℝ Ψ z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hfst_eq : euc4FstCLM ∘ Ψ = Φ₂ ∘ euc4FstCLM := funext fun w => by ext i; fin_cases i <;> rfl
      have hfst_d : fderiv ℝ Φ₂ (euc4FstCLM z) (euc4FstCLM v) = 0 := by
        have h1 : fderiv ℝ (euc4FstCLM ∘ Ψ) z = euc4FstCLM.comp (fderiv ℝ Ψ z) := by
          rw [fderiv_comp z euc4FstCLM.differentiableAt hΨ_at, ContinuousLinearMap.fderiv]
        have h2 : fderiv ℝ (Φ₂ ∘ euc4FstCLM) z = (fderiv ℝ Φ₂ (euc4FstCLM z)).comp euc4FstCLM := by
          rw [fderiv_comp z hΦ_at euc4FstCLM.differentiableAt, ContinuousLinearMap.fderiv]
        rw [hfst_eq, h2] at h1
        simpa [ContinuousLinearMap.comp_apply, hv] using congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) h1
      have hv_fst : euc4FstCLM v = 0 := (hΦ2_bij (euc4FstCLM z) hz.1).1 (hfst_d.trans (map_zero _).symm)
      have hproj_zero : ∀ (k : Fin 4) (g : Euc 2 → ℝ), ContDiffOn ℝ ∞ g U_2 →
          ((EuclideanSpace.proj (𝕜 := ℝ) k : Euc4 →L[ℝ] ℝ) ∘ Ψ =
            fun w => g (euc4FstCLM w) + ε_n * (EuclideanSpace.proj (𝕜 := ℝ) k w)) → v k = 0 := fun k g hg hpeq => by
        have hg_at : DifferentiableAt ℝ g (euc4FstCLM z) := (hg.contDiffAt (hU2_open.mem_nhds hz.1)).differentiableAt (by simp)
        have hL := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hΨ_at.hasFDerivAt
        have hR := (hg_at.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt).add ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul ε_n)
        rw [hpeq] at hL
        have hval : fderiv ℝ g (euc4FstCLM z) (euc4FstCLM v) + ε_n * v k = 0 := by
          simpa [ContinuousLinearMap.comp_apply, hv] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (hL.unique hR)).symm
        rw [hv_fst, map_zero, zero_add] at hval; exact (mul_eq_zero.mp hval).resolve_left hεn0.ne'
      have hv2 := hproj_zero 2 g₀ hg₀_cd rfl
      have hv3 := hproj_zero 3 g₁ hg₁_cd rfl
      have hv0 : v 0 = 0 := congrArg (fun x : Euc 2 => x 0) hv_fst
      have hv1 : v 1 = 0 := congrArg (fun x : Euc 2 => x 1) hv_fst
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨hCD, hBij, hInj, _, _⟩ := sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l_y hθ he0 he
  refine ⟨hU4_open, hCD.comp hΨ_cd.contMDiffOn hΨ_box, fun z hz => ?_, fun x hx y hy hxy => hΨ_inj hx hy (hInj (hΨ_box x hx) (hΨ_box y hy) hxy),
    fun u hu => ⟨by rwa [swFinalA0C2_fst], by rwa [swFinalA0C2_snd, norm_zero]⟩⟩
  have hD1 : DifferentiableAt ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l_y θ θ₀ e (Ψ z)) ∘
      swCaseAAltRealWallChart Qv l_y θ θ₀ e) (Ψ z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hCD.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds (hΨ_box z hz))))).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (swCaseAAltRealWallChart Qv l_y θ θ₀ e (Ψ z)) ∘
    swCaseAAltRealWallChart Qv l_y θ θ₀ e) ∘ Ψ) z)
  rw [fderiv_comp z hD1 ((hΨ_cd.contDiffAt (hU4_open.mem_nhds hz)).differentiableAt (by simp))]
  exact (hBij (Ψ z) (hΨ_box z hz)).comp (hΨ_bij z hz)

end ShiftedRealWallChart

#print axioms Poincare4DModern.Core.swFinalA0C_multiPatch_localReframe_exactOutside
#print axioms Poincare4DModern.Core.swFinalA0C_shiftedRealWallChart_regular_embedding

end Poincare4DModern.Core
