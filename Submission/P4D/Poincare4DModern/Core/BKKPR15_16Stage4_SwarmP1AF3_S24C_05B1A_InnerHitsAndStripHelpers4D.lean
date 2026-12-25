import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B2_Round1StepDFinWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_05A2_FilledFig159Diffeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C1_CollarPushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step E.2a — Module 05B1A: Inner-Hits `FinWhitney` Bundle & Push-Off Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_05B1A_InnerHitsAndStripHelpers4D`)

Shared structures and modular primitives consumed by `S24C_05B1B` (paired filled Fig. 15.9 push-off
of `M_0 → M_1`) and `S24C_05B2` (sequential `03C3B` Whitney moves `C_par → (C_parA, C_parB)`):

1. **`S24CInnerHitsFinWhitneyFamilyGen` / `S24CInnerHitsFinWhitneyFamily`**: inner-hits (`‖v‖ < 1/2`,
   `‖u‖ < 1/2`) Round-1 `FinWhitney` bundle with `(9/20) * R_W` shell control and pairwise-disjoint
   clean collars.
2. **`s24c_smoothCap_of_pushed_disc`**: wraps any `CInfFramedDisc b` from `s24c_fig15_9_push_disc_with_fill_4d`
   via `preparedThinMap (1/2) a_th` into a literal `SmoothCap4D b` preserving `discCoreMap4D`
   identically everywhere and preserving `framing` verbatim on `{1/2 ≤ ‖p.1‖}`.
3. **`s24c_strip_shrink_all`**: shrinks `δ_s : B.Idx → ℝ` inside `min (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))`
   below all finitely many non-arc interior hits of EVERY `D.W i` with `M_0` and `C0.C_par`.
4. **`s24c_sign_abs_one_of_ne_zero`**, **`s24c_sign_comp_right_diffeo_const`**,
   **`s24c_whitneySegLoop_symm_fill`**, **`s24c_pairing_add_two`**, **`s24c_pairing_add_four`**.
5. **`s24c_pushOff_star_diameter_r1Whit`**: certifies `HasControlDiameter r (extra05_r1WhitRadius η_fill)`
   for every pushed cap `M_1 α`, every updated old filling disc, and every updated new finger disc.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

section InnerHitsStructure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radius inner-hits Step-D `FinWhitney` family consumed by Steps E.2 & F (`S24C_05B1B`/`05B2`). -/
structure S24CInnerHitsFinWhitneyFamilyGen
    {η : ControlRadius} (η_cap η_pre2 η_slab η_r1W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollarsGen η_cap η_pre2 η_slab η_r1W Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type where
  ρ' : B.Idx → ℝ
  Φ' : B.Idx → Euc4 → M
  W : ∀ i : B.Idx,
    FramedWhitneyDiscOnCollar4D r η_r1W (s24cStage1Obs Qv hLift S1 K_par) (ρ' i) (Φ' i)
  hρ'0 : ∀ i, 0 < ρ' i
  hρ'1 : ∀ i, ρ' i < 1 / 4
  hΦ'_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ' i)
    (Metric.thickening (ρ' i) parabLensBdry4D)
  hΦ'_inj : ∀ i, Set.InjOn (Φ' i) (Metric.thickening (ρ' i) parabLensBdry4D)
  hΦ'_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ' i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' i z) ∘ Φ' i) z)
  hCol_pw : Pairwise fun i j : B.Idx =>
    Disjoint (Φ' i '' Metric.thickening (ρ' i) parabLensBdry4D)
      (Φ' j '' Metric.thickening (ρ' j) parabLensBdry4D)
  hCol_disj_stage1Obs : ∀ i,
    Disjoint (Φ' i '' Metric.thickening (ρ' i) parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 K_par)
  hCol_disj_whitney : ∀ i l,
    Disjoint (Φ' i '' Metric.thickening (ρ' i) parabLensBdry4D)
      (Set.range (Qv.Q.S.whitney l).core)
  hrtop_le_strip : ∀ i, (W i).r_top ≤ B.δ_strip i
  hW_shell : ∀ i, ∀ y ∈ (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D,
    dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
      (9 / 20 : ℝ) * η_r1W
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
  hF_eq : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + (W i).r_top / 8 → |t| ≤ (W i).r_top / 8 →
    Φ' i (parabSheetF (WithLp.toLp 2 ![s, t])) = B.Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t]))
  hG_eq : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + (W i).r_top / 8 → |t| ≤ (W i).r_top / 8 →
    Φ' i (parabSheetG (WithLp.toLp 2 ![t, s])) = B.Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s]))
  hOff_Farc : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (W i).wCore p ≠ B.Φ_col j (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hOff_Garc : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + B.δ_strip j →
    (W i).wCore p ≠ B.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, s]))
  hM0_hit_inner : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ‖(v : Euc 2)‖ < 1 / 2
  hPar_hit_inner : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (C0.C_par c).disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2
  hFin_M0 : ∀ i (α : Sub24BaseCapIdx Qv),
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧
      (W i).wCore pv.1 = (sub24_baseCap0 outCaps α).disc.core pv.2}.Finite
  hTr_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (sub24_baseCap0 outCaps α).disc) p v.1
  hNoDP_W_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoDP_M0_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      ∀ v' : ClosedD2, (sub24_baseCap0 outCaps α).disc.core v' = (W i).wCore p → v' = v
  hNoCross_M0_M0 : ∀ i (α β : Sub24BaseCapIdx Qv), α ≠ β → ∀ (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ Set.range (sub24_baseCap0 outCaps β).disc.core
  hNoPar_M0 : ∀ i (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ Set.range (C0.C_par c).disc.core
  hFin_par : ∀ i (c : Sub24ParCapIdx S1),
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (W i).wCore pu.1 = (C0.C_par c).disc.core pu.2}.Finite
  hTr_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D (C0.C_par c).disc) p u.1
  hNoDP_W_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoDP_par_par : ∀ i (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (W i).wCore p = (C0.C_par c).disc.core u →
      ∀ u' : ClosedD2, (C0.C_par c).disc.core u' = (W i).wCore p → u' = u
  hFin_cross : ∀ i j : B.Idx, i ≠ j →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (W i).wCore pq.1 = (W j).wCore pq.2}.Finite
  hCross_int : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W i).wCore p = (W j).wCore q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  hTr_cross : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (W i).wCore (W j).wCore p q
  hNoDP_cross : ∀ i j : B.Idx, i ≠ j →
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, (W i).wCore p = (W j).wCore q →
      ∀ p' ∈ parabLens2D, p' ≠ p → (W i).wCore p' ≠ (W i).wCore p
  hNoM0_cross : ∀ i j : B.Idx, i ≠ j → ∀ (α : Sub24BaseCapIdx Qv) (p : Euc 2) (v : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (sub24_baseCap0 outCaps α).disc.core v →
      (W i).wCore p ∉ (W j).wCore '' parabLens2D
  hNoPar_cross : ∀ i j : B.Idx, i ≠ j → ∀ (c : Sub24ParCapIdx S1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (W i).wCore p = (C0.C_par c).disc.core u →
      (W i).wCore p ∉ (W j).wCore '' parabLens2D
  hCross_uniq : ∀ i : B.Idx, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂,
    j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
    (W i).wCore p = (W j₁).wCore q₁ → (W i).wCore p = (W j₂).wCore q₂ →
      j₁ = j₂ ∧ q₁ = q₂
  hFin_whit : ∀ i (l : Qv.Q.S.κ),
    {p ∈ parabLens2D | (W i).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite

/-- Canonical-radius specialization of `S24CInnerHitsFinWhitneyFamilyGen`. -/
abbrev S24CInnerHitsFinWhitneyFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (K_par : Set M) : Type :=
  S24CInnerHitsFinWhitneyFamilyGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) (extra05_r1SlabClearRadius η_fill)
    Qv hLift outCaps S1 Z_slab C0 B K_par

end InnerHitsStructure

section SmoothCapWrapperAndSigns

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Wraps a pushed `CInfFramedDisc b` from `s24c_fig15_9_push_disc_with_fill_4d` via
`preparedThinMap (1/2) a_th` into a literal `SmoothCap4D b` preserving `discCoreMap4D` identically
and preserving `framing` verbatim on `{1/2 ≤ ‖p.1‖}`! -/
theorem s24c_smoothCap_of_pushed_disc
    {K_D : Set M} {b : FramedDiskBoundary M K_D}
    (D : SmoothCap4D b) (D_raw : CInfFramedDisc b)
    (hDraw_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_raw.extMap (handleToEuc4 p)) ∘ D_raw.extMap) (handleToEuc4 p)))
    {u₀ : Euc 2} {r_u a_th : ℝ} (_hru0 : 0 < r_u)
    (ha0 : 0 < a_th) (ha_lt : a_th < 1 / 2)
    (hBall_a : ∀ u : Euc 2, ‖u - u₀‖ < 2 * r_u → ‖u‖ < a_th)
    {K_supp : Set M} (hKsupp_disj_bdy : Disjoint K_supp (Set.range b.map))
    (hOutF : ∀ p : StandardHandle, p.1.1 ∉ Metric.ball u₀ (2 * r_u) → D_raw.framing p = D.disc.framing p)
    (hRng : Set.range D_raw.framing ⊆ Set.range D.disc.framing ∪ K_supp)
    (hInt : D_raw.framing '' handleInterior ⊆ D.disc.framing '' handleInterior ∪ K_supp) :
    ∃ D_cap : SmoothCap4D b,
      (∀ u : Euc 2, discCoreMap4D D_cap.disc u = discCoreMap4D D_raw u) ∧
      (∀ x : ClosedD2, D_cap.disc.core x = D_raw.core x) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D_cap.disc.framing p = D.disc.framing p) ∧
      Set.range D_cap.disc.framing ⊆ Set.range D.disc.framing ∪ K_supp := by
  let T_th : Euc4 → Euc4 := preparedThinMap (1 / 2) a_th
  have hTth_cd : ContDiff ℝ ∞ T_th :=
    (contDiff_affDisc4DInv 0 2).comp
      ((contDiff_thinNormalMap4D (by linarith : 0 < 2 * a_th) (by linarith : 2 * a_th < 1)).comp
        (contDiff_affDisc4D 0 2))
  have hTth_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ T_th z) := fun z => by
    have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
    have hB := (contDiff_thinNormalMap4D (ρ := 1 / 2) (by linarith : 0 < 2 * a_th)
      (by linarith : 2 * a_th < 1)).differentiable (by simp)
    have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
    change Function.Bijective (fderiv ℝ (affDisc4DInv 0 2 ∘ (thinNormalMap4D (1 / 2) (2 * a_th) ∘ affDisc4D 0 2)) z)
    rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
    exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
      ((thinNormalMap4D_bijective_fderiv (by norm_num) (by norm_num) (by linarith) (by linarith) _).comp
        (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))
  let mapH : StandardHandle → StandardHandle := fun p =>
    let s : ℝ := thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖)
    (p.1, ⟨s • p.2.1, by
      have hs0 : 0 ≤ s := le_trans (by norm_num) (thinNormalScale_bounds (by norm_num) _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds (by norm_num) _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hmapH_eq : ∀ p : StandardHandle, T_th (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    change preparedThinMap (1 / 2) a_th (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
    rw [preparedThinMap_product_eq_v3]; rfl
  have hmapH_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → mapH p = p := fun p hp =>
    Prod.ext rfl (Subtype.ext (by
      change thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖) • p.2.1 = p.2.1
      rw [thinNormalScale_eq_one (by linarith) (by linarith), one_smul]))
  have hDth_ext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D_raw.extMap ∘ T_th) :=
    D_raw.contMDiff_extMap.comp hTth_cd.contMDiff
  have hDth_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D_raw.extMap ∘ T_th) (handleToEuc4 p)) ∘ (D_raw.extMap ∘ T_th)) (handleToEuc4 p)) := fun p => by
    have hbijC : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_raw.extMap (T_th (handleToEuc4 p))) ∘ D_raw.extMap) (T_th (handleToEuc4 p))) := by
      rw [hmapH_eq p]; exact hDraw_bij (mapH p)
    exact swarmW04D_bij_comp D_raw.contMDiff_extMap.contMDiffAt hbijC (hTth_cd.differentiable (by simp) _) (hTth_bij _)
  let D_disc : CInfFramedDisc b := {
    framing := ⟨fun p => (D_raw.extMap ∘ T_th) (handleToEuc4 p),
      hDth_ext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      change D_raw.extMap (T_th (handleToEuc4 p.1)) = b.map p
      rw [hmapH_eq p.1, D_raw.extMap_eq,
        hmapH_half p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
      exact D_raw.agrees_boundary p
    disjoint_K := D_raw.disjoint_K.mono_left (by
      rintro _ ⟨p, rfl⟩; change D_raw.extMap (T_th (handleToEuc4 p)) ∈ _
      rw [hmapH_eq p, D_raw.extMap_eq]; exact ⟨mapH p, rfl⟩)
    locally_injective := locally_injective_of_bij_fderiv_disc hDth_ext_sm hDth_bij
    extMap := D_raw.extMap ∘ T_th
    contMDiff_extMap := hDth_ext_sm
    extMap_eq := fun _ => rfl }
  have hD_open_bdy : Disjoint (D_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hb
    change D_raw.extMap (T_th (handleToEuc4 p)) ∈ _ at hb
    rw [hmapH_eq p, D_raw.extMap_eq] at hb
    by_cases hdist : p.1.1 ∈ Metric.ball u₀ (2 * r_u)
    · have hp_a : ‖(p.1 : Euc 2)‖ < a_th := hBall_a p.1.1 (by simpa [dist_eq_norm] using Metric.mem_ball.mp hdist)
      have hmp_int : mapH p ∈ handleInterior := by
        refine ⟨hp_open, mem_ball_zero_iff.mpr ?_⟩
        change ‖thinNormalScale (1 / 2) (2 * a_th) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2)‖ < 1
        rw [thinNormalScale_eq_rho (by linarith) (by linarith), norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      rcases hInt ⟨mapH p, hmp_int, rfl⟩ with ⟨q, hq_int, hq_eq⟩ | hK
      · exact Set.disjoint_left.mp D.open_disj_bdy ⟨q, hq_int.1, hq_eq⟩ hb
      · exact Set.disjoint_left.mp hKsupp_disj_bdy hK hb
    · rw [hOutF (mapH p) hdist] at hb
      exact Set.disjoint_left.mp D.open_disj_bdy ⟨mapH p, hp_open, rfl⟩ hb
  refine ⟨⟨D_disc, hDth_bij, hD_open_bdy⟩, ?_, ?_, ?_, ?_⟩
  · intro u
    change D_raw.extMap (preparedThinMap (1 / 2) a_th (euc2ProdToEuc4 (u, 0))) = D_raw.extMap (euc2ProdToEuc4 (u, 0))
    rw [preparedThinMap_product_eq_v3]; simp
  · intro x
    change D_raw.extMap (preparedThinMap (1 / 2) a_th (euc2ProdToEuc4 (x.1, 0))) = D_raw.core x
    rw [preparedThinMap_product_eq_v3]; simp only [smul_zero]
    exact D_raw.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro p hp
    change D_raw.extMap (T_th (handleToEuc4 p)) = D.disc.framing p
    rw [hmapH_eq p, D_raw.extMap_eq, hmapH_half p hp]
    refine hOutF p fun hin => ?_
    have hlt := hBall_a p.1.1 (by simpa [dist_eq_norm] using Metric.mem_ball.mp hin)
    linarith
  · rintro _ ⟨p, rfl⟩
    change D_raw.extMap (T_th (handleToEuc4 p)) ∈ _
    rw [hmapH_eq p, D_raw.extMap_eq]
    exact hRng ⟨mapH p, rfl⟩

/-- Any nonzero `manifoldTransverseSign4D` has absolute value `1`. -/
lemma s24c_sign_abs_one_of_ne_zero (orient : SmoothOrientation4D M)
    {f g : Euc 2 → M} {x y : Euc 2}
    (hne : manifoldTransverseSign4D orient f g x y ≠ 0) :
    |manifoldTransverseSign4D orient f g x y| = 1 := by
  unfold manifoldTransverseSign4D at hne ⊢
  dsimp only at hne ⊢
  have hcs_pm : orient.chartSign (chartAt Euc4 (f x)) (f x) = 1 ∨
      orient.chartSign (chartAt Euc4 (f x)) (f x) = -1 :=
    orient.chartSign_eq_pm_one (chartAt Euc4 (f x)) (IsManifold.chart_mem_maximalAtlas _)
      (f x) (mem_chart_source Euc4 _)
  have hts_pm : transverseSign (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (f x) ∘ f) (chartAt Euc4 (f x) ∘ g) x y = 1 ∨
      transverseSign (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (f x) ∘ f) (chartAt Euc4 (f x) ∘ g) x y = -1 := by
    have hts_ne := right_ne_zero_of_mul hne
    unfold transverseSign at hts_ne ⊢
    dsimp only at hts_ne ⊢
    split_ifs at hts_ne ⊢ <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hts_ne]
  rw [abs_mul]
  rcases hcs_pm with hc | hc <;> rcases hts_pm with ht | ht <;> rw [hc, ht] <;> norm_num

/-- Constant-sign transfer of `manifoldTransverseSign4D` under a global `C^∞` diffeomorphism
`φ : Euc 2 ≃ₜ Euc 2` on the right surface! -/
lemma s24c_sign_comp_right_diffeo_const (orient : SmoothOrientation4D M)
    {f g : Euc 2 → M}
    (hg_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g)
    (φ : Euc 2 ≃ₜ Euc 2) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_inv : ContDiff ℝ ∞ φ.symm) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ (u q : Euc 2), f u = g (φ q) →
        manifoldTransverseSign4D orient f (g ∘ φ) u q =
          s * manifoldTransverseSign4D orient f g u (φ q) := by
  have hdet_ne : ∀ q : Euc 2, LinearMap.det (fderiv ℝ φ q).toLinearMap ≠ 0 := fun q => by
    have hcomp : fderiv ℝ (φ.symm ∘ φ) q = (fderiv ℝ φ.symm (φ q)).comp (fderiv ℝ φ q) :=
      fderiv_comp q (hφ_inv.differentiable (by simp) _) (hφ_cd.differentiable (by simp) _)
    have hid : (φ.symm ∘ φ : Euc 2 → Euc 2) = id := funext φ.symm_apply_apply
    rw [hid, fderiv_id] at hcomp
    have hdet1 : LinearMap.det (fderiv ℝ φ.symm (φ q)).toLinearMap *
        LinearMap.det (fderiv ℝ φ q).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hlm : (fderiv ℝ φ.symm (φ q)).toLinearMap.comp (fderiv ℝ φ q).toLinearMap =
          (ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap := congrArg ContinuousLinearMap.toLinearMap hcomp.symm
      rw [hlm]; exact LinearMap.det_id
    exact right_ne_zero_of_mul (by rw [hdet1]; exact one_ne_zero)
  have hdet_cont : Continuous (fun q : Euc 2 => LinearMap.det (fderiv ℝ φ q).toLinearMap) := by
    have hf_cont : Continuous (fun q : Euc 2 => fderiv ℝ φ q) := hφ_cd.continuous_fderiv (by simp)
    have hdet_eq : (fun q : Euc 2 => LinearMap.det (fderiv ℝ φ q).toLinearMap) = fun q =>
        (fderiv ℝ φ q (EuclideanSpace.single 0 1)) 0 * (fderiv ℝ φ q (EuclideanSpace.single 1 1)) 1 -
        (fderiv ℝ φ q (EuclideanSpace.single 1 1)) 0 * (fderiv ℝ φ q (EuclideanSpace.single 0 1)) 1 := by
      funext q
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    rw [hdet_eq]
    have hEv : ∀ (i j : Fin 2), Continuous (fun q : Euc 2 => (fderiv ℝ φ q (EuclideanSpace.single j 1)) i) := fun i j =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Euc 2) (EuclideanSpace.single j 1)).continuous.comp hf_cont)
    exact ((hEv 0 0).mul (hEv 1 1)).sub ((hEv 0 1).mul (hEv 1 0))
  have hdet_same : ∀ q : Euc 2,
      (0 < LinearMap.det (fderiv ℝ φ q).toLinearMap) ↔
      (0 < LinearMap.det (fderiv ℝ φ 0).toLinearMap) := fun q => by
    have hconn : IsConnected (Set.univ : Set (Euc 2)) := isConnected_univ
    have hne : ∀ x ∈ (Set.univ : Set (Euc 2)), LinearMap.det (fderiv ℝ φ x).toLinearMap ≠ 0 :=
      fun x _ => hdet_ne x
    have hsign_eq : ∀ x : Euc 2,
        (0 < LinearMap.det (fderiv ℝ φ x).toLinearMap ↔ 0 < LinearMap.det (fderiv ℝ φ 0).toLinearMap) := by
      intro x
      by_cases h0 : 0 < LinearMap.det (fderiv ℝ φ 0).toLinearMap
      · simp only [h0, iff_true]
        by_contra hnx
        have hlt : LinearMap.det (fderiv ℝ φ x).toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hnx) (hdet_ne x)
        have hzero : (0 : ℝ) ∈ (fun p : Euc 2 => LinearMap.det (fderiv ℝ φ p).toLinearMap) '' Set.univ :=
          isPreconnected_univ.image _ hdet_cont.continuousOn |>.Icc_subset ⟨x, trivial, rfl⟩ ⟨0, trivial, rfl⟩
            ⟨hlt.le, h0.le⟩
        rcases hzero with ⟨p, _, hp0⟩; exact hdet_ne p hp0
      · simp only [h0, iff_false]
        intro hx
        have hlt : LinearMap.det (fderiv ℝ φ 0).toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp h0) (hdet_ne 0)
        have hzero : (0 : ℝ) ∈ (fun p : Euc 2 => LinearMap.det (fderiv ℝ φ p).toLinearMap) '' Set.univ :=
          isPreconnected_univ.image _ hdet_cont.continuousOn |>.Icc_subset ⟨0, trivial, rfl⟩ ⟨x, trivial, rfl⟩
            ⟨hlt.le, hx.le⟩
        rcases hzero with ⟨p, _, hp0⟩; exact hdet_ne p hp0
    exact hsign_eq q
  let s : ℤ := if 0 < LinearMap.det (fderiv ℝ φ 0).toLinearMap then 1 else -1
  refine ⟨s, by dsimp [s]; split_ifs <;> simp, fun u q hEq => ?_⟩
  unfold manifoldTransverseSign4D
  have hR_diff : DifferentiableAt ℝ (chartAt Euc4 (f u) ∘ g) (φ q) := by
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (f u)) (g (φ q)) := by
      rw [← hEq]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (φ q) hg_sm.contMDiffAt)).differentiableAt (by simp)
  have hts := transverseSign_comp_right_eq (f₁ := chartAt Euc4 (f u) ∘ f) (f₂ := chartAt Euc4 (f u) ∘ g)
    (T := φ) (x₁ := u) (x₂ := q) hR_diff (hφ_cd.differentiable (by simp) q) (hdet_ne q)
  change orient.chartSign (chartAt Euc4 (f u)) (f u) *
      transverseSign (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (f u) ∘ f)
        ((chartAt Euc4 (f u) ∘ g) ∘ φ) u q = _
  rw [hts]; simp only [hdet_same q]
  dsimp only [s]; ring

/-- Reversing the two sheets `(f, g) ↔ (g, f)` on a `whitneySegLoop` filling disc via vertical
reflection `(x, y) ↦ (x, -y)` of `ClosedD2` (preserving `Set.range D`!). -/
lemma s24c_whitneySegLoop_symm_fill {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
    {h₁ : f x₁ = g y₁} {h₂ : f x₂ = g y₂}
    (D : C(ClosedD2, M))
    (hD : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = whitneySegLoop g f y₁ y₂ x₁ x₂ h₁.symm h₂.symm z) ∧
      Set.range D' ⊆ Set.range D := by
  let refl : ClosedD2 → ClosedD2 := fun w =>
    ⟨WithLp.toLp 2 ![(w : Euc 2) 0, -(w : Euc 2) 1], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖WithLp.toLp 2 ![(w : Euc 2) 0, -(w : Euc 2) 1]‖ ^ 2 = ‖(w : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hw : ‖(w : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(w : Euc 2) 0, -(w : Euc 2) 1]), norm_nonneg (w : Euc 2)]⟩
  have hrefl_cont : Continuous refl := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).neg
  refine ⟨⟨fun w => D (refl w), D.continuous.comp hrefl_cont⟩, ?_, by rintro _ ⟨w, rfl⟩; exact ⟨refl w, rfl⟩⟩
  intro z
  let z' : BoundaryS1 := ⟨WithLp.toLp 2 ![(z : Euc 2) 0, -(z : Euc 2) 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 ![(z : Euc 2) 0, -(z : Euc 2) 1]‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [mem_sphere_zero_iff_norm.mp z.2] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(z : Euc 2) 0, -(z : Euc 2) 1])]⟩
  have href_eq : refl (boundaryS1ToD2 z) = boundaryS1ToD2 z' := rfl
  change D (refl (boundaryS1ToD2 z)) = _
  rw [href_eq, hD z']
  have h0eq : (z' : Euc 2) 0 = (z : Euc 2) 0 := rfl
  have h1eq : (z' : Euc 2) 1 = -(z : Euc 2) 1 := rfl
  have ht_b : ∀ w : BoundaryS1, 0 ≤ (1 - (w : Euc 2) 0) / 2 ∧ (1 - (w : Euc 2) 0) / 2 ≤ 1 := fun w => by
    have h0 : |(w : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le (w : Euc 2) (0 : Fin 2)
    have h0' := abs_le.mp h0; exact ⟨by linarith, by linarith⟩
  change (if (0 : ℝ) ≤ (z' : Euc 2) 1 then f (closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2)
      else g (closedD2Seg y₁ y₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2)) =
    (if (0 : ℝ) ≤ (z : Euc 2) 1 then g (closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2)
      else f (closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2))
  by_cases hz1 : (0 : ℝ) < (z : Euc 2) 1
  · have hge : (0 : ℝ) ≤ (z : Euc 2) 1 := hz1.le
    have hnot : ¬ (0 : ℝ) ≤ (z' : Euc 2) 1 := by rw [h1eq]; linarith
    rw [ite_eq_right hnot, ite_eq_left hge]
    exact congrArg g (Subtype.ext (by simp [closedD2Seg, h0eq]))
  · by_cases hlt : (z : Euc 2) 1 < 0
    · have hnot : ¬ (0 : ℝ) ≤ (z : Euc 2) 1 := not_le.mpr hlt
      have hge : (0 : ℝ) ≤ (z' : Euc 2) 1 := by rw [h1eq]; linarith
      rw [ite_eq_left hge, ite_eq_right hnot]
      exact congrArg f (Subtype.ext (by simp [closedD2Seg, h0eq]))
    · have hz0 : (z : Euc 2) 1 = 0 := le_antisymm (not_lt.mp hz1) (not_lt.mp hlt)
      have hz'0 : (z' : Euc 2) 1 = 0 := by rw [h1eq, hz0, neg_zero]
      rw [ite_eq_left (by rw [hz'0]), ite_eq_left (by rw [hz0])]
      have hsq : ((z : Euc 2) 0) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
        rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
        simp only [Real.norm_eq_abs, sq_abs, hz0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero] at h
        linarith
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · have hF : closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2 = x₁ :=
          Subtype.ext (by simp [closedD2Seg, h0eq, hpos])
        have hG : closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2 = y₁ :=
          Subtype.ext (by simp [closedD2Seg, hpos])
        rw [hF, hG, h₁]
      · have hF : closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2 = x₂ :=
          Subtype.ext (by simp [closedD2Seg, h0eq, hneg])
        have hG : closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2 = y₂ :=
          Subtype.ext (by simp [closedD2Seg, hneg])
        rw [hF, hG, h₂]

end SmoothCapWrapperAndSigns

section PairingCombinatorics

/-- Extends a `SwarmFiniteOppositePairing` on `S_old` by one disjoint opposite-sign pair `{p₁, p₂}`. -/
def s24c_pairing_add_two {X : Type} {S_old : Set X} {sgn_old sgn_new : X → ℤ}
    (P : SwarmV5.SwarmFiniteOppositePairing S_old sgn_old)
    (hsgn_old : ∀ x ∈ S_old, sgn_new x = sgn_old x)
    (p₁ p₂ : X) (hp1_out : p₁ ∉ S_old) (hp2_out : p₂ ∉ S_old) (h12 : p₁ ≠ p₂)
    (hopp : sgn_new p₂ = -sgn_new p₁) (habs : |sgn_new p₁| = 1) :
    SwarmV5.SwarmFiniteOppositePairing (S_old ∪ {p₁, p₂}) sgn_new :=
  let inv_fn : ↑(S_old ∪ {p₁, p₂}) → ↑(S_old ∪ {p₁, p₂}) := fun x =>
    if hx : x.1 ∈ S_old then ⟨(P.inv ⟨x.1, hx⟩).1, Set.mem_union_left _ (P.inv ⟨x.1, hx⟩).2⟩
    else if x.1 = p₁ then ⟨p₂, Set.mem_union_right _ (Or.inr rfl)⟩
    else ⟨p₁, Set.mem_union_right _ (Or.inl rfl)⟩
  { finite := P.finite.union ((Set.finite_singleton p₁).union (Set.finite_singleton p₂))
    inv := inv_fn
    involutive := fun ⟨x, hx_mem⟩ => by
      apply Subtype.ext
      by_cases hx : x ∈ S_old
      · have h1 : (inv_fn ⟨x, hx_mem⟩).1 = (P.inv ⟨x, hx⟩).1 := by dsimp [inv_fn]; rw [dite_eq_left hx]
        have h2 : (inv_fn ⟨x, hx_mem⟩).1 ∈ S_old := h1 ▸ (P.inv ⟨x, hx⟩).2
        have h3 : (inv_fn (inv_fn ⟨x, hx_mem⟩)).1 = (P.inv ⟨(inv_fn ⟨x, hx_mem⟩).1, h2⟩).1 := by
          dsimp [inv_fn]; rw [dite_eq_left h2]
        rw [h3]
        have hsub : (⟨(inv_fn ⟨x, hx_mem⟩).1, h2⟩ : S_old) = P.inv ⟨x, hx⟩ := Subtype.ext h1
        rw [hsub]; exact congrArg Subtype.val (P.involutive ⟨x, hx⟩)
      · rcases hx_mem with hS | (h1 | h2)
        · exact absurd hS hx
        · have hstep1 : (inv_fn ⟨x, Or.inr (Or.inl h1)⟩).1 = p₂ := by
            dsimp [inv_fn]; rw [dite_eq_right hx, ite_eq_left h1]
          have hstep2 : (inv_fn (inv_fn ⟨x, Or.inr (Or.inl h1)⟩)).1 = p₁ := by
            dsimp [inv_fn]; rw [dite_eq_right (hstep1.symm ▸ hp2_out), ite_eq_right (hstep1.symm ▸ h12.symm)]
          exact hstep2.trans h1.symm
        · have hstep1 : (inv_fn ⟨x, Or.inr (Or.inr h2)⟩).1 = p₁ := by
            dsimp [inv_fn]; rw [dite_eq_right hx, ite_eq_right (h2.symm ▸ h12.symm)]
          have hstep2 : (inv_fn (inv_fn ⟨x, Or.inr (Or.inr h2)⟩)).1 = p₂ := by
            dsimp [inv_fn]; rw [dite_eq_right (hstep1.symm ▸ hp1_out), ite_eq_left hstep1]
          exact hstep2.trans h2.symm
    no_fixed := fun ⟨x, hx_mem⟩ hfix => by
      have hval : (inv_fn ⟨x, hx_mem⟩).1 = x := congrArg Subtype.val hfix
      by_cases hx : x ∈ S_old
      · have h1 : (inv_fn ⟨x, hx_mem⟩).1 = (P.inv ⟨x, hx⟩).1 := by dsimp [inv_fn]; rw [dite_eq_left hx]
        exact P.no_fixed ⟨x, hx⟩ (Subtype.ext (h1.symm.trans hval))
      · rcases hx_mem with hS | (h1 | h2)
        · exact absurd hS hx
        · have hs : (inv_fn ⟨x, Or.inr (Or.inl h1)⟩).1 = p₂ := by
            dsimp [inv_fn]; rw [dite_eq_right hx, ite_eq_left h1]
          exact h12 (h1.symm.trans (hval.symm.trans hs))
        · have hs : (inv_fn ⟨x, Or.inr (Or.inr h2)⟩).1 = p₁ := by
            dsimp [inv_fn]; rw [dite_eq_right hx, ite_eq_right (h2.symm ▸ h12.symm)]
          exact h12 (hs.symm.trans (hval.trans h2))
    opposite := fun ⟨x, hx_mem⟩ => by
      by_cases hx : x ∈ S_old
      · have h1 : (inv_fn ⟨x, hx_mem⟩).1 = (P.inv ⟨x, hx⟩).1 := by dsimp [inv_fn]; rw [dite_eq_left hx]
        change sgn_new (inv_fn ⟨x, hx_mem⟩).1 = -sgn_new x
        rw [h1, hsgn_old _ (P.inv ⟨x, hx⟩).2, hsgn_old _ hx]; exact P.opposite ⟨x, hx⟩
      · rcases hx_mem with hS | (h1 | h2)
        · exact absurd hS hx
        · have hs : (inv_fn ⟨x, Or.inr (Or.inl h1)⟩).1 = p₂ := by
            dsimp [inv_fn]; rw [dite_eq_right hx, ite_eq_left h1]
          change sgn_new (inv_fn ⟨x, Or.inr (Or.inl h1)⟩).1 = -sgn_new x
          rw [hs, h1]; exact hopp
        · have hs : (inv_fn ⟨x, Or.inr (Or.inr h2)⟩).1 = p₁ := by
            dsimp [inv_fn]; rw [dite_eq_right hx, ite_eq_right (h2.symm ▸ h12.symm)]
          change sgn_new (inv_fn ⟨x, Or.inr (Or.inr h2)⟩).1 = -sgn_new x
          rw [hs, h2, hopp, neg_neg]
    sign_abs := fun ⟨x, hx_mem⟩ => by
      change |sgn_new x| = 1
      rcases hx_mem with hS | (h1 | h2)
      · rw [hsgn_old _ hS]; exact P.sign_abs ⟨x, hS⟩
      · rw [h1]; exact habs
      · rw [h2, hopp, abs_neg]; exact habs }

end PairingCombinatorics

section StripShrinkAndDiameter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s24c_strip_shrink_1d {φ : Euc 2 ≃ₜ Euc 2} {U : Set ClosedD2} (hU_fin : U.Finite)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hU_off : ∀ u ∈ U, ∀ s : ℝ, |s| ≤ 1 + δ → (u : Euc 2) ≠ φ (WithLp.toLp 2 ![s, 0])) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      ∀ u ∈ U, ∀ s t : ℝ, |s| ≤ 1 + δ' → |t| ≤ δ' → (u : Euc 2) ≠ φ (WithLp.toLp 2 ![s, t]) := by
  let S : Set (Euc 2) := (fun u : ClosedD2 => φ.symm u.1) '' U
  have hS_fin : S.Finite := hU_fin.image _
  have hS_off : ∀ x ∈ S, ∀ s : ℝ, |s| ≤ 1 + δ → x ≠ WithLp.toLp 2 ![s, 0] := by
    rintro _ ⟨u, hu, rfl⟩ s hs hEq
    exact hU_off u hu s hs (by rw [← hEq, φ.apply_symm_apply])
  let B : Set (Euc 2) := {x ∈ S | |x 0| ≤ 1 + δ}
  have hB_fin : B.Finite := hS_fin.subset (by exact fun _ hx => hx.1)
  have hB_pos : ∀ x ∈ B, 0 < |x 1| := fun x ⟨hxS, hx0⟩ => by
    refine abs_pos.mpr fun hx1 => hS_off x hxS (x 0) hx0 ?_
    ext i; fin_cases i <;> simp [hx1]
  by_cases hBe : B.Nonempty
  · obtain ⟨m, hmB, hm_min⟩ := hB_fin.toFinset.exists_min_image (fun x : Euc 2 => |x 1|)
      (hBe.imp fun x hx => hB_fin.mem_toFinset.mpr hx)
    have hmB' : m ∈ B := hB_fin.mem_toFinset.mp hmB
    refine ⟨min δ (|m 1| / 2), lt_min hδ0 (by linarith [hB_pos m hmB']), min_le_left _ _, ?_⟩
    intro u hu s t hs ht hEq
    let x : Euc 2 := φ.symm u.1
    have hx_eq : x = WithLp.toLp 2 ![s, t] := by dsimp only [x]; rw [hEq, φ.symm_apply_apply]
    have hxB : x ∈ B := ⟨⟨u, hu, rfl⟩, by
      rw [hx_eq]; exact hs.trans (by linarith [min_le_left δ (|m 1| / 2)])⟩
    have hle : |m 1| ≤ |x 1| := hm_min x (hB_fin.mem_toFinset.mpr hxB)
    have hx1 : |x 1| = |t| := by rw [hx_eq]; rfl
    have hlt : |t| ≤ |m 1| / 2 := ht.trans (min_le_right _ _)
    linarith [hB_pos m hmB']
  · refine ⟨δ, hδ0, le_rfl, fun u hu s t hs ht hEq => ?_⟩
    let x : Euc 2 := φ.symm u.1
    have hx_eq : x = WithLp.toLp 2 ![s, t] := by dsimp only [x]; rw [hEq, φ.symm_apply_apply]
    exact hBe ⟨x, ⟨u, hu, rfl⟩, by rw [hx_eq]; exact hs⟩

/-- Shrinks `δ_s j ∈ (0, min (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8)))` simultaneously
below all non-arc interior hits of EVERY `D.W i` on both `F` and `G` strips! -/
theorem s24c_strip_shrink_all
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    {B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0}
    {K_par : Set M}
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) :
    ∃ δ_s : B.Idx → ℝ,
      (∀ j, 0 < δ_s j ∧ δ_s j ≤ B.δ_strip j ∧ δ_s j ≤ (D.W j).r_top / 8 ∧ δ_s j ≤ D.ρ' j / 8) ∧
      (∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ_s j → |t| ≤ δ_s j →
        (D.W i).wCore p ≠ D.Φ' j (parabSheetF (WithLp.toLp 2 ![s, t]))) ∧
      (∀ i j : B.Idx, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ, |s| ≤ 1 + δ_s j → |t| ≤ δ_s j →
        (D.W i).wCore p ≠ D.Φ' j (parabSheetG (WithLp.toLp 2 ![t, s]))) ∧
      (∀ i : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_s i →
        (D.W i).wCore p ≠ D.Φ' i (parabSheetG (WithLp.toLp 2 ![0, s]))) := by
  have hW_lf : LocallyFinite fun i : B.Idx => (D.W i).wCore '' parabLens2D :=
    B.hShell920_lf.subset fun i _ ⟨p, hp, hEq⟩ =>
      hEq ▸ D.hW_shell i _ (v6attack_wCore_mem_thickening (D.W i) hp)
  have hOne : ∀ j : B.Idx, ∃ δ' : ℝ,
      0 < δ' ∧ δ' ≤ B.δ_strip j ∧ δ' ≤ (D.W j).r_top / 8 ∧ δ' ≤ D.ρ' j / 8 ∧
      (∀ i : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ' → |t| ≤ δ' →
        (D.W i).wCore p ≠ D.Φ' j (parabSheetF (WithLp.toLp 2 ![s, t]))) ∧
      (∀ i : B.Idx, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ, |s| ≤ 1 + δ' → |t| ≤ δ' →
        (D.W i).wCore p ≠ D.Φ' j (parabSheetG (WithLp.toLp 2 ![t, s]))) := by
    intro j
    let δ₀ : ℝ := min (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))
    have hδ₀0 : 0 < δ₀ := lt_min (B.hδs0 j) (lt_min (by linarith [(D.W j).hrtop_pos]) (by linarith [D.hρ'0 j]))
    have hI_M0 : {i : B.Idx | ((D.W i).wCore '' parabLens2D ∩ Set.range (sub24_baseCap0 outCaps (B.baseIdx j)).disc.core).Nonempty}.Finite :=
      hW_lf.finite_nonempty_inter_compact (isCompact_range (sub24_baseCap0 outCaps (B.baseIdx j)).disc.core.continuous)
    let U_F : Set ClosedD2 := {v : ClosedD2 | ∃ i : B.Idx, ∃ p ∈ parabLensInt2D,
      (D.W i).wCore p = (sub24_baseCap0 outCaps (B.baseIdx j)).disc.core v}
    have hUF_fin : U_F.Finite :=
      (hI_M0.biUnion fun i _ => (D.hFin_M0 i (B.baseIdx j)).image Prod.snd).subset fun v ⟨i, p, hp, hEq⟩ =>
        Set.mem_biUnion ⟨(D.W i).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨v, hEq.symm⟩⟩
          ⟨(p, v), ⟨hp, hEq⟩, rfl⟩
    obtain ⟨δ_F, hδF0, hδF_le, hUF_clr⟩ := s24c_strip_shrink_1d (φ := B.φ_F j) hUF_fin hδ₀0
      fun v ⟨i, p, hp, hEq⟩ s hs hv_eq => by
        have hF := B.hΦ_sheetF j s 0 (hs.trans (by linarith [min_le_left (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))]))
          (by simp [(B.hδs0 j).le])
        rw [← hv_eq, discCoreMap4D_eq_core] at hF
        exact D.hOff_Farc i j p hp s (hs.trans (by linarith [min_le_left (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))]))
          (hEq.trans hF.symm)
    have hI_par : {i : B.Idx | ((D.W i).wCore '' parabLens2D ∩ Set.range (C0.C_par (B.parIdx j)).disc.core).Nonempty}.Finite :=
      hW_lf.finite_nonempty_inter_compact (isCompact_range (C0.C_par (B.parIdx j)).disc.core.continuous)
    let U_G : Set ClosedD2 := {u : ClosedD2 | ∃ i : B.Idx, ∃ p ∈ parabLensInt2D,
      (D.W i).wCore p = (C0.C_par (B.parIdx j)).disc.core u}
    have hUG_fin : U_G.Finite :=
      (hI_par.biUnion fun i _ => (D.hFin_par i (B.parIdx j)).image Prod.snd).subset fun u ⟨i, p, hp, hEq⟩ =>
        Set.mem_biUnion ⟨(D.W i).wCore p, ⟨p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩, ⟨u, hEq.symm⟩⟩
          ⟨(p, u), ⟨hp, hEq⟩, rfl⟩
    let swap : Euc 2 ≃ₜ Euc 2 :=
      { toFun := fun p => WithLp.toLp 2 ![p 1, p 0]
        invFun := fun p => WithLp.toLp 2 ![p 1, p 0]
        left_inv := fun p => by ext a; fin_cases a <;> rfl
        right_inv := fun p => by ext a; fin_cases a <;> rfl
        continuous_toFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun a => by fin_cases a <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous)
        continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun a => by fin_cases a <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous) }
    have hsw : ∀ a b : ℝ, swap (WithLp.toLp 2 ![a, b]) = WithLp.toLp 2 ![b, a] := fun a b => by
      ext c; fin_cases c <;> rfl
    obtain ⟨δ_G, hδG0, hδG_le, hUG_clr⟩ := s24c_strip_shrink_1d (φ := swap.trans (B.φ_G j)) hUG_fin hδ₀0
      fun u ⟨i, p, hp, hEq⟩ s hs hu_eq => by
        change (u : Euc 2) = B.φ_G j (swap (WithLp.toLp 2 ![s, 0])) at hu_eq
        have hG := B.hΦ_sheetG j 0 s (hs.trans (by linarith [min_le_left (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))]))
          (by simp [(B.hδs0 j).le])
        rw [hsw] at hu_eq
        rw [← hu_eq, discCoreMap4D_eq_core] at hG
        exact D.hOff_Garc i j p hp s (hs.trans (by linarith [min_le_left (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))]))
          (hEq.trans hG.symm)
    let δ' : ℝ := min δ_F δ_G
    have hδ'0 : 0 < δ' := lt_min hδF0 hδG0
    have hδ'_le0 : δ' ≤ δ₀ := (min_le_left _ _).trans hδF_le
    refine ⟨δ', hδ'0, hδ'_le0.trans (min_le_left _ _),
      hδ'_le0.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hδ'_le0.trans ((min_le_right _ _).trans (min_le_right _ _)), ?_, ?_⟩
    · intro i p hp s t hs ht hEq
      have hs_rtop : |s| ≤ 1 + (D.W j).r_top / 8 := hs.trans (by linarith [hδ'_le0, min_le_right (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8)), min_le_left ((D.W j).r_top / 8) (D.ρ' j / 8)])
      have ht_rtop : |t| ≤ (D.W j).r_top / 8 := ht.trans (hδ'_le0.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hs_str : |s| ≤ 1 + B.δ_strip j := hs.trans (by linarith [hδ'_le0, min_le_left (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))])
      have ht_str : |t| ≤ B.δ_strip j := ht.trans (hδ'_le0.trans (min_le_left _ _))
      rw [D.hF_eq j s t hs_rtop ht_rtop, B.hΦ_sheetF j s t hs_str ht_str] at hEq
      let v : ClosedD2 := ⟨B.φ_F j (WithLp.toLp 2 ![s, t]), Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num) (B.hφF_ball j ⟨WithLp.toLp 2 ![s, t], ⟨hs_str, ht_str⟩, rfl⟩))⟩
      rw [discCoreMap4D_eq_core _ v] at hEq
      exact hUF_clr v ⟨i, p, hp, hEq⟩ s t (hs.trans (by linarith [min_le_left δ_F δ_G])) (ht.trans (min_le_left _ _)) rfl
    · intro i _ p hp t s hs ht hEq
      have hs_rtop : |s| ≤ 1 + (D.W j).r_top / 8 := hs.trans (by linarith [hδ'_le0, min_le_right (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8)), min_le_left ((D.W j).r_top / 8) (D.ρ' j / 8)])
      have ht_rtop : |t| ≤ (D.W j).r_top / 8 := ht.trans (hδ'_le0.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hs_str : |s| ≤ 1 + B.δ_strip j := hs.trans (by linarith [hδ'_le0, min_le_left (B.δ_strip j) (min ((D.W j).r_top / 8) (D.ρ' j / 8))])
      have ht_str : |t| ≤ B.δ_strip j := ht.trans (hδ'_le0.trans (min_le_left _ _))
      rw [D.hG_eq j t s hs_rtop ht_rtop, B.hΦ_sheetG j t s hs_str ht_str] at hEq
      let u : ClosedD2 := ⟨B.φ_G j (WithLp.toLp 2 ![t, s]), Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num) (B.hφG_ball j ⟨WithLp.toLp 2 ![t, s], ⟨ht_str, hs_str⟩, rfl⟩))⟩
      rw [discCoreMap4D_eq_core _ u] at hEq
      have hbad := hUG_clr u ⟨i, p, hp, hEq⟩ s t (hs.trans (by linarith [min_le_right δ_F δ_G])) (ht.trans (min_le_right _ _))
      change (u : Euc 2) ≠ B.φ_G j (swap (WithLp.toLp 2 ![s, t])) at hbad
      rw [hsw] at hbad; exact hbad rfl
  choose δ_s hδs_pos hδs_str hδs_rtop hδs_rho hF_clr hG_clr using hOne
  refine ⟨δ_s, fun j => ⟨hδs_pos j, hδs_str j, hδs_rtop j, hδs_rho j⟩,
    fun i j => hF_clr j i, fun i j => hG_clr j i, ?_⟩
  intro i p hp s hs hEq
  rw [D.hG_eq i 0 s (hs.trans (by linarith [hδs_rtop i])) (by simp; linarith [(D.W i).hrtop_pos])] at hEq
  exact D.hOff_Garc i i p hp s (hs.trans (by linarith [hδs_str i])) hEq

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Universal Round-1 Push-Off Star-Union Diameter Bound (`s24c_pushOff_star_diameter_r1Whit`)**:
Any set `S` whose every point lies within `3 * extra05_r1SlabClearRadius η_fill (r x₀)` of some
anchor `x₀ ∈ M` satisfies `HasControlDiameter r (extra05_r1WhitRadius η_fill) S` (with `> 1.5×`
headroom inside `extra05_r1WhitRadius = 12 * extra05_r1SlabClearRadius`)! -/
theorem s24c_pushOff_star_diameter_r1Whit {η_fill : ControlRadius} {S : Set M} {x₀ : M}
    (hRad : ∀ y ∈ S, dist (r x₀) (r y) < (3 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀)) :
    HasControlDiameter r (extra05_r1WhitRadius η_fill) S := by
  intro y₁ hy₁ y₂ hy₂
  set R₀ := extra05_r1SlabClearRadius η_fill (r x₀)
  set R₁ := extra05_r1SlabClearRadius η_fill (r y₁)
  have hR₀ : 0 < R₀ := (extra05_r1SlabClearRadius η_fill).pos (r x₀)
  have hR₁ : 0 < R₁ := (extra05_r1SlabClearRadius η_fill).pos (r y₁)
  have h1 : dist (r x₀) (r y₁) < 3 * R₀ := hRad y₁ hy₁
  have h2 : dist (r x₀) (r y₂) < 3 * R₀ := hRad y₂ hy₂
  have hlip := (abs_le.mp (s24c_r1SlabClear_lipschitz η_fill (r x₀) (r y₁))).2
  have hR₀_le : R₀ < (4 / 3 : ℝ) * R₁ := by linarith
  have htri : dist (r y₁) (r y₂) ≤ dist (r y₁) (r x₀) + dist (r x₀) (r y₂) := dist_triangle _ _ _
  rw [dist_comm (r y₁) (r x₀)] at htri
  have h12 : extra05_r1SlabClearRadius η_fill (r y₁) = extra05_r1WhitRadius η_fill (r y₁) / 12 := by
    unfold extra05_r1SlabClearRadius
    have h1lip : ∀ a b : HalfLine,
        |extra05_r1WhitRadius η_fill a - extra05_r1WhitRadius η_fill b| ≤ dist a b := by
      unfold extra05_r1WhitRadius; exact chainControlRadius_one_lipschitz _ (by omega)
    rw [chainControlRadius_eq_div_of_one_lipschitz _ h1lip]; norm_num
  have hR1_eq : R₁ = extra05_r1WhitRadius η_fill (r y₁) / 12 := h12
  linarith

end StripShrinkAndDiameter

#print axioms s24c_smoothCap_of_pushed_disc
#print axioms s24c_sign_comp_right_diffeo_const
#print axioms s24c_whitneySegLoop_symm_fill
#print axioms s24c_strip_shrink_all
#print axioms s24c_pushOff_star_diameter_r1Whit

end Poincare4DModern.Core
