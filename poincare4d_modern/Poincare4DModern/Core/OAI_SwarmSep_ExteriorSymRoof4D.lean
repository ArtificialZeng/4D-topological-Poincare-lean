import Poincare4DModern.Core.OAI_SwarmSep_ExteriorSymAnn4D
import Poincare4DModern.Core.BKKPR17_18SymContractRoof4D
import Poincare4DModern.Core.BKKPR17_18SymContractAssemble4D

/-!
# Exterior Symmetric Contraction — Exact B-Side Roof, Collar & Tube Chain
(`OAI_SwarmSep_ExteriorSymRoof4D`)

Upgrades the 4 frozen B-side smooth annulus attachments:
- `archCapEllip4D` → `archCapEllip4D_exact` (`r_in = 1/2 → 1/3`)
- `archCapBotCollar4D` → `archCapBotCollar4D_exact` (`r_in = 1/3 → 2/9`)
- `archCapVertTube4D` → `archCapVertTube4D_exact` (`r_in = 2/9 → 4/27`, through `orthEps2D ε`)
- `torusRoofCapB4D` → `torusRoofCapB4D_exact` (`r_in = 4/27 → 8/81`)

using `attachSmoothAnnulus4D_exact` (preserving `SymTorusInvariant R_tube`, global collar
injectivity, outer-locus avoidance of any closed obstacle `Z_ext`, and exact inner-disk framing
and `discCoreMap4D` germs), then composes them with `archCapCore4D_exact` into
`torusRoofCapB4D_full_exact`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section Helpers

/-- Any point of `torusLocalChart4D q` with `‖q.1‖ ≤ 1/4` and `‖q.2‖ ≤ 1` satisfies
`7/8 < (torusThickInvPhi (torusLocalChart4D q)) 0`. -/
lemma extSym_torusLocalChart4D_phi0_gt {q : Euc4}
    (hq1 : ‖(euc4ToEuc2Prod q).1‖ ≤ 1 / 4) (hq2 : ‖(euc4ToEuc2Prod q).2‖ ≤ 1) :
    (7 / 8 : ℝ) < (torusThickInvPhi (torusLocalChart4D q)) 0 := by
  have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hinv := torusThickInv_leftInverse hθ1 hφ1 hq2
  have hβ_abs : |(euc4ToEuc2Prod q).1 1| ≤ 1 / 4 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2)
    rw [Real.norm_eq_abs] at h; exact h.trans hq1
  have hβ2 : ((euc4ToEuc2Prod q).1 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hβ_abs, abs_nonneg ((euc4ToEuc2Prod q).1 1)]
  change (7 / 8 : ℝ) < (torusThickInvPhi (torusThickMap _ _ _)) 0
  rw [hinv.2.1]
  simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod q).1 1)
  linarith only [hcos, hβ2]

/-- Scaled centers and radii of the two `basisB` inner core holes inside `torusRoofCapB4D_full_exact`. -/
def symBHoleCenter (ε : ℝ) (k : Fin 2) : Euc2 :=
  (16 / 81 : ℝ) • orthEps2DInv ε (archHoleCenter k)

def symBHoleRadius (k : Fin 2) : ℝ :=
  (16 / 81 : ℝ) * archHoleRadius k

lemma symBHoleRadius_pos (k : Fin 2) : 0 < symBHoleRadius k := by
  unfold symBHoleRadius archHoleRadius
  match k with
  | 0 => norm_num
  | 1 => norm_num

lemma extSym_scale_orth_sub {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : Fin 2) (x : Euc2) :
    (81 / 16 : ℝ) • orthEps2D ε x - archHoleCenter k =
      (81 / 16 : ℝ) • orthEps2D ε (x - symBHoleCenter ε k) := by
  have hlin : orthEps2D ε (x - symBHoleCenter ε k) =
      orthEps2D ε x - (16 / 81 : ℝ) • archHoleCenter k := by
    change orthEps2DCLM ε (x - (16 / 81 : ℝ) • orthEps2DInv ε (archHoleCenter k)) = _
    rw [map_sub, map_smul]
    change orthEps2D ε x - (16 / 81 : ℝ) • orthEps2D ε (orthEps2DInv ε (archHoleCenter k)) = _
    rw [orthEps2D_rightInv hε]
  rw [hlin, smul_sub, smul_smul]; norm_num

lemma extSym_scale_orth_dist {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : Fin 2) (x : Euc2) :
    ‖(81 / 16 : ℝ) • orthEps2D ε x - archHoleCenter k‖ =
      (81 / 16 : ℝ) * ‖x - symBHoleCenter ε k‖ := by
  rw [extSym_scale_orth_sub hε k x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 81 / 16), norm_orthEps2D hε]

end Helpers

/-! ## Part 1 — `archCapEllip4D_exact` (`r_in = 1/2 → 1/3`) -/

section EllipExact

set_option maxHeartbeats 1200000 in
theorem archCapEllip4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (b_arch b_ellip : FramedDiskBoundary M K)
    (hb_arch : ∀ p : attachingRegion,
      b_arch.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))))
    (hb_ellip : ∀ p : attachingRegion,
      b_ellip.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_arch : SmoothCap4D b_arch)
    (hDarch_rng_inv : Set.range D_arch.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand)
    (hDarch_rng_M : Set.range D_arch.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb)
    (hDarch_open : D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        1 / 32 < ‖archRoofY w - torusBaseE0‖})) ∪ C_B.symBandOpen)
    (hDarch_collar : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      D_arch.disc.framing p = D_arch.disc.framing q → p = q)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_barch : Disjoint (Set.range b_arch.map) Z_ext) :
    ∃ D : SmoothCap4D b_ellip,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖})) ∪ C_B.symBandOpen ∧
      (∀ p q : StandardHandle, 1 / 3 ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = D.disc.framing q → p = q) ∧
      D.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
        (D_arch.disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∪
          (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (torusThickInvV w) 0 < -(1 / 6 : ℝ)})) ∪
          (V_amb \ Z_ext) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 →
        D.disc.framing p = D_arch.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 2 →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x => discCoreMap4D D_arch.disc ((3 / 2 : ℝ) • x)) := by
  classical
  have hH := archHeight_bounds
  have hH_pos : 0 < archHeight := by linarith only [hH.1]
  let a₀ : ℝ := 16 * archHeight * R_tube
  let b₀ : ℝ := 2 * R_tube
  have ha0 : 0 < a₀ := by dsimp [a₀]; positivity
  have hb0 : 0 < b₀ := by dsimp [b₀]; positivity
  have haR : a₀ < 1 / 32 := by dsimp [a₀]; nlinarith only [hH.2, hR0, hR_le]
  have hbR : b₀ < 1 / 32 := by dsimp [b₀]; linarith only [hR0, hR_le]
  -- Annulus map: `z ↦ S.torusMap j (archMap4D symCs (torusBaseE0 + ellipToCircle2D a₀ b₀ (1/32) (radAff4D (-2) 4 z).1, z.2))`
  let liftE : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (torusBaseE0 + ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2)
  let F_in4 : Euc4 → Euc4 := fun z => liftE (radAff4D (-2) 4 z)
  let F_out : Euc4 → M := fun z => S.torusMap j (archMap4D symCs (F_in4 z))
  -- Open neighborhood where `archMap4D symCs` is smooth & has bijective fderiv
  let U_arch_imm : Set Euc4 :=
    archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)} ∩
      archMap4D symCs ⁻¹' (S.torusOpenDom j)
  have hUarch_open : IsOpen U_arch_imm := by
    have hbij_open : IsOpen (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hqU, hqbij⟩
      let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (archMap4D symCs) q
      let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
      let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hrL_pos : 0 < rL := by positivity
      have hcont : ContinuousAt (fderiv ℝ (archMap4D symCs)) q :=
        ((contDiffOn_archMap4D symCs).continuousOn_fderiv_of_isOpen isOpen_archOpenDom (by simp)).continuousAt
          (isOpen_archOpenDom.mem_nhds hqU)
      filter_upwards [isOpen_archOpenDom.mem_nhds hqU, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxU hxB
      refine ⟨hxU, ?_⟩
      suffices hinj : Function.Injective (fderiv ℝ (archMap4D symCs) x) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdist : ‖fderiv ℝ (archMap4D symCs) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
        have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
        have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
        have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
        dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
      have hsub : ‖L v‖ = ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ := by
        simp only [sub_apply, hv, zero_sub, norm_neg]
      have hup : ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ ≤ ‖fderiv ℝ (archMap4D symCs) x - L‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
      exact norm_eq_zero.mp hv0
    have h2 := ((contDiffOn_archMap4D symCs).continuousOn).isOpen_inter_preimage isOpen_archOpenDom (S.isOpen_torusOpenDom j)
    have hEq : U_arch_imm = (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) ∩
        (archOpenDom ∩ archMap4D symCs ⁻¹' (S.torusOpenDom j)) := by
      ext q; simp only [U_arch_imm, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
    rw [hEq]; exact hbij_open.inter h2
  -- Open domain `U_out` of `F_out`
  let U_rad : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4}
  have hUrad_open : IsOpen U_rad :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hrad_cd : ContDiffOn ℝ ∞ (radAff4D (-2) 4) U_rad :=
    (contDiffOn_radAff4D (-2) 4).mono fun z hz => norm_ne_zero_iff.mp (by linarith only [hz.1])
  have hrad_range : ∀ z ∈ U_rad,
      1 / 2 < ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ < 3 := fun z hz => by
    rw [radAff4D_norm (by linarith only [hz.1]) (by linarith only [hz.2])]
    constructor <;> linarith only [hz.1, hz.2]
  have hliftE_cd : ContDiffOn ℝ ∞ liftE {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.add ((contDiffOn_ellipToCircle2D a₀ b₀ (1 / 32)).comp euc4FstCLM.contDiff.contDiffOn
        fun _ hq => hq)).prodMk euc4SndCLM.contDiff.contDiffOn)
  have hFin4_cd : ContDiffOn ℝ ∞ F_in4 U_rad :=
    hliftE_cd.comp hrad_cd fun z hz => norm_ne_zero_iff.mp (by linarith only [(hrad_range z hz).1])
  let U_out : Set Euc4 := U_rad ∩ {z : Euc4 | 0 < a₀ + (1 / 32 - a₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1) ∧
    0 < b₀ + (1 / 32 - b₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)} ∩ F_in4 ⁻¹' U_arch_imm
  have hUout_open : IsOpen U_out := by
    have hnorm_rad : ContinuousOn (fun z => ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖) U_rad :=
      (continuous_norm.comp euc4FstCLM.continuous).comp_continuousOn hrad_cd.continuousOn
    have h1 : IsOpen (U_rad ∩ {z | 0 < a₀ + (1 / 32 - a₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) :=
      (continuousOn_const.add (continuousOn_const.mul (hnorm_rad.sub continuousOn_const))).isOpen_inter_preimage
        hUrad_open isOpen_Ioi
    have h2 : IsOpen (U_rad ∩ {z | 0 < b₀ + (1 / 32 - b₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) :=
      (continuousOn_const.add (continuousOn_const.mul (hnorm_rad.sub continuousOn_const))).isOpen_inter_preimage
        hUrad_open isOpen_Ioi
    have h3 : IsOpen (U_rad ∩ F_in4 ⁻¹' U_arch_imm) := hFin4_cd.continuousOn.isOpen_inter_preimage hUrad_open hUarch_open
    have hEq : U_out = (U_rad ∩ {z | 0 < a₀ + (1 / 32 - a₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) ∩
        (U_rad ∩ {z | 0 < b₀ + (1 / 32 - b₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) ∩
        (U_rad ∩ F_in4 ⁻¹' U_arch_imm) := by
      ext z; simp only [U_out, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
    rw [hEq]; exact (h1.inter h2).inter h3
  have hAnn_props : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 ∧
      31 / 32 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 33 / 32 ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0‖ ≤ 1 / 32 ∧
      2 * R_tube ≤ ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖ ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → 2 * R_tube < ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖) := by
    intro z h1 h2 hv
    have hrn : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ = -2 * ‖(euc4ToEuc2Prod z).1‖ + 4 :=
      radAff4D_norm (by linarith only [h1]) (by linarith only [h2])
    have hw1 : 1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ := by linarith only [hrn, h2]
    have hw2 : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 := by linarith only [hrn, h1]
    have heb := ellipToCircle2D_botNorm_bounds hR0 hR_le hw1 hw2
    have hfst : (euc4ToEuc2Prod (F_in4 z)).1 = torusBaseE0 + ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      dsimp only [F_in4, liftE]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : (euc4ToEuc2Prod (F_in4 z)).2 = (euc4ToEuc2Prod z).2 := by
      dsimp only [F_in4, liftE]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radAff4D_snd]
    have hsub : (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      rw [hfst, add_sub_cancel_left]
    have hy_lo : 31 / 32 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-(ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1))
      rw [sub_neg_eq_add, ← hfst, norm_torusBaseE0, norm_neg] at htri
      linarith only [htri, heb.1]
    have hy_hi : ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 33 / 32 := by
      rw [hfst]; calc ‖torusBaseE0 + _‖ ≤ ‖torusBaseE0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 32 := by rw [norm_torusBaseE0]; linarith only [heb.1]
        _ = 33 / 32 := by norm_num
    refine ⟨hw1, hw2, hy_lo, hy_hi, by rw [hsnd]; exact hv, by rw [hsub]; exact heb.1,
      by rw [hsub]; exact heb.2.2.1, fun hlt => by rw [hsub]; exact heb.2.2.2 (by linarith only [hrn, hlt])⟩
  -- Key `SymTorusInvariant R_tube` bound on any `archMap4D symCs (F_in4 z)` (disjoint from shaft `‖q‖ ≤ R_tube / 3`)!
  have hFin4_inv : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → SymTorusInvariant R_tube (archMap4D symCs (F_in4 z)) := fun {z} h1 h2 hv => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    refine ⟨htb.2.1, fun _ => htb.2.2.1, ?_, fun h => htb.2.2.2.2.1 ⟨h.2.1, h.2.2⟩,
      fun _ => by linarith only [htb.2.2.2.1], fun h => by linarith only [htb.2.2.2.1, h.2.2]⟩
    rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
    have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube / 3 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hβ_abs : |(euc4ToEuc2Prod q).1 1| ≤ R_tube / 3 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hroof_z : archRoofY (archMap4D symCs (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).1 :=
      htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])
    have hroof_q : archRoofY (torusLocalChart4D q) = torusBaseE0 + botRoofMap2D (euc4ToEuc2Prod q).1 := by
      unfold archRoofY torusLocalChart4D botRoofMap2D; rw [hinv_q.1, hinv_q.2.1]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
        add_zero, neg_neg]
      have hpi := Real.two_le_pi
      rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
        (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
      abel
    have hbot_eq : (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = botRoofMap2D (euc4ToEuc2Prod q).1 := by
      have h := congrArg (fun w => archRoofY w - torusBaseE0) hEq
      rw [hroof_z, hroof_q, add_sub_cancel_left] at h; exact h.symm
    -- Upper bound `‖botRoofLinInvCLM (botRoofMap2D q.1)‖ < 2 * R_tube`!
    set α := (euc4ToEuc2Prod q).1 0; set β := (euc4ToEuc2Prod q).1 1
    have h0_lt : |botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight)| ≤ R_tube := by
      have h0_eq : botRoofMap2D (euc4ToEuc2Prod q).1 0 = (1 + 8 * archHeight * α) * Real.cos β - 1 := by
        simp [botRoofMap2D, rotAngle2D, torusBaseE0, α, β]
      rw [h0_eq]
      have h1 : (1 + 8 * archHeight * α) * Real.cos β - 1 =
          8 * archHeight * α * Real.cos β - (1 - Real.cos β) := by ring
      rw [h1, abs_div, abs_of_pos (by positivity : 0 < 8 * archHeight), div_le_iff₀ (by positivity)]
      have hcos_le : |Real.cos β| ≤ 1 := Real.abs_cos_le_one β
      have ht1 : |8 * archHeight * α * Real.cos β| ≤ 8 * archHeight * (R_tube / 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hH_pos]
        have hm : 8 * archHeight * |α| ≤ 8 * archHeight * (R_tube / 3) := mul_le_mul_of_nonneg_left hα_abs (by positivity)
        exact (mul_le_of_le_one_right (by positivity) hcos_le).trans hm
      have ht2 : |1 - Real.cos β| ≤ (R_tube / 3) ^ 2 / 2 := by
        have hnn : 0 ≤ 1 - Real.cos β := by linarith only [Real.cos_le_one β]
        rw [abs_of_nonneg hnn]
        have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
        have hβ2 : β ^ 2 ≤ (R_tube / 3) ^ 2 := by rw [← sq_abs]; nlinarith only [hβ_abs, abs_nonneg β]
        linarith only [hcos, hβ2]
      have htri := abs_sub (8 * archHeight * α * Real.cos β) (1 - Real.cos β)
      nlinarith only [htri, ht1, ht2, hH.1, hR0, hR_le]
    have h1_lt : |botRoofMap2D (euc4ToEuc2Prod q).1 1| ≤ R_tube := by
      have h1_eq : botRoofMap2D (euc4ToEuc2Prod q).1 1 = (1 + 8 * archHeight * α) * Real.sin β := by
        simp [botRoofMap2D, rotAngle2D, torusBaseE0, α, β]
      rw [h1_eq, abs_mul]
      have hpos1 : 0 ≤ 1 + 8 * archHeight * α := by
        nlinarith only [(abs_le.mp hα_abs).1, (abs_le.mp hα_abs).2, hH.1, hH.2, hR0, hR_le]
      have hle2 : 1 + 8 * archHeight * α ≤ 2 := by
        nlinarith only [(abs_le.mp hα_abs).1, (abs_le.mp hα_abs).2, hH.1, hH.2, hR0, hR_le]
      rw [abs_of_nonneg hpos1]
      have hsin : |Real.sin β| ≤ R_tube / 3 := Real.abs_sin_le_abs.trans hβ_abs
      nlinarith only [hpos1, hle2, hsin, abs_nonneg (Real.sin β), hR0]
    have hsq_lt : ‖botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)‖ ^ 2 < (2 * R_tube) ^ 2 := by
      have hc0 : (botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)) 0 = botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight) := rfl
      have hc1 : (botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)) 1 = botRoofMap2D (euc4ToEuc2Prod q).1 1 := rfl
      rw [euc2_norm_sq_expand, hc0, hc1,
        ← sq_abs (botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight)),
        ← sq_abs (botRoofMap2D (euc4ToEuc2Prod q).1 1)]
      nlinarith only [h0_lt, h1_lt, hR0, abs_nonneg (botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight)),
        abs_nonneg (botRoofMap2D (euc4ToEuc2Prod q).1 1)]
    have hnorm_lt : ‖botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)‖ < 2 * R_tube := by
      nlinarith only [hsq_lt, norm_nonneg (botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)), hR0]
    rw [← hbot_eq] at hnorm_lt
    linarith only [hnorm_lt, ha.2.2.2.2.2.2.1]
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    refine ⟨⟨⟨by linarith only [h1], by linarith only [h2]⟩,
      ⟨by nlinarith only [ha0, haR, ha.1], by nlinarith only [hb0, hbR, ha.1]⟩⟩,
      ⟨⟨by linarith only [ha.2.2.1], by linarith only [ha.2.2.2.1], by linarith only [ha.2.2.2.2.1]⟩,
        archMap4D_bijective_fderiv symCs_pos symCs_le symCs_arch_width
          (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1⟩,
      S.torus_subset_dom j htb.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (archMap4D symCs ∘ F_in4) U_out :=
      (contDiffOn_archMap4D symCs).comp (hFin4_cd.mono (inter_subset_left.trans inter_subset_left))
        fun _ hz => hz.2.1.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hz_rad := hz.1.1
    have hr_rng := hrad_range z hz_rad
    have hd1 : DifferentiableAt ℝ (radAff4D (-2) 4) z :=
      (hrad_cd.contDiffAt (hUrad_open.mem_nhds hz_rad)).differentiableAt (by simp)
    have hlift_bij : Function.Bijective (fderiv ℝ liftE (radAff4D (-2) 4 z)) := by
      have hu_ne : (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hr_rng.1])
      have hcd2 := (contDiffOn_ellipToCircle2D a₀ b₀ (1 / 32)).contDiffAt (isOpen_ne.mem_nhds hu_ne)
      have hfst : HasFDerivAt (fun x : Euc4 => torusBaseE0 + ellipToCircle2D a₀ b₀ (1 / 32) (euc4FstCLM x))
          ((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM)
          (radAff4D (-2) 4 z) :=
        (HasFDerivAt.comp (g := ellipToCircle2D a₀ b₀ (1 / 32)) (f := euc4FstCLM) (radAff4D (-2) 4 z)
          ((hcd2.differentiableAt (by simp)).hasFDerivAt) euc4FstCLM.hasFDerivAt).const_add torusBaseE0
      have hfd : HasFDerivAt liftE
          (euc2ProdToEuc4CLM.comp (((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32))
            (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM)) (radAff4D (-2) 4 z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ (hfst.prodMk euc4SndCLM.hasFDerivAt)
      rw [hfd.fderiv]
      have heb_bij := ellipToCircle2D_bijective_fderiv haR hbR hu_ne hz.1.2.1 hz.1.2.2
      suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
          (((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM)) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      intro x y hxy
      have h1 := congrArg euc4ToEuc2Prod hxy
      change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) _) (euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) _) (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hf := heb_bij.1 (Prod.mk.inj h1).1
      have hs := (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
    have hd2 : DifferentiableAt ℝ liftE (radAff4D (-2) 4 z) :=
      (hliftE_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
        (norm_ne_zero_iff.mp (show ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≠ 0 by linarith only [hr_rng.1])))).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (archMap4D symCs) (F_in4 z) :=
      ((contDiffOn_archMap4D symCs).contDiffAt (isOpen_archOpenDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
    have hd4 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (archMap4D symCs (F_in4 z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (archMap4D symCs (F_in4 z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ archMap4D symCs) ∘ liftE) ∘ radAff4D (-2) 4) z)
    rw [fderiv_comp z ((hd4.comp (F_in4 z) hd3).comp (radAff4D (-2) 4 z) hd2) hd1,
      fderiv_comp (radAff4D (-2) 4 z) (hd4.comp (F_in4 z) hd3) hd2,
      fderiv_comp (F_in4 z) hd4 hd3]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp hz.2.1.2).comp hlift_bij).comp
      (radAff4D_bijective_fderiv (by norm_num) (by linarith only [hz_rad.1]) (by linarith only [hz_rad.2]))
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have a1 := hAnn_props hz₁.1 hz₁.2.1 hz₁.2.2; have a2 := hAnn_props hz₂.1 hz₂.2.1 hz₂.2.2
    dsimp only [F_out] at hEq
    have htor := htor_injW
      (htor_sub_W (archMap4D_sym_bounds (z := F_in4 z₁) (by linarith only [a1.2.2.1]) (by linarith only [a1.2.2.2.1]) a1.2.2.2.2.1).1)
      (htor_sub_W (archMap4D_sym_bounds (z := F_in4 z₂) (by linarith only [a2.2.2.1]) (by linarith only [a2.2.2.2.1]) a2.2.2.2.2.1).1) hEq
    have harch := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
      ⟨by linarith only [a1.2.2.1], by linarith only [a1.2.2.2.1], a1.2.2.2.2.1⟩
      ⟨by linarith only [a2.2.2.1], by linarith only [a2.2.2.2.1], a2.2.2.2.2.1⟩ htor
    have he_eq : ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 =
        ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1) harch
      simp only [F_in4, liftE, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact add_left_cancel h
    have hr1_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 :=
      ellipToCircle2D_injOn ha0 hb0 haR hbR ⟨a1.1, a1.2.1⟩ ⟨a2.1, a2.2.1⟩ he_eq
    have hr2_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).2 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) harch
      simpa only [F_in4, liftE, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hrad_eq : radAff4D (-2) 4 z₁ = radAff4D (-2) 4 z₂ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₁), ← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₂)]
      exact congrArg euc2ProdToEuc4 (Prod.ext hr1_eq hr2_eq)
    have h := congrArg (radAff4D (-2 : ℝ)⁻¹ (-(4 : ℝ) / (-2))) hrad_eq
    rwa [radAff4D_leftInv (by norm_num) (by linarith only [hz₁.1]) (by linarith only [hz₁.2.1]),
      radAff4D_leftInv (by norm_num) (by linarith only [hz₂.1]) (by linarith only [hz₂.2.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_arch.map p := fun p => by
    rw [hb_arch p]; dsimp only [F_out, F_in4, liftE]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (handleToEuc4 p.1) = euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
      unfold radAff4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hp1]
      congr 1; apply Prod.ext
      · change ((-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹) • p.1.1.1 = (2 : ℝ) • p.1.1.1
        rw [show (-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹ = 2 by norm_num]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4,
      ellipToCircle2D_outer a₀ b₀ (1 / 32) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]),
      smul_smul, show ((1 / 32 : ℝ) / 2) * 2 = 1 / 32 by norm_num]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_ellip.map p := fun p => by
    rw [hb_ellip p]; dsimp only [F_out, F_in4, liftE]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) = euc2ProdToEuc4 (p.1.1.1, p.1.2.1) := by
      unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
      congr 1; apply Prod.ext
      · change ((-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = p.1.1.1
        rw [show (-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2) = 1 by norm_num, one_smul]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, ellipToCircle2D_inner a₀ b₀ (1 / 32) hp1]
    congr 1; apply Prod.ext
    · dsimp only; congr 1; ext i; fin_cases i
      · change a₀ * p.1.1.1 0 = 8 * archHeight * (2 * R_tube * p.1.1.1 0); dsimp [a₀]; ring
      · change b₀ * p.1.1.1 1 = 2 * R_tube * p.1.1.1 1; rfl
    · rfl
  -- Open seam zone `W_seam` preserving `SymTorusInvariant R_tube ∧ v₀ < -1/6 ∧ θ₀ < -1/2 ∧ 2 * R_tube < ‖botRoofLinInvCLM (archRoofY - e₀)‖`!
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧
      (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
      2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hbn : ContinuousOn (fun w => ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖) torusThickOpenDom :=
      (botRoofLinInvCLM.continuous.comp_continuousOn (continuousOn_archRoofY.sub continuousOn_const)).norm
    have hEq : W_seam = W_tor ∩ {w | SymTorusInvariant R_tube w} ∩
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | 2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖}) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hW, hS, h1, hθ, h2⟩ => ⟨⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, hθ⟩, hS.1, h2⟩,
        fun ⟨⟨⟨⟨hW, hS⟩, _, h1⟩, _, hθ⟩, _, h2⟩ => ⟨hW, hS, h1, hθ, h2⟩⟩
    rw [hEq]
    exact (((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hbn.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hbel_norm : ∀ p : attachingRegion,
      archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1)) ∈ modelPuncturedTorus4D ∧
      ‖botRoofLinInvCLM (archRoofY (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))) - torusBaseE0)‖ =
        2 * R_tube := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hnorm_l : ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 1 / 64 := by
      calc ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 8 * ‖(2 * R_tube) • p.1.1.1‖ := norm_botRoofLinCLM_le _
        _ = 16 * R_tube := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp1, mul_one]; ring
        _ ≤ 1 / 64 := by linarith only [hR_le]
    have hy_lo : 63 / 64 ≤ ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-botRoofLinCLM ((2 * R_tube) • p.1.1.1))
      rw [sub_neg_eq_add, norm_torusBaseE0, norm_neg] at htri; linarith only [htri, hnorm_l]
    have hy_hi : ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 65 / 64 := by
      calc ‖torusBaseE0 + _‖ ≤ ‖torusBaseE0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 64 := by rw [norm_torusBaseE0]; linarith only [hnorm_l]
        _ = 65 / 64 := by norm_num
    have htb := archMap4D_sym_bounds (z := euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_hi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp2)
    refine ⟨htb.1, ?_⟩
    rw [htb.2.2.2.2.2.1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_hi]),
      euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, botRoofLinInv_leftInv,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp1, mul_one]
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2.le hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    refine ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2.le hv, by linarith only [htb.2.2.2.1],
      archMap4D_theta0_lt (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1, ?_⟩, rfl⟩
    rw [htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])]
    exact ha.2.2.2.2.2.2.2 h2
  have hDarch_open_Wseam : D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ C_B.symBandOpen := by
    refine hDarch_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hv0, hθ0, h32⟩, rfl⟩
    have hbn : 2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖ := by
      have h := norm_botRoofLinInvCLM_ge (archRoofY w - torusBaseE0)
      linarith only [h, h32, hR_le]
    exact ⟨w, ⟨hW, hS, hv0, hθ0, hbn⟩, rfl⟩
  have hWseam_disj_bellip : Disjoint (S.torusMap j '' W_seam) (Set.range b_ellip.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_ellip p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbel_norm p).1) hpb.symm
    linarith only [hw.2.2.2.2, hwEq ▸ (hbel_norm p).2]
  have hVseam_barch : Set.range b_arch.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_props hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨hVamb_tor ⟨_, htb.1, rfl⟩, hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    rcases hDarch_open hy with ⟨w, ⟨hW, _, _, _, h32⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W htb.1) hwEq
      rw [hw_eq, htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])] at h32
      linarith only [h32, ha.2.2.2.2.2.1]
    · exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_ellip.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDarch_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_bellip hyW ⟨p, hpb⟩
    · rw [hb_ellip p] at hpb
      exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbel_norm p).1, rfl⟩))
  obtain ⟨D, hD_rng, hD_open, hD_col, hD_ann, hD_in_eq, hD_core⟩ :=
    attachSmoothAnnulus4D_exact D_arch (r_in := 1 / 2) (by norm_num) le_rfl hDarch_collar
      hUout_open hOut_sub hFout_cd hFout_bij
      hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
      (hWseam_disj_bellip.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_barch
      (hVamb_K.mono_left inter_subset_left) (hWseam_disj_bellip.mono_left inter_subset_right)
      Z_ext hZext_cl hZext_barch
  have h13 : (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 := by norm_num
  rw [h13] at hD_col hD_ann
  refine ⟨D, ?_, ?_, ?_, hD_col, ?_, hD_in_eq, hD_core⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨_, ⟨w, hw, rfl⟩⟩, _⟩)
    · exact hDarch_rng_inv hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2 hv⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, _⟩)
    · exact hDarch_rng_M hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl (Or.inl ⟨_, htb.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨⟨_, hyW⟩, _⟩)
    · exact hDarch_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW
  · refine hD_ann.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, hnz⟩)
    · exact Or.inl (Or.inl hyIn)
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      have hv_lt : (torusThickInvV (archMap4D symCs (F_in4 z))) 0 < -(1 / 6 : ℝ) := by
        linarith only [htb.2.2.2.1]
      exact Or.inl (Or.inr ⟨archMap4D symCs (F_in4 z), ⟨htb.1, hv_lt⟩, rfl⟩)
    · exact Or.inr ⟨hV, hnz⟩

end EllipExact

/-! ## Part 2 — `archCapBotCollar4D_exact` (`r_in = 1/3 → 2/9`) -/

section BotCollarExact

set_option maxHeartbeats 1200000 in
theorem archCapBotCollar4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    {g_bot : Euc2 → Euc2}
    (hg1 : ∀ u : Euc2, ‖u‖ ≤ 1 → g_bot u = R_tube⁻¹ • botRoofMap2D (R_tube • u))
    (hg2 : ∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_bot u = botRoofLinCLM u)
    (hg_cd : ContDiffOn ℝ ∞ g_bot (Metric.ball (0 : Euc2) 2))
    (hg_bij : ∀ u ∈ Metric.ball (0 : Euc2) 2, Function.Bijective (fderiv ℝ g_bot u))
    (hg_inj : Set.InjOn g_bot (Metric.closedBall (0 : Euc2) 2))
    (hg_mv : ∀ u : Euc2, ‖u‖ ≤ 2 → ‖botRoofLinInvCLM (g_bot u) - u‖ ≤ (1 / 8 : ℝ) * ‖u‖)
    (b_ellip b_bot : FramedDiskBoundary M K)
    (hb_ellip : ∀ p : attachingRegion,
      b_ellip.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))))
    (hb_bot : ∀ p : attachingRegion,
      b_bot.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1]))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_ellip : SmoothCap4D b_ellip)
    (hDel_rng_inv : Set.range D_ellip.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand)
    (hDel_rng_M : Set.range D_ellip.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb)
    (hDel_open : D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖})) ∪ C_B.symBandOpen)
    (hDel_collar : ∀ p q : StandardHandle, 1 / 3 ≤ ‖(p.1 : Euc2)‖ →
      D_ellip.disc.framing p = D_ellip.disc.framing q → p = q)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_bellip : Disjoint (Set.range b_ellip.map) Z_ext) :
    ∃ D : SmoothCap4D b_bot,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}})) ∪ C_B.symBandOpen ∧
      (∀ p q : StandardHandle, 2 / 9 ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = D.disc.framing q → p = q) ∧
      D.disc.framing '' {p : StandardHandle | 2 / 9 ≤ ‖(p.1 : Euc2)‖} ⊆
        (D_ellip.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∪
          (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (torusThickInvV w) 0 < -(1 / 6 : ℝ)})) ∪
          (V_amb \ Z_ext) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 →
        D.disc.framing p = D_ellip.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 2 →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x => discCoreMap4D D_ellip.disc ((3 / 2 : ℝ) • x)) := by
  classical
  -- NOTE: `g_bot` is `C^∞` on `ball 0 2`, AND on `{3/2 ≤ ‖u‖}` equals `botRoofLinCLM u` (which is globally `C^∞`!).
  -- So define `g_ext u := if ‖u‖ < 7/4 then g_bot u else botRoofLinCLM u`, which is `C^∞` on ALL of `Euc2`!
  let g_ext : Euc2 → Euc2 := fun u => if ‖u‖ < 7 / 4 then g_bot u else botRoofLinCLM u
  have hgext_eq_bot : ∀ u : Euc2, ‖u‖ ≤ 2 → g_ext u = g_bot u := fun u hu2 => by
    dsimp only [g_ext]
    split_ifs with hlt
    · rfl
    · exact (hg2 u (by linarith only [not_lt.mp hlt])).symm
  have hgext_cd : ContDiff ℝ ∞ g_ext := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases h1 : ‖u‖ < 7 / 4
    · exact (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith only [h1])))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1)) fun x hx => by
          dsimp only [g_ext]; exact ite_eq_left (mem_ball_zero_iff.mp hx))
    · have hgt : 3 / 2 < ‖u‖ := by linarith only [not_lt.mp h1]
      exact botRoofLinCLM.contDiff.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun x hx => by
          dsimp only [g_ext]
          split_ifs with hlt
          · exact hg2 x (le_of_lt hx)
          · rfl)
  have hgext_bij : ∀ u : Euc2, Function.Bijective (fderiv ℝ g_ext u) := fun u => by
    by_cases h1 : ‖u‖ < 7 / 4
    · have hev : g_ext =ᶠ[𝓝 u] g_bot :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1)) fun x hx => by
          dsimp only [g_ext]; exact ite_eq_left (mem_ball_zero_iff.mp hx)
      rw [hev.fderiv_eq]; exact hg_bij u (mem_ball_zero_iff.mpr (by linarith only [h1]))
    · have hgt : 3 / 2 < ‖u‖ := by linarith only [not_lt.mp h1]
      have hev : g_ext =ᶠ[𝓝 u] botRoofLinCLM :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun x hx => by
          dsimp only [g_ext]
          split_ifs with hlt
          · exact hg2 x (le_of_lt hx)
          · rfl
      rw [hev.fderiv_eq, botRoofLinCLM.hasFDerivAt.fderiv]
      exact ⟨fun a b hab => by rw [← botRoofLinInv_leftInv a, ← botRoofLinInv_leftInv b, hab],
        fun y => ⟨botRoofLinInvCLM y, botRoofLinInv_rightInv y⟩⟩
  -- Build annulus map `F_out z = S.torusMap j (archMap4D symCs (torusBaseE0 + R_tube • g_ext (radAff4D (-2) 4 z).1, z.2))`!
  let liftG : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (torusBaseE0 + R_tube • g_ext (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2)
  let F_in4 : Euc4 → Euc4 := fun z => liftG (radAff4D (-2) 4 z)
  let F_out : Euc4 → M := fun z => S.torusMap j (archMap4D symCs (F_in4 z))
  -- Open neighborhood where `archMap4D symCs` is smooth & has bijective fderiv
  let U_arch_imm : Set Euc4 :=
    archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)} ∩
      archMap4D symCs ⁻¹' (S.torusOpenDom j)
  have hUarch_open : IsOpen U_arch_imm := by
    have hbij_open : IsOpen (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hqU, hqbij⟩
      let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (archMap4D symCs) q
      let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
      let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hrL_pos : 0 < rL := by positivity
      have hcont : ContinuousAt (fderiv ℝ (archMap4D symCs)) q :=
        ((contDiffOn_archMap4D symCs).continuousOn_fderiv_of_isOpen isOpen_archOpenDom (by simp)).continuousAt
          (isOpen_archOpenDom.mem_nhds hqU)
      filter_upwards [isOpen_archOpenDom.mem_nhds hqU, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxU hxB
      refine ⟨hxU, ?_⟩
      suffices hinj : Function.Injective (fderiv ℝ (archMap4D symCs) x) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdist : ‖fderiv ℝ (archMap4D symCs) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
        have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
        have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
        have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
        dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
      have hsub : ‖L v‖ = ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ := by
        simp only [sub_apply, hv, zero_sub, norm_neg]
      have hup : ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ ≤ ‖fderiv ℝ (archMap4D symCs) x - L‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
      exact norm_eq_zero.mp hv0
    have h2 := ((contDiffOn_archMap4D symCs).continuousOn).isOpen_inter_preimage isOpen_archOpenDom (S.isOpen_torusOpenDom j)
    have hEq : U_arch_imm = (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) ∩
        (archOpenDom ∩ archMap4D symCs ⁻¹' (S.torusOpenDom j)) := by
      ext q; simp only [U_arch_imm, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
    rw [hEq]; exact hbij_open.inter h2
  let U_rad : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4}
  have hUrad_open : IsOpen U_rad :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hrad_cd : ContDiffOn ℝ ∞ (radAff4D (-2) 4) U_rad :=
    (contDiffOn_radAff4D (-2) 4).mono fun z hz => norm_ne_zero_iff.mp (by linarith only [hz.1])
  have hliftG_cd : ContDiff ℝ ∞ liftG :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add ((hgext_cd.comp euc4FstCLM.contDiff).const_smul R_tube)).prodMk euc4SndCLM.contDiff)
  have hFin4_cd : ContDiffOn ℝ ∞ F_in4 U_rad := hliftG_cd.comp_contDiffOn hrad_cd
  let U_out : Set Euc4 := U_rad ∩ F_in4 ⁻¹' U_arch_imm
  have hUout_open : IsOpen U_out := hFin4_cd.continuousOn.isOpen_inter_preimage hUrad_open hUarch_open
  -- Key norm & disjointness bounds on `{1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1}`!
  have hBot_norm_le : ∀ {w : Euc2}, ‖w‖ ≤ 2 →
      ‖botRoofLinInvCLM (g_bot w)‖ ≤ 2 ∧
      ‖R_tube • g_bot w‖ ≤ 1 / 64 ∧
      (1 ≤ ‖w‖ → ‖w‖ < 2 → ‖botRoofLinInvCLM (g_bot w)‖ < 2) := fun {w} hw2 => by
    have hmv := hg_mv w hw2
    have hinv_le : ‖botRoofLinInvCLM (g_bot w)‖ ≤ 2 := by
      by_cases h32 : 3 / 2 ≤ ‖w‖
      · rw [hg2 w h32, botRoofLinInv_leftInv]; exact hw2
      · have htri : ‖botRoofLinInvCLM (g_bot w)‖ ≤ ‖botRoofLinInvCLM (g_bot w) - w‖ + ‖w‖ := by
          simpa using norm_add_le (botRoofLinInvCLM (g_bot w) - w) w
        linarith only [htri, hmv, not_le.mp h32]
    have hnorm_g : ‖R_tube • g_bot w‖ ≤ 1 / 64 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
      have h1 : ‖g_bot w‖ ≤ 8 * ‖botRoofLinInvCLM (g_bot w)‖ := by
        have := norm_botRoofLinCLM_le (botRoofLinInvCLM (g_bot w))
        rwa [botRoofLinInv_rightInv] at this
      nlinarith only [h1, hinv_le, hR0, hR_le]
    refine ⟨hinv_le, hnorm_g, fun h1 hlt => ?_⟩
    by_cases h32 : 3 / 2 ≤ ‖w‖
    · rw [hg2 w h32, botRoofLinInv_leftInv]; exact hlt
    · have htri : ‖botRoofLinInvCLM (g_bot w)‖ ≤ ‖botRoofLinInvCLM (g_bot w) - w‖ + ‖w‖ := by
        simpa using norm_add_le (botRoofLinInvCLM (g_bot w) - w) w
      linarith only [htri, hmv, not_le.mp h32]
  have hAnn_props : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 ∧
      63 / 64 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 65 / 64 ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ 1 ∧
      ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖ ≤ 2 * R_tube ∧
      (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
    intro z h1 h2 hv
    have hrn : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ = -2 * ‖(euc4ToEuc2Prod z).1‖ + 4 :=
      radAff4D_norm (by linarith only [h1]) (by linarith only [h2])
    have hw1 : 1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ := by linarith only [hrn, h2]
    have hw2 : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 := by linarith only [hrn, h1]
    have hbn := hBot_norm_le hw2
    have hfst : (euc4ToEuc2Prod (F_in4 z)).1 = torusBaseE0 + R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      dsimp only [F_in4, liftG]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hgext_eq_bot _ hw2]
    have hsnd : (euc4ToEuc2Prod (F_in4 z)).2 = (euc4ToEuc2Prod z).2 := by
      dsimp only [F_in4, liftG]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radAff4D_snd]
    have hsub : (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      rw [hfst, add_sub_cancel_left]
    have hy_lo : 63 / 64 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-(R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1))
      rw [sub_neg_eq_add, ← hfst, norm_torusBaseE0, norm_neg] at htri; linarith only [htri, hbn.2.1]
    have hy_hi : ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 65 / 64 := by
      rw [hfst]; calc ‖torusBaseE0 + _‖ ≤ ‖torusBaseE0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 64 := by rw [norm_torusBaseE0]; linarith only [hbn.2.1]
        _ = 65 / 64 := by norm_num
    have hinv_b : ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖ ≤ 2 * R_tube := by
      rw [hsub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]; nlinarith only [hR0, hbn.1]
    exact ⟨hw1, hw2, hy_lo, hy_hi, by rw [hsnd]; exact hv, hinv_b, hsub⟩
  -- Key disjointness from `torusLocalChart4D '' {‖q.1‖ ≤ R_tube ∧ ‖q.2‖ ≤ 1}` via `hg_inj`!
  have hAvoid_ball : ∀ {z : Euc4} {ρ : ℝ}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ρ ≤ R_tube →
      (ρ < R_tube ∨ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2) →
      archMap4D symCs (F_in4 z) ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ ρ ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro z ρ h1 h2 hv hρle hstrict
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
    have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact (h.trans hq1).trans hρle
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hroof_z : archRoofY (archMap4D symCs (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).1 :=
      htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])
    have hroof_q : archRoofY (torusLocalChart4D q) = torusBaseE0 + botRoofMap2D (euc4ToEuc2Prod q).1 := by
      unfold archRoofY torusLocalChart4D botRoofMap2D; rw [hinv_q.1, hinv_q.2.1]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
        add_zero, neg_neg]
      have hpi := Real.two_le_pi
      rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
        (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
      abel
    have hbot_eq : R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 = botRoofMap2D (euc4ToEuc2Prod q).1 := by
      have h := congrArg (fun w => archRoofY w - torusBaseE0) hEq
      rw [hroof_z, hroof_q, add_sub_cancel_left, ha.2.2.2.2.2.2] at h; exact h.symm
    let uq : Euc2 := R_tube⁻¹ • (euc4ToEuc2Prod q).1
    have huq_norm : ‖uq‖ ≤ ρ / R_tube := by
      dsimp only [uq]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hq1 (by positivity)
    have huq_le1 : ‖uq‖ ≤ 1 := huq_norm.trans ((div_le_one hR0).mpr hρle)
    have hg_uq : g_bot uq = R_tube⁻¹ • botRoofMap2D (euc4ToEuc2Prod q).1 := by
      rw [hg1 uq huq_le1]; dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    have hg_eq : g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 = g_bot uq := by
      rw [hg_uq]
      exact smul_right_injective Euc2 hR0.ne' (by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]; exact hbot_eq)
    have hu_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 = uq :=
      hg_inj (mem_closedBall_zero_iff.mpr ha.2.1) (mem_closedBall_zero_iff.mpr (huq_le1.trans (by norm_num))) hg_eq
    have hrn : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ = -2 * ‖(euc4ToEuc2Prod z).1‖ + 4 :=
      radAff4D_norm (by linarith only [h1]) (by linarith only [h2])
    rw [hu_eq] at hrn
    rcases hstrict with hρlt | hult
    · have huq_lt1 : ‖uq‖ < 1 := huq_norm.trans_lt ((div_lt_one hR0).mpr hρlt)
      linarith only [huq_lt1, hrn, h2]
    · linarith only [huq_le1, hrn, hult]
  have hFin4_inv : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → SymTorusInvariant R_tube (archMap4D symCs (F_in4 z)) := fun {z} h1 h2 hv => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨htb.2.1, fun _ => htb.2.2.1,
      hAvoid_ball h1 h2 hv (by linarith only [hR0]) (Or.inl (by linarith only [hR0])),
      fun h => htb.2.2.2.2.1 ⟨h.2.1, h.2.2⟩,
      fun _ => by linarith only [htb.2.2.2.1], fun h => by linarith only [htb.2.2.2.1, h.2.2]⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩,
      ⟨⟨by linarith only [ha.2.2.1], by linarith only [ha.2.2.2.1], by linarith only [ha.2.2.2.2.1]⟩,
        archMap4D_bijective_fderiv symCs_pos symCs_le symCs_arch_width
          (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1⟩,
      S.torus_subset_dom j htb.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (archMap4D symCs ∘ F_in4) U_out :=
      (contDiffOn_archMap4D symCs).comp (hFin4_cd.mono inter_subset_left) fun _ hz => hz.2.1.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (radAff4D (-2) 4) z :=
      (hrad_cd.contDiffAt (hUrad_open.mem_nhds hz.1)).differentiableAt (by simp)
    have hlift_bij : Function.Bijective (fderiv ℝ liftG (radAff4D (-2) 4 z)) := by
      have hfst : HasFDerivAt (fun x : Euc4 => torusBaseE0 + R_tube • g_ext (euc4FstCLM x))
          ((R_tube • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM) (radAff4D (-2) 4 z) := by
        have h := (((hgext_cd.differentiable (by simp) _).hasFDerivAt.comp (radAff4D (-2) 4 z) euc4FstCLM.hasFDerivAt).const_smul R_tube).const_add torusBaseE0
        refine h.congr_fderiv ?_; ext v i
        simp only [smul_apply, ContinuousLinearMap.comp_apply]; rfl
      have hfd : HasFDerivAt liftG
          (euc2ProdToEuc4CLM.comp (((R_tube • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM))
          (radAff4D (-2) 4 z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ (hfst.prodMk euc4SndCLM.hasFDerivAt)
      rw [hfd.fderiv]
      suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
          (((R_tube • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM)) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      intro x y hxy
      have h1 := congrArg euc4ToEuc2Prod hxy
      change euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • (fderiv ℝ g_ext _) (euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • (fderiv ℝ g_ext _) (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hf := (hgext_bij _).1 (smul_right_injective Euc2 hR0.ne' (Prod.mk.inj h1).1)
      have hs := (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
    have hd2 : DifferentiableAt ℝ liftG (radAff4D (-2) 4 z) := (hliftG_cd.differentiable (by simp)) _
    have hd3 : DifferentiableAt ℝ (archMap4D symCs) (F_in4 z) :=
      ((contDiffOn_archMap4D symCs).contDiffAt (isOpen_archOpenDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
    have hd4 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (archMap4D symCs (F_in4 z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (archMap4D symCs (F_in4 z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ archMap4D symCs) ∘ liftG) ∘ radAff4D (-2) 4) z)
    rw [fderiv_comp z ((hd4.comp (F_in4 z) hd3).comp (radAff4D (-2) 4 z) hd2) hd1,
      fderiv_comp (radAff4D (-2) 4 z) (hd4.comp (F_in4 z) hd3) hd2,
      fderiv_comp (F_in4 z) hd4 hd3]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp hz.2.1.2).comp hlift_bij).comp
      (radAff4D_bijective_fderiv (by norm_num) (by linarith only [hz.1.1]) (by linarith only [hz.1.2]))
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have a1 := hAnn_props hz₁.1 hz₁.2.1 hz₁.2.2; have a2 := hAnn_props hz₂.1 hz₂.2.1 hz₂.2.2
    dsimp only [F_out] at hEq
    have htor := htor_injW
      (htor_sub_W (archMap4D_sym_bounds (by linarith only [a1.2.2.1]) (by linarith only [a1.2.2.2.1]) a1.2.2.2.2.1).1)
      (htor_sub_W (archMap4D_sym_bounds (by linarith only [a2.2.2.1]) (by linarith only [a2.2.2.2.1]) a2.2.2.2.2.1).1) hEq
    have harch := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
      ⟨by linarith only [a1.2.2.1], by linarith only [a1.2.2.2.1], a1.2.2.2.2.1⟩
      ⟨by linarith only [a2.2.2.1], by linarith only [a2.2.2.2.1], a2.2.2.2.2.1⟩ htor
    have hg_eq : g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 = g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1 - torusBaseE0) harch
      rw [a1.2.2.2.2.2.2, a2.2.2.2.2.2.2] at h
      exact smul_right_injective Euc2 hR0.ne' h
    have hr1_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 :=
      hg_inj (mem_closedBall_zero_iff.mpr a1.2.1) (mem_closedBall_zero_iff.mpr a2.2.1) hg_eq
    have hr2_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).2 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) harch
      simpa only [F_in4, liftG, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hrad_eq : radAff4D (-2) 4 z₁ = radAff4D (-2) 4 z₂ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₁), ← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₂)]
      exact congrArg euc2ProdToEuc4 (Prod.ext hr1_eq hr2_eq)
    have h := congrArg (radAff4D (-2 : ℝ)⁻¹ (-(4 : ℝ) / (-2))) hrad_eq
    rwa [radAff4D_leftInv (by norm_num) (by linarith only [hz₁.1]) (by linarith only [hz₁.2.1]),
      radAff4D_leftInv (by norm_num) (by linarith only [hz₂.1]) (by linarith only [hz₂.2.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_ellip.map p := fun p => by
    rw [hb_ellip p]; dsimp only [F_out, F_in4, liftG]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (handleToEuc4 p.1) = euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
      unfold radAff4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hp1]
      congr 1; apply Prod.ext
      · change ((-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹) • p.1.1.1 = (2 : ℝ) • p.1.1.1
        rw [show (-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹ = 2 by norm_num]
      · rfl
    have hn2 : ‖(2 : ℝ) • p.1.1.1‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hgext_eq_bot _ hn2.le, hg2 _ (by linarith only [hn2]),
      ← map_smul, smul_smul, mul_comm R_tube 2]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_bot.map p := fun p => by
    rw [hb_bot p]; dsimp only [F_out, F_in4, liftG]; congr 1
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) = euc2ProdToEuc4 (p.1.1.1, p.1.2.1) := by
      unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
      congr 1; apply Prod.ext
      · change ((-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = p.1.1.1
        rw [show (-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2) = 1 by norm_num, one_smul]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hgext_eq_bot _ (by linarith only [hp1]), hg1 _ hp1.le,
      smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    exact archMap4D_botRoofMap2D (by
      have h := PiLp.norm_apply_le (R_tube • p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hp1, mul_one] at h; linarith only [h, hR_le])
  -- Compact ball `K_ball := torusLocalChart4D '' {‖q.1‖ ≤ R_tube ∧ ‖q.2‖ ≤ 1}` and open seam zone `W_seam`!
  let K_ball : Set Euc4 := torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}
  have hKball_closed : IsClosed K_ball := by
    have hcpt : IsCompact {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
      have hEq : {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} =
          euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) R_tube ×ˢ Metric.closedBall (0 : Euc2) 1) := by
        ext q; simp only [mem_ofPred_eq, mem_image, mem_prod, mem_closedBall_zero_iff]
        exact ⟨fun hq => ⟨euc4ToEuc2Prod q, hq, euc2ProdToEuc4_euc4ToEuc2Prod q⟩,
          fun ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩ => by rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hu, hv⟩⟩
      rw [hEq]
      exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    exact (hcpt.image contDiff_torusLocalChart4D.continuous).isClosed
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧
      (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧ w ∉ K_ball}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_seam = (W_tor ∩ {w | SymTorusInvariant R_tube w}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩ K_ballᶜ := by
      ext w; simp only [W_seam, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hW, hS, h1, hθ, h2⟩ => ⟨⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, hθ⟩, h2⟩,
        fun ⟨⟨⟨⟨hW, hS⟩, _, h1⟩, _, hθ⟩, h2⟩ => ⟨hW, hS, h1, hθ, h2⟩⟩
    rw [hEq]
    exact (((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter hKball_closed.isOpen_compl
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hKball_botNorm : ∀ w ∈ K_ball, ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖ ≤ 2 * R_tube := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hroof_q : archRoofY (torusLocalChart4D q) - torusBaseE0 = botRoofMap2D (euc4ToEuc2Prod q).1 := by
      unfold archRoofY torusLocalChart4D botRoofMap2D; rw [hinv_q.1, hinv_q.2.1]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
        add_zero, neg_neg]
      have hpi := Real.two_le_pi
      rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
        (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
    rw [hroof_q]
    let uq : Euc2 := R_tube⁻¹ • (euc4ToEuc2Prod q).1
    have huq1 : ‖uq‖ ≤ 1 := by
      dsimp only [uq]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]
      exact (inv_mul_le_iff₀ hR0).mpr (by linarith only [hq1])
    have heq : botRoofMap2D (euc4ToEuc2Prod q).1 = R_tube • g_bot uq := by
      rw [hg1 uq huq1, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
      dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    rw [heq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
    nlinarith only [hR0, (hBot_norm_le (huq1.trans (by norm_num))).1]
  have hDel_open_Wseam : D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ C_B.symBandOpen := by
    refine hDel_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hv0, hθ0, h2R⟩, rfl⟩
    exact ⟨w, ⟨hW, hS, hv0, hθ0, fun hwK => by linarith only [h2R, hKball_botNorm w hwK]⟩, rfl⟩
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2.le hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2.le hv, by linarith only [htb.2.2.2.1],
      archMap4D_theta0_lt (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1,
      hAvoid_ball h1 h2.le hv le_rfl (Or.inr h2)⟩, rfl⟩
  have hbbot_mem : ∀ p : attachingRegion,
      torusLocalChart4D (euc2ProdToEuc4 (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1])) ∈
        modelPuncturedTorus4D ∧
      torusLocalChart4D (euc2ProdToEuc4 (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1])) ∈
        K_ball := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hq1 : ‖R_tube • p.1.1.1‖ ≤ R_tube := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hp1, mul_one]
    have hv_le : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2)‖ ≤ 1 := by
      have hv0 : |p.1.2.1 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1.2.1 (0 : Fin 2) : |p.1.2.1 0| ≤ ‖p.1.2.1‖).trans hp2
      have hv1 : |p.1.2.1 1| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1.2.1 (1 : Fin 2) : |p.1.2.1 1| ≤ ‖p.1.2.1‖).trans hp2
      have hsq : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2)‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand]
        change (-(1 / 2 : ℝ) - symCs * p.1.2.1 0) ^ 2 + (symCs * p.1.2.1 1) ^ 2 ≤ 1
        have ha : |symCs * p.1.2.1 0| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hv0, abs_nonneg (p.1.2.1 0)]
        have hb : |symCs * p.1.2.1 1| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hv1, abs_nonneg (p.1.2.1 1)]
        nlinarith only [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2)]
    refine ⟨torusLocalChart4D_mem_torus (by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := PiLp.norm_apply_le (R_tube • p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le),
      ⟨_, ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le⟩, rfl⟩⟩
  have hWseam_disj_bbot : Disjoint (S.torusMap j '' W_seam) (Set.range b_bot.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_bot p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbbot_mem p).1) hpb.symm
    exact hw.2.2.2.2 (hwEq ▸ (hbbot_mem p).2)
  have hVseam_bellip : Set.range b_ellip.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_props hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨hVamb_tor ⟨_, htb.1, rfl⟩, hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    rcases hDel_open hy with ⟨w, ⟨hW, _, _, _, h2R⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W htb.1) hwEq
      rw [hw_eq, htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])] at h2R
      linarith only [h2R, ha.2.2.2.2.2.1]
    · exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_bot.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDel_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_bbot hyW ⟨p, hpb⟩
    · rw [hb_bot p] at hpb
      exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbbot_mem p).1, rfl⟩))
  obtain ⟨D, hD_rng, hD_open, hD_col, hD_ann, hD_in_eq, hD_core⟩ :=
    attachSmoothAnnulus4D_exact D_ellip (r_in := 1 / 3) (by norm_num) (by norm_num) hDel_collar
      hUout_open hOut_sub hFout_cd hFout_bij
      hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
      (hWseam_disj_bbot.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_bellip
      (hVamb_K.mono_left inter_subset_left) (hWseam_disj_bbot.mono_left inter_subset_right)
      Z_ext hZext_cl hZext_bellip
  have h29 : (2 / 3 : ℝ) * (1 / 3 : ℝ) = 2 / 9 := by norm_num
  rw [h29] at hD_col hD_ann
  refine ⟨D, ?_, ?_, ?_, hD_col, ?_, hD_in_eq, hD_core⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨_, ⟨w, hw, rfl⟩⟩, _⟩)
    · exact hDel_rng_inv hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2 hv⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, _⟩)
    · exact hDel_rng_M hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl (Or.inl ⟨_, htb.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨⟨_, hyW⟩, _⟩)
    · exact hDel_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW
  · refine hD_ann.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, hnz⟩)
    · exact Or.inl (Or.inl hyIn)
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      have hv_lt : (torusThickInvV (archMap4D symCs (F_in4 z))) 0 < -(1 / 6 : ℝ) := by
        linarith only [htb.2.2.2.1]
      exact Or.inl (Or.inr ⟨archMap4D symCs (F_in4 z), ⟨htb.1, hv_lt⟩, rfl⟩)
    · exact Or.inr ⟨hV, hnz⟩

end BotCollarExact

/-! ## Part 3 — `archCapVertTube4D_exact` (`r_in = 2/9 → 4/27`) -/

section VertTubeExact

set_option maxHeartbeats 1200000 in
theorem archCapVertTube4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (b_bot b_tube : FramedDiskBoundary M K)
    (hb_bot : ∀ p : attachingRegion,
      b_bot.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1]))))
    (hb_tube : ∀ p : attachingRegion,
      b_tube.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_bot : SmoothCap4D b_bot)
    (hDbot_rng_inv : Set.range D_bot.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand)
    (hDbot_rng_M : Set.range D_bot.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb)
    (hDbot_open : D_bot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∧
          w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1})})) ∪ C_B.symBandOpen)
    (hDbot_collar : ∀ p q : StandardHandle, 2 / 9 ≤ ‖(p.1 : Euc2)‖ →
      D_bot.disc.framing p = D_bot.disc.framing q → p = q)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_bbot : Disjoint (Set.range b_bot.map) Z_ext) :
    ∃ D : SmoothCap4D b_tube,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∨
            w ∈ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R_tube ∧
              ‖(euc4ToEuc2Prod q).2‖ < 1})})) ∪ C_B.symBandOpen ∧
      (∀ p q : StandardHandle, 4 / 27 ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = D.disc.framing q → p = q) ∧
      D.disc.framing '' {p : StandardHandle | 4 / 27 ≤ ‖(p.1 : Euc2)‖} ⊆
        (D_bot.disc.framing '' {p : StandardHandle | 2 / 9 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∪
          (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (7 / 8 : ℝ) < (torusThickInvPhi w) 0})) ∪
          (V_amb \ Z_ext) ∧
      (∀ (p : StandardHandle) (hp : ‖(p.1 : Euc2)‖ ≤ 1 / 2),
        D.disc.framing p = D_bot.disc.framing
          (⟨orthEps2D ε ((3 / 2 : ℝ) • p.1.1), mem_closedBall_zero_iff.mpr (by
            rw [norm_orthEps2D hε, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
            linarith only [hp])⟩, p.2)) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 2 →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x => discCoreMap4D D_bot.disc (orthEps2D ε ((3 / 2 : ℝ) • x))) := by
  have hDbot_open' : D_bot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}})) ∪ C_B.symBandOpen :=
    hDbot_open.trans fun _ hx => by
      rcases hx with ⟨w, ⟨hW, hS, ⟨hv, hθ⟩, hnot⟩, rfl⟩ | hCB
      · exact Or.inl ⟨w, ⟨hW, hS, hv, hθ, hnot⟩, rfl⟩
      · exact Or.inr hCB
  classical
  let D_in := D_bot.reparamDiscAuto (DiscAuto2D.orthEps hε)
  have hDin_rng_inv : Set.range D_in.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand := by
    dsimp only [D_in]; rw [SmoothCap4D.reparamDiscAuto_range_eq]; exact hDbot_rng_inv
  have hDin_rng_M : Set.range D_in.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb := by
    dsimp only [D_in]; rw [SmoothCap4D.reparamDiscAuto_range_eq]; exact hDbot_rng_M
  have hDin_open : D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}})) ∪ C_B.symBandOpen := by
    dsimp only [D_in]; rw [SmoothCap4D.reparamDiscAuto_open_eq]; exact hDbot_open'
  let wS : ℝ := 2 * tubeHeight * symCs
  have hwS_pos : 0 < wS := mul_pos (mul_pos (by norm_num) tubeHeight_pos) symCs_pos
  have hwS_le : wS ≤ tubeMaxWidth := symCs_tube_width
  have hcoeff_eq : ((1 / 2 : ℝ) / tubeHeight) * wS = symCs := by
    dsimp only [wS]; field_simp [tubeHeight_pos.ne']
  -- Inner orthogonal 4D map `orthFlip4D z = (orthEps2D ε z.1, flipV0_2D z.2)`!
  let orthFlip4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (orthEps2D ε (euc4ToEuc2Prod z).1, flipV0_2D (euc4ToEuc2Prod z).2)
  let orthFlipInv4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (orthEps2DInv ε (euc4ToEuc2Prod z).1, flipV0_2D (euc4ToEuc2Prod z).2)
  have horth_cd : ContDiff ℝ ∞ orthFlip4D :=
    euc2ProdToEuc4CLM.contDiff.comp (((contDiff_orthEps2D ε).comp euc4FstCLM.contDiff).prodMk (contDiff_flipV0_2D.comp euc4SndCLM.contDiff))
  have horthInv_cd : ContDiff ℝ ∞ orthFlipInv4D :=
    euc2ProdToEuc4CLM.contDiff.comp (((contDiff_orthEps2DInv ε).comp euc4FstCLM.contDiff).prodMk (contDiff_flipV0_2D.comp euc4SndCLM.contDiff))
  have horth_leftInv : ∀ z : Euc4, orthFlipInv4D (orthFlip4D z) = z := fun z => by
    unfold orthFlipInv4D orthFlip4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, orthEps2D_leftInv hε, flipV0_2D_invol, euc2ProdToEuc4_euc4ToEuc2Prod]
  have horth_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ orthFlip4D z) := fun z => by
    have hfd : (fderiv ℝ orthFlipInv4D (orthFlip4D z)).comp (fderiv ℝ orthFlip4D z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (horthInv_cd.differentiable (by simp) _) (horth_cd.differentiable (by simp) _),
        show orthFlipInv4D ∘ orthFlip4D = id from funext horth_leftInv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ orthFlip4D z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Tube composition `F_tube z := flipV0_4D (tubeNeck4D R_tube (1/2) wS (orthFlip4D (radShiftHalf4D z)))`
  let F_tube : Euc4 → Euc4 := fun z => flipV0_4D (tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z)))
  let F_out : Euc4 → M := fun z => S.torusMap j (torusLocalChart4D (F_tube z))
  -- Bounds on `F_tube z` for `1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1`!
  have hTube_bounds : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 / 2 ≤ ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ ∧
      ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2‖ ≤ 1 ∧
      R_tube / 2 ≤ ‖(euc4ToEuc2Prod (F_tube z)).1‖ ∧
      ‖(euc4ToEuc2Prod (F_tube z)).1‖ ≤ R_tube ∧
      (1 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → ‖(euc4ToEuc2Prod (F_tube z)).1‖ < R_tube) ∧
      -(1 / 2 : ℝ) - symCs ≤ (euc4ToEuc2Prod (F_tube z)).2 0 ∧
      (euc4ToEuc2Prod (F_tube z)).2 0 ≤ symCs ∧
      |(euc4ToEuc2Prod (F_tube z)).2 1| ≤ symCs ∧
      ‖(euc4ToEuc2Prod (F_tube z)).2‖ ≤ 1 ∧
      (‖(euc4ToEuc2Prod z).1‖ = 1 → (euc4ToEuc2Prod (F_tube z)).2 0 ≤ -(1 / 2 : ℝ) + symCs) := by
    intro z h1 h2 hv
    have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [h1]
    have hof1 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ = ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 := by
      dsimp only [orthFlip4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_orthEps2D hε, radShiftHalf4D_norm hgt]
    have hof2 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2‖ ≤ 1 := by
      dsimp only [orthFlip4D, radShiftHalf4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_flipV0_2D]; exact hv
    have hrb := tubeNeck4D_rad_bounds (L := 1 / 2) hR0 hwS_pos hwS_le (by linarith only [hof1, h1])
      (by linarith only [hof1, h2]) hof2
    have hft1 : (euc4ToEuc2Prod (F_tube z)).1 = (euc4ToEuc2Prod (tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z)))).1 := by
      dsimp only [F_tube, flipV0_4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv0_abs : |(euc4ToEuc2Prod z).2 0| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
    have hv1_abs : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
    set t := 2 * (1 - ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hof1, h2]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hof1, h1]
    have hS0 := tubeS0_bounds ht0 ht1
    have hth_pos : 0 < tubeHeight := tubeHeight_pos
    have hS0_sc : 0 ≤ ((1 / 2 : ℝ) / tubeHeight) * tubeS0 t ∧ ((1 / 2 : ℝ) / tubeHeight) * tubeS0 t ≤ 1 / 2 := by
      constructor
      · exact mul_nonneg (by positivity) hS0.1
      · calc ((1 / 2 : ℝ) / tubeHeight) * tubeS0 t ≤ ((1 / 2 : ℝ) / tubeHeight) * tubeHeight :=
              mul_le_mul_of_nonneg_left hS0.2 (by positivity)
          _ = 1 / 2 := by field_simp [hth_pos.ne']
    have hv0_of : (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 0 = -((euc4ToEuc2Prod z).2 0) := by
      dsimp only [orthFlip4D, radShiftHalf4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [flipV0_2D]
    have hv1_of : (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 1 = (euc4ToEuc2Prod z).2 1 := by
      dsimp only [orthFlip4D, radShiftHalf4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [flipV0_2D]
    have hft_v0 : (euc4ToEuc2Prod (F_tube z)).2 0 =
        -(((1 / 2 : ℝ) / tubeHeight) * tubeS0 t + symCs * (-((euc4ToEuc2Prod z).2 0)) * Real.cos (tubeAngle t)) := by
      dsimp only [F_tube, flipV0_4D, tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      change -(((1 / 2 : ℝ) / tubeHeight) * (tubeS0 t + wS * (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 0 * Real.cos (tubeAngle t))) = _
      rw [hv0_of, mul_add, ← mul_assoc, ← mul_assoc, hcoeff_eq]
    have hft_v1 : (euc4ToEuc2Prod (F_tube z)).2 1 = symCs * (euc4ToEuc2Prod z).2 1 := by
      dsimp only [F_tube, flipV0_4D, tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      change ((1 / 2 : ℝ) / tubeHeight) * wS * (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 1 = _
      rw [hv1_of, hcoeff_eq]
    have hcos_abs : |symCs * (-((euc4ToEuc2Prod z).2 0)) * Real.cos (tubeAngle t)| ≤ symCs := by
      have hcs_pos : 0 < symCs := symCs_pos
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hcs_pos]
      have h1' : symCs * |(euc4ToEuc2Prod z).2 0| ≤ symCs := mul_le_of_le_one_right hcs_pos.le hv0_abs
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1'
    have hv0_lo : -(1 / 2 : ℝ) - symCs ≤ (euc4ToEuc2Prod (F_tube z)).2 0 := by
      rw [hft_v0]; linarith only [hS0_sc.2, (abs_le.mp hcos_abs).2]
    have hv0_hi : (euc4ToEuc2Prod (F_tube z)).2 0 ≤ symCs := by
      rw [hft_v0]; linarith only [hS0_sc.1, (abs_le.mp hcos_abs).1]
    have hv1_le : |(euc4ToEuc2Prod (F_tube z)).2 1| ≤ symCs := by
      rw [hft_v1, abs_mul, abs_of_pos symCs_pos]; exact mul_le_of_le_one_right symCs_pos.le hv1_abs
    have hv_norm : ‖(euc4ToEuc2Prod (F_tube z)).2‖ ≤ 1 := by
      have hsq : ‖(euc4ToEuc2Prod (F_tube z)).2‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand, ← sq_abs ((euc4ToEuc2Prod (F_tube z)).2 1)]
        nlinarith only [hv0_lo, hv0_hi, hv1_le, symCs_pos, symCs_le, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).2 1)]
      nlinarith only [hsq, norm_nonneg (euc4ToEuc2Prod (F_tube z)).2]
    have hbot_v0 : ‖(euc4ToEuc2Prod z).1‖ = 1 → (euc4ToEuc2Prod (F_tube z)).2 0 ≤ -(1 / 2 : ℝ) + symCs := fun heq1 => by
      have ht_eq1 : t = 1 := by dsimp [t]; rw [hof1, heq1]; norm_num
      rw [hft_v0, ht_eq1, show tubeS0 1 = tubeHeight from rfl,
        show ((1 / 2 : ℝ) / tubeHeight) * tubeHeight = 1 / 2 by field_simp [tubeHeight_pos.ne']]
      rw [← ht_eq1]; linarith only [(abs_le.mp hcos_abs).1]
    refine ⟨by linarith only [hof1, h1], by linarith only [hof1, h2], hof2,
      by rw [hft1]; linarith only [hrb.1], by rw [hft1]; exact hrb.2.1,
      fun ha hb => by rw [hft1]; exact hrb.2.2 (by linarith only [hof1, ha]) (by linarith only [hof1, hb]),
      hv0_lo, hv0_hi, hv1_le, hv_norm, hbot_v0⟩
  have hFtube_inv : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      torusLocalChart4D (F_tube z) ∈ modelPuncturedTorus4D ∧
      SymTorusInvariant R_tube (torusLocalChart4D (F_tube z)) := fun {z} h1 h2 hv => by
    have hb := hTube_bounds h1 h2 hv
    have hq0 : |(euc4ToEuc2Prod (F_tube z)).1 0| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      exact h.trans hb.2.2.2.2.1
    have hq1 : |(euc4ToEuc2Prod (F_tube z)).1 1| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      exact h.trans hb.2.2.2.2.1
    have htor : torusLocalChart4D (F_tube z) ∈ modelPuncturedTorus4D :=
      torusLocalChart4D_mem_torus (by linarith only [hq0, hR_le]) hb.2.2.2.2.2.2.2.2.2.1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv := torusThickInv_leftInverse hθ1 hφ1 hb.2.2.2.2.2.2.2.2.2.1
    have hinv_v : torusThickInvV (torusLocalChart4D (F_tube z)) = (euc4ToEuc2Prod (F_tube z)).2 := hinv.2.2
    have hinv_φ : torusThickInvPhi (torusLocalChart4D (F_tube z)) = rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 1) torusBaseE0 := hinv.2.1
    refine ⟨htor, modelPuncturedTorus4D_subset_openDom htor,
      fun _ => by rw [hinv_v]; linarith only [hb.2.2.2.2.2.2.2.2.1, symCs_le],
      ?_,
      fun _ => by rw [hinv_v]; linarith only [hb.2.2.2.2.2.2.1, symCs_le],
      fun h => by
        have hφ0 : (torusThickInvPhi (torusLocalChart4D (F_tube z))) 0 = Real.cos ((euc4ToEuc2Prod (F_tube z)).1 1) := by
          rw [hinv_φ]; simp [rotAngle2D, torusBaseE0]
        have hcos : 1 / 2 ≤ Real.cos ((euc4ToEuc2Prod (F_tube z)).1 1) := by
          have hsq : ((euc4ToEuc2Prod (F_tube z)).1 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hq1, hR_le, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).1 1)]
          linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod (F_tube z)).1 1)]
        linarith only [h.2.1, hφ0, hcos],
      fun h => by have h0 := h.2.2; rw [hinv_v] at h0; linarith only [h0, hb.2.2.2.2.2.2.2.1, symCs_le]⟩
    rintro ⟨q, ⟨hqu, hqv⟩, hEq⟩
    have hqa0 : |(euc4ToEuc2Prod q).1 0| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le]
    have hqa1 : |(euc4ToEuc2Prod q).1 1| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le]
    have hq_eq : q = F_tube z := torusLocalChart4D_injOn ⟨hqa0, hqa1, by linarith only [hqv]⟩
      ⟨by linarith only [hq0, hR_le], by linarith only [hq1, hR_le], by linarith only [hb.2.2.2.2.2.2.2.2.2.1]⟩ hEq
    rw [hq_eq] at hqu; linarith only [hqu, hb.2.2.2.1, hR0]
  -- Open domain `U_out` where `F_out` is `C^∞` with bijective fderiv!
  let U_tube_imm : Set Euc4 :=
    {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} ∩
      {q : Euc4 | Function.Bijective (fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) q)}
  have hUtube_open : IsOpen U_tube_imm := by
    rw [isOpen_iff_mem_nhds]; rintro q ⟨hqnz, hqbij⟩
    let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) q
    let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
    let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
    have hrL_pos : 0 < rL := by positivity
    have hopen0 : IsOpen {x : Euc4 | (euc4ToEuc2Prod x).1 ≠ 0} := isOpen_ne.preimage euc4FstCLM.continuous
    have hcont : ContinuousAt (fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS)) q :=
      ((tubeNeck4D_contDiffOn R_tube (1 / 2) wS).continuousOn_fderiv_of_isOpen hopen0 (by simp)).continuousAt
        (hopen0.mem_nhds hqnz)
    filter_upwards [hopen0.mem_nhds hqnz, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxnz hxB
    refine ⟨hxnz, ?_⟩
    suffices hinj : Function.Injective (fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro v hv
    have hdist : ‖fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
    have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
      have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
      have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
      have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
      dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
    have hsub : ‖L v‖ = ‖(fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L) v‖ := by
      simp only [sub_apply, hv, zero_sub, norm_neg]
    have hup : ‖(fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L) v‖ ≤ ‖fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
    exact norm_eq_zero.mp hv0
  let U_chart : Set Euc4 :=
    {q : Euc4 | |(euc4ToEuc2Prod q).1 0| < 1 ∧ |(euc4ToEuc2Prod q).1 1| < 1 ∧ ‖(euc4ToEuc2Prod q).2‖ < 2} ∩
      torusLocalChart4D ⁻¹' (S.torusOpenDom j)
  have hUchart_open : IsOpen U_chart :=
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))).inter
      ((S.isOpen_torusOpenDom j).preimage contDiff_torusLocalChart4D.continuous)
  let U_half : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖}
  have hUhalf_open : IsOpen U_half := isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hof_rad_cd : ContDiffOn ℝ ∞ (fun z => orthFlip4D (radShiftHalf4D z)) U_half :=
    horth_cd.comp_contDiffOn contDiffOn_radShiftHalf4D
  let U_mid : Set Euc4 := U_half ∩ (fun z => orthFlip4D (radShiftHalf4D z)) ⁻¹' U_tube_imm
  have hUmid_open : IsOpen U_mid := hof_rad_cd.continuousOn.isOpen_inter_preimage hUhalf_open hUtube_open
  have hFtube_cd : ContDiffOn ℝ ∞ F_tube U_mid :=
    contDiff_flipV0_4D.comp_contDiffOn
      ((tubeNeck4D_contDiffOn R_tube (1 / 2) wS).comp (hof_rad_cd.mono inter_subset_left) fun _ hz => hz.2.1)
  let U_out : Set Euc4 := U_mid ∩ F_tube ⁻¹' U_chart
  have hUout_open : IsOpen U_out := hFtube_cd.continuousOn.isOpen_inter_preimage hUmid_open hUchart_open
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have hb := hTube_bounds h1 h2 hv
    have hi := hFtube_inv h1 h2 hv
    have hq0 : |(euc4ToEuc2Prod (F_tube z)).1 0| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hb.2.2.2.2.1, hR_le]
    have hq1 : |(euc4ToEuc2Prod (F_tube z)).1 1| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hb.2.2.2.2.1, hR_le]
    exact ⟨⟨show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ by linarith only [h1], norm_ne_zero_iff.mp (show ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ ≠ 0 by linarith only [hb.1]),
        tubeNeck4D_bijective_fderiv hR0 (by norm_num) hwS_pos hwS_le hb.1 hb.2.1 hb.2.2.1⟩,
      ⟨hq0, hq1, by linarith only [hb.2.2.2.2.2.2.2.2.2.1]⟩, S.torus_subset_dom j hi.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    (S.contMDiffOn_torusMap j).comp (contDiff_torusLocalChart4D.comp_contDiffOn (hFtube_cd.mono inter_subset_left)).contMDiffOn
      fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ radShiftHalf4D z :=
      (contDiffOn_radShiftHalf4D.contDiffAt (hUhalf_open.mem_nhds hz.1.1)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ orthFlip4D (radShiftHalf4D z) := (horth_cd.differentiable (by simp)) _
    have hd3 : DifferentiableAt ℝ (tubeNeck4D R_tube (1 / 2) wS) (orthFlip4D (radShiftHalf4D z)) :=
      ((tubeNeck4D_contDiffOn R_tube (1 / 2) wS).contDiffAt
        ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.2.1)).differentiableAt (by simp)
    have hd4 : DifferentiableAt ℝ flipV0_4D (tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z))) :=
      (contDiff_flipV0_4D.differentiable (by simp)) _
    have hd5 : DifferentiableAt ℝ torusLocalChart4D (F_tube z) := (contDiff_torusLocalChart4D.differentiable (by simp)) _
    have hd6 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (torusLocalChart4D (F_tube z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (torusLocalChart4D (F_tube z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘
      flipV0_4D) ∘ tubeNeck4D R_tube (1 / 2) wS) ∘ orthFlip4D) ∘ radShiftHalf4D) z)
    let p1 := radShiftHalf4D z
    let p2 := orthFlip4D p1
    let p3 := tubeNeck4D R_tube (1 / 2) wS p2
    have h456 : DifferentiableAt ℝ (((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ flipV0_4D) p3 :=
      (hd6.comp (F_tube z) hd5).comp p3 hd4
    have h3456 : DifferentiableAt ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ flipV0_4D) ∘
        tubeNeck4D R_tube (1 / 2) wS) p2 := h456.comp p2 hd3
    have h23456 : DifferentiableAt ℝ (((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ flipV0_4D) ∘
        tubeNeck4D R_tube (1 / 2) wS) ∘ orthFlip4D) p1 := h3456.comp p1 hd2
    rw [fderiv_comp z h23456 hd1, fderiv_comp p1 h3456 hd2, fderiv_comp p2 h456 hd3,
      fderiv_comp p3 (hd6.comp (F_tube z) hd5) hd4, fderiv_comp (F_tube z) hd6 hd5]
    exact (((((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusLocalChart4D_bijective_fderiv hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp
      (flipV0_4D_bijective_fderiv _)).comp hz.1.2.2).comp (horth_bij _)).comp
      (radShiftHalf4D_bijective_fderiv hz.1.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have b1 := hTube_bounds hz₁.1 hz₁.2.1 hz₁.2.2; have b2 := hTube_bounds hz₂.1 hz₂.2.1 hz₂.2.2
    have i1 := hFtube_inv hz₁.1 hz₁.2.1 hz₁.2.2; have i2 := hFtube_inv hz₂.1 hz₂.2.1 hz₂.2.2
    have htor := htor_injW (htor_sub_W i1.1) (htor_sub_W i2.1) hEq
    have hft_eq : F_tube z₁ = F_tube z₂ := torusLocalChart4D_injOn
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₁)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b1.2.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₁)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b1.2.2.2.2.1, hR_le],
       by linarith only [b1.2.2.2.2.2.2.2.2.2.1]⟩
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₂)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b2.2.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₂)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b2.2.2.2.2.1, hR_le],
       by linarith only [b2.2.2.2.2.2.2.2.2.2.1]⟩ htor
    have htn_eq : tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z₁)) =
        tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z₂)) := by
      have h := congrArg flipV0_4D hft_eq; simpa [F_tube, flipV0_4D_invol] using h
    have hof_eq := tubeNeck4D_injOn hR0 (by norm_num) hwS_pos hwS_le
      ⟨b1.1, b1.2.1, b1.2.2.1⟩ ⟨b2.1, b2.2.1, b2.2.2.1⟩ htn_eq
    have hrad_eq : radShiftHalf4D z₁ = radShiftHalf4D z₂ := by
      have h := congrArg orthFlipInv4D hof_eq; rwa [horth_leftInv, horth_leftInv] at h
    have h := congrArg radShiftHalfInv4D hrad_eq
    rwa [radShiftHalf4D_leftInv (by linarith only [hz₁.1]), radShiftHalf4D_leftInv (by linarith only [hz₂.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = (b_bot.reparamDiscAuto (DiscAuto2D.orthEps hε)).map p := fun p => by
    change S.torusMap j (torusLocalChart4D (F_tube (handleToEuc4 p.1))) = b_bot.map ((DiscAuto2D.orthEps hε).attachingCoord p)
    rw [hb_bot]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : orthFlip4D (radShiftHalf4D (handleToEuc4 p.1)) =
        euc2ProdToEuc4 ((1 / 2 : ℝ) • orthEps2D ε p.1.1.1, flipV0_2D p.1.2.1) := by
      unfold orthFlip4D radShiftHalf4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [hp1, show 1 - (2 * (1 : ℝ))⁻¹ = 1 / 2 by norm_num]
      congr 1; apply Prod.ext
      · change orthEps2DCLM ε ((1 / 2 : ℝ) • p.1.1.1) = _; rw [map_smul]; rfl
      · rfl
    have hn12 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D (handleToEuc4 p.1)))).1‖ = 1 / 2 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        norm_orthEps2D hε, hp1, mul_one]
    dsimp only [F_tube]; rw [tubeNeck4D_inner_seam R_tube (1 / 2) wS hn12, hrad, euc4ToEuc2Prod_euc2ProdToEuc4]
    unfold flipV0_4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    congr 1; apply Prod.ext
    · dsimp only
      change R_tube • (2 : ℝ) • (1 / 2 : ℝ) • orthEps2D ε p.1.1.1 = R_tube • orthEps2D ε p.1.1.1
      rw [smul_smul, smul_smul]; congr 1; ring
    · dsimp only; ext i; fin_cases i
      · change -(1 / 2 - (1 / 2 / tubeHeight) * wS * (-(p.1.2.1 0))) = -(1 / 2 : ℝ) - symCs * p.1.2.1 0
        rw [hcoeff_eq]; ring
      · change (1 / 2 / tubeHeight) * wS * p.1.2.1 1 = symCs * p.1.2.1 1
        rw [hcoeff_eq]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_tube.map p := fun p => by
    rw [hb_tube p]; dsimp only [F_out]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : orthFlip4D (radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))) =
        euc2ProdToEuc4 (orthEps2D ε p.1.1.1, flipV0_2D p.1.2.1) := by
      unfold orthFlip4D radShiftHalf4D
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one,
        smul_smul, show (1 - (2 * (3 / 2 : ℝ))⁻¹) * (3 / 2) = 1 by norm_num, one_smul]
    have hn1 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))))).1‖ = 1 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, norm_orthEps2D hε, hp1]
    dsimp only [F_tube]; rw [tubeNeck4D_outer_seam R_tube (1 / 2) wS hn1, hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hcoeff_eq]
    unfold flipV0_4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    congr 1; apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> simp [flipV0_2D]
  -- Open interior invariant `W_seam`: `SymTorusInvariant R_tube ∧ ((v₀ < -1/6 ∧ θ₀ < -1/2) ∨ w ∈ U_tube_open)`!
  let U_box : Set Euc4 :=
    {q : Euc4 | |(euc4ToEuc2Prod q).1 0| < 1 ∧ |(euc4ToEuc2Prod q).1 1| < 1 ∧ ‖(euc4ToEuc2Prod q).2‖ < 2}
  have hUbox_open : IsOpen U_box :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  let B_tube : Set Euc4 :=
    {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ < 1}
  have hBtube_open : IsOpen B_tube :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hBtube_sub : B_tube ⊆ U_box := fun q hq =>
    ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq.1, hR_le],
     by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq.1, hR_le],
     by linarith only [hq.2]⟩
  let U_tube_open : Set Euc4 := torusLocalChart4D '' B_tube
  have hUtube_open' : IsOpen U_tube_open :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUbox_open contDiff_torusLocalChart4D.contMDiff.contMDiffOn
      (fun q hq => torusLocalChart4D_bijective_fderiv hq.1 hq.2.1 hq.2.2) hBtube_open hBtube_sub
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
      (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∨ w ∈ U_tube_open)}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_seam = (W_tor ∩ {w | SymTorusInvariant R_tube w}) ∩
        (((torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
          (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)})) ∪ U_tube_open) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_union, mem_ofPred_eq]
      exact ⟨fun ⟨hW, hS, hor⟩ => ⟨⟨hW, hS⟩, hor.imp (fun ⟨h1, h2⟩ => ⟨⟨hS.1, h1⟩, ⟨hS.1, h2⟩⟩) id⟩,
        fun ⟨⟨hW, hS⟩, hor⟩ => ⟨hW, hS, hor.imp (fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩) id⟩⟩
    rw [hEq]
    exact (hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (((hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio).inter
        (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).union hUtube_open')
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hDin_open_Wseam : D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ C_B.symBandOpen := by
    refine hDin_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hv0, hθ0, _⟩, rfl⟩
    exact ⟨w, ⟨hW, hS, Or.inl ⟨hv0, hθ0⟩⟩, rfl⟩
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have hb := hTube_bounds h1 h2.le hv
    have hi := hFtube_inv h1 h2.le hv
    refine ⟨_, ⟨htor_sub_W hi.1, hi.2, ?_⟩, rfl⟩
    by_cases hgt1 : 1 < ‖(euc4ToEuc2Prod z).1‖
    · have hv_lt1 : ‖(euc4ToEuc2Prod (F_tube z)).2‖ < 1 := by
        have hsq : ‖(euc4ToEuc2Prod (F_tube z)).2‖ ^ 2 < 1 := by
          rw [euc2_norm_sq_expand, ← sq_abs ((euc4ToEuc2Prod (F_tube z)).2 1)]
          nlinarith only [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
            symCs_pos, symCs_le, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).2 1)]
        nlinarith only [hsq, norm_nonneg (euc4ToEuc2Prod (F_tube z)).2]
      exact Or.inr ⟨F_tube z, ⟨hb.2.2.2.2.2.1 hgt1 h2, hv_lt1⟩, rfl⟩
    · have heq1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm (not_lt.mp hgt1) h1
      have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
        nlinarith only [hsq, norm_nonneg torusAntiE0]
      have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      have hinv := torusThickInv_leftInverse hθ1 hφ1 hb.2.2.2.2.2.2.2.2.2.1
      have hv0_lt : (torusThickInvV (torusLocalChart4D (F_tube z))) 0 < -(1 / 6 : ℝ) := by
        change (torusThickInvV (torusThickMap _ _ _)) 0 < _
        rw [hinv.2.2]; linarith only [hb.2.2.2.2.2.2.2.2.2.2 heq1, symCs_le]
      have hθ0_lt : (torusThickInvTheta (torusLocalChart4D (F_tube z))) 0 < -(1 / 2 : ℝ) := by
        change (torusThickInvTheta (torusThickMap _ _ _)) 0 < _
        rw [hinv.1]
        simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
        have hα0 : |(euc4ToEuc2Prod (F_tube z)).1 0| ≤ R_tube := by
          have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
          exact h.trans hb.2.2.2.2.1
        have hcos := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod (F_tube z)).1 0)
        have hα2 : ((euc4ToEuc2Prod (F_tube z)).1 0) ^ 2 ≤ R_tube ^ 2 := by
          rw [← sq_abs]; nlinarith only [hα0, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).1 0)]
        nlinarith only [hcos, hα2, hR0, hR_le]
      exact Or.inl ⟨hv0_lt, hθ0_lt⟩
  have hbtube_mem : ∀ p : attachingRegion,
      let q_p : Euc4 := euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1)
      torusLocalChart4D q_p ∈ modelPuncturedTorus4D ∧
      ‖(euc4ToEuc2Prod q_p).1‖ = R_tube ∧
      ‖(euc4ToEuc2Prod q_p).2‖ ≤ symCs ∧
      -(1 / 6 : ℝ) ≤ (torusThickInvV (torusLocalChart4D q_p)) 0 := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hq1 : ‖R_tube • orthEps2D ε p.1.1.1‖ = R_tube := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, hp1, mul_one]
    have hv_le : ‖symCs • p.1.2.1‖ ≤ symCs := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; exact mul_le_of_le_one_right symCs_pos.le hp2
    have hv0_ge : -(1 / 6 : ℝ) ≤ (symCs • p.1.2.1) 0 := by
      have h := PiLp.norm_apply_le (symCs • p.1.2.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [(abs_le.mp (h.trans hv_le)).1, symCs_le]
    have hθ1 : ‖rotAngle2D ((R_tube • orthEps2D ε p.1.1.1) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((R_tube • orthEps2D ε p.1.1.1) 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv := torusThickInv_leftInverse hθ1 hφ1 (by linarith only [hv_le, symCs_le])
    refine ⟨torusLocalChart4D_mem_torus (by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_le, symCs_le]),
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le,
      by unfold torusLocalChart4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hinv.2.2]; exact hv0_ge⟩
  have hWseam_disj_btube : Disjoint (S.torusMap j '' W_seam) (Set.range b_tube.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_tube p] at hpb
    have hbp := hbtube_mem p
    have hwEq := htor_injW hw.1 (htor_sub_W hbp.1) hpb.symm
    rcases hw.2.2 with ⟨hv0, _⟩ | ⟨q, ⟨hq1, hq2⟩, hEq⟩
    · rw [hwEq] at hv0; linarith only [hv0, hbp.2.2.2]
    · have hq_eq : q = euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1) :=
        torusLocalChart4D_injOn
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by linarith only [hq2]⟩
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hbp.2.1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hbp.2.1, hR_le],
           by linarith only [hbp.2.2.1, symCs_le]⟩ (hEq.trans hwEq)
      rw [hq_eq] at hq1; linarith only [hq1, hbp.2.1]
  have hVseam_bin : Set.range (b_bot.reparamDiscAuto (DiscAuto2D.orthEps hε)).map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have hi := hFtube_inv hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    exact ⟨hVamb_tor ⟨_, hi.1, rfl⟩, hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have hb := hTube_bounds h1 h2 hv
    have hi := hFtube_inv h1 h2 hv
    rcases hDin_open hy with ⟨w, ⟨hW, _, _, _, hnotB⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W hi.1) hwEq
      rw [hw_eq] at hnotB
      exact hnotB ⟨F_tube z, ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩, rfl⟩
    · exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hi.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have hi := hFtube_inv h1 h2 hv
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hi.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_tube.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDin_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_btube hyW ⟨p, hpb⟩
    · rw [hb_tube p] at hpb
      exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbtube_mem p).1, rfl⟩))
  have hDin_framing : ∀ p : StandardHandle,
      D_in.disc.framing p = D_bot.disc.framing
        (⟨orthEps2D ε p.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_orthEps2D hε]; exact mem_closedBall_zero_iff.mp p.1.2)⟩, p.2) := fun p => by
    change D_bot.disc.framing _ = D_bot.disc.framing _; congr 1
  have hDin_collar : ∀ p q : StandardHandle, 2 / 9 ≤ ‖(p.1 : Euc2)‖ →
      D_in.disc.framing p = D_in.disc.framing q → p = q := by
    intro p q hp hEq
    rw [hDin_framing p, hDin_framing q] at hEq
    have h1 := hDbot_collar _ _ (by change 2 / 9 ≤ ‖orthEps2D ε p.1.1‖; rw [norm_orthEps2D hε]; exact hp) hEq
    have hu1 : orthEps2D ε p.1.1 = orthEps2D ε q.1.1 := congrArg Subtype.val (Prod.mk.inj h1).1
    have hu : p.1 = q.1 := Subtype.ext (by
      rw [← orthEps2D_leftInv hε p.1.1, ← orthEps2D_leftInv hε q.1.1, hu1])
    exact Prod.ext hu (Prod.mk.inj h1).2
  have hZext_bin : Disjoint (Set.range (b_bot.reparamDiscAuto (DiscAuto2D.orthEps hε)).map) Z_ext :=
    hZext_bbot.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
  obtain ⟨D, hD_rng, hD_open, hD_col, hD_ann, hD_in_eq, hD_core⟩ :=
    attachSmoothAnnulus4D_exact D_in (r_in := 2 / 9) (by norm_num) (by norm_num) hDin_collar
      hUout_open hOut_sub hFout_cd hFout_bij
      hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
      (hWseam_disj_btube.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_bin
      (hVamb_K.mono_left inter_subset_left) (hWseam_disj_btube.mono_left inter_subset_right)
      Z_ext hZext_cl hZext_bin
  have h427 : (2 / 3 : ℝ) * (2 / 9 : ℝ) = 4 / 27 := by norm_num
  rw [h427] at hD_col hD_ann
  refine ⟨D, ?_, ?_, ?_, hD_col, ?_, ?_, ?_⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨_, ⟨w, hw, rfl⟩⟩, _⟩)
    · exact hDin_rng_inv hyIn
    · have hi := hFtube_inv h1 h2 hv
      exact Or.inl ⟨_, ⟨htor_sub_W hi.1, hi.2⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, _⟩)
    · exact hDin_rng_M hyIn
    · have hi := hFtube_inv h1 h2 hv
      exact Or.inl (Or.inl ⟨_, hi.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨⟨_, hyW⟩, _⟩)
    · exact hDin_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW
  · refine hD_ann.trans ?_
    rintro y ((⟨p, hp, rfl⟩ | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, hnz⟩)
    · rw [hDin_framing p]
      exact Or.inl (Or.inl ⟨_, ⟨by change 2 / 9 ≤ ‖orthEps2D ε p.1.1‖; rw [norm_orthEps2D hε]; exact hp.1,
        by change ‖orthEps2D ε p.1.1‖ < 1; rw [norm_orthEps2D hε]; exact hp.2⟩, rfl⟩)
    · have hi := hFtube_inv h1 h2 hv
      have hb := hTube_bounds h1 h2 hv
      have hφ_gt : (7 / 8 : ℝ) < (torusThickInvPhi (torusLocalChart4D (F_tube z))) 0 :=
        extSym_torusLocalChart4D_phi0_gt (hb.2.2.2.2.1.trans (hR_le.trans (by norm_num)))
          hb.2.2.2.2.2.2.2.2.2.1
      exact Or.inl (Or.inr ⟨torusLocalChart4D (F_tube z), ⟨hi.1, hφ_gt⟩, rfl⟩)
    · exact Or.inr ⟨hV, hnz⟩
  · intro p hp
    have hsc_le : ‖(3 / 2 : ℝ) • p.1.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith only [hp]
    let p' : StandardHandle := (⟨(3 / 2 : ℝ) • p.1.1, mem_closedBall_zero_iff.mpr hsc_le⟩, p.2)
    rw [hD_in_eq p hp]
    change D_in.disc.extMap (handleToEuc4 p') = _
    rw [D_in.disc.extMap_eq p', hDin_framing p']
  · intro u hu
    have hsc_le : ‖(3 / 2 : ℝ) • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith only [hu]
    have hev_o := discCoreMap4D_reparamDiscAuto_ev D_bot (DiscAuto2D.orthEps hε) hsc_le
    have hsc_cont : Continuous (fun x : Euc2 => (3 / 2 : ℝ) • x) := continuous_id.const_smul (3 / 2 : ℝ)
    filter_upwards [hD_core u hu, hsc_cont.continuousAt.tendsto.eventually hev_o] with x hx1 hx2
    rw [hx1, hx2]; rfl

end VertTubeExact

/-! ## Part 4 — `torusRoofCapB4D_exact` (`r_in = 4/27 → 8/81`) -/

section RoofCapBExact

set_option maxHeartbeats 1200000 in
theorem torusRoofCapB4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (F_base : Euc4 → Euc4)
    (hFbase_cont : ContinuousOn F_base (handleToEuc4 '' {p : StandardHandle |
      (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧ (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖}))
    (hFbase_pants : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 →
      (1 / 6 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ →
      (3 / 10 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_base z = torusPolar4D (euc2ProdToEuc4
        (-(mobiusPants2D (conjEps2D ε (euc4ToEuc2Prod z).1)), (euc4ToEuc2Prod z).2)))
    {r_top_max R_tube δ_sep : ℝ} (hrtop_max_pos : 0 < r_top_max) (hrtop_max_le : r_top_max ≤ 1 / 256)
    (hpsi_b : ∀ w : Euc2, ‖w‖ ≤ 3 * r_top_max →
      15 * ‖w‖ ≤ ‖topChartPsi ε w‖ ∧ ‖topChartPsi ε w‖ ≤ 17 * ‖w‖)
    (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (hR_top : R_tube / 16 ≤ r_top_max) (hR_sep : 3 * R_tube ≤ δ_sep)
    (hδ_far : ∀ (q : Euc4), ‖(euc4ToEuc2Prod q).1‖ ≤ δ_sep → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      ∀ p : StandardHandle, (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ →
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ →
        3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖ →
        torusLocalChart4D q ≠ F_base (thinNormalMap4D symCs (1 / 2) (handleToEuc4 p)))
    (hKbase3_no_neg : ∀ w ∈ (fun z => F_base (thinNormalMap4D symCs (1 / 2) z)) '' (handleToEuc4 ''
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        R_tube / 8 ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}),
      w ∈ torusThickOpenDom → (torusThickInvV w) 0 < -(1 / 6 : ℝ) → ¬((torusThickInvTheta w) 0 < -(1 / 2 : ℝ)))
    {g_ext : Euc2 → Euc2}
    (hg1 : ∀ u : Euc2, ‖u‖ ≤ 1 → g_ext u = (16 : ℝ) • orthEps2D ε u)
    (hg2 : ∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_ext u = (R_tube / 16)⁻¹ • topChartPsi ε ((R_tube / 16) • u))
    (hg_cd : ContDiffOn ℝ ∞ g_ext (Metric.ball (0 : Euc2) (5 / 2)))
    (hg_bij : ∀ u ∈ Metric.ball (0 : Euc2) (5 / 2), Function.Bijective (fderiv ℝ g_ext u))
    (hg_inj : Set.InjOn g_ext (Metric.closedBall (0 : Euc2) 2))
    (hg_norms : ∀ u : Euc2, 1 ≤ ‖u‖ → ‖u‖ ≤ 2 →
      16 ≤ ‖g_ext u‖ ∧ (1 < ‖u‖ → 16 < ‖g_ext u‖) ∧
      ‖(R_tube / 16) • g_ext u‖ ≤ 34 * (R_tube / 16) ∧
      (‖u‖ < 3 / 2 → ‖(R_tube / 16) • g_ext u‖ ≤ 26 * (R_tube / 16)))
    (b_tube b_B : FramedDiskBoundary M K)
    (hb_tube : ∀ p : attachingRegion,
      b_tube.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))))
    (hb_B : ∀ p : attachingRegion,
      b_B.map p = S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2)
        (affDisc4D pantsBBaseCenter (R_tube / 8) (handleToEuc4 p.1)))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_tube : SmoothCap4D b_tube)
    (hDtube_rng_inv : Set.range D_tube.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand)
    (hDtube_rng_M : Set.range D_tube.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb)
    (hDtube_open : D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∨
          w ∈ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R_tube ∧
            ‖(euc4ToEuc2Prod q).2‖ < 1})})) ∪ C_B.symBandOpen)
    (hDtube_collar : ∀ p q : StandardHandle, 4 / 27 ≤ ‖(p.1 : Euc2)‖ →
      D_tube.disc.framing p = D_tube.disc.framing q → p = q)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_btube : Disjoint (Set.range b_tube.map) Z_ext) :
    let P_pants3 : Set StandardHandle :=
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        R_tube / 8 ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}
    ∃ D : SmoothCap4D b_B,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          w ∉ (fun z => F_base (thinNormalMap4D symCs (1 / 2) z)) '' (handleToEuc4 '' P_pants3)})) ∪ C_B.symBandOpen ∧
      (∀ p q : StandardHandle, 8 / 81 ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = D.disc.framing q → p = q) ∧
      D.disc.framing '' {p : StandardHandle | 8 / 81 ≤ ‖(p.1 : Euc2)‖} ⊆
        (D_tube.disc.framing '' {p : StandardHandle | 4 / 27 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) ∪
          (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (7 / 8 : ℝ) < (torusThickInvPhi w) 0})) ∪
          (V_amb \ Z_ext) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 / 2 →
        D.disc.framing p = D_tube.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      (∀ u : Euc2, ‖u‖ < 1 / 2 →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x => discCoreMap4D D_tube.disc ((3 / 2 : ℝ) • x)) := by
  classical
  intro P_pants3
  let r_top : ℝ := R_tube / 16
  let r_B : ℝ := R_tube / 8
  have hrtop_pos : 0 < r_top := by dsimp [r_top]; positivity
  -- Compact base image `K_base3 := (F_base ∘ thinNormalMap4D symCs (1/2)) '' (handleToEuc4 '' P_pants3)`!
  let F_thin : Euc4 → Euc4 := fun z => F_base (thinNormalMap4D symCs (1 / 2) z)
  let K_base3 : Set Euc4 := F_thin '' (handleToEuc4 '' P_pants3)
  have hKbase3_closed : IsClosed K_base3 := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hP3_cl : IsClosed P_pants3 :=
      (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
        ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
          (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)))
    have hthin_sub : thinNormalMap4D symCs (1 / 2) '' (handleToEuc4 '' P_pants3) ⊆
        handleToEuc4 '' {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
          (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖} := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hsc := thinNormalScale_bounds (ρ := symCs) (r₀ := 1 / 2) (symCs_le.trans (by norm_num)) ‖(p.1 : Euc2)‖
      have hv1 : ‖thinNormalScale symCs (1 / 2) ‖(p.1 : Euc2)‖ • (p.2 : Euc2)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [symCs_pos, hsc.1])]
        nlinarith only [symCs_pos, hsc.1, hsc.2, norm_nonneg (p.2 : Euc2), mem_closedBall_zero_iff.mp p.2.2]
      let q : StandardHandle := (p.1, ⟨thinNormalScale symCs (1 / 2) ‖(p.1 : Euc2)‖ • p.2.1, mem_closedBall_zero_iff.mpr hv1⟩)
      exact ⟨q, ⟨hp.1, hp.2.1⟩, by unfold thinNormalMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hcont_thin : ContinuousOn F_thin (handleToEuc4 '' P_pants3) :=
      hFbase_cont.comp (contDiff_thinNormalMap4D (by norm_num) (by norm_num)).continuous.continuousOn
        fun z hz => hthin_sub ⟨z, hz, rfl⟩
    exact ((hP3_cl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn hcont_thin).isClosed
  -- Crucial disjointness lemma: ANY `torusLocalChart4D q` with `‖q.1‖ < 30 * r_top` (or `q.1 = topChartPsi ε y` with `‖y‖ < r_B`) avoids `K_base3`!
  have hChart_avoid_Kbase3 : ∀ {q : Euc4}, ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      (‖(euc4ToEuc2Prod q).1‖ < 30 * r_top ∨
        ∃ y : Euc2, ‖y‖ < r_B ∧ (euc4ToEuc2Prod q).1 = topChartPsi ε y) →
      torusLocalChart4D q ∉ K_base3 := by
    intro q hqv hcase
    rintro ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    by_cases hfar : 3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖
    · have hq1_le : ‖(euc4ToEuc2Prod q).1‖ ≤ δ_sep := by
        rcases hcase with hlt | ⟨y, hy, hyEq⟩
        · have : 30 * r_top ≤ 3 * R_tube := by dsimp [r_top]; linarith only [hR0]
          linarith only [hlt, this, hR_sep]
        · rw [hyEq]
          have hy3 : ‖y‖ ≤ 3 * r_top_max := by
            have : r_B ≤ 2 * r_top_max := by dsimp [r_B]; linarith only [hR_top]
            linarith only [hy, this, hrtop_max_pos]
          have h17 := (hpsi_b y hy3).2
          have : 17 * r_B ≤ 3 * R_tube := by dsimp [r_B]; linarith only [hR0]
          linarith only [h17, hy, this, hR_sep]
      exact hδ_far q hq1_le hqv p hp.1 hp.2.1 hfar hEq.symm
    · push Not at hfar
      let y_p : Euc2 := (p.1 : Euc2) - pantsBBaseCenter
      have hyp_lt64 : ‖y_p‖ < 1 / 64 := by linarith only [hfar, hrtop_max_le]
      have hp1_le12 : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := by
        have htri : ‖(p.1 : Euc2)‖ ≤ ‖y_p‖ + ‖pantsBBaseCenter‖ := by
          simpa [y_p] using norm_add_le ((p.1 : Euc2) - pantsBBaseCenter) pantsBBaseCenter
        have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
          have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
          nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
        linarith only [htri, hyp_lt64, hcn]
      have hthin_eq : thinNormalMap4D symCs (1 / 2) (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, symCs • p.2.1) := by
        rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp1_le12)]
        unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hvp_le : ‖symCs • p.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
        nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.2.2]
      have hFp_eq : F_thin (handleToEuc4 p) = torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε y_p, symCs • p.2.1)) := by
        dsimp only [F_thin]; rw [hthin_eq, hFbase_pants _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp1_le12)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.1) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.2.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvp_le), euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [torusLocalChart4D_topChartPsi hε hyp_lt64]
        unfold topPantsZ; rw [show pantsBBaseCenter + y_p = p.1.1 by dsimp [y_p]; abel]
      rw [hFp_eq] at hEq
      have hpsi_yp_le : ‖topChartPsi ε y_p‖ ≤ 17 * (3 * r_top_max) := by
        have h := (hpsi_b y_p hfar.le).2; linarith only [h, hfar]
      have hq1_lt1 : ‖(euc4ToEuc2Prod q).1‖ < 1 := by
        rcases hcase with hlt | ⟨y, hy, hyEq⟩
        · dsimp [r_top] at hlt; linarith only [hlt, hR_le]
        · rw [hyEq]
          have hy3 : ‖y‖ ≤ 3 * r_top_max := by
            have : r_B ≤ 2 * r_top_max := by dsimp [r_B]; linarith only [hR_top]
            linarith only [hy, this, hrtop_max_pos]
          linarith only [(hpsi_b y hy3).2, hy3, hrtop_max_le]
      have hq_eq : euc2ProdToEuc4 (topChartPsi ε y_p, symCs • p.2.1) = q := torusLocalChart4D_injOn
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (topChartPsi ε y_p) (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hpsi_yp_le, hrtop_max_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (topChartPsi ε y_p) (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hpsi_yp_le, hrtop_max_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hvp_le]⟩
        ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1_lt1],
         by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1_lt1],
         by linarith only [hqv]⟩ hEq
      have hfst : topChartPsi ε y_p = (euc4ToEuc2Prod q).1 := by
        have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hq_eq
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using h
      rcases hcase with hlt | ⟨y, hy, hyEq⟩
      · have h15 := (hpsi_b y_p hfar.le).1
        have hy_ge : r_B ≤ ‖y_p‖ := hp.2.2
        have h30 : 30 * r_top ≤ 15 * r_B := by dsimp [r_top, r_B]; ring_nf; linarith only [hR0]
        rw [← hfst] at hlt; linarith only [h15, hy_ge, h30, hlt]
      · rw [hyEq] at hfst
        have hy_lt64 : ‖y‖ < 1 / 64 := by dsimp [r_B] at hy; linarith only [hy, hR_le]
        have hpol_eq : torusPolar4D (euc2ProdToEuc4 (topPantsZ ε y_p, (0 : Euc2))) =
            torusPolar4D (euc2ProdToEuc4 (topPantsZ ε y, (0 : Euc2))) := by
          rw [← torusLocalChart4D_topChartPsi hε hyp_lt64, ← torusLocalChart4D_topChartPsi hε hy_lt64, hfst]
        have hzp1 := topPantsZ_bounds hε hyp_lt64; have hzp2 := topPantsZ_bounds hε hy_lt64
        have hpol_leftInv := torusPolar4D_diffeo_data_wide.2.2.1
        have hz_eq_4 : euc2ProdToEuc4 (topPantsZ ε y_p, (0 : Euc2)) = euc2ProdToEuc4 (topPantsZ ε y, (0 : Euc2)) := by
          have h1 := hpol_leftInv (euc2ProdToEuc4 (topPantsZ ε y_p, (0 : Euc2)))
            ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp1.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp1.2.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
          have h2 := hpol_leftInv (euc2ProdToEuc4 (topPantsZ ε y, (0 : Euc2)))
            ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp2.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hzp2.2.2.2.1],
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
          rw [← h1, ← h2, hpol_eq]
        have hzp_eq : topPantsZ ε y_p = topPantsZ ε y := by
          have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hz_eq_4
          simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using h
        have hce_eq : conjEps2D ε (pantsBBaseCenter + y_p) = conjEps2D ε (pantsBBaseCenter + y) := by
          have hmp : mobiusPants2D (conjEps2D ε (pantsBBaseCenter + y_p)) = mobiusPants2D (conjEps2D ε (pantsBBaseCenter + y)) :=
            neg_injective hzp_eq
          rw [← mobiusPants2D_leftInv hzp1.2.1, ← mobiusPants2D_leftInv hzp2.2.1, hmp]
        have hy_eq : y_p = y := by
          have hinv := congrArg (conjEps2D ε) hce_eq
          rw [conjEps2D_invol hε, conjEps2D_invol hε] at hinv
          exact add_left_cancel hinv
        have hge : r_B ≤ ‖y_p‖ := hp.2.2
        rw [hy_eq] at hge; linarith only [hge, hy]
  -- Build annulus map `F_out z = S.torusMap j (torusLocalChart4D (r_top • g_ext (radAff4D 2 (-1) z).1, symCs • z.2))`!
  let liftTop : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (r_top • g_ext (euc4ToEuc2Prod q).1, symCs • (euc4ToEuc2Prod q).2)
  let F_in4 : Euc4 → Euc4 := fun z => liftTop (radAff4D 2 (-1) z)
  let F_out : Euc4 → M := fun z => S.torusMap j (torusLocalChart4D (F_in4 z))
  let U_rad : Set Euc4 := {z : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4}
  have hUrad_open : IsOpen U_rad :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hrad_cd : ContDiffOn ℝ ∞ (radAff4D 2 (-1)) U_rad :=
    (contDiffOn_radAff4D 2 (-1)).mono fun z hz => norm_ne_zero_iff.mp (by linarith only [hz.1])
  have hrad_in_ball : ∀ z ∈ U_rad, (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1 ∈ Metric.ball (0 : Euc2) (5 / 2) := fun z hz => by
    rw [mem_ball_zero_iff, radAff4D_norm (by linarith only [hz.1]) (by linarith only [hz.1])]
    linarith only [hz.2]
  have hliftTop_cd : ContDiffOn ℝ ∞ liftTop {q : Euc4 | (euc4ToEuc2Prod q).1 ∈ Metric.ball (0 : Euc2) (5 / 2)} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((hg_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hq => hq).const_smul r_top).prodMk
        (euc4SndCLM.contDiff.const_smul symCs).contDiffOn)
  have hFin4_cd : ContDiffOn ℝ ∞ F_in4 U_rad := hliftTop_cd.comp hrad_cd hrad_in_ball
  let U_chart : Set Euc4 :=
    {q : Euc4 | |(euc4ToEuc2Prod q).1 0| < 1 ∧ |(euc4ToEuc2Prod q).1 1| < 1 ∧ ‖(euc4ToEuc2Prod q).2‖ < 2} ∩
      torusLocalChart4D ⁻¹' (S.torusOpenDom j)
  have hUchart_open : IsOpen U_chart :=
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))).inter
      ((S.isOpen_torusOpenDom j).preimage contDiff_torusLocalChart4D.continuous)
  let U_out : Set Euc4 := U_rad ∩ F_in4 ⁻¹' U_chart
  have hUout_open : IsOpen U_out := hFin4_cd.continuousOn.isOpen_inter_preimage hUrad_open hUchart_open
  have hAnn_props : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ ≤ 2 ∧
      R_tube ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 34 * r_top ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ symCs ∧
      -(1 / 6 : ℝ) ≤ (euc4ToEuc2Prod (F_in4 z)).2 0 ∧
      torusLocalChart4D (F_in4 z) ∈ modelPuncturedTorus4D ∧
      SymTorusInvariant R_tube (torusLocalChart4D (F_in4 z)) ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → torusLocalChart4D (F_in4 z) ∉ K_base3) := by
    intro z h1 h2 hv
    have hrn : ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ = 2 * ‖(euc4ToEuc2Prod z).1‖ - 1 := by
      have h := radAff4D_norm (a := 2) (b := -1) (by linarith only [h1]) (by linarith only [h1])
      linarith only [h]
    have hw1 : 1 ≤ ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ := by linarith only [hrn, h1]
    have hw2 : ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ ≤ 2 := by linarith only [hrn, h2]
    have hgn := hg_norms _ hw1 hw2
    have hfst : (euc4ToEuc2Prod (F_in4 z)).1 = r_top • g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1 := by
      dsimp only [F_in4, liftTop]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : (euc4ToEuc2Prod (F_in4 z)).2 = symCs • (euc4ToEuc2Prod z).2 := by
      dsimp only [F_in4, liftTop]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radAff4D_snd]
    have hq_lo : R_tube ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ := by
      rw [hfst, norm_smul, Real.norm_eq_abs, abs_of_pos hrtop_pos]
      dsimp [r_top]; nlinarith only [hgn.1, hR0]
    have hq_hi : ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 34 * r_top := by rw [hfst]; exact hgn.2.2.1
    have hv_cs : ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ symCs := by
      rw [hsnd, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; exact mul_le_of_le_one_right symCs_pos.le hv
    have hv1 : ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ 1 := hv_cs.trans (symCs_le.trans (by norm_num))
    have hv0_abs : |(euc4ToEuc2Prod (F_in4 z)).2 0| ≤ symCs := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).2 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv_cs
    have hv1_abs : |(euc4ToEuc2Prod (F_in4 z)).2 1| ≤ symCs := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).2 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv_cs
    have hq0_abs : |(euc4ToEuc2Prod (F_in4 z)).1 0| ≤ 34 * r_top := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq_hi
    have hq1_abs : |(euc4ToEuc2Prod (F_in4 z)).1 1| ≤ 34 * r_top := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq_hi
    have htor : torusLocalChart4D (F_in4 z) ∈ modelPuncturedTorus4D :=
      torusLocalChart4D_mem_torus (by dsimp [r_top] at hq0_abs; linarith only [hq0_abs, hR_le]) hv1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_t := torusThickInv_leftInverse hθ1 hφ1 hv1
    have hinv_tv : torusThickInvV (torusLocalChart4D (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).2 := hinv_t.2.2
    have hinv_tφ : torusThickInvPhi (torusLocalChart4D (F_in4 z)) = rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 1) torusBaseE0 := hinv_t.2.1
    have hsym : SymTorusInvariant R_tube (torusLocalChart4D (F_in4 z)) := by
      refine ⟨modelPuncturedTorus4D_subset_openDom htor,
        fun _ => by rw [hinv_tv]; linarith only [hv1_abs, symCs_le],
        ?_,
        fun _ => by rw [hinv_tv]; linarith only [(abs_le.mp hv0_abs).1, symCs_le],
        fun h => by
          have hφ0 : (torusThickInvPhi (torusLocalChart4D (F_in4 z))) 0 = Real.cos ((euc4ToEuc2Prod (F_in4 z)).1 1) := by
            rw [hinv_tφ]; simp [rotAngle2D, torusBaseE0]
          have hcos : 1 / 2 ≤ Real.cos ((euc4ToEuc2Prod (F_in4 z)).1 1) := by
            have h1' : |(euc4ToEuc2Prod (F_in4 z)).1 1| ≤ 1 := by dsimp [r_top] at hq1_abs; linarith only [hq1_abs, hR_le]
            have hsq : ((euc4ToEuc2Prod (F_in4 z)).1 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [h1', abs_nonneg ((euc4ToEuc2Prod (F_in4 z)).1 1)]
            linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod (F_in4 z)).1 1)]
          linarith only [h.2.1, hφ0, hcos],
        fun h => by have h0 := h.2.2; rw [hinv_tv] at h0; linarith only [h0, (abs_le.mp hv0_abs).2, symCs_le]⟩
      rintro ⟨q, ⟨hqu, hqv⟩, hEq⟩
      have hq_eq : q = F_in4 z := torusLocalChart4D_injOn
        ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le],
         by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le],
         by linarith only [hqv]⟩
        ⟨by dsimp [r_top] at hq0_abs; linarith only [hq0_abs, hR_le],
         by dsimp [r_top] at hq1_abs; linarith only [hq1_abs, hR_le], by linarith only [hv1]⟩ hEq
      rw [hq_eq] at hqu; linarith only [hqu, hq_lo, hR0]
    have havoid : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → torusLocalChart4D (F_in4 z) ∉ K_base3 := fun hlt => by
      apply hChart_avoid_Kbase3 hv1
      by_cases h32 : ‖(euc4ToEuc2Prod (radAff4D 2 (-1) z)).1‖ < 3 / 2
      · left; rw [hfst]; dsimp [r_top] at *; linarith only [hgn.2.2.2 h32, hR0]
      · right
        refine ⟨r_top • (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrtop_pos]
          dsimp [r_top, r_B]; nlinarith only [hrn, hlt, hR0]
        · rw [hfst, hg2 _ (not_lt.mp h32), smul_smul, mul_inv_cancel₀ hrtop_pos.ne', one_smul]
    exact ⟨hw1, hw2, hq_lo, hq_hi, hv_cs, by linarith only [(abs_le.mp hv0_abs).1, symCs_le], htor, hsym, havoid⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have ha := hAnn_props h1 h2 hv
    have hq0 : |(euc4ToEuc2Prod (F_in4 z)).1 0| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le]
    have hq1 : |(euc4ToEuc2Prod (F_in4 z)).1 1| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le]
    exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩,
      ⟨hq0, hq1, by linarith only [ha.2.2.2.2.1, symCs_le]⟩, S.torus_subset_dom j ha.2.2.2.2.2.2.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    (S.contMDiffOn_torusMap j).comp (contDiff_torusLocalChart4D.comp_contDiffOn (hFin4_cd.mono inter_subset_left)).contMDiffOn
      fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (radAff4D 2 (-1)) z :=
      (hrad_cd.contDiffAt (hUrad_open.mem_nhds hz.1)).differentiableAt (by simp)
    have hrb : (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1 ∈ Metric.ball (0 : Euc2) (5 / 2) := hrad_in_ball z hz.1
    have hlift_bij : Function.Bijective (fderiv ℝ liftTop (radAff4D 2 (-1) z)) := by
      have hcd2 := hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hrb)
      have hfst : HasFDerivAt (fun x : Euc4 => r_top • g_ext (euc4FstCLM x))
          ((r_top • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1).comp euc4FstCLM) (radAff4D 2 (-1) z) := by
        have h := ((hcd2.differentiableAt (by simp)).hasFDerivAt.comp (radAff4D 2 (-1) z) euc4FstCLM.hasFDerivAt).const_smul r_top
        refine h.congr_fderiv ?_; ext v i
        simp only [smul_apply, ContinuousLinearMap.comp_apply]
      have hsnd : HasFDerivAt (fun x : Euc4 => symCs • euc4SndCLM x) (symCs • euc4SndCLM) (radAff4D 2 (-1) z) :=
        euc4SndCLM.hasFDerivAt.const_smul symCs
      have hfd : HasFDerivAt liftTop
          (euc2ProdToEuc4CLM.comp (((r_top • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1).comp euc4FstCLM).prod
            (symCs • euc4SndCLM))) (radAff4D 2 (-1) z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ (hfst.prodMk hsnd)
      rw [hfd.fderiv]
      suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
          (((r_top • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z)).1).comp euc4FstCLM).prod (symCs • euc4SndCLM))) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      intro x y hxy
      have h1 := congrArg euc4ToEuc2Prod hxy
      change euc4ToEuc2Prod (euc2ProdToEuc4 (r_top • (fderiv ℝ g_ext _) (euc4ToEuc2Prod x).1, symCs • (euc4ToEuc2Prod x).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 (r_top • (fderiv ℝ g_ext _) (euc4ToEuc2Prod y).1, symCs • (euc4ToEuc2Prod y).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hf := (hg_bij _ hrb).1 (smul_right_injective Euc2 hrtop_pos.ne' (Prod.mk.inj h1).1)
      have hs := smul_right_injective Euc2 symCs_pos.ne' (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
    have hd2 : DifferentiableAt ℝ liftTop (radAff4D 2 (-1) z) :=
      (hliftTop_cd.contDiffAt ((Metric.isOpen_ball.preimage euc4FstCLM.continuous).mem_nhds hrb)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ torusLocalChart4D (F_in4 z) := (contDiff_torusLocalChart4D.differentiable (by simp)) _
    have hd4 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (torusLocalChart4D (F_in4 z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (torusLocalChart4D (F_in4 z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ liftTop) ∘ radAff4D 2 (-1)) z)
    rw [fderiv_comp z ((hd4.comp (F_in4 z) hd3).comp (radAff4D 2 (-1) z) hd2) hd1,
      fderiv_comp (radAff4D 2 (-1) z) (hd4.comp (F_in4 z) hd3) hd2,
      fderiv_comp (F_in4 z) hd4 hd3]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusLocalChart4D_bijective_fderiv hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp hlift_bij).comp
      (radAff4D_bijective_fderiv (by norm_num) (by linarith only [hz.1.1]) (by linarith only [hz.1.1]))
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have a1 := hAnn_props hz₁.1 hz₁.2.1 hz₁.2.2; have a2 := hAnn_props hz₂.1 hz₂.2.1 hz₂.2.2
    have htor := htor_injW (htor_sub_W a1.2.2.2.2.2.2.1) (htor_sub_W a2.2.2.2.2.2.2.1) hEq
    have hfin_eq : F_in4 z₁ = F_in4 z₂ := torusLocalChart4D_injOn
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₁)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a1; linarith only [h, a1.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₁)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a1; linarith only [h, a1.2.2.2.1, hR_le],
       by linarith only [a1.2.2.2.2.1, symCs_le]⟩
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₂)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a2; linarith only [h, a2.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z₂)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at a2; linarith only [h, a2.2.2.2.1, hR_le],
       by linarith only [a2.2.2.2.2.1, symCs_le]⟩ htor
    have hg_eq : g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z₁)).1 = g_ext (euc4ToEuc2Prod (radAff4D 2 (-1) z₂)).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1) hfin_eq
      simp only [F_in4, liftTop, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact smul_right_injective Euc2 hrtop_pos.ne' h
    have hr1_eq : (euc4ToEuc2Prod (radAff4D 2 (-1) z₁)).1 = (euc4ToEuc2Prod (radAff4D 2 (-1) z₂)).1 :=
      hg_inj (mem_closedBall_zero_iff.mpr a1.2.1) (mem_closedBall_zero_iff.mpr a2.2.1) hg_eq
    have hr2_eq : (euc4ToEuc2Prod (radAff4D 2 (-1) z₁)).2 = (euc4ToEuc2Prod (radAff4D 2 (-1) z₂)).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) hfin_eq
      simp only [F_in4, liftTop, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact smul_right_injective Euc2 symCs_pos.ne' h
    have hrad_eq : radAff4D 2 (-1) z₁ = radAff4D 2 (-1) z₂ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D 2 (-1) z₁), ← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D 2 (-1) z₂)]
      exact congrArg euc2ProdToEuc4 (Prod.ext hr1_eq hr2_eq)
    have h := congrArg (radAff4D (2 : ℝ)⁻¹ (-(-1 : ℝ) / 2)) hrad_eq
    rwa [radAff4D_leftInv (by norm_num) (by linarith only [hz₁.1]) (by linarith only [hz₁.1]),
      radAff4D_leftInv (by norm_num) (by linarith only [hz₂.1]) (by linarith only [hz₂.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_tube.map p := fun p => by
    rw [hb_tube p]; dsimp only [F_out, F_in4, liftTop]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D 2 (-1) (handleToEuc4 p.1) = euc2ProdToEuc4 (p.1.1.1, p.1.2.1) := by
      unfold radAff4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hp1]
      congr 1; apply Prod.ext
      · change ((2 * (1 : ℝ) + -1) * (1 : ℝ)⁻¹) • p.1.1.1 = p.1.1.1
        rw [show (2 * (1 : ℝ) + -1) * (1 : ℝ)⁻¹ = 1 by norm_num, one_smul]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hg1 _ hp1.le, smul_smul,
      show r_top * 16 = R_tube by dsimp [r_top]; ring]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_B.map p := fun p => by
    rw [hb_B p]; dsimp only [F_out, F_in4, liftTop]; congr 1
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hrad : radAff4D 2 (-1) (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) =
        euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
      unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
      congr 1; apply Prod.ext
      · change ((2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = (2 : ℝ) • p.1.1.1
        rw [show (2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2) = 2 by norm_num]
      · rfl
    have hn2 : ‖(2 : ℝ) • p.1.1.1‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hg2 _ (by linarith only [hn2]), smul_smul,
      mul_inv_cancel₀ hrtop_pos.ne', one_smul, smul_smul, show r_top * 2 = r_B by dsimp [r_top, r_B]; ring]
    have hrb_lt64 : ‖r_B • p.1.1.1‖ < 1 / 64 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [r_B]; positivity), hp1, mul_one]
      dsimp [r_B]; linarith only [hR_le]
    rw [torusLocalChart4D_topChartPsi hε hrb_lt64]
    have haff_le12 : ‖(euc4ToEuc2Prod (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1))).1‖ ≤ 1 / 2 := by
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
        have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
        nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
      calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
        _ ≤ 1 / 2 := by linarith only [hcn, hrb_lt64]
    have hthin_eq : thinNormalMap4D symCs (1 / 2) (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
        euc2ProdToEuc4 (pantsBBaseCenter + r_B • p.1.1.1, symCs • p.1.2.1) := by
      rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) haff_le12]
      unfold scaleV4D affDisc4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hthin_eq]
    have hneg_ge : 1 / 6 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
      have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) (0 : Fin 2)
      have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
      have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0 = 1 / 8 + (r_B • p.1.1.1) 0 - 1 / 3 := by
        simp [pantsBBaseCenter, pantsHoleNeg]
      rw [hv0] at h0; linarith only [(abs_le.mp h0).1, (abs_lt.mp hr0_le).2]
    have hpos_ge : 3 / 10 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
      have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) (0 : Fin 2)
      have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
      have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0 = 1 / 8 + (r_B • p.1.1.1) 0 + 1 / 5 := by
        simp [pantsBBaseCenter, pantsHolePos32]
      rw [hv0] at h0; linarith only [(abs_le.mp h0).2, (abs_lt.mp hr0_le).1]
    have hv_le : ‖symCs • p.1.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hp2]
    rw [hFbase_pants _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simpa [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using haff_le12)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hneg_ge) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hpos_ge)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le), euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  -- Open seam zone `W_seam := W_tor ∩ {w | SymTorusInvariant R_tube w ∧ θ₀ < -1/2 ∧ w ∉ K_base3}`!
  let W_seam : Set Euc4 := W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧ w ∉ K_base3}
  have hWseam_open : IsOpen W_seam := by
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_seam = (W_tor ∩ {w | SymTorusInvariant R_tube w}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩ K_base3ᶜ := by
      ext w; simp only [W_seam, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hW, hS, hθ, hK⟩ => ⟨⟨⟨hW, hS⟩, hS.1, hθ⟩, hK⟩,
        fun ⟨⟨⟨hW, hS⟩, _, hθ⟩, hK⟩ => ⟨hW, hS, hθ, hK⟩⟩
    rw [hEq]
    exact ((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter hKbase3_closed.isOpen_compl
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hbB_mem_Kbase3 : ∀ p : attachingRegion,
      F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) ∈ modelPuncturedTorus4D ∧
      F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) ∈ K_base3 := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrb_lt64 : ‖r_B • p.1.1.1‖ < 1 / 64 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [r_B]; positivity), hp1, mul_one]; dsimp [r_B]; linarith only [hR_le]
    have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
      have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
      nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
    have hu_le1 : ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ 1 := by
      calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
        _ ≤ 1 := by linarith only [hcn, hrb_lt64]
    let q : StandardHandle := (⟨pantsBBaseCenter + r_B • p.1.1.1, mem_closedBall_zero_iff.mpr hu_le1⟩, p.1.2)
    have hq_aff : handleToEuc4 q = affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1) := by
      simp [q, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hq_P3 : q ∈ P_pants3 := by
      refine ⟨?_, ?_, ?_⟩
      · have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) (0 : Fin 2)
        have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
        have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0 = 1 / 8 + (r_B • p.1.1.1) 0 - 1 / 3 := by
          simp [pantsBBaseCenter, pantsHoleNeg]
        rw [hv0] at h0; change 1 / 6 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖
        linarith only [(abs_le.mp h0).1, (abs_lt.mp hr0_le).2]
      · have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) (0 : Fin 2)
        have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
        have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0 = 1 / 8 + (r_B • p.1.1.1) 0 + 1 / 5 := by
          simp [pantsBBaseCenter, pantsHolePos32]
        rw [hv0] at h0; change 3 / 10 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖
        linarith only [(abs_le.mp h0).2, (abs_lt.mp hr0_le).1]
      · change r_B ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsBBaseCenter‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [r_B]; positivity), hp1, mul_one]
    have ha := hAnn_props (z := euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]; norm_num)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)
    have hEq_m : S.torusMap j (torusLocalChart4D (F_in4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)))) =
        S.torusMap j (F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1))) :=
      (hAgree_out p).trans (hb_B p)
    have htor_eq : F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
        torusLocalChart4D (F_in4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))) := by
      -- Prove directly via `hAgree_out` inner equality!
      have hthin_eq : thinNormalMap4D symCs (1 / 2) (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
          euc2ProdToEuc4 (pantsBBaseCenter + r_B • p.1.1.1, symCs • p.1.2.1) := by
        rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) (by
          simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
            _ ≤ 1 / 2 := by linarith only [hcn, hrb_lt64])]
        unfold scaleV4D affDisc4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv_le : ‖symCs • p.1.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
      have h1 : F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
          torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε (r_B • p.1.1.1), symCs • p.1.2.1)) := by
        dsimp only [F_thin]; rw [hthin_eq, hFbase_pants _ (by
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
              _ ≤ 1 / 2 := by linarith only [hcn, hrb_lt64])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_P3.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_P3.2.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le),
          euc4ToEuc2Prod_euc2ProdToEuc4, torusLocalChart4D_topChartPsi hε hrb_lt64]; rfl
      rw [h1]
      congr 1; dsimp only [F_in4, liftTop]
      have hrad : radAff4D 2 (-1) (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) = euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
        unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
        congr 1; apply Prod.ext
        · change ((2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = (2 : ℝ) • p.1.1.1
          rw [show (2 * (3 / 2 : ℝ) + -1) * (3 / 2)⁻¹ * (3 / 2) = 2 by norm_num]
        · rfl
      have hn2 : ‖(2 : ℝ) • p.1.1.1‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hg2 _ (by linarith only [hn2]), smul_smul,
        mul_inv_cancel₀ hrtop_pos.ne', one_smul, smul_smul, show r_top * 2 = r_B by dsimp [r_top, r_B]; ring]
    exact ⟨htor_eq ▸ ha.2.2.2.2.2.2.1, ⟨handleToEuc4 q, ⟨q, hq_P3, rfl⟩, by rw [hq_aff]⟩⟩
  -- Open interior of `D_tube` lands inside `(S.torusMap j '' W_seam) ∪ C_B.openInt`!
  have hChart_theta0_lt : ∀ {q : Euc4}, ‖(euc4ToEuc2Prod q).1‖ ≤ 1 / 8 → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      (torusThickInvTheta (torusLocalChart4D q)) 0 < -(1 / 2 : ℝ) := fun {q} hq1 hq2 => by
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hinv_θ : torusThickInvTheta (torusLocalChart4D q) = rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0 := hinv.1
    rw [hinv_θ]
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
    have hα0 : |(euc4ToEuc2Prod q).1 0| ≤ 1 / 8 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hα2 : ((euc4ToEuc2Prod q).1 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hα0, abs_nonneg ((euc4ToEuc2Prod q).1 0)]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod q).1 0), hα2]
  have hDtube_open_Wseam : D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ C_B.symBandOpen := by
    refine hDtube_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hor⟩, rfl⟩
    rcases hor with ⟨hv0, hθ0⟩ | ⟨q, ⟨hq1, hq2⟩, rfl⟩
    · exact ⟨w, ⟨hW, hS, hθ0, fun hwK => hKbase3_no_neg w hwK hS.1 hv0 hθ0⟩, rfl⟩
    · exact ⟨torusLocalChart4D q, ⟨hW, hS, hChart_theta0_lt (by linarith only [hq1, hR_le]) hq2.le,
        hChart_avoid_Kbase3 hq2.le (Or.inl (by dsimp [r_top]; linarith only [hq1, hR0]))⟩, rfl⟩
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2.le hv
    exact ⟨_, ⟨htor_sub_W ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
      hChart_theta0_lt (by dsimp [r_top] at ha; linarith only [ha.2.2.2.1, hR_le])
        (ha.2.2.2.2.1.trans (symCs_le.trans (by norm_num))),
      ha.2.2.2.2.2.2.2.2 h2⟩, rfl⟩
  have hWseam_disj_bB : Disjoint (S.torusMap j '' W_seam) (Set.range b_B.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_B p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbB_mem_Kbase3 p).1) hpb.symm
    exact hw.2.2.2 (hwEq ▸ (hbB_mem_Kbase3 p).2)
  have hVseam_btube : Set.range b_tube.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_props hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    exact ⟨hVamb_tor ⟨_, ha.2.2.2.2.2.2.1, rfl⟩,
      hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2 hv
    rcases hDtube_open hy with ⟨w, ⟨hW, _, hor⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W ha.2.2.2.2.2.2.1) hwEq
      rcases hor with ⟨hv0, _⟩ | ⟨q, ⟨hq1, hq2⟩, hEq⟩
      · have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 0) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [hsq, norm_nonneg torusAntiE0]
        have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_in4 z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hinv := torusThickInv_leftInverse hθ1 hφ1 (ha.2.2.2.2.1.trans (symCs_le.trans (by norm_num)))
        have hinv_v : torusThickInvV (torusLocalChart4D (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).2 := hinv.2.2
        rw [hw_eq, hinv_v] at hv0
        linarith only [hv0, ha.2.2.2.2.2.1]
      · have hq_eq : q = F_in4 z := torusLocalChart4D_injOn
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by linarith only [hq2]⟩
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_in4 z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; dsimp [r_top] at ha; linarith only [h, ha.2.2.2.1, hR_le],
           by linarith only [ha.2.2.2.2.1, symCs_le]⟩ (hEq.trans hw_eq)
        rw [hq_eq] at hq1; linarith only [hq1, ha.2.2.1]
    · exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, ha.2.2.2.2.2.2.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have ha := hAnn_props h1 h2 hv
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, ha.2.2.2.2.2.2.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_tube.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_B.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDtube_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_bB hyW ⟨p, hpb⟩
    · rw [hb_B p] at hpb
      exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbB_mem_Kbase3 p).1, rfl⟩))
  obtain ⟨D, hD_rng, hD_open, hD_col, hD_ann, hD_in_eq, hD_core⟩ :=
    attachSmoothAnnulus4D_exact D_tube (r_in := 4 / 27) (by norm_num) (by norm_num) hDtube_collar
      hUout_open hOut_sub hFout_cd hFout_bij
      hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
      (hWseam_disj_bB.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_btube
      (hVamb_K.mono_left inter_subset_left) (hWseam_disj_bB.mono_left inter_subset_right)
      Z_ext hZext_cl hZext_btube
  have h881 : (2 / 3 : ℝ) * (4 / 27 : ℝ) = 8 / 81 := by norm_num
  rw [h881] at hD_col hD_ann
  refine ⟨D, ?_, ?_, ?_, hD_col, ?_, hD_in_eq, hD_core⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨_, ⟨w, hw, rfl⟩⟩, _⟩)
    · exact hDtube_rng_inv hyIn
    · have ha := hAnn_props h1 h2 hv
      exact Or.inl ⟨_, ⟨htor_sub_W ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, _⟩)
    · exact hDtube_rng_M hyIn
    · have ha := hAnn_props h1 h2 hv
      exact Or.inl (Or.inl ⟨_, ha.2.2.2.2.2.2.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨⟨_, hyW⟩, _⟩)
    · exact hDtube_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW
  · refine hD_ann.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨⟨hV, _⟩, hnz⟩)
    · exact Or.inl (Or.inl hyIn)
    · have ha := hAnn_props h1 h2 hv
      have hq1_le : ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 1 / 4 := by
        have h34 : 34 * r_top ≤ 1 / 4 := by dsimp [r_top]; linarith only [hR_le]
        exact ha.2.2.2.1.trans h34
      have hq2_le : ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ 1 :=
        ha.2.2.2.2.1.trans (symCs_le.trans (by norm_num))
      have hφ_gt : (7 / 8 : ℝ) < (torusThickInvPhi (torusLocalChart4D (F_in4 z))) 0 :=
        extSym_torusLocalChart4D_phi0_gt hq1_le hq2_le
      exact Or.inl (Or.inr ⟨torusLocalChart4D (F_in4 z), ⟨ha.2.2.2.2.2.2.1, hφ_gt⟩, rfl⟩)
    · exact Or.inr ⟨hV, hnz⟩

end RoofCapBExact

/-! ## Part 5 — Composed 5-Step Exact B-Side Cap (`torusRoofCapB4D_full_exact`) -/

section ComposedBExact

set_option maxHeartbeats 1200000 in
/-- **Complete 5-step exact B-side cap (`torusRoofCapB4D_full_exact`)**:
Chains `archCapCore4D_exact → archCapEllip4D_exact → archCapBotCollar4D_exact →
archCapVertTube4D_exact → torusRoofCapB4D_exact`, yielding global non-core injectivity and
`Z_ext`-avoidance outside the two scaled inner disks `B(symBHoleCenter ε k, symBHoleRadius k / 2)`,
plus exact opposite-orientation local `discCoreMap4D` germs (`mobiusNeg` at `w₀ = -1/2` for `k = 0`,
`mobiusPos` at `w₀ = +1/2` for `k = 1`). -/
theorem torusRoofCapB4D_full_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB_collar : ∀ p q : StandardHandle, 1 / 3 ≤ ‖(p.1 : Euc2)‖ →
      C_B.disc.framing p = C_B.disc.framing q → p = q)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (F_base : Euc4 → Euc4)
    (hFbase_cont : ContinuousOn F_base (handleToEuc4 '' {p : StandardHandle |
      (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧ (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖}))
    (hFbase_pants : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 →
      (1 / 6 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ →
      (3 / 10 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_base z = torusPolar4D (euc2ProdToEuc4
        (-(mobiusPants2D (conjEps2D ε (euc4ToEuc2Prod z).1)), (euc4ToEuc2Prod z).2)))
    {r_top_max R_tube δ_sep : ℝ} (hrtop_max_pos : 0 < r_top_max) (hrtop_max_le : r_top_max ≤ 1 / 256)
    (hpsi_b : ∀ w : Euc2, ‖w‖ ≤ 3 * r_top_max →
      15 * ‖w‖ ≤ ‖topChartPsi ε w‖ ∧ ‖topChartPsi ε w‖ ≤ 17 * ‖w‖)
    (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (hR_top : R_tube / 16 ≤ r_top_max) (hR_sep : 3 * R_tube ≤ δ_sep)
    (hδ_far : ∀ (q : Euc4), ‖(euc4ToEuc2Prod q).1‖ ≤ δ_sep → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
      ∀ p : StandardHandle, (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ →
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ →
        3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖ →
        torusLocalChart4D q ≠ F_base (thinNormalMap4D symCs (1 / 2) (handleToEuc4 p)))
    (hKbase3_no_neg : ∀ w ∈ (fun z => F_base (thinNormalMap4D symCs (1 / 2) z)) '' (handleToEuc4 ''
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        R_tube / 8 ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}),
      w ∈ torusThickOpenDom → (torusThickInvV w) 0 < -(1 / 6 : ℝ) → ¬((torusThickInvTheta w) 0 < -(1 / 2 : ℝ)))
    {g_bot : Euc2 → Euc2}
    (hgbot1 : ∀ u : Euc2, ‖u‖ ≤ 1 → g_bot u = R_tube⁻¹ • botRoofMap2D (R_tube • u))
    (hgbot2 : ∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_bot u = botRoofLinCLM u)
    (hgbot_cd : ContDiffOn ℝ ∞ g_bot (Metric.ball (0 : Euc2) 2))
    (hgbot_bij : ∀ u ∈ Metric.ball (0 : Euc2) 2, Function.Bijective (fderiv ℝ g_bot u))
    (hgbot_inj : Set.InjOn g_bot (Metric.closedBall (0 : Euc2) 2))
    (hgbot_mv : ∀ u : Euc2, ‖u‖ ≤ 2 → ‖botRoofLinInvCLM (g_bot u) - u‖ ≤ (1 / 8 : ℝ) * ‖u‖)
    {g_ext : Euc2 → Euc2}
    (hgext1 : ∀ u : Euc2, ‖u‖ ≤ 1 → g_ext u = (16 : ℝ) • orthEps2D ε u)
    (hgext2 : ∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_ext u = (R_tube / 16)⁻¹ • topChartPsi ε ((R_tube / 16) • u))
    (hgext_cd : ContDiffOn ℝ ∞ g_ext (Metric.ball (0 : Euc2) (5 / 2)))
    (hgext_bij : ∀ u ∈ Metric.ball (0 : Euc2) (5 / 2), Function.Bijective (fderiv ℝ g_ext u))
    (hgext_inj : Set.InjOn g_ext (Metric.closedBall (0 : Euc2) 2))
    (hgext_norms : ∀ u : Euc2, 1 ≤ ‖u‖ → ‖u‖ ≤ 2 →
      16 ≤ ‖g_ext u‖ ∧ (1 < ‖u‖ → 16 < ‖g_ext u‖) ∧
      ‖(R_tube / 16) • g_ext u‖ ≤ 34 * (R_tube / 16) ∧
      (‖u‖ < 3 / 2 → ‖(R_tube / 16) • g_ext u‖ ≤ 26 * (R_tube / 16)))
    (b_arch b_ellip b_bot b_tube b_B : FramedDiskBoundary M K)
    (hb_arch : ∀ p : attachingRegion,
      b_arch.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))))
    (hb_ellip : ∀ p : attachingRegion,
      b_ellip.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))))
    (hb_bot : ∀ p : attachingRegion,
      b_bot.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1]))))
    (hb_tube : ∀ p : attachingRegion,
      b_tube.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))))
    (hb_B : ∀ p : attachingRegion,
      b_B.map p = S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2)
        (affDisc4D pantsBBaseCenter (R_tube / 8) (handleToEuc4 p.1)))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_basisB : Set.range (S.toThickened.basisB j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_CBcol : Disjoint (C_B.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) Z_ext)
    (hZext_torB : Disjoint
      (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 |
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∨ (7 / 8 : ℝ) < (torusThickInvPhi w) 0})) Z_ext) :
    let P_pants3 : Set StandardHandle :=
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        R_tube / 8 ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}
    ∃ D : SmoothCap4D b_B,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_B.symBand ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          w ∉ (fun z => F_base (thinNormalMap4D symCs (1 / 2) z)) '' (handleToEuc4 '' P_pants3)})) ∪ C_B.symBandOpen ∧
      (∀ p q : StandardHandle,
        (∀ k : Fin 2, (1 / 2 : ℝ) * symBHoleRadius k ≤ ‖(p.1 : Euc2) - symBHoleCenter ε k‖) →
        D.disc.framing p = D.disc.framing q → p = q) ∧
      (∀ p : StandardHandle, 8 / 81 ≤ ‖(p.1 : Euc2)‖ →
        ∀ k : Fin 2, (1 / 2 : ℝ) * symBHoleRadius k ≤ ‖(p.1 : Euc2) - symBHoleCenter ε k‖) ∧
      (∀ p : StandardHandle,
        (∀ k : Fin 2, (1 / 2 : ℝ) * symBHoleRadius k ≤ ‖(p.1 : Euc2) - symBHoleCenter ε k‖) →
        D.disc.framing p ∉ Z_ext) ∧
      (∀ (k : Fin 2) (p : StandardHandle),
        ‖(p.1 : Euc2) - symBHoleCenter ε k‖ < (1 / 2 : ℝ) * symBHoleRadius k →
        D.disc.framing p ∈ C_B.symBand) ∧
      (∀ (k : Fin 2) (u : Euc2),
        ‖u - symBHoleCenter ε k‖ < (1 / 2 : ℝ) * symBHoleRadius k →
        discCoreMap4D D.disc =ᶠ[𝓝 u] fun x =>
          let y := (archHoleRadius k)⁻¹ • ((81 / 16 : ℝ) • orthEps2D ε x - archHoleCenter k)
          if k = 0 then
            C_B.disc.extMap (euc2ProdToEuc4
              (-(mobiusNeg2D (flipV0_2D (radZoom2D 42 y))), WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]))
          else
            C_B.disc.extMap (euc2ProdToEuc4
              (-(mobiusPos2D (flipV0_2D (radZoom2D 42 y))), WithLp.toLp 2 ![(1 / 2 : ℝ), 0]))) := by
  classical
  intro P_pants3
  have hZext_neg : Disjoint
      (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (torusThickInvV w) 0 < -(1 / 6 : ℝ)})) Z_ext :=
    hZext_torB.mono_left (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.1, Or.inl hw.2⟩, rfl⟩)
  have hZext_phi : Disjoint
      (S.torusMap j '' (modelPuncturedTorus4D ∩ {w : Euc4 | (7 / 8 : ℝ) < (torusThickInvPhi w) 0})) Z_ext :=
    hZext_torB.mono_left (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.1, Or.inr hw.2⟩, rfl⟩)
  have hZ_barch : Disjoint (Set.range b_arch.map) Z_ext := by
    refine hZext_neg.mono_left ?_
    rintro _ ⟨p, rfl⟩; rw [hb_arch p]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hlo : 1 / 2 ≤ ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-(1 / 32 : ℝ) • p.1.1.1)
      have hsub : torusBaseE0 - (-(1 / 32 : ℝ) • p.1.1.1) = torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1 := by
        rw [neg_smul, sub_neg_eq_add]
      rw [hsub, norm_torusBaseE0, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num), hp1, mul_one] at htri
      linarith only [htri]
    have hhi : ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ 3 / 2 := by
      calc ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ ‖torusBaseE0‖ + ‖(1 / 32 : ℝ) • p.1.1.1‖ := norm_add_le _ _
        _ = 1 + 1 / 32 := by rw [norm_torusBaseE0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
        _ ≤ 3 / 2 := by norm_num
    have htb := archMap4D_sym_bounds (z := euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))
      (by rwa [euc4ToEuc2Prod_euc2ProdToEuc4]) (by rwa [euc4ToEuc2Prod_euc2ProdToEuc4])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)
    have hv_lt : (torusThickInvV (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1)))) 0 < -(1 / 6 : ℝ) := by
      linarith only [htb.2.2.2.1]
    exact ⟨_, ⟨htb.1, hv_lt⟩, rfl⟩
  have hZ_bellip : Disjoint (Set.range b_ellip.map) Z_ext := by
    refine hZext_neg.mono_left ?_
    rintro _ ⟨p, rfl⟩; rw [hb_ellip p]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hbn : ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 1 / 64 := by
      calc ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖
          ≤ 8 * ‖(2 * R_tube) • p.1.1.1‖ := norm_botRoofLinCLM_le _
        _ = 16 * R_tube := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp1]; ring
        _ ≤ 1 / 64 := by linarith only [hR_le]
    have hlo : 1 / 2 ≤ ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-botRoofLinCLM ((2 * R_tube) • p.1.1.1))
      rw [sub_neg_eq_add, norm_torusBaseE0, norm_neg] at htri; linarith only [htri, hbn]
    have hhi : ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 3 / 2 := by
      calc ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖
          ≤ ‖torusBaseE0‖ + ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 64 := by rw [norm_torusBaseE0]; linarith only [hbn]
        _ ≤ 3 / 2 := by norm_num
    have htb := archMap4D_sym_bounds (z := euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))
      (by rwa [euc4ToEuc2Prod_euc2ProdToEuc4]) (by rwa [euc4ToEuc2Prod_euc2ProdToEuc4])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)
    have hv_lt : (torusThickInvV (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1)))) 0 < -(1 / 6 : ℝ) := by
      linarith only [htb.2.2.2.1]
    exact ⟨_, ⟨htb.1, hv_lt⟩, rfl⟩
  have hZ_bbot : Disjoint (Set.range b_bot.map) Z_ext := by
    refine hZext_phi.mono_left ?_
    rintro _ ⟨p, rfl⟩; rw [hb_bot p]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hq1 : ‖R_tube • p.1.1.1‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hp1, mul_one]; linarith only [hR_le]
    have hq2 : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2)‖ ≤ 1 := by
      have hsp : (WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2) =
          WithLp.toLp 2 ![-(1 / 2), 0] + symCs • flipV0_2D p.1.2.1 := by
        ext i; fin_cases i <;> simp [flipV0_2D]; ring
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2) + symCs • flipV0_2D p.1.2.1‖
          ≤ ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ + ‖symCs • flipV0_2D p.1.2.1‖ := norm_add_le _ _
        _ = 1 / 2 + symCs * ‖p.1.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ = 1 / 2 := by
              have hsq : ‖(WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
                rw [euc2_norm_sq_expand]; simp
              nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-(1 / 2), 0] : Euc2)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos, norm_flipV0_2D]
        _ ≤ 1 := by nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
    have hq0 : |(R_tube • p.1.1.1) 0| ≤ 1 / 4 := by
      have h := PiLp.norm_apply_le (R_tube • p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    let q0 : Euc4 := euc2ProdToEuc4 (R_tube • p.1.1.1,
      WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1])
    have hmem : torusLocalChart4D q0 ∈ modelPuncturedTorus4D :=
      torusLocalChart4D_mem_torus
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq0])
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq2)
    have hφ : (7 / 8 : ℝ) < (torusThickInvPhi (torusLocalChart4D q0)) 0 :=
      extSym_torusLocalChart4D_phi0_gt
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1)
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq2)
    exact ⟨torusLocalChart4D q0, ⟨hmem, hφ⟩, rfl⟩
  have hZ_btube : Disjoint (Set.range b_tube.map) Z_ext := by
    refine hZext_phi.mono_left ?_
    rintro _ ⟨p, rfl⟩; rw [hb_tube p]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hq1 : ‖R_tube • orthEps2D ε p.1.1.1‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, hp1, mul_one]; linarith only [hR_le]
    have hq2 : ‖symCs • p.1.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
      nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
    have hq0 : |(R_tube • orthEps2D ε p.1.1.1) 0| ≤ 1 / 4 := by
      have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    let q0 : Euc4 := euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1)
    have hmem : torusLocalChart4D q0 ∈ modelPuncturedTorus4D :=
      torusLocalChart4D_mem_torus
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq0])
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq2)
    have hφ : (7 / 8 : ℝ) < (torusThickInvPhi (torusLocalChart4D q0)) 0 :=
      extSym_torusLocalChart4D_phi0_gt
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1)
        (by dsimp only [q0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq2)
    exact ⟨torusLocalChart4D q0, ⟨hmem, hφ⟩, rfl⟩
  -- 5-step exact chain!
  obtain ⟨D_arch, hDa_inv, hDa_M, hDa_open, hDa_inj, hDa_noZ, hDa_half, hDa_core, hDa_inCB⟩ :=
    archCapCore4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj hCB_collar
      hR0 hR_le b_arch hb_arch V_amb hVamb_open hVamb_basisB hVamb_K Z_ext hZext_cl hZext_CBcol hZext_neg
  obtain ⟨D_ellip, hDe_inv, hDe_M, hDe_open, hDe_col, hDe_ann, hDe_in, hDe_core⟩ :=
    archCapEllip4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj
      hR0 hR_le b_arch b_ellip hb_arch hb_ellip V_amb hVamb_open hVamb_tor hVamb_K
      D_arch hDa_inv hDa_M hDa_open (fun p q hp => hDa_inj p q (hDa_half p hp)) Z_ext hZext_cl hZ_barch
  obtain ⟨D_bot, hDb_inv, hDb_M, hDb_open, hDb_col, hDb_ann, hDb_in, hDb_core⟩ :=
    archCapBotCollar4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj
      hR0 hR_le hgbot1 hgbot2 hgbot_cd hgbot_bij hgbot_inj hgbot_mv
      b_ellip b_bot hb_ellip hb_bot V_amb hVamb_open hVamb_tor hVamb_K
      D_ellip hDe_inv hDe_M hDe_open hDe_col Z_ext hZext_cl hZ_bellip
  have hDb_open' : D_bot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∧
          w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1})})) ∪ C_B.symBandOpen :=
    hDb_open.trans fun _ hx => by
      rcases hx with ⟨w, ⟨hW, hS, hv, hθ, hnot⟩, rfl⟩ | hCB
      · exact Or.inl ⟨w, ⟨hW, hS, ⟨hv, hθ⟩, hnot⟩, rfl⟩
      · exact Or.inr hCB
  obtain ⟨D_tube, hDt_inv, hDt_M, hDt_open, hDt_col, hDt_ann, hDt_in, hDt_core⟩ :=
    archCapVertTube4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj
      hε hR0 hR_le b_bot b_tube hb_bot hb_tube V_amb hVamb_open hVamb_tor hVamb_K
      D_bot hDb_inv hDb_M hDb_open' hDb_col Z_ext hZext_cl hZ_bbot
  obtain ⟨D, hD_inv, hD_M, hD_open, hD_col, hD_ann, hD_in, hD_core⟩ :=
    torusRoofCapB4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj
      hε F_base hFbase_cont hFbase_pants hrtop_max_pos hrtop_max_le hpsi_b
      hR0 hR_le hR_top hR_sep hδ_far hKbase3_no_neg
      hgext1 hgext2 hgext_cd hgext_bij hgext_inj hgext_norms
      b_tube b_B hb_tube hb_B V_amb hVamb_open hVamb_tor hVamb_K
      D_tube hDt_inv hDt_M hDt_open hDt_col Z_ext hZext_cl hZ_btube
  -- Exact composed inner formula for `‖p.1‖ ≤ 8/81`!
  have hD_inner : ∀ (p : StandardHandle) (hp : ‖(p.1 : Euc2)‖ ≤ 8 / 81),
      D.disc.framing p = D_arch.disc.framing
        (⟨(81 / 16 : ℝ) • orthEps2D ε p.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2D hε]
          linarith only [hp])⟩, p.2) := by
    intro p hp
    have hp1_le : ‖(3 / 2 : ℝ) • p.1.1‖ ≤ 4 / 27 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith only [hp]
    let p1 : StandardHandle := (⟨(3 / 2 : ℝ) • p.1.1, mem_closedBall_zero_iff.mpr (by linarith only [hp1_le])⟩, p.2)
    have hstep1 : D.disc.framing p = D_tube.disc.framing p1 := by
      rw [hD_in p (by linarith only [hp])]; exact D_tube.disc.extMap_eq p1
    have hp2_le : ‖orthEps2D ε ((3 / 2 : ℝ) • p1.1.1)‖ ≤ 2 / 9 := by
      rw [norm_orthEps2D hε, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      change (3 / 2 : ℝ) * ‖(3 / 2 : ℝ) • p.1.1‖ ≤ 2 / 9; linarith only [hp1_le]
    let p2 : StandardHandle := (⟨orthEps2D ε ((3 / 2 : ℝ) • p1.1.1), mem_closedBall_zero_iff.mpr (by linarith only [hp2_le])⟩, p.2)
    have hstep2 : D_tube.disc.framing p1 = D_bot.disc.framing p2 :=
      hDt_in p1 (by change ‖(3 / 2 : ℝ) • p.1.1‖ ≤ 1 / 2; linarith only [hp1_le])
    have hp3_le : ‖(3 / 2 : ℝ) • p2.1.1‖ ≤ 1 / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      change (3 / 2 : ℝ) * ‖orthEps2D ε ((3 / 2 : ℝ) • p1.1.1)‖ ≤ 1 / 3; linarith only [hp2_le]
    let p3 : StandardHandle := (⟨(3 / 2 : ℝ) • p2.1.1, mem_closedBall_zero_iff.mpr (by linarith only [hp3_le])⟩, p.2)
    have hstep3 : D_bot.disc.framing p2 = D_ellip.disc.framing p3 := by
      rw [hDb_in p2 (by change ‖orthEps2D ε ((3 / 2 : ℝ) • p1.1.1)‖ ≤ 1 / 2; linarith only [hp2_le])]
      exact D_ellip.disc.extMap_eq p3
    have hp4_eq : (3 / 2 : ℝ) • p3.1.1 = (81 / 16 : ℝ) • orthEps2D ε p.1.1 := by
      change (3 / 2 : ℝ) • ((3 / 2 : ℝ) • orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • p.1.1))) = _
      have hm : orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • p.1.1)) =
          (9 / 4 : ℝ) • orthEps2D ε p.1.1 := by
        rw [smul_smul, show (3 / 2 : ℝ) * (3 / 2) = 9 / 4 by norm_num]
        exact (orthEps2DCLM ε).map_smul (9 / 4 : ℝ) p.1.1
      rw [hm, smul_smul, smul_smul]; norm_num
    let p4 : StandardHandle := (⟨(81 / 16 : ℝ) • orthEps2D ε p.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2D hε]
      linarith only [hp])⟩, p.2)
    have hstep4 : D_ellip.disc.framing p3 = D_arch.disc.framing p4 := by
      rw [hDe_in p3 (by change ‖(3 / 2 : ℝ) • p2.1.1‖ ≤ 1 / 2; linarith only [hp3_le])]
      have : euc2ProdToEuc4 ((3 / 2 : ℝ) • p3.1.1, p3.2.1) = handleToEuc4 p4 := by
        simp [p4, p3, handleToEuc4, hp4_eq]
      rw [this, D_arch.disc.extMap_eq p4]
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  -- Collar `8/81 ≤ ‖p.1‖` avoids both scaled holes!
  have hD_881 : ∀ p : StandardHandle, 8 / 81 ≤ ‖(p.1 : Euc2)‖ →
      ∀ k : Fin 2, (1 / 2 : ℝ) * symBHoleRadius k ≤ ‖(p.1 : Euc2) - symBHoleCenter ε k‖ := by
    intro p hp k
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 16 / 81
    · let q : StandardHandle := (⟨(81 / 16 : ℝ) • orthEps2D ε p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2D hε]; linarith only [hle])⟩, p.2)
      have hq_ge : 1 / 2 ≤ ‖(q.1 : Euc2)‖ := by
        change 1 / 2 ≤ ‖(81 / 16 : ℝ) • orthEps2D ε p.1.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2D hε]; linarith only [hp]
      have hd := hDa_half q hq_ge k
      change (1 / 2 : ℝ) * archHoleRadius k ≤ ‖(81 / 16 : ℝ) • orthEps2D ε p.1.1 - archHoleCenter k‖ at hd
      rw [extSym_scale_orth_dist hε k p.1.1] at hd
      unfold symBHoleRadius; linarith only [hd]
    · push Not at hle
      have hc_le : ‖symBHoleCenter ε k‖ + (1 / 2 : ℝ) * symBHoleRadius k ≤ 8 / 81 := by
        have hcn : ‖archHoleCenter k‖ ≤ 1 / 4 := by
          unfold archHoleCenter
          match k with
          | 0 =>
            change ‖-(1 / 8 : ℝ) • pantsHoleNeg‖ ≤ 1 / 4
            rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
            have hpn : ‖pantsHoleNeg‖ ≤ 1 := by
              have hsq : ‖pantsHoleNeg‖ ^ 2 ≤ 1 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]; norm_num
              nlinarith only [hsq, norm_nonneg pantsHoleNeg]
            linarith only [hpn]
          | 1 =>
            change ‖-(1 / 8 : ℝ) • pantsHolePos32‖ ≤ 1 / 4
            rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
            have hpp : ‖pantsHolePos32‖ ≤ 1 := by
              have hsq : ‖pantsHolePos32‖ ^ 2 ≤ 1 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]; norm_num
              nlinarith only [hsq, norm_nonneg pantsHolePos32]
            linarith only [hpp]
        have hrn : archHoleRadius k ≤ 1 / 16 := by
          unfold archHoleRadius; match k with | 0 => norm_num | 1 => norm_num
        unfold symBHoleCenter symBHoleRadius
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2DInv hε]
        linarith only [hcn, hrn]
      have htri := norm_sub_norm_le (p.1 : Euc2) (symBHoleCenter ε k)
      linarith only [htri, hle, hc_le]
  -- Outer collar `8/81 ≤ ‖p.1‖` avoids `Z_ext`!
  have hD_col_noZ : ∀ p : StandardHandle, 8 / 81 ≤ ‖(p.1 : Euc2)‖ → D.disc.framing p ∉ Z_ext := by
    intro p hp hz
    rcases hD_ann ⟨p, hp, rfl⟩ with (⟨pt, hpt, hptEq⟩ | hphi) | ⟨_, hnz⟩
    · rw [← hptEq] at hz
      rcases hDt_ann ⟨pt, hpt.1, rfl⟩ with (⟨pb, hpb, hpbEq⟩ | hphi) | ⟨_, hnz⟩
      · rw [← hpbEq] at hz
        rcases hDb_ann ⟨pb, hpb.1, rfl⟩ with (⟨pe, hpe, hpeEq⟩ | hneg) | ⟨_, hnz⟩
        · rw [← hpeEq] at hz
          rcases hDe_ann ⟨pe, hpe.1, rfl⟩ with (⟨pa, hpa, hpaEq⟩ | hneg) | ⟨_, hnz⟩
          · rw [← hpaEq] at hz; exact hDa_noZ pa (hDa_half pa hpa.1) hz
          · exact Set.disjoint_left.mp hZext_neg hneg hz
          · exact hnz hz
        · exact Set.disjoint_left.mp hZext_neg hneg hz
        · exact hnz hz
      · exact Set.disjoint_left.mp hZext_phi hphi hz
      · exact hnz hz
    · exact Set.disjoint_left.mp hZext_phi hphi hz
    · exact hnz hz
  refine ⟨D, hD_inv, hD_M, hD_open, ?_, hD_881, ?_, ?_, ?_⟩
  · intro p q hp hEq
    by_cases hp8 : 8 / 81 ≤ ‖(p.1 : Euc2)‖
    · exact hD_col p q hp8 hEq
    · push Not at hp8
      have hq8 : ‖(q.1 : Euc2)‖ < 8 / 81 := by
        by_contra hge; push Not at hge
        have := hD_col q p hge hEq.symm
        rw [this] at hge; linarith only [hp8, hge]
      let p4 : StandardHandle := (⟨(81 / 16 : ℝ) • orthEps2D ε p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2D hε]
        linarith only [hp8])⟩, p.2)
      let q4 : StandardHandle := (⟨(81 / 16 : ℝ) • orthEps2D ε q.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2D hε]
        linarith only [hq8])⟩, q.2)
      have hEq4 : D_arch.disc.framing p4 = D_arch.disc.framing q4 := by
        rw [← hD_inner p hp8.le, ← hD_inner q hq8.le, hEq]
      have hp4_out : ∀ k : Fin 2, (1 / 2 : ℝ) * archHoleRadius k ≤
          ‖(p4.1 : Euc2) - archHoleCenter k‖ := fun k => by
        change (1 / 2 : ℝ) * archHoleRadius k ≤ ‖(81 / 16 : ℝ) • orthEps2D ε p.1.1 - archHoleCenter k‖
        rw [extSym_scale_orth_dist hε k p.1.1]
        have := hp k; unfold symBHoleRadius at this; linarith only [this]
      have h1 : p4 = q4 := hDa_inj p4 q4 hp4_out hEq4
      have hu1 : (81 / 16 : ℝ) • orthEps2D ε p.1.1 = (81 / 16 : ℝ) • orthEps2D ε q.1.1 :=
        congrArg Subtype.val (Prod.mk.inj h1).1
      have hu2 : orthEps2D ε p.1.1 = orthEps2D ε q.1.1 :=
        smul_right_injective Euc2 (by norm_num : (81 / 16 : ℝ) ≠ 0) hu1
      have hu : p.1 = q.1 := Subtype.ext (by
        rw [← orthEps2D_leftInv hε p.1.1, ← orthEps2D_leftInv hε q.1.1, hu2])
      exact Prod.ext hu (Prod.mk.inj h1).2
  · intro p hp
    by_cases hp8 : 8 / 81 ≤ ‖(p.1 : Euc2)‖
    · exact hD_col_noZ p hp8
    · push Not at hp8
      rw [hD_inner p hp8.le]
      refine hDa_noZ _ fun k => ?_
      change (1 / 2 : ℝ) * archHoleRadius k ≤ ‖(81 / 16 : ℝ) • orthEps2D ε p.1.1 - archHoleCenter k‖
      rw [extSym_scale_orth_dist hε k p.1.1]
      have := hp k; unfold symBHoleRadius at this; linarith only [this]
  · intro k p hp
    have hp8 : ‖(p.1 : Euc2)‖ < 8 / 81 := by
      by_contra hge; push Not at hge
      linarith only [hp, hD_881 p hge k]
    rw [hD_inner p hp8.le]
    refine hDa_inCB k _ ?_
    change ‖(81 / 16 : ℝ) • orthEps2D ε p.1.1 - archHoleCenter k‖ < (1 / 2 : ℝ) * archHoleRadius k
    rw [extSym_scale_orth_dist hε k p.1.1]
    unfold symBHoleRadius at hp; linarith only [hp]
  · intro k u hu
    have hu8 : ‖u‖ < 8 / 81 := by
      by_contra hge; push Not at hge
      by_cases hle1 : ‖u‖ ≤ 1
      · let pu : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hle1⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)
        linarith only [hu, hD_881 pu hge k]
      · push Not at hle1
        have hcn : ‖archHoleCenter k‖ ≤ 1 / 4 := by
          unfold archHoleCenter
          match k with
          | 0 =>
            change ‖-(1 / 8 : ℝ) • pantsHoleNeg‖ ≤ 1 / 4
            rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
            have hsq : ‖pantsHoleNeg‖ ^ 2 ≤ 1 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]; norm_num
            nlinarith only [hsq, norm_nonneg pantsHoleNeg]
          | 1 =>
            change ‖-(1 / 8 : ℝ) • pantsHolePos32‖ ≤ 1 / 4
            rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
            have hsq : ‖pantsHolePos32‖ ^ 2 ≤ 1 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]; norm_num
            nlinarith only [hsq, norm_nonneg pantsHolePos32]
        have hrn : archHoleRadius k ≤ 1 / 16 := by unfold archHoleRadius; match k with | 0 => norm_num | 1 => norm_num
        have htri := norm_sub_norm_le u (symBHoleCenter ε k)
        unfold symBHoleCenter at hu htri
        unfold symBHoleRadius at hu
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_orthEps2DInv hε] at htri
        linarith only [hu, htri, hle1, hcn, hrn]
    have hu1 : ‖(3 / 2 : ℝ) • u‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith only [hu8]
    have hu2 : ‖orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • u))‖ < 2 / 9 := by
      rw [norm_orthEps2D hε, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith only [hu8]
    have hu3 : ‖(3 / 2 : ℝ) • orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • u))‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith only [hu2]
    have hu4_eq : ∀ x : Euc2,
        (3 / 2 : ℝ) • ((3 / 2 : ℝ) • orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • x))) =
          (81 / 16 : ℝ) • orthEps2D ε x := fun x => by
      have hm : orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • x)) = (9 / 4 : ℝ) • orthEps2D ε x := by
        rw [smul_smul, show (3 / 2 : ℝ) * (3 / 2) = 9 / 4 by norm_num]
        exact (orthEps2DCLM ε).map_smul (9 / 4 : ℝ) x
      rw [hm, smul_smul, smul_smul]; norm_num
    have hu4 : ‖(81 / 16 : ℝ) • orthEps2D ε u - archHoleCenter k‖ < (1 / 2 : ℝ) * archHoleRadius k := by
      rw [extSym_scale_orth_dist hε k u]; unfold symBHoleRadius at hu; linarith only [hu]
    have hc1 : Continuous (fun x : Euc2 => (3 / 2 : ℝ) • x) := continuous_id.const_smul (3 / 2 : ℝ)
    have hc2 : Continuous (fun x : Euc2 => orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • x))) :=
      (orthEps2DCLM ε).continuous.comp (hc1.comp hc1)
    have hc3 : Continuous (fun x : Euc2 => (3 / 2 : ℝ) • orthEps2D ε ((3 / 2 : ℝ) • ((3 / 2 : ℝ) • x))) :=
      hc1.comp hc2
    have hc4 : Continuous (fun x : Euc2 => (81 / 16 : ℝ) • orthEps2D ε x) :=
      (orthEps2DCLM ε).continuous.const_smul (81 / 16 : ℝ)
    filter_upwards [
      hD_core u (by linarith only [hu8]),
      hc1.continuousAt.tendsto.eventually (hDt_core _ hu1),
      hc2.continuousAt.tendsto.eventually (hDb_core _ (by linarith only [hu2])),
      hc3.continuousAt.tendsto.eventually (hDe_core _ hu3),
      hc4.continuousAt.tendsto.eventually (hDa_core k _ hu4)] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx2, hx3, hx4, hu4_eq x, hx5]
    dsimp only; split_ifs <;> rfl

end ComposedBExact

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.archCapEllip4D_exact
#print axioms Poincare4DModern.Core.archCapBotCollar4D_exact
#print axioms Poincare4DModern.Core.archCapVertTube4D_exact
#print axioms Poincare4DModern.Core.torusRoofCapB4D_exact
#print axioms Poincare4DModern.Core.torusRoofCapB4D_full_exact
