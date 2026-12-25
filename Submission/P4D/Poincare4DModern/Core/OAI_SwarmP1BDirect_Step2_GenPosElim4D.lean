import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownStage14D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_InitialCaps4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4C-1a: Collar-Preserving Triple/Bad-DP Elimination & Smooth Cap Lift (`OAI_SwarmP1BDirect_Step2_GenPosElim4D`)

Provides two clean reusable primitives for Step 4 (`GenPosAndClear4D`):
1. `p1bStep2_disc_eliminate_bad_self_dp_rel_collar`: collar-preserving version of
   `disc_eliminate_bad_self_dp` (using `normalShearDisc`), eliminating all self-triple points
   `D ∩ D ∩ D` and all self-double points landing on finite target framed discs `E j`, while
   preserving `extMap` **identically** on `{d₁ < ‖u‖}` (`d₁ < 1`) — preserving both the two-sided
   collar match on `{d₁ < ‖u‖ < R₀}`, `hCol_reg`, and `=ᶠ[𝓝ˢ attachingCircle]`!
2. `p1bStep2_smoothCap_of_rel_core_matching_collar`: lifts any smooth self-transverse core
   `g : Euc2 → M` matching a two-sided collar `raw` on `{d_r ≤ ‖u‖ ≤ R_r}` into a genuine
   `SmoothCap4D b'` inside any prescribed open room `Ω_room ⊇ g '' ClosedD2`, avoiding closed `K_obs`,
   with `C'.disc.extMap (u, 0) = g u` and bijective `fderiv` on `{‖u‖ ≤ R₁}` (`1 < R₁ < R_r`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private compact_compl_disjoint_of_c0_small compact_avoid_closed_of_c0_small
  finset_fold_min_spec fderiv_smul_const_norm_le
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section GenPosElim

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: outside `{‖u‖ ≤ (1 + r₀) / 2}`, `normalShearDisc.extMap` equals `D.extMap` identically. -/
private lemma p1bStep2_normalShearDisc_extMap_eq_outside
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {z : Euc4} (hz : (1 + r₀) / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ hφ_supp hφ_norm hD_bij).extMap z = D.extMap z := by
  change D.extMap (normalShearMap4D r₀ φ z) = D.extMap z
  congr 1; unfold normalShearMap4D; dsimp only
  rw [normalScaleFactor_eq_one hr₀_lt1 hz, one_smul, hφ_supp _ (by linarith), add_zero,
    euc2ProdToEuc4_euc4ToEuc2Prod]

set_option maxHeartbeats 3200000 in
/-- **Collar-Preserving Triple-Point & Bad-DP Elimination (`p1bStep2_disc_eliminate_bad_self_dp_rel_collar`)**:
Eliminates all self-triple points `D' ∩ D' ∩ D'` and all self-double points hitting `E j`, keeping
`range D'.framing ⊆ range D.framing`, `D'.framing '' handleInterior ⊆ D.framing '' handleInterior`,
`D'.extMap z = D.extMap z` identically for all `z` with `d₁ < ‖(euc4ToEuc2Prod z).1‖` (`d₀ < d₁ < 1`),
and sign-preserving bijections on `DP(D')` and `D' ∩ E j`! -/
theorem p1bStep2_disc_eliminate_bad_self_dp_rel_collar
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {mE : ℕ} {bE : Fin mE → FramedDiskBoundary M K} (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    (hE_bdy : ∀ j : Fin mE, Disjoint (Set.range (E j).framing) (Set.range b.map))
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_int_bdy : Disjoint (D.framing '' handleInterior) (Set.range b.map))
    (hD_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.framing) (Set.range (bE j).map))
    (hD_dp_open : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_E : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0)
    {d₀ : ℝ} (hd₀_lt1 : d₀ < 1) :
    ∃ (D' : CInfFramedDisc b) (d₁ : ℝ),
      d₀ < d₁ ∧ d₁ < 1 ∧
      (∀ z : Euc4, d₁ < ‖(euc4ToEuc2Prod z).1‖ → D'.extMap z = D.extMap z) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      D'.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ (x y : ClosedD2), x ≠ y → D'.core x = D'.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1) ∧
      (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | D.core p.1 = (E j).core p.2} ≃
          {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
      (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
      (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
        D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
  classical
  have horient_loc := orient.chartSign_locallyConstant
  let isBad (Dc : CInfFramedDisc b) (p : ClosedD2 × ClosedD2) : Prop :=
    (p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2) ∧
      ((∃ x₃ : ClosedD2, x₃ ≠ p.1 ∧ x₃ ≠ p.2 ∧ Dc.core p.1 = Dc.core x₃) ∨
       (∃ (j : Fin mE) (y : ClosedD2), Dc.core p.1 = (E j).core y))
  have hint_E_of_sub : ∀ (Dc : CInfFramedDisc b) (j : Fin mE),
      Disjoint (Set.range Dc.framing) (Set.range (bE j).map) →
      ∀ (x y : ClosedD2), Dc.core x = (E j).core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro Dc j hDbE x y hEq
    refine ⟨?_, ?_⟩
    · by_contra hge
      have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
      let q_att : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp (hE_bdy j) ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        ⟨q_att, (hEq.symm.trans (Dc.agrees_boundary q_att)).symm⟩
    · by_contra hge
      have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp hDbE ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        ⟨q_att, (hEq.trans ((E j).agrees_boundary q_att)).symm⟩
  have hmain : ∀ (k : ℕ) (Dc : CInfFramedDisc b) (dc : ℝ), dc < 1 →
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Dc.extMap (handleToEuc4 p)) ∘ Dc.extMap) (handleToEuc4 p))) →
      Disjoint (Dc.framing '' handleInterior) (Set.range b.map) →
      (∀ j : Fin mE, Disjoint (Set.range Dc.framing) (Set.range (bE j).map)) →
      (∀ (x y : ClosedD2), x ≠ y → Dc.core x = Dc.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1) →
      (∀ x y : ClosedD2, x ≠ y → Dc.core x = Dc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) x.1 y.1 ≠ 0) →
      (∀ (j : Fin mE) (x y : ClosedD2), Dc.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) x.1 y.1 ≠ 0) →
      ∀ (hbad_fin : {p | isBad Dc p}.Finite), hbad_fin.toFinset.card ≤ k →
      ∃ (D' : CInfFramedDisc b) (d₁ : ℝ), dc < d₁ ∧ d₁ < 1 ∧
        (∀ z : Euc4, d₁ < ‖(euc4ToEuc2Prod z).1‖ → D'.extMap z = Dc.extMap z) ∧
        Set.range D'.framing ⊆ Set.range Dc.framing ∧
        D'.framing '' handleInterior ⊆ Dc.framing '' handleInterior ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ (x y : ClosedD2), x ≠ y → D'.core x = D'.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1) ∧
        (∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e_self p).1.1.1 (e_self p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D Dc) p.1.1.1 p.1.2.1) ∧
        (∀ j : Fin mE, ∃ e_E : {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = (E j).core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D (E j)) (e_E p).1.1.1 (e_E p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Dc) (discCoreMap4D (E j)) p.1.1.1 p.1.2.1) ∧
        (∀ x₁ x₂ x₃ : ClosedD2, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ D'.core x₃) ∧
        (∀ (j : Fin mE) (x₁ x₂ y : ClosedD2), x₁ ≠ x₂ →
          D'.core x₁ = D'.core x₂ → D'.core x₁ ≠ (E j).core y) := by
    intro k; induction k with
    | zero =>
      intro Dc dc hdc hDc_bij _ _ hDc_open _ _ hbad_fin hcard0
      have hbad_empty : ∀ p, ¬ isBad Dc p := fun p hp => by
        have hpos : 0 < hbad_fin.toFinset.card := Finset.card_pos.mpr ⟨p, hbad_fin.mem_toFinset.mpr hp⟩
        omega
      refine ⟨Dc, (dc + 1) / 2, by linarith, by linarith, fun _ _ => rfl,
        Subset.rfl, Subset.rfl, hDc_bij, hDc_open,
        ⟨Equiv.refl _, fun _ => rfl⟩, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩,
        fun x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inl ⟨x₃, h13.symm, h23.symm, hEq13⟩⟩,
        fun j x₁ x₂ y h12 hEq12 hEqE =>
          hbad_empty (x₁, x₂) ⟨⟨h12, hEq12⟩, Or.inr ⟨j, y, hEqE⟩⟩⟩
    | succ k ih =>
      intro Dc dc hdc hDc_bij hDc_int_bdy hDc_bdy_E hDc_open hDc_self hDc_E hbad_fin hcard_le
      by_cases hemp : hbad_fin.toFinset = ∅
      · exact ih Dc dc hdc hDc_bij hDc_int_bdy hDc_bdy_E hDc_open hDc_self hDc_E hbad_fin (by simp [hemp])
      obtain ⟨p₀, hp₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hp₀_bad : isBad Dc p₀ := hbad_fin.mem_toFinset.mp hp₀_mem
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have ⟨hp01_lt1, _⟩ := hDc_open p₀.1 p₀.2 hp₀_bad.1.1 hp₀_bad.1.2
      obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
        disc_pert_transverse_stability_self orient horient_loc Dc hDc_bij hDc_open hDc_self
      choose hE_fin ε_E hε_E_pos hstab_E using fun j : Fin mE =>
        disc_pert_transverse_stability_disc orient horient_loc Dc hDc_bij (E j)
          (hint_E_of_sub Dc j (hDc_bdy_E j)) (hDc_E j)
      obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj Dc hDc_bij
      let DP : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ Dc.core p.1 = Dc.core p.2}
      let P_self : Set ClosedD2 := Prod.fst '' DP
      have hP_other_fin : (P_self \ {p₀.1}).Finite := (hDP_fin.image Prod.fst).sdiff
      have : Fintype (P_self \ {p₀.1} : Set ClosedD2) := hP_other_fin.fintype
      let r : ℝ := Finset.univ.fold min (min (δ_inj / 2) ((1 - ‖(p₀.1 : Euc 2)‖) / 2))
        (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
      obtain ⟨hr_pos, hr_le_base, hr_le_other⟩ :=
        finset_fold_min_spec (min (δ_inj / 2) ((1 - ‖(p₀.1 : Euc 2)‖) / 2))
          (fun x : (P_self \ {p₀.1} : Set ClosedD2) => dist p₀.1 x.1 / 2)
          (lt_min (half_pos hδ_inj_pos) (by linarith)) (fun x => half_pos (dist_pos.mpr (Ne.symm x.2.2)))
      change 0 < r at hr_pos
      have hr_le_inj : r ≤ δ_inj / 2 := hr_le_base.trans (min_le_left _ _)
      have hr_le_bdy : r ≤ (1 - ‖(p₀.1 : Euc 2)‖) / 2 := hr_le_base.trans (min_le_right _ _)
      let r₀_supp : ℝ := ‖(p₀.1 : Euc 2)‖ + 3 / 4 * r
      have hr₀_pos : 0 < r₀_supp := by dsimp only [r₀_supp]; linarith [norm_nonneg (p₀.1 : Euc 2)]
      have hr₀_lt : r₀_supp < 1 := by dsimp only [r₀_supp]; linarith
      let r_box : ℝ := r / 4
      have hr_box_pos : 0 < r_box := by dsimp only [r_box]; linarith
      let K_out : Set (ClosedD2 × ClosedD2) :=
        {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖z.1.1 - z.2.1‖} \ (⋃ p ∈ DP, Metric.ball p r_box)
      have hK_out_cpt : IsCompact K_out :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
          (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      have hK_out_ne : ∀ z ∈ K_out, Dc.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ Dc.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
        intro z hz hEq
        have hne : z.1 ≠ z.2 := fun h => by
          have hge : δ_inj ≤ ‖z.1.1 - z.2.1‖ := hz.1; rw [h, sub_self, norm_zero] at hge; linarith
        have hzDP : z ∈ DP := ⟨hne, by rw [← discCoreMap4D_eq_core Dc z.1, ← discCoreMap4D_eq_core Dc z.2]; exact hEq⟩
        exact hz.2 (Set.mem_iUnion₂.mpr ⟨z, hzDP, Metric.mem_ball_self hr_box_pos⟩)
      obtain ⟨ε_box, hε_box_pos, hε_box_spec⟩ := compact_compl_disjoint_of_c0_small
        (F₁ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (F₂ := fun zv : ClosedD2 × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        (Dc.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
        hK_out_cpt hK_out_ne
      let W_dp : Set M := (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) '' DP
      let W_E : Set M := ⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => Dc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | Dc.core p.1 = (E j).core p.2}
      let W_all : Set M := W_dp ∪ W_E
      have hW_dp_fin : W_dp.Finite := hDP_fin.image _
      have hW_all_fin : W_all.Finite := hW_dp_fin.union (Set.finite_iUnion fun j => (hE_fin j).image _)
      let A_tr : Set ClosedD2 := {x : ClosedD2 | r / 2 ≤ ‖x.1 - p₀.1.1‖ ∧ ‖x.1 - p₀.1.1‖ ≤ 3 / 4 * r}
      have hA_tr_cpt : IsCompact A_tr :=
        ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
          (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
      have hA_tr_avoid : ∀ x ∈ A_tr, Dc.extMap (euc2ProdToEuc4 (x.1, 0)) ∉ W_dp := by
        intro x hx hmem
        change discCoreMap4D Dc x.1 ∈ W_dp at hmem; rw [discCoreMap4D_eq_core Dc x] at hmem
        obtain ⟨q, hqDP, hqEq⟩ := hmem
        have hx_P : x ∈ P_self := by
          by_cases hxq : x = q.1
          · exact hxq ▸ ⟨q, hqDP, rfl⟩
          · exact ⟨(x, q.1), ⟨hxq, hqEq.symm⟩, rfl⟩
        by_cases h0 : x = p₀.1
        · have hx1 : r / 2 ≤ ‖x.1 - p₀.1.1‖ := hx.1; rw [h0, sub_self, norm_zero] at hx1; linarith
        · have hle := hr_le_other ⟨x, hx_P, h0⟩
          have hdist : dist p₀.1 x = ‖x.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
          linarith [hx.2]
      have : CompactSpace A_tr := isCompact_iff_compactSpace.mp hA_tr_cpt
      obtain ⟨ε_tr, hε_tr_pos, hε_tr_spec⟩ := compact_avoid_closed_of_c0_small
        (F := fun zv : A_tr × Euc 2 => Dc.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
        (Dc.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
          (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
        hW_dp_fin.isClosed (fun x => hA_tr_avoid x.1 x.2)
      let ε_E_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_E
      obtain ⟨hε_E_all_pos, _, hε_E_all_le⟩ := finset_fold_min_spec (1 : ℝ) ε_E zero_lt_one hε_E_pos
      let ε_all : ℝ := min (min (min ε_self ε_inj) ε_E_all) (min ε_box (min ε_tr (1 / 4)))
      have hε_all_pos : 0 < ε_all :=
        lt_min (lt_min (lt_min hε_self_pos hε_inj_pos) hε_E_all_pos) (lt_min hε_box_pos (lt_min hε_tr_pos (by norm_num)))
      obtain ⟨B_bump, hB_pos, hB_le⟩ := radialBump2D_fderiv_bounded p₀.1.1 hr_pos
      let η : ℝ := min ε_all (ε_all / (B_bump + 1))
      have hη_pos : 0 < η := lt_min hε_all_pos (div_pos hε_all_pos (by linarith))
      have hK0_D2 : ∀ u ∈ Metric.closedBall p₀.1.1 (r / 2), u ∈ ClosedD2 := fun u hu => by
        rw [ClosedD2, mem_closedBall_zero_iff]
        have h1 : ‖u - p₀.1.1‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr; linarith
      obtain ⟨c, hc_lt, _, hc_avoid⟩ := exists_small_normal_shift_transverse_and_avoiding
        Dc.contMDiff_extMap (isCompact_closedBall p₀.1.1 (r / 2))
        (fun u hu => hDc_bij (⟨u, hK0_D2 u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
        (m := 0) (V := Fin.elim0) (surf := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
        hW_all_fin hη_pos
      let φ : Euc 2 → Euc 2 := fun u => radialBump2D p₀.1.1 r u • c
      have hφ_cd : ContDiff ℝ ∞ φ := (radialBump2D_contDiff p₀.1.1 r).smul contDiff_const
      have hφ_supp : ∀ u : Euc 2, r₀_supp < ‖u‖ → φ u = 0 := fun u hu => by
        have hge : 3 / 4 * r ≤ ‖u - p₀.1.1‖ := by
          have htr := norm_add_le (u - p₀.1.1) p₀.1.1; rw [sub_add_cancel] at htr; dsimp only [r₀_supp] at hu; linarith
        simp only [φ, radialBump2D_zero_of_ge hr_pos hge, zero_smul]
      have hφ_norm : ∀ u : Euc 2, ‖φ u‖ < ε_all := fun u => by
        have hIcc := radialBump2D_mem_Icc p₀.1.1 r u
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
        have hc_all : ‖c‖ < ε_all := lt_of_lt_of_le hc_lt (min_le_left _ _)
        calc radialBump2D p₀.1.1 r u * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right hIcc.2 (norm_nonneg c)
          _ = ‖c‖ := one_mul _
          _ < ε_all := hc_all
      have hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
        (hφ_norm u).le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hφ_fd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ < ε_all := fun u => by
        have h1 := fderiv_smul_const_norm_le (radialBump2D_contDiff p₀.1.1 r) c u
        have hc_div : ‖c‖ < ε_all / (B_bump + 1) := lt_of_lt_of_le hc_lt (min_le_right _ _)
        have hB1 : 0 < B_bump + 1 := by linarith
        calc ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ (radialBump2D p₀.1.1 r) u‖ * ‖c‖ := h1
          _ ≤ B_bump * ‖c‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg c)
          _ ≤ (B_bump + 1) * ‖c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
          _ < (B_bump + 1) * (ε_all / (B_bump + 1)) := mul_lt_mul_of_pos_left hc_div hB1
          _ = ε_all := mul_div_cancel₀ _ hB1.ne'
      have hφ_sm : ∀ ε_t : ℝ, ε_all ≤ ε_t → ∀ u ∈ ClosedD2, ‖φ u‖ < ε_t ∧ ‖fderiv ℝ φ u‖ < ε_t :=
        fun ε_t hle u _ => ⟨lt_of_lt_of_le (hφ_norm u) hle, lt_of_lt_of_le (hφ_fd u) hle⟩
      let D₁ : CInfFramedDisc b := normalShearDisc Dc hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_core : ∀ u : ClosedD2, D₁.core u = Dc.extMap (euc2ProdToEuc4 (u.1, φ u.1)) :=
        normalShearDisc_core_eq Dc hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_sub := normalShearDisc_range_subset Dc hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_int_sub := normalShearDisc_int_subset Dc hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_bij := normalShearDisc_bijective_fderiv Dc hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hDc_bij
      have hD₁_int_bdy : Disjoint (D₁.framing '' handleInterior) (Set.range b.map) := hDc_int_bdy.mono_left hD₁_int_sub
      have hD₁_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D₁.framing) (Set.range (bE j).map) :=
        fun j => (hDc_bdy_E j).mono_left hD₁_sub
      have hD₁_open : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
        intro x y hne hEq
        have h1_not : ∀ u v : ClosedD2, u ≠ v → D₁.core u = D₁.core v → ‖u.1‖ = 1 → False := fun u v huv hEq' hu1 => by
          let q_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
          have hb_u : D₁.core u = b.map q_att := D₁.agrees_boundary q_att
          by_cases hv1 : ‖v.1‖ < 1
          · exact Set.disjoint_left.mp hD₁_int_bdy
              ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), by simpa [handleInterior, OpenD2, mem_ball_zero_iff] using hv1, rfl⟩
              ⟨q_att, (hEq'.symm.trans hb_u).symm⟩
          · have hDc_u : D₁.core u = Dc.core u := by
              rw [hD₁_core u, hφ_supp u.1 (by linarith)]; exact discCoreMap4D_eq_core Dc u
            have hDc_v : D₁.core v = Dc.core v := by
              have hv_eq1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv1)
              rw [hD₁_core v, hφ_supp v.1 (by linarith)]; exact discCoreMap4D_eq_core Dc v
            linarith [(hDc_open u v huv (hDc_u.symm.trans (hEq'.trans hDc_v))).1]
        refine ⟨?_, ?_⟩
        · by_contra hge; exact h1_not x y hne hEq (le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge))
        · by_contra hge; exact h1_not y x hne.symm hEq.symm (le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge))
      obtain ⟨e1_self, he1_self⟩ := hstab_self hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd
        (hφ_sm ε_self ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      choose e1_E he1_E using fun j : Fin mE => hstab_E j hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd
        (hφ_sm (ε_E j) (((min_le_left _ _).trans (min_le_right _ _)).trans (hε_E_all_le j)))
      have hD₁_self : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he1_self (e1_self.symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_self _ _ (e1_self.symm q).2.1 (e1_self.symm q).2.2
      have hD₁_E : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E j).core y →
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D (E j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        let q : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = (E j).core p.2} := ⟨(x, y), hEq⟩
        have h := he1_E j ((e1_E j).symm q); rw [Equiv.apply_symm_apply] at h
        rw [h]; exact hDc_E j _ _ ((e1_E j).symm q).2
      have hbad1_sub : {p | isBad D₁ p} ⊆ {p | isBad Dc p} \ {p₀} := by
        intro q hq_bad
        have hq_DP1 := hq_bad.1
        have hq_ge_inj : δ_inj ≤ ‖q.1.1 - q.2.1‖ := by
          by_contra hlt
          exact hinj φ hφ_cd
            (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            q.1 q.2 (not_le.mp hlt) hq_DP1.1 (by rw [← hD₁_core q.1, ← hD₁_core q.2]; exact hq_DP1.2)
        have hq_in_boxes : q ∈ ⋃ p ∈ DP, Metric.ball p r_box := by
          by_contra hnot
          exact hε_box_spec q ⟨hq_ge_inj, hnot⟩ (φ q.1.1) (φ q.2.1)
            (lt_of_lt_of_le (hφ_norm q.1.1) ((min_le_right _ _).trans (min_le_left _ _)))
            (lt_of_lt_of_le (hφ_norm q.2.1) ((min_le_right _ _).trans (min_le_left _ _)))
            (by rw [← hD₁_core q.1, ← hD₁_core q.2]; exact hq_DP1.2)
        obtain ⟨p, hpDP, hq_ball⟩ := Set.mem_iUnion₂.mp hq_in_boxes
        have hq1_d : dist q.1 p.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).1
        have hq2_d : dist q.2 p.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).2
        have hnear_avoid : ∀ x : ClosedD2, dist x p₀.1 < r_box → D₁.core x ∉ W_all := fun x hx => by
          have hx_r2 : ‖x.1 - p₀.1.1‖ ≤ r / 2 := by
            have h1 : dist x p₀.1 < r / 4 := hx; rw [Subtype.dist_eq, dist_eq_norm] at h1; linarith
          have hbump1 : radialBump2D p₀.1.1 r x.1 = 1 := radialBump2D_one_of_le hr_pos hx_r2
          have hD1x : D₁.core x = Dc.extMap (euc2ProdToEuc4 (x.1, c)) := by rw [hD₁_core x]; simp only [φ, hbump1, one_smul]
          rw [hD1x]; exact hc_avoid x.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_r2)
        have hfar_unmoved : ∀ x z : ClosedD2, z ∈ P_self \ {p₀.1} → dist x z < r_box →
            D₁.core x = Dc.core x ∧ 3 / 4 * r ≤ ‖x.1 - p₀.1.1‖ := fun x z hz hxz => by
          have hsep : r ≤ dist p₀.1 z / 2 := hr_le_other ⟨z, hz⟩
          have htri := dist_triangle p₀.1 x z
          have hdx : dist p₀.1 x > 3 / 4 * r := by linarith [show dist x z < r / 4 from hxz]
          have hnorm : 3 / 4 * r ≤ ‖x.1 - p₀.1.1‖ := by rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at hdx; linarith
          refine ⟨?_, hnorm⟩
          rw [hD₁_core x]; simp only [φ, radialBump2D_zero_of_ge hr_pos hnorm, zero_smul]
          exact discCoreMap4D_eq_core Dc x
        have hno_hit_near : ∀ x_near x_far : ClosedD2,
            dist x_near p₀.1 < r_box → 3 / 4 * r ≤ ‖x_far.1 - p₀.1.1‖ →
            D₁.core x_near = Dc.core x_far →
            ((∃ x₃ : ClosedD2, x₃ ≠ x_near ∧ x₃ ≠ x_far ∧ D₁.core x_near = D₁.core x₃) ∨
             (∃ (j : Fin mE) (y : ClosedD2), D₁.core x_near = (E j).core y)) → False := by
          intro x_near x_far hxn hxf hEq hor
          rcases hor with ⟨x₃, h3n, h3f, hEq3⟩ | ⟨j, y, hEqE⟩
          · by_cases h3_out : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖
            · have hD1_x3 : D₁.core x₃ = Dc.core x₃ := by
                rw [hD₁_core x₃]; simp only [φ, radialBump2D_zero_of_ge hr_pos h3_out, zero_smul]
                exact discCoreMap4D_eq_core Dc x₃
              rw [hD1_x3] at hEq3
              exact hnear_avoid x_near hxn (Or.inl ⟨(x_far, x₃), ⟨h3f.symm, hEq.symm.trans hEq3⟩, hEq.symm⟩)
            · push Not at h3_out
              have hxn_norm : ‖x_near.1 - p₀.1.1‖ < r / 4 := by simpa [r_box, Subtype.dist_eq, dist_eq_norm] using hxn
              have hdist_lt : ‖x_near.1 - x₃.1‖ < δ_inj := by
                have htr := norm_add_le (x_near.1 - p₀.1.1) (p₀.1.1 - x₃.1)
                have hsub : x_near.1 - p₀.1.1 + (p₀.1.1 - x₃.1) = x_near.1 - x₃.1 := by abel
                rw [hsub, norm_sub_rev p₀.1.1 x₃.1] at htr; linarith
              exact hinj φ hφ_cd
                (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                x_near x₃ hdist_lt h3n.symm (by rw [← hD₁_core x_near, ← hD₁_core x₃]; exact hEq3)
          · exact hnear_avoid x_near hxn
              (Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨(x_far, y), hEq.symm.trans hEqE, hEq.symm⟩⟩))
        by_cases hp1 : p.1 = p₀.1
        · exfalso
          have hp2_P : p.2 ∈ P_self \ {p₀.1} := ⟨⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp1 ▸ hpDP.1.symm⟩
          have ⟨hD1_q2, hq2_far⟩ := hfar_unmoved q.2 p.2 hp2_P hq2_d
          exact hno_hit_near q.1 q.2 (hp1 ▸ hq1_d) hq2_far (hq_DP1.2.trans hD1_q2) hq_bad.2
        · by_cases hp2 : p.2 = p₀.1
          · exfalso
            have hp1_P : p.1 ∈ P_self \ {p₀.1} := ⟨⟨p, hpDP, rfl⟩, hp1⟩
            have ⟨hD1_q1, hq1_far⟩ := hfar_unmoved q.1 p.1 hp1_P hq1_d
            refine hno_hit_near q.2 q.1 (hp2 ▸ hq2_d) hq1_far (hq_DP1.2.symm.trans hD1_q1) ?_
            rcases hq_bad.2 with ⟨x₃, h31, h32, hEq3⟩ | ⟨j, y, hEqE⟩
            · exact Or.inl ⟨x₃, h32, h31, hq_DP1.2.symm.trans hEq3⟩
            · exact Or.inr ⟨j, y, hq_DP1.2.symm.trans hEqE⟩
          · have hp1_P : p.1 ∈ P_self \ {p₀.1} := ⟨⟨p, hpDP, rfl⟩, hp1⟩
            have hp2_P : p.2 ∈ P_self \ {p₀.1} := ⟨⟨(p.2, p.1), ⟨hpDP.1.symm, hpDP.2.symm⟩, rfl⟩, hp2⟩
            have ⟨hD1_q1, hq1_far⟩ := hfar_unmoved q.1 p.1 hp1_P hq1_d
            have ⟨hD1_q2, _⟩ := hfar_unmoved q.2 p.2 hp2_P hq2_d
            have hq_DPc : q ∈ DP := ⟨hq_DP1.1, hD1_q1.symm.trans (hq_DP1.2.trans hD1_q2)⟩
            have hq_ne_p0 : q ≠ p₀ := fun h => by
              have h1 : q.1 = p₀.1 := congrArg Prod.fst h; rw [h1, sub_self, norm_zero] at hq1_far; linarith
            refine ⟨⟨hq_DPc, ?_⟩, hq_ne_p0⟩
            rcases hq_bad.2 with ⟨x₃, h31, h32, hEq3⟩ | ⟨j, y, hEqE⟩
            · by_cases h3_far : 3 / 4 * r ≤ ‖x₃.1 - p₀.1.1‖
              · have hD1_x3 : D₁.core x₃ = Dc.core x₃ := by
                  rw [hD₁_core x₃]; simp only [φ, radialBump2D_zero_of_ge hr_pos h3_far, zero_smul]
                  exact discCoreMap4D_eq_core Dc x₃
                exact Or.inl ⟨x₃, h31, h32, hD1_q1.symm.trans (hEq3.trans hD1_x3)⟩
              · push Not at h3_far; exfalso
                by_cases h3_tr : r / 2 ≤ ‖x₃.1 - p₀.1.1‖
                · have hmem : Dc.extMap (euc2ProdToEuc4 (x₃.1, φ x₃.1)) ∈ W_dp := by
                    rw [← hD₁_core x₃, ← hEq3, hD1_q1]; exact ⟨q, hq_DPc, rfl⟩
                  exact hε_tr_spec ⟨x₃, h3_tr, h3_far.le⟩ (φ x₃.1)
                    (lt_of_lt_of_le (hφ_norm x₃.1) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hmem
                · push Not at h3_tr
                  have hx3_ge_inj : δ_inj ≤ ‖x₃.1 - q.1.1‖ := by
                    by_contra hlt
                    exact hinj φ hφ_cd
                      (fun u _ => lt_of_lt_of_le (hφ_norm u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                      (fun u _ => lt_of_lt_of_le (hφ_fd u) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
                      x₃ q.1 (not_le.mp hlt) h31 (by rw [← hD₁_core x₃, ← hD₁_core q.1]; exact hEq3.symm)
                  have hx3_in_boxes : (x₃, q.1) ∈ ⋃ p' ∈ DP, Metric.ball p' r_box := by
                    by_contra hnot
                    exact hε_box_spec (x₃, q.1) ⟨hx3_ge_inj, hnot⟩ (φ x₃.1) (φ q.1.1)
                      (lt_of_lt_of_le (hφ_norm x₃.1) ((min_le_right _ _).trans (min_le_left _ _)))
                      (lt_of_lt_of_le (hφ_norm q.1.1) ((min_le_right _ _).trans (min_le_left _ _)))
                      (by rw [← hD₁_core x₃, ← hD₁_core q.1]; exact hEq3.symm)
                  obtain ⟨p', hp'DP, hx3_ball⟩ := Set.mem_iUnion₂.mp hx3_in_boxes
                  have hx3_d : dist x₃ p'.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hx3_ball)).1
                  have hp'1_eq : p'.1 = p₀.1 := by
                    by_contra hne'
                    have hsep := hr_le_other ⟨p'.1, ⟨p', hp'DP, rfl⟩, hne'⟩
                    have htri := dist_triangle p₀.1 x₃ p'.1
                    have h1 : dist p₀.1 x₃ < r / 2 := by rwa [dist_comm, Subtype.dist_eq, dist_eq_norm]
                    linarith [show dist x₃ p'.1 < r / 4 from hx3_d]
                  exact hnear_avoid x₃ (hp'1_eq ▸ hx3_d) (Or.inl ⟨q, hq_DPc, hD1_q1.symm.trans hEq3⟩)
            · exact Or.inr ⟨j, y, hD1_q1.symm.trans hEqE⟩
      have hbad1_fin : {p | isBad D₁ p}.Finite := (hbad_fin.sdiff).subset hbad1_sub
      have hcard_lt : hbad1_fin.toFinset.card < hbad_fin.toFinset.card := by
        have hss : hbad1_fin.toFinset ⊂ hbad_fin.toFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => hbad_fin.mem_toFinset.mpr (hbad1_sub (hbad1_fin.mem_toFinset.mp hp)).1, fun heq => ?_⟩
          exact (hbad1_sub (hbad1_fin.mem_toFinset.mp (heq ▸ hp₀_mem))).2 rfl
        exact Finset.card_lt_card hss
      let dc₁ : ℝ := max dc ((1 + r₀_supp) / 2)
      have hdc₁_lt1 : dc₁ < 1 := max_lt hdc (by linarith)
      obtain ⟨D', d₁, hd₁_gt, hd₁_lt, hD'_ext, hD'_sub, hD'_int, hD'_bij, hD'_open, ⟨e2_self, he2_self⟩, hE2, hno3, hnoE⟩ :=
        ih D₁ dc₁ hdc₁_lt1 hD₁_bij hD₁_int_bdy hD₁_bdy_E hD₁_open hD₁_self hD₁_E hbad1_fin (by omega)
      refine ⟨D', d₁, lt_of_le_of_lt (le_max_left _ _) hd₁_gt, hd₁_lt, fun z hz => ?_,
        hD'_sub.trans hD₁_sub, hD'_int.trans hD₁_int_sub, hD'_bij, hD'_open,
        ⟨e1_self.trans e2_self, fun p => (he2_self (e1_self p)).trans (he1_self p)⟩,
        fun j => let ⟨e2_E, he2_E⟩ := hE2 j; ⟨(e1_E j).trans e2_E, fun p => (he2_E (e1_E j p)).trans (he1_E j p)⟩,
        hno3, hnoE⟩
      rw [hD'_ext z hz]
      exact p1bStep2_normalShearDisc_extMap_eq_outside Dc hr₀_pos hr₀_lt φ hφ_cd hφ_supp hφ_bd hDc_bij
        (le_trans (le_max_right _ _) (hd₁_gt.trans hz).le)
  have hDP0_fin := (disc_pert_transverse_stability_self orient horient_loc D hD_bij hD_dp_open htransv_self).1
  have hbad0_fin : {p | isBad D p}.Finite := hDP0_fin.subset (by exact fun p hp => hp.1)
  exact hmain hbad0_fin.toFinset.card D d₀ hd₀_lt1 hD_bij hD_int_bdy hD_bdy_E hD_dp_open
    htransv_self htransv_E hbad0_fin le_rfl

set_option maxHeartbeats 2400000 in
/-- **Smooth Cap Lift from a Two-Sided Collar-Matching Generic Core (`p1bStep2_smoothCap_of_rel_core_matching_collar`)**:
Factors out the exact `R₁`-rescaled `l4Disk_smoothCap_of_relative_core` + normal thinning from
`InitialCaps4D.lean`, producing a `SmoothCap4D b'` inside any prescribed open room `Ω_room ⊇ g '' ClosedD2`,
with `C'.disc.extMap (u, 0) = g u` and bijective `fderiv` on `{‖u‖ ≤ R₁}` (`1 < R₁ < R_r`). -/
theorem p1bStep2_smoothCap_of_rel_core_matching_collar
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K_obs : Set M} (hK_cl : IsClosed K_obs)
    {Ω_room : Set M} (hΩ_open : IsOpen Ω_room) (hΩ_ctrl : HasControlDiameter r δ Ω_room)
    {g raw : Euc2 → M} {Vg : Set Euc2} {d_r R_r : ℝ}
    (hVg_o : IsOpen Vg) (hD2_Vg : ClosedD2 ⊆ Vg)
    (hd_pos : 0 < d_r) (hd_lt1 : d_r < 1) (hR_gt1 : 1 < R_r)
    (hg_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g Vg)
    (hg_col : ∀ u : Euc2, d_r ≤ ‖u‖ → ‖u‖ ≤ R_r → g u = raw u)
    (hRaw_imm : ∀ u : Euc2, d_r < ‖u‖ → ‖u‖ < R_r → IsManifoldImmersionAt 2 4 raw u)
    (hRaw_inj : InjOn raw {u : Euc2 | d_r ≤ ‖u‖ ∧ ‖u‖ ≤ R_r})
    (hg_sub_Ω : g '' ClosedD2 ⊆ Ω_room)
    (hg_clear : Disjoint (g '' ClosedD2) K_obs)
    (hg_imm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u)
    (hg_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v)
    (hg_fin : {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite)
    (hg_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1) :
    ∃ (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b') (R₁ : ℝ),
      1 < R₁ ∧ R₁ < R_r ∧
      range C'.disc.framing ⊆ Ω_room ∧
      (∀ u : Euc2, ‖u‖ ≤ R₁ → C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = g u) ∧
      (∀ u : Euc2, ‖u‖ ≤ R₁ →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
          (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hGd_cpt : IsCompact (g '' Metric.closedBall (0 : Euc2) d_r) :=
    (isCompact_closedBall (0 : Euc2) d_r).image_of_continuousOn
      (hg_cd.continuousOn.mono ((Metric.closedBall_subset_closedBall hd_lt1.le).trans hD2_Vg))
  let W_outer : Set M := (Ω_room ∩ K_obsᶜ) \ (g '' Metric.closedBall (0 : Euc2) d_r)
  have hWout_o : IsOpen W_outer := (hΩ_open.inter hK_cl.isOpen_compl).sdiff hGd_cpt.isClosed
  have hSph_in : Metric.sphere (0 : Euc2) 1 ⊆ Vg ∩ g ⁻¹' W_outer := fun u hu => by
    have huD : u ∈ ClosedD2 := Metric.sphere_subset_closedBall hu
    refine ⟨hD2_Vg huD, ⟨hg_sub_Ω ⟨u, huD, rfl⟩, fun ho => disjoint_left.mp hg_clear ⟨u, huD, rfl⟩ ho⟩, ?_⟩
    rintro ⟨v, hv, hvEq⟩
    have hvD : v ∈ ClosedD2 := Metric.closedBall_subset_closedBall hd_lt1.le hv
    have hne : u ≠ v := fun h => by
      have h1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have h2 : ‖v‖ ≤ d_r := mem_closedBall_zero_iff.mp hv
      rw [h] at h1; linarith
    linarith [(hg_open u huD v hvD hne hvEq.symm).1, mem_sphere_zero_iff_norm.mp hu]
  have hO_g : IsOpen (Vg ∩ g ⁻¹' W_outer) := hg_cd.continuousOn.isOpen_inter_preimage hVg_o hWout_o
  obtain ⟨ρ_g, hρg_pos, hρg_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open hO_g hSph_in
  let R₁ : ℝ := min ((1 + R_r) / 2) (1 + ρ_g / 2)
  have hR₁_gt1 : 1 < R₁ := lt_min (by linarith) (by linarith)
  have hR₁_ltR : R₁ < R_r := (min_le_left _ _).trans_lt (by linarith)
  have hR₁_pos : 0 < R₁ := by linarith
  have hOuter_mem : ∀ u : Euc2, 1 < ‖u‖ → ‖u‖ ≤ R₁ → u ∈ Vg ∧ g u ∈ W_outer := fun u h1 huR₁ => by
    let u1 : Euc2 := ‖u‖⁻¹ • u
    have hu1_s : u1 ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    have hdist : dist u u1 < ρ_g := by
      rw [dist_eq_norm, show u - u1 = (1 - ‖u‖⁻¹) • u by dsimp [u1]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      linarith [min_le_right ((1 + R_r) / 2) (1 + ρ_g / 2)]
    exact hρg_sub (Metric.mem_thickening_iff.mpr ⟨u1, hu1_s, hdist⟩)
  have hBall_R₁_Vg : Metric.closedBall (0 : Euc2) R₁ ⊆ Vg ∧ g '' Metric.closedBall (0 : Euc2) R₁ ⊆ Ω_room ∩ K_obsᶜ := by
    have hpt : ∀ u ∈ Metric.closedBall (0 : Euc2) R₁, u ∈ Vg ∧ g u ∈ Ω_room ∩ K_obsᶜ := fun u hu => by
      by_cases h1 : ‖u‖ ≤ 1
      · exact ⟨hD2_Vg (mem_closedBall_zero_iff.mpr h1), hg_sub_Ω ⟨u, mem_closedBall_zero_iff.mpr h1, rfl⟩,
          fun ho => disjoint_left.mp hg_clear ⟨u, mem_closedBall_zero_iff.mpr h1, rfl⟩ ho⟩
      · have h := hOuter_mem u (lt_of_not_ge h1) (mem_closedBall_zero_iff.mp hu); exact ⟨h.1, h.2.1⟩
    exact ⟨fun u hu => (hpt u hu).1, by rintro _ ⟨u, hu, rfl⟩; exact (hpt u hu).2⟩
  let g_big : Euc2 → M := fun u => g (R₁ • u)
  let V_big : Set Euc2 := (fun u : Euc2 => R₁ • u) ⁻¹' Vg
  have hVbig_o : IsOpen V_big := hVg_o.preimage (continuous_id.const_smul R₁)
  have hD2_Vbig : ClosedD2 ⊆ V_big := fun u hu => hBall_R₁_Vg.1 (mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]))
  have hgbig_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g_big V_big :=
    hg_cd.comp (contDiff_id.const_smul R₁).contMDiff.contMDiffOn fun _ h => h
  have hgbig_imm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g_big u := fun u hu => by
    have hRu : ‖R₁ • u‖ ≤ R₁ := by rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]
    have himm_Ru : IsManifoldImmersionAt 2 4 g (R₁ • u) := by
      by_cases h1 : ‖R₁ • u‖ ≤ 1
      · exact hg_imm _ (mem_closedBall_zero_iff.mpr h1)
      · push Not at h1
        have hev : g =ᶠ[𝓝 (R₁ • u)] raw := Filter.eventually_of_mem
          (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
            ⟨hd_lt1.trans h1, hRu.trans_lt hR₁_ltR⟩) fun v hv => hg_col v hv.1.le hv.2.le
        have he' : chartAt Euc4 (g (R₁ • u)) ∘ g =ᶠ[𝓝 (R₁ • u)] chartAt Euc4 (raw (R₁ • u)) ∘ raw := by
          rw [hev.eq_of_nhds]; exact hev.fun_comp _
        unfold IsManifoldImmersionAt; rw [he'.fderiv_eq]; exact hRaw_imm (R₁ • u) (hd_lt1.trans h1) (hRu.trans_lt hR₁_ltR)
    have hsm : DifferentiableAt ℝ (chartAt Euc4 (g (R₁ • u)) ∘ g) (R₁ • u) :=
      (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hg_cd.contMDiffAt (hVg_o.mem_nhds (hD2_Vbig hu))))).differentiableAt (by simp)
    have hsc_diff : HasFDerivAt (fun x : Euc2 => R₁ • x) (R₁ • ContinuousLinearMap.id ℝ Euc2) u :=
      (hasFDerivAt_id u).const_smul R₁
    change Injective (fderiv ℝ ((chartAt Euc4 (g (R₁ • u)) ∘ g) ∘ fun x : Euc2 => R₁ • x) u)
    rw [(hsm.hasFDerivAt.comp u hsc_diff).fderiv]
    exact himm_Ru.comp fun x y hxy => smul_right_injective Euc2 hR₁_pos.ne' (by change R₁ • x = R₁ • y at hxy; exact hxy)
  let c_big : ℝ := (d_r + 1) / (2 * R₁)
  have hc_big_pos : 0 < c_big := div_pos (by linarith) (by positivity)
  have hc_big_lt1 : c_big < 1 := by dsimp [c_big]; rw [div_lt_one (by positivity)]; linarith
  have hcbig_gt_d : d_r < R₁ * c_big := by
    have he : R₁ * c_big = (d_r + 1) / 2 := by dsimp [c_big]; field_simp [hR₁_pos.ne']
    linarith
  have hgbig_colInj : InjOn g_big {u : Euc2 | c_big ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv hEq => by
    have hRu : d_r ≤ ‖R₁ • u‖ ∧ ‖R₁ • u‖ ≤ R_r := by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2, hR₁_ltR]⟩
    have hRv : d_r ≤ ‖R₁ • v‖ ∧ ‖R₁ • v‖ ≤ R_r := by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; exact ⟨by nlinarith [hv.1], by nlinarith [hv.2, hR₁_ltR]⟩
    change g (R₁ • u) = g (R₁ • v) at hEq
    rw [hg_col _ hRu.1 hRu.2, hg_col _ hRv.1 hRv.2] at hEq
    exact smul_right_injective Euc2 hR₁_pos.ne' (hRaw_inj hRu hRv hEq)
  have hgbig_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g_big u = g_big v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    have hnot_eq1 : ∀ w₁ w₂ : Euc2, ‖w₁‖ ≤ R₁ → ‖w₂‖ ≤ R₁ → w₁ ≠ w₂ → g w₁ = g w₂ → ‖w₁‖ < R₁ := by
      intro w₁ w₂ hw₁ hw₂ hne12 hgw; by_contra! hge
      have hw1_eq : ‖w₁‖ = R₁ := le_antisymm hw₁ hge
      by_cases hw2_d : d_r ≤ ‖w₂‖
      · rw [hg_col w₁ (by linarith) (by linarith), hg_col w₂ hw2_d (hw₂.trans hR₁_ltR.le)] at hgw
        exact hne12 (hRaw_inj ⟨by linarith, by linarith⟩ ⟨hw2_d, hw₂.trans hR₁_ltR.le⟩ hgw)
      · exact (hOuter_mem w₁ (by linarith) hw₁).2.2 ⟨w₂, mem_closedBall_zero_iff.mpr (le_of_not_ge hw2_d), hgw.symm⟩
    intro u hu v hv hne hEq
    have hneR : R₁ • u ≠ R₁ • v := fun h => hne (smul_right_injective Euc2 hR₁_pos.ne' h)
    have hRu : ‖R₁ • u‖ = R₁ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]
    have hRv : ‖R₁ • v‖ = R₁ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]
    have hlt1 := hnot_eq1 (R₁ • u) (R₁ • v) (by nlinarith [mem_closedBall_zero_iff.mp hu]) (by nlinarith [mem_closedBall_zero_iff.mp hv]) hneR hEq
    have hlt2 := hnot_eq1 (R₁ • v) (R₁ • u) (by nlinarith [mem_closedBall_zero_iff.mp hv]) (by nlinarith [mem_closedBall_zero_iff.mp hu]) hneR.symm hEq.symm
    exact ⟨by nlinarith, by nlinarith⟩
  have hgbig_img_sub : g_big '' ClosedD2 ⊆ Ω_room ∩ K_obsᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hBall_R₁_Vg.2 ⟨R₁ • u, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]), rfl⟩
  obtain ⟨_, D_big, hDbig_core, hDbig_sub, _, _⟩ :=
    l4Disk_smoothCap_of_relative_core hr hK_cl hVbig_o hD2_Vbig hc_big_pos hc_big_lt1 hgbig_cd hgbig_imm hgbig_colInj hgbig_open
      (disjoint_left.mpr fun _ hx ho => (hgbig_img_sub hx).2 ho) (hΩ_ctrl.mono (hgbig_img_sub.trans inter_subset_left))
      hΩ_open (hgbig_img_sub.trans inter_subset_left) isOpen_univ (subset_univ _)
  let scaleU : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((R₁⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp euc4FstCLM).prod euc4SndCLM)
  have hscaleU_apply (u v : Euc2) : scaleU (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (R₁⁻¹ • u, v) := by
    simp [scaleU, euc4FstCLM, euc4SndCLM]; rfl
  have hscaleU_bij : Function.Bijective scaleU := by
    have hinj : Injective scaleU := fun z₁ z₂ hEq => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂] at hEq ⊢
      rw [hscaleU_apply, hscaleU_apply] at hEq
      have hp := congrArg euc4ToEuc2Prod hEq; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact congrArg euc2ProdToEuc4 (Prod.ext (smul_right_injective Euc2 (inv_ne_zero hR₁_pos.ne') h1) h2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let E_base : Euc4 → M := D_big.disc.extMap ∘ scaleU
  have hEbase_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_base :=
    D_big.disc.contMDiff_extMap.comp scaleU.contDiff.contMDiff
  have hEbase_core (u : Euc2) (hu : ‖u‖ ≤ R₁) : E_base (euc2ProdToEuc4 (u, 0)) = g u := by
    change D_big.disc.extMap (scaleU (euc2ProdToEuc4 (u, 0))) = g u; rw [hscaleU_apply]
    have hu' : ‖R₁⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁_pos.le), inv_mul_le_iff₀ hR₁_pos, mul_one]; exact hu
    have hc := hDbig_core ⟨R₁⁻¹ • u, mem_closedBall_zero_iff.mpr hu'⟩
    rw [← discCoreMap4D_eq_core] at hc
    change D_big.disc.extMap (euc2ProdToEuc4 (R₁⁻¹ • u, 0)) = g (R₁ • (R₁⁻¹ • u)) at hc
    rwa [smul_inv_smul₀ hR₁_pos.ne'] at hc
  have hEbase_bij (u v : Euc2) (hu : ‖u‖ ≤ R₁) (hv : ‖v‖ ≤ 1) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_base (euc2ProdToEuc4 (u, v))) ∘ E_base) (euc2ProdToEuc4 (u, v))) := by
    have hu' : ‖R₁⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁_pos.le), inv_mul_le_iff₀ hR₁_pos, mul_one]; exact hu
    let p_big : StandardHandle := (⟨R₁⁻¹ • u, mem_closedBall_zero_iff.mpr hu'⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (D_big.disc.extMap (handleToEuc4 p_big)) ∘ D_big.disc.extMap) (handleToEuc4 p_big) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        D_big.disc.contMDiff_extMap.contMDiffAt
    have hsc : scaleU (euc2ProdToEuc4 (u, v)) = handleToEuc4 p_big := hscaleU_apply u v
    have hchain := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (euc2ProdToEuc4 (u, v)) (by simpa [hsc] using scaleU.hasFDerivAt (x := euc2ProdToEuc4 (u, v)))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D_big.disc.extMap (scaleU (euc2ProdToEuc4 (u, v)))) ∘
      D_big.disc.extMap) ∘ scaleU) (euc2ProdToEuc4 (u, v)))
    rw [hsc, hchain.fderiv]; exact (D_big.bij_fderiv p_big).comp hscaleU_bij
  let A_ann : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | d_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc2)})
  have hA_cpt : IsCompact A_ann :=
    (((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hA_inj : InjOn E_base A_ann := by
    rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
    rw [hEbase_core u (hu.2.trans hR₁_gt1.le), hEbase_core v (hv.2.trans hR₁_gt1.le),
      hg_col u hu.1 (hu.2.trans hR_gt1.le), hg_col v hv.1 (hv.2.trans hR_gt1.le)] at hEq
    have huv : u = v := hRaw_inj ⟨hu.1, hu.2.trans hR_gt1.le⟩ ⟨hv.1, hv.2.trans hR_gt1.le⟩ hEq
    rw [huv]
  have hA_bij : ∀ z ∈ A_ann, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_base z) ∘ E_base) z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact hEbase_bij u 0 (hu.2.trans hR₁_gt1.le) (by simp)
  obtain ⟨U_reg, hUreg_o, hA_sub_Ureg, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) hEbase_cd.contMDiffOn hA_bij
  obtain ⟨W_ann, _, hWann_o, hA_sub_W, _, hE_inj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hA_cpt hA_sub_Ureg hEbase_cd.contMDiffOn hUreg_bij hA_inj
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hA_cpt.exists_thickening_subset_open hWann_o hA_sub_W
  have hBdy_cpt : IsCompact (g '' Metric.sphere (0 : Euc2) 1) :=
    (isCompact_sphere (0 : Euc2) 1).image_of_continuousOn (hg_cd.continuousOn.mono (Metric.sphere_subset_closedBall.trans hD2_Vg))
  have hIn_disj_bdy : Disjoint (g '' Metric.closedBall (0 : Euc2) d_r) (g '' Metric.sphere (0 : Euc2) 1) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩; exact (hSph_in hv).2.2 ⟨u, hu, hEq.symm⟩
  obtain ⟨η_sep, hη_pos, hη_sub⟩ :=
    hGd_cpt.exists_thickening_subset_open hBdy_cpt.isClosed.isOpen_compl (subset_compl_iff_disjoint_right.mpr hIn_disj_bdy)
  let O_in := Metric.thickening (η_sep / 2) (g '' Metric.closedBall (0 : Euc2) d_r)
  let O_bdy := Metric.thickening (η_sep / 2) (g '' Metric.sphere (0 : Euc2) 1)
  have hO_disj : Disjoint O_in O_bdy := by
    rw [disjoint_left]; intro y hy1 hy2
    obtain ⟨x1, hx1, hd1⟩ := Metric.mem_thickening_iff.mp hy1
    obtain ⟨x2, hx2, hd2⟩ := Metric.mem_thickening_iff.mp hy2
    exact hη_sub (Metric.mem_thickening_iff.mpr ⟨x1, hx1, (dist_triangle_left x2 x1 y).trans_lt (by linarith)⟩) hx2
  let K_in4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) d_r ×ˢ {(0 : Euc2)})
  let K_bdy4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    ((isCompact_closedBall (0 : Euc2) d_r).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (Metric.isOpen_thickening.preimage hEbase_cd.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        change E_base (euc2ProdToEuc4 (u, 0)) ∈ O_in
        rw [hEbase_core u ((mem_closedBall_zero_iff.mp hu).trans (hd_lt1.le.trans hR₁_gt1.le))]
        exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩)
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (Metric.isOpen_thickening.preimage hEbase_cd.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        change E_base (euc2ProdToEuc4 (u, 0)) ∈ O_bdy
        rw [hEbase_core u ((mem_sphere_zero_iff_norm.mp hu).le.trans hR₁_gt1.le)]
        exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩)
  let ρ : ℝ := min 1 (min (ρ₁ / 2) (min (ρ₂ / 2) (ρ₃ / 2)))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (lt_min (half_pos hρ₁_pos) (lt_min (half_pos hρ₂_pos) (half_pos hρ₃_pos)))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_lt1 : ρ < ρ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ₁_pos)
  have hρ_lt2 : ρ < ρ₂ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hρ₂_pos)
  have hρ_lt3 : ρ < ρ₃ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hρ₃_pos)
  let Eρ : Euc4 → M := E_base ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ := hEbase_cd.comp (contDiff_scaleV4D ρ).contMDiff
  have hscale_dist (u w : Euc2) (hw : ‖w‖ ≤ 1) :
      dist (scaleV4D ρ (euc2ProdToEuc4 (u, w))) (euc2ProdToEuc4 (u, 0)) ≤ ρ := by
    rw [dist_eq_norm]; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h := norm_euc2ProdToEuc4_sub_le u (ρ • w) u 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos] at h; nlinarith
  have hEρ_in_Dbig : Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range D_big.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    let q_big : StandardHandle :=
      (⟨R₁⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁_pos.le), inv_mul_le_iff₀ hR₁_pos, mul_one]
        exact (mem_closedBall_zero_iff.mp p.1.2).trans hR₁_gt1.le)⟩,
       ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    refine ⟨q_big, ?_⟩; rw [← D_big.disc.extMap_eq]
    exact congrArg D_big.disc.extMap (by unfold scaleV4D handleToEuc4 q_big; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hscaleU_apply])
  have hEρ_bij_of (u v : Euc2) (hu : ‖u‖ ≤ R₁) (hv : ‖v‖ ≤ 1) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (euc2ProdToEuc4 (u, v))) ∘ Eρ) (euc2ProdToEuc4 (u, v))) := by
    have hsc : scaleV4D ρ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, ρ • v) := by unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (E_base (scaleV4D ρ (euc2ProdToEuc4 (u, v)))) ∘ E_base) (scaleV4D ρ (euc2ProdToEuc4 (u, v))) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hEbase_cd.contMDiffAt
    have hchain := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (euc2ProdToEuc4 (u, v)) ((contDiff_scaleV4D ρ).differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E_base (scaleV4D ρ (euc2ProdToEuc4 (u, v)))) ∘ E_base) ∘ scaleV4D ρ) (euc2ProdToEuc4 (u, v)))
    rw [hchain.fderiv, hsc]
    exact (hEbase_bij u (ρ • v) hu (by rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith)).comp
      (scaleV4D_bijective_fderiv hρ_pos.ne' (euc2ProdToEuc4 (u, v)))
  have hEρ_bij (p : StandardHandle) : Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (handleToEuc4 p)) ∘ Eρ) (handleToEuc4 p)) :=
    hEρ_bij_of p.1.1 p.2.1 ((mem_closedBall_zero_iff.mp p.1.2).trans hR₁_gt1.le) (mem_closedBall_zero_iff.mp p.2.2)
  have hscale_in_W (p : StandardHandle) (hc : d_r ≤ ‖(p.1 : Euc2)‖) : scaleV4D ρ (handleToEuc4 p) ∈ W_ann :=
    hρ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨⟨hc, mem_closedBall_zero_iff.mp p.1.2⟩, rfl⟩, rfl⟩,
      (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt1⟩)
  have hEρ_bdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := fun p q hEq => by
    have hsc := hE_inj_W (hscale_in_W p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hd_lt1.le))
      (hscale_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hd_lt1.le)) hEq
    have h1 := congrArg (scaleV4D ρ⁻¹) hsc
    rw [scaleV4D_leftInv hρ_pos.ne', scaleV4D_leftInv hρ_pos.ne'] at h1
    exact Subtype.ext (isEmbedding_handleToEuc4.injective h1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have hEρ_disjK : Disjoint (Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K_obs :=
    D_big.disc.disjoint_K.mono_left hEρ_in_Dbig
  let b_cap : FramedDiskBoundary M K_obs :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := ((hEρ_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hEρ_bdy_inj).isEmbedding
      disjoint_obstacle := hEρ_disjK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc_cap : CInfFramedDisc b_cap := cinfFramedDisc_of_global_smooth_l4 b_cap Eρ hEρ_cd (fun _ => rfl) hEρ_disjK hEρ_bij
  have hBdy_O (p : attachingRegion) : Eρ (handleToEuc4 p.1) ∈ O_bdy :=
    hρ₃_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0),
      ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩, (hscale_dist p.1.1.1 p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2)).trans_lt hρ_lt3⟩)
  have hOpen_disj : Disjoint (disc_cap.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_cap.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : Eρ (handleToEuc4 p) = Eρ (handleToEuc4 q.1) := hq.symm
    by_cases hpc : ‖(p.1 : Euc2)‖ ≤ d_r
    · exact disjoint_left.mp hO_disj (show Eρ (handleToEuc4 p) ∈ O_in from
        hρ₂_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpc, rfl⟩, rfl⟩,
          (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt2⟩))
        (hEq.symm ▸ hBdy_O q)
    · have hsc := hE_inj_W (hscale_in_W p (le_of_not_ge hpc))
        (hscale_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hd_lt1.le)) hEq
      have h1 := congrArg (scaleV4D ρ⁻¹) hsc; rw [scaleV4D_leftInv hρ_pos.ne', scaleV4D_leftInv hρ_pos.ne'] at h1
      have hpq := isEmbedding_handleToEuc4.injective h1
      have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hlt; exact lt_irrefl _ hlt
  let C₀ : SmoothCap4D b_cap := ⟨disc_cap, hEρ_bij, hOpen_disj⟩
  have hC₀_core_eq (u : Euc2) (hu : ‖u‖ ≤ R₁) : C₀.disc.extMap (euc2ProdToEuc4 (u, 0)) = g u := by
    change E_base (scaleV4D ρ (euc2ProdToEuc4 (u, 0))) = g u
    have h0 : scaleV4D ρ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [h0, hEbase_core u hu]
  have hRange_C₀ : range C₀.disc.framing ⊆ Ω_room :=
    (by rintro _ ⟨p, rfl⟩; exact hEρ_in_Dbig ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩ : range C₀.disc.framing ⊆ range D_big.disc.framing).trans hDbig_sub
  refine ⟨b_cap, C₀, R₁, hR₁_gt1, hR₁_ltR, hRange_C₀, hC₀_core_eq, fun u hu => hEρ_bij_of u 0 hu (by simp), ?_, ?_, ?_⟩
  · intro u hu v hv hne hEq
    simp only [discCoreMap4D] at hEq
    rw [hC₀_core_eq u ((mem_closedBall_zero_iff.mp hu).trans hR₁_gt1.le),
      hC₀_core_eq v ((mem_closedBall_zero_iff.mp hv).trans hR₁_gt1.le)] at hEq
    exact hg_open u hu v hv hne hEq
  · intro u hu v hv hne hEq
    have hEq_g : g u = g v := by
      simpa [discCoreMap4D, hC₀_core_eq u ((mem_closedBall_zero_iff.mp hu).trans hR₁_gt1.le),
        hC₀_core_eq v ((mem_closedBall_zero_iff.mp hv).trans hR₁_gt1.le)] using hEq
    have hop := hg_open u hu v hv hne hEq_g
    have hu_ev : discCoreMap4D C₀.disc =ᶠ[𝓝 u] g := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hop.1))
      fun w hw => hC₀_core_eq w ((Metric.ball_subset_closedBall hw |> mem_closedBall_zero_iff.mp).trans hR₁_gt1.le)
    have hv_ev : discCoreMap4D C₀.disc =ᶠ[𝓝 v] g := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hop.2))
      fun w hw => hC₀_core_eq w ((Metric.ball_subset_closedBall hw |> mem_closedBall_zero_iff.mp).trans hR₁_gt1.le)
    have hfd_u : fderiv ℝ (chartAt Euc4 (discCoreMap4D C₀.disc u) ∘ discCoreMap4D C₀.disc) u =
        fderiv ℝ (chartAt Euc4 (g u) ∘ g) u := by rw [hu_ev.eq_of_nhds]; exact (hu_ev.fun_comp _).fderiv_eq
    have hfd_v : fderiv ℝ (chartAt Euc4 (discCoreMap4D C₀.disc u) ∘ discCoreMap4D C₀.disc) v =
        fderiv ℝ (chartAt Euc4 (g u) ∘ g) v := by rw [hu_ev.eq_of_nhds]; exact (hv_ev.fun_comp _).fderiv_eq
    intro _; dsimp only; rw [hfd_u, hfd_v]; exact hg_tr u hu v hv hne hEq_g
  · refine (hg_fin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))).subset ?_
    rintro ⟨u, v⟩ ⟨huv, hEq⟩
    refine ⟨u.2, v.2, fun h => huv (Subtype.ext h), ?_⟩
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core] at hEq; simp only [discCoreMap4D] at hEq
    rw [hC₀_core_eq u.1 ((mem_closedBall_zero_iff.mp u.2).trans hR₁_gt1.le),
      hC₀_core_eq v.1 ((mem_closedBall_zero_iff.mp v.2).trans hR₁_gt1.le)] at hEq
    exact hEq

end GenPosElim

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_disc_eliminate_bad_self_dp_rel_collar
#print axioms Poincare4DModern.Core.p1bStep2_smoothCap_of_rel_core_matching_collar
