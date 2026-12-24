import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_03A_FixedCompactHelpers

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 3A1): Fixed-Compact Self-Transversality Engine

Implements **Step 2a (`swarmV5M2_disc_make_self_transverse_fixCompact`)**: makes ANY regular
framed disc `D` 100% self-transverse via ONE `C¹`-small `collarShearDisc` perturbation fixing an
open neighborhood `V_fix ⊇ K_fix` and `{R ≤ ‖p.1‖}` verbatim, while preserving `ClosedAvoid`,
fixed-sphere transverse sign bijections, and keeping all self-double points inside `{‖x‖ < R ∧ x ∉ K_fix}`.

All declarations use strictly `[propext, Classical.choice, Quot.sound]` with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section FixedCompactSelfTransverse

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
set_option maxHeartbeats 2000000 in
/-- **Step 2a — Fixed-Compact Collar-Preserving Self-Transversality Engine**:
Makes ANY regular framed disc `D : CInfFramedDisc b` 100% self-transverse via ONE `C¹`-small
`collarShearDisc` perturbation fixing an open neighborhood `V_fix ⊇ K_fix` AND `{R ≤ ‖p.1‖}`
verbatim, preserving `ClosedAvoid` on `{‖x‖ < R ∧ x ∉ K_fix}`, fixed-sphere transverse sign
bijections, and keeping all self-double points inside `{‖x‖ < R ∧ x ∉ K_fix}`! -/
theorem swarmV5M2_disc_make_self_transverse_fixCompact
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    {mS : ℕ} (S : Fin mS → CInfFramedSphere M K_S)
    (D : CInfFramedDisc b)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    {K_fix : Set (Euc 2)} (hK_fix_cl : IsClosed K_fix)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix)
    {ClosedAvoid : Set M} (hCl_closed : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D.core x ∉ ClosedAvoid)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    {ε_bound : ℝ} (hε_bound : 0 < ε_bound) :
    ∃ (r₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R)
      (V_fix : Set (Euc 2)) (_hV_open : IsOpen V_fix) (_hK_sub_V : K_fix ⊆ V_fix)
      (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
      (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
      (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
      (∀ u ∈ V_fix, φ u = 0) ∧
      (∀ u : Euc 2, ‖φ u‖ < ε_bound ∧ ‖fderiv ℝ φ u‖ < ε_bound) ∧
      let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < R ∧ x.1 ∉ K_fix ∧ y.1 ∉ K_fix) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → x.1 ∉ K_fix → D'.core x ∉ ClosedAvoid) ∧
      (∀ l : Fin mS, ∃ e_S : {p : ClosedD2 × SphereS2 | D.core p.1 = (S l).core p.2} ≃
          {p : ClosedD2 × SphereS2 | D'.core p.1 = (S l).core p.2},
        ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D (S l) (e_S p).1.2)
            (e_S p).1.1.1 (sphereLocalCoord4D (e_S p).1.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) p.1.2)
            p.1.1.1 (sphereLocalCoord4D p.1.2)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δ_inj, hδ_inj_pos, ε_inj, hε_inj_pos, hinj⟩ := disc_uniform_local_inj D hD_bij
  let S_self : Set (ClosedD2 × ClosedD2) := {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ D.core p.1 = D.core p.2}
  have hS_self_cpt : IsCompact S_self :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      (isClosed_eq (D.core.continuous.comp continuous_fst) (D.core.continuous.comp continuous_snd))).isCompact
  let K_self : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => p.1.1) '' S_self
  have hK_self_cpt : IsCompact K_self := hS_self_cpt.image (continuous_subtype_val.comp continuous_fst)
  -- Degenerate case: `D` already has ZERO off-diagonal self-double points!
  by_cases hne_S : K_self.Nonempty
  swap
  · refine ⟨R / 2, half_pos hR_pos, by linarith, Set.univ, isOpen_univ, Set.subset_univ _,
      fun _ => 0, contDiff_const, fun _ _ => rfl, fun _ => by norm_num, fun _ _ => rfl,
      fun _ => by simp [fderiv_const_apply, hε_bound], ?_, ?_, ?_, ?_⟩
    · intro x y hne hEq
      have hcore : ∀ u : ClosedD2, (collarShearDisc D (half_pos hR_pos) (by linarith) hR_le (fun _ => 0)
          contDiff_const (fun _ _ => rfl) (fun _ => by norm_num) hD_bij).core u = D.core u := fun u => by
        rw [collarShearDisc_core_eq, swarmV5M2_disc_extMap_core_eq]
      rw [hcore x, hcore y] at hEq
      exact hD_self_central x y hne hEq
    · intro x y hne hEq
      have hcore : ∀ u : ClosedD2, (collarShearDisc D (half_pos hR_pos) (by linarith) hR_le (fun _ => 0)
          contDiff_const (fun _ _ => rfl) (fun _ => by norm_num) hD_bij).core u = D.core u := fun u => by
        rw [collarShearDisc_core_eq, swarmV5M2_disc_extMap_core_eq]
      rw [hcore x, hcore y] at hEq
      have hsep : δ_inj ≤ ‖x.1 - y.1‖ := by
        by_contra hlt; push Not at hlt
        exact hinj (fun _ => 0) contDiff_const (fun _ _ => by simp [hε_inj_pos])
          (fun _ _ => by simp [fderiv_const_apply, hε_inj_pos]) x y hlt hne
          (by rw [swarmV5M2_disc_extMap_core_eq, swarmV5M2_disc_extMap_core_eq]; exact hEq)
      exact False.elim (hne_S ⟨x.1, (x, y), ⟨hsep, hEq⟩, rfl⟩)
    · intro x hx1 hx2
      rw [collarShearDisc_core_eq, swarmV5M2_disc_extMap_core_eq]; exact hCl_avoid x hx1 hx2
    · intro l
      have hcore : ∀ u : ClosedD2, (collarShearDisc D (half_pos hR_pos) (by linarith) hR_le (fun _ => 0)
          contDiff_const (fun _ _ => rfl) (fun _ => by norm_num) hD_bij).core u = D.core u := fun u => by
        rw [collarShearDisc_core_eq, swarmV5M2_disc_extMap_core_eq]
      have hmap : discCoreMap4D (collarShearDisc D (half_pos hR_pos) (by linarith) hR_le (fun _ => 0)
          contDiff_const (fun _ _ => rfl) (fun _ => by norm_num) hD_bij) = discCoreMap4D D := by
        funext u; rw [collarShearDisc_discCoreMap4D_eq]; rfl
      refine ⟨Equiv.subtypeEquivRight (fun p => by simp only [Set.mem_ofPred_eq, hcore p.1]), fun p => by simp [hmap]⟩
  -- Nonempty case: cover `K_self` by finitely many balls `Metric.ball (c j) (ρ j)` avoiding `K_fix ∪ {R ≤ ‖u‖}`!
  let C_bad : Set (Euc 2) := K_fix ∪ {u : Euc 2 | R ≤ ‖u‖}
  have hCbad_cl : IsClosed C_bad := hK_fix_cl.union (isClosed_le continuous_const continuous_norm)
  have hKself_sub : ∀ u ∈ K_self, u ∈ C_badᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    have hne : p.1 ≠ p.2 := fun h => by
      have hge := hp.1; rw [h, sub_self, norm_zero] at hge; linarith
    have hc := hD_self_central p.1 p.2 hne hp.2
    rintro (h1 | h2)
    · exact hc.2.2.1 h1
    · exact not_lt.mpr h2 hc.1
  have hpt_ball : ∀ u : K_self, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ_inj / 8 ∧ Metric.closedBall u.1 (3 * ρ) ⊆ C_badᶜ := by
    intro u
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hCbad_cl.isOpen_compl u.1 (hKself_sub u.1 u.2)
    refine ⟨min (δ_inj / 8) (δ / 4), lt_min (by positivity) (by positivity), min_le_left _ _, fun w hw => ?_⟩
    exact hδ_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw)
      (by linarith [min_le_right (δ_inj / 8) (δ / 4)])))
  choose ρ_pt hρ_pt_pos hρ_pt_inj hρ_pt_sub using hpt_ball
  obtain ⟨t, ht_cov⟩ := hK_self_cpt.elim_finite_subcover
    (fun u : K_self => Metric.ball u.1 (ρ_pt u)) (fun _ => Metric.isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hρ_pt_pos ⟨u, hu⟩)⟩)
  let N : ℕ := Fintype.card t
  let eN : Fin N ≃ t := (Fintype.equivFin t).symm
  let c : Fin N → Euc 2 := fun j => (eN j).1.1
  let ρ : Fin N → ℝ := fun j => ρ_pt (eN j).1
  have hρ_pos : ∀ j, 0 < ρ j := fun j => hρ_pt_pos (eN j).1
  have hρ_inj : ∀ j, ρ j ≤ δ_inj / 8 := fun j => hρ_pt_inj (eN j).1
  have hρ_sub : ∀ j, Metric.closedBall (c j) (3 * ρ j) ⊆ C_badᶜ := fun j => hρ_pt_sub (eN j).1
  let U_buf : Set (Euc 2) := ⋃ j : Fin N, Metric.ball (c j) (ρ j)
  let K_supp : Set (Euc 2) := ⋃ j : Fin N, Metric.closedBall (c j) (3 * ρ j)
  have hUbuf_open : IsOpen U_buf := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hKself_sub_Ubuf : K_self ⊆ U_buf := fun u hu => by
    obtain ⟨b, hbt, hub⟩ := Set.mem_iUnion₂.mp (ht_cov hu)
    exact Set.mem_iUnion.mpr ⟨eN.symm ⟨b, hbt⟩, by simpa [c, ρ, Equiv.apply_symm_apply] using hub⟩
  have hUbuf_sub_Ksupp : U_buf ⊆ K_supp := Set.iUnion_mono fun j =>
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hρ_pos j]))
  have hKsupp_cpt : IsCompact K_supp := isCompact_iUnion fun j => isCompact_closedBall _ _
  have hKsupp_sub_compl : K_supp ⊆ C_badᶜ := Set.iUnion_subset hρ_sub
  have hKsupp_ne : K_supp.Nonempty := hne_S.mono (hKself_sub_Ubuf.trans hUbuf_sub_Ksupp)
  obtain ⟨u_max, hu_max_in, hu_max⟩ := hKsupp_cpt.exists_isMaxOn hKsupp_ne continuous_norm.continuousOn
  have hu_max_lt : ‖u_max‖ < R := by
    by_contra hge; push Not at hge; exact hKsupp_sub_compl hu_max_in (Or.inr hge)
  let r₀ : ℝ := max (R / 2) ((‖u_max‖ + R) / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hR_pos) (le_max_left _ _)
  have hr₀_lt : r₀ < R := max_lt (by linarith) (by linarith)
  have hKsupp_sub_r₀ : ∀ u ∈ K_supp, ‖u‖ ≤ r₀ := fun u hu =>
    (hu_max hu).trans ((by linarith : ‖u_max‖ ≤ (‖u_max‖ + R) / 2).trans (le_max_right _ _))
  let V_fix : Set (Euc 2) := K_suppᶜ
  have hVf_open : IsOpen V_fix := hKsupp_cpt.isClosed.isOpen_compl
  have hKf_sub_Vf : K_fix ⊆ V_fix := fun u hu hsupp => hKsupp_sub_compl hsupp (Or.inl hu)
  -- 1. `C⁰`-small threshold `ε_out` keeping all off-diagonal self-hits inside `U_buf × U_buf`!
  let K_out : Set (ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖ ∧ (p.1.1 ∉ U_buf ∨ p.2.1 ∉ U_buf)}
  have hK_out_cpt : IsCompact K_out :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      ((hUbuf_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_fst)).union
        (hUbuf_open.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)))).isCompact
  have hK_out_ne : ∀ z ∈ K_out, D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    rw [swarmV5M2_disc_extMap_core_eq, swarmV5M2_disc_extMap_core_eq] at hEq
    rcases hz.2 with h1 | h2
    · exact h1 (hKself_sub_Ubuf ⟨z, ⟨hz.1, hEq⟩, rfl⟩)
    · have hsep' : δ_inj ≤ ‖(z.2 : Euc 2) - (z.1 : Euc 2)‖ := by rw [norm_sub_rev]; exact hz.1
      exact h2 (hKself_sub_Ubuf ⟨(z.2, z.1), ⟨hsep', hEq.symm⟩, rfl⟩)
  obtain ⟨ε_out, hε_out_pos, hε_out_spec⟩ := swarmV5M2_compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_out_cpt hK_out_ne
  -- 2. `C⁰`-small threshold `ε_cl` preserving `ClosedAvoid` on `CB_supp := {x | x.1 ∈ K_supp}`!
  let CB_supp : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ K_supp}
  have hCB_cpt : IsCompact CB_supp := (hKsupp_cpt.isClosed.preimage continuous_subtype_val).isCompact
  have : CompactSpace CB_supp := isCompact_iff_compactSpace.mp hCB_cpt
  obtain ⟨ε_cl, hε_cl_pos, hε_cl_spec⟩ := swarmV5M2_compact_avoid_closed_of_c0_small
    (F := fun zv : CB_supp × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)))
    hCl_closed
    (fun x => by
      rw [swarmV5M2_disc_extMap_core_eq]
      have hc := hKsupp_sub_compl x.2
      exact hCl_avoid x.1 (lt_of_not_ge fun hge => hc (Or.inr hge)) (fun hk => hc (Or.inl hk)))
  -- 3. Stability thresholds for fixed spheres `S l`.
  choose _ ε_S hε_S_pos hstab_S using fun l : Fin mS =>
    swarmV5M2_collar_stability_sphere orient D hD_bij (S l) (hS_bdy l) (htransv_S l)
  obtain ⟨hε_S_all_pos, _, hε_S_all_le⟩ := swarmV5M2_finset_fold_min_pos (1 : ℝ) ε_S zero_lt_one hε_S_pos
  let ε_S_all : ℝ := Finset.univ.fold min (1 : ℝ) ε_S
  let ε_max : ℝ := min (min ε_bound (1 / 4)) (min (min ε_inj ε_out) (min ε_cl ε_S_all))
  have hε_max_pos : 0 < ε_max :=
    lt_min (lt_min hε_bound (by norm_num))
      (lt_min (lt_min hε_inj_pos hε_out_pos) (lt_min hε_cl_pos hε_S_all_pos))
  -- 4. Inductive construction of `φ_k` (`k ≤ N`) making `D` self-transverse on `⋃_{j < k} closedBall (c j) (ρ j)`!
  let P_cov (k : ℕ) : Set (ClosedD2 × ClosedD2) :=
    {p | (∃ j : Fin N, j.1 < k ∧ p.1.1 ∈ Metric.closedBall (c j) (ρ j)) ∧
      δ_inj ≤ ‖(p.1 : Euc 2) - (p.2 : Euc 2)‖}
  have hP_cpt : ∀ k : ℕ, IsCompact (P_cov k) := fun k => by
    have hcl1 : IsClosed {p : ClosedD2 × ClosedD2 | ∃ j : Fin N, j.1 < k ∧ p.1.1 ∈ Metric.closedBall (c j) (ρ j)} := by
      have hEq : {p : ClosedD2 × ClosedD2 | ∃ j : Fin N, j.1 < k ∧ p.1.1 ∈ Metric.closedBall (c j) (ρ j)} =
          ⋃ (j : {j : Fin N // j.1 < k}), (fun p : ClosedD2 × ClosedD2 => p.1.1) ⁻¹' Metric.closedBall (c j.1) (ρ j.1) := by
        ext p; simp
      rw [hEq]
      exact isClosed_iUnion_of_finite fun j =>
        Metric.isClosed_closedBall.preimage (continuous_subtype_val.comp continuous_fst)
    exact (hcl1.inter (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm))).isCompact
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (φ : Euc 2 → Euc 2), ContDiff ℝ ∞ φ ∧
        (∀ u ∈ V_fix, φ u = 0) ∧
        (∀ u : Euc 2, ‖φ u‖ < ε_max ∧ ‖fderiv ℝ φ u‖ < ε_max) ∧
        (∀ p ∈ P_cov k, IsManifoldTransverseAt 4
          (fun u => D.extMap (euc2ProdToEuc4 (u, φ u)))
          (fun v => D.extMap (euc2ProdToEuc4 (v, φ v))) p.1.1 p.2.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 0, contDiff_const, fun _ _ => rfl, fun _ => ?_, fun p hp => ?_⟩
      · simp [fderiv_const_apply, hε_max_pos]
      · rcases hp.1 with ⟨_, hlt, _⟩; exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k ih =>
      intro hk
      obtain ⟨φ, hφ_cd, hφ_Vf, hφ_bd, hφ_tr⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin N := ⟨k, hk⟩
      have hφ_supp_r₀ : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu =>
        hφ_Vf u (fun hsupp => not_le.mpr hu (hKsupp_sub_r₀ u hsupp))
      let shiftMap : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, φ (euc4FstCLM z) + euc4SndCLM z)
      let shiftInv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z - φ (euc4FstCLM z))
      have hsh_cd : ContDiff ℝ ∞ shiftMap := euc2ProdToEuc4CLM.contDiff.comp
        (euc4FstCLM.contDiff.prodMk ((hφ_cd.comp euc4FstCLM.contDiff).add euc4SndCLM.contDiff))
      have hshi_cd : ContDiff ℝ ∞ shiftInv := euc2ProdToEuc4CLM.contDiff.comp
        (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.sub (hφ_cd.comp euc4FstCLM.contDiff)))
      have hfst_eq : ∀ u v : Euc 2, euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := fun u v => by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsnd_eq : ∀ u v : Euc 2, euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := fun u v => by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsh_linv : ∀ z, shiftInv (shiftMap z) = z := fun z => by
        dsimp only [shiftInv, shiftMap]; rw [hfst_eq, hsnd_eq, add_sub_cancel_left]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      have hsh_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ shiftMap z) := fun z => by
        have hd1 := hsh_cd.differentiable (by simp) z
        have hd2 := hshi_cd.differentiable (by simp) (shiftMap z)
        have hleft : (fderiv ℝ shiftInv (shiftMap z)).comp (fderiv ℝ shiftMap z) =
            ContinuousLinearMap.id ℝ Euc4 := by
          have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
          rw [show shiftInv ∘ shiftMap = id from funext hsh_linv, fderiv_id] at hcomp; exact hcomp.symm
        have hinj_L : Function.Injective (fderiv ℝ shiftMap z) := fun v₁ v₂ hv => by
          have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hleft
          have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hleft
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
          rw [← h1, ← h2, hv]
        exact ⟨hinj_L, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_L⟩
      let G : Euc4 → M := D.extMap ∘ shiftMap
      have hG_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G := D.contMDiff_extMap.comp hsh_cd.contMDiff
      have hG_eq : ∀ u w : Euc 2, G (euc2ProdToEuc4 (u, w)) = D.extMap (euc2ProdToEuc4 (u, φ u + w)) := fun u w => by
        dsimp only [G, shiftMap, Function.comp_apply, euc4FstCLM, euc4SndCLM]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hG_0 : (fun u => G (euc2ProdToEuc4 (u, 0))) = fun u => D.extMap (euc2ProdToEuc4 (u, φ u)) := by
        funext u; rw [hG_eq, add_zero]
      have hG_bij : ∀ u ∈ Metric.closedBall (c j₀) (ρ j₀),
          Function.Bijective (fderiv ℝ (chartAt Euc4 (G (euc2ProdToEuc4 (u, 0))) ∘ G)
            (euc2ProdToEuc4 (u, 0))) := fun u hu => by
        have hu_Ksupp : u ∈ K_supp := Set.mem_iUnion.mpr ⟨j₀,
          Metric.closedBall_subset_closedBall (by linarith [hρ_pos j₀]) hu⟩
        have hu1 : ‖u‖ ≤ 1 := (hKsupp_sub_r₀ u hu_Ksupp).trans (hr₀_lt.le.trans hR_le)
        have hφu1 : ‖φ u‖ ≤ 1 := by
          have h1 := (hφ_bd u).1.le.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
        let p_h : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨φ u, mem_closedBall_zero_iff.mpr hφu1⟩)
        have hsh_eq : shiftMap (euc2ProdToEuc4 (u, 0)) = handleToEuc4 p_h := by
          dsimp only [shiftMap, handleToEuc4, p_h, euc4FstCLM, euc4SndCLM]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hpt : G (euc2ProdToEuc4 (u, 0)) = D.extMap (handleToEuc4 p_h) := congrArg D.extMap hsh_eq
        let e := chartAt Euc4 (G (euc2ProdToEuc4 (u, 0)))
        have hdD : DifferentiableAt ℝ (e ∘ D.extMap) (shiftMap (euc2ProdToEuc4 (u, 0))) :=
          (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
            (mem_chart_source Euc4 _)).comp _ D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        have hcomp := (hdD.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
          (hsh_cd.differentiable (by simp) _).hasFDerivAt).fderiv
        change Function.Bijective (fderiv ℝ ((e ∘ D.extMap) ∘ shiftMap) (euc2ProdToEuc4 (u, 0)))
        have he_eq : e = chartAt Euc4 (D.extMap (handleToEuc4 p_h)) := congrArg (chartAt Euc4) hpt
        rw [hcomp, hsh_eq, he_eq]
        exact (hD_bij p_h).comp (hsh_bij (euc2ProdToEuc4 (u, 0)))
      obtain ⟨ε_prev, hε_prev_pos, hε_prev_spec⟩ :=
        swarmV5M2_transverse_open_c1_compact orient hG_sm (hP_cpt k) (by simpa [hG_0] using hφ_tr)
      have hroom_ex : ∃ ε_rem : ℝ, 0 < ε_rem ∧
          ∀ u : Euc 2, ‖φ u‖ + ε_rem ≤ ε_max ∧ ‖fderiv ℝ φ u‖ + ε_rem ≤ ε_max := by
        let K_b : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (r₀ + 1)
        have hKb_ne : K_b.Nonempty := ⟨0, mem_closedBall_self (by linarith)⟩
        obtain ⟨u₀, _, hu₀⟩ := (isCompact_closedBall (0 : Euc 2) (r₀ + 1)).exists_isMaxOn hKb_ne
          hφ_cd.continuous.norm.continuousOn
        obtain ⟨u₁, _, hu₁⟩ := (isCompact_closedBall (0 : Euc 2) (r₀ + 1)).exists_isMaxOn hKb_ne
          ((hφ_cd.continuous_fderiv (by simp)).norm).continuousOn
        let ε_rem : ℝ := min ((ε_max - ‖φ u₀‖) / 2) ((ε_max - ‖fderiv ℝ φ u₁‖) / 2)
        have hrem_pos : 0 < ε_rem := lt_min (by linarith [(hφ_bd u₀).1]) (by linarith [(hφ_bd u₁).2])
        refine ⟨ε_rem, hrem_pos, fun u => ?_⟩
        by_cases hu : u ∈ K_b
        · have h0 : ‖φ u‖ ≤ ‖φ u₀‖ := hu₀ hu
          have h1 : ‖fderiv ℝ φ u‖ ≤ ‖fderiv ℝ φ u₁‖ := hu₁ hu
          have hr0 : ε_rem ≤ (ε_max - ‖φ u₀‖) / 2 := min_le_left _ _
          have hr1 : ε_rem ≤ (ε_max - ‖fderiv ℝ φ u₁‖) / 2 := min_le_right _ _
          exact ⟨by linarith [(hφ_bd u₀).1], by linarith [(hφ_bd u₁).2]⟩
        · have hgt : r₀ < ‖u‖ := by
            have : r₀ + 1 < ‖u‖ := by simpa [K_b, Metric.mem_closedBall, dist_zero_right] using hu
            linarith
          have h0 : φ u = 0 := hφ_supp_r₀ u hgt
          have hev : φ =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
            exact hφ_supp_r₀ w hw
          have h1 : fderiv ℝ φ u = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          have hr0 : ε_rem ≤ (ε_max - ‖φ u₀‖) / 2 := min_le_left _ _
          simp only [h0, h1, norm_zero, zero_add]
          exact ⟨by linarith [norm_nonneg (φ u₀), (hφ_bd u₀).1], by linarith [norm_nonneg (φ u₀), (hφ_bd u₀).1]⟩
      obtain ⟨ε_rem, hε_rem_pos, hε_rem_spec⟩ := hroom_ex
      let ε_step : ℝ := min ε_prev ε_rem
      have hε_step_pos : 0 < ε_step := lt_min hε_prev_pos hε_rem_pos
      have h3ρ_pos : 0 < 3 * ρ j₀ := by linarith [hρ_pos j₀]
      obtain ⟨B_bump, hB_pos, hB_le⟩ := radialBump2D_fderiv_bounded (c j₀) h3ρ_pos
      let η : ℝ := min ε_step (ε_step / (B_bump + 1))
      have hη_pos : 0 < η := lt_min hε_step_pos (div_pos hε_step_pos (by linarith))
      let V0 : Set (Euc 2) := OpenD2 \ Metric.closedBall (c j₀) (3 * ρ j₀)
      obtain ⟨cv, hcv_lt, hcv_tr, _⟩ := exists_small_normal_shift_transverse_and_avoiding
        hG_sm (isCompact_closedBall (c j₀) (ρ j₀)) hG_bij
        (m := 1) (V := fun _ => V0) (surf := fun _ => fun u => G (euc2ProdToEuc4 (u, 0)))
        (fun _ => Metric.isOpen_ball.sdiff Metric.isClosed_closedBall)
        (fun _ => (hG_sm.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
        Set.finite_empty hη_pos
      let ψ : Euc 2 → Euc 2 := fun u => radialBump2D (c j₀) (3 * ρ j₀) u • cv
      have hψ_cd : ContDiff ℝ ∞ ψ := (radialBump2D_contDiff (c j₀) (3 * ρ j₀)).smul contDiff_const
      have hψ_Vf : ∀ u ∈ V_fix, ψ u = 0 := fun u hu => by
        have hgt : 3 * ρ j₀ < ‖u - c j₀‖ := by
          by_contra hle; push Not at hle
          exact hu (Set.mem_iUnion.mpr ⟨j₀, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩)
        simp only [ψ, radialBump2D_zero_of_ge h3ρ_pos (by linarith : (3 / 4 : ℝ) * (3 * ρ j₀) ≤ ‖u - c j₀‖), zero_smul]
      have hψ_bd : ∀ u : Euc 2, ‖ψ u‖ < ε_step ∧ ‖fderiv ℝ ψ u‖ < ε_step := fun u => by
        constructor
        · have hIcc := radialBump2D_mem_Icc (c j₀) (3 * ρ j₀) u
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
          have hc1 : ‖cv‖ < ε_step := lt_of_lt_of_le hcv_lt (min_le_left _ _)
          nlinarith [norm_nonneg cv]
        · have h1 := swarmV5M2_fderiv_smul_const_norm_le (radialBump2D_contDiff (c j₀) (3 * ρ j₀)) cv u
          have hc2 : ‖cv‖ < ε_step / (B_bump + 1) := lt_of_lt_of_le hcv_lt (min_le_right _ _)
          have hB1 : 0 < B_bump + 1 := by linarith
          calc ‖fderiv ℝ ψ u‖ ≤ ‖fderiv ℝ (radialBump2D (c j₀) (3 * ρ j₀)) u‖ * ‖cv‖ := h1
            _ ≤ B_bump * ‖cv‖ := mul_le_mul_of_nonneg_right (hB_le u) (norm_nonneg cv)
            _ ≤ (B_bump + 1) * ‖cv‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg cv)
            _ < (B_bump + 1) * (ε_step / (B_bump + 1)) := mul_lt_mul_of_pos_left hc2 hB1
            _ = ε_step := mul_div_cancel₀ _ hB1.ne'
      let φ' : Euc 2 → Euc 2 := fun u => φ u + ψ u
      have hφ'_cd : ContDiff ℝ ∞ φ' := hφ_cd.add hψ_cd
      have hφ'_Vf : ∀ u ∈ V_fix, φ' u = 0 := fun u hu => by simp [φ', hφ_Vf u hu, hψ_Vf u hu]
      have hφ'_bd : ∀ u : Euc 2, ‖φ' u‖ < ε_max ∧ ‖fderiv ℝ φ' u‖ < ε_max := fun u => by
        have hrm := hε_rem_spec u
        have hψ0 : ‖ψ u‖ < ε_rem := lt_of_lt_of_le (hψ_bd u).1 (min_le_right _ _)
        have hψ1 : ‖fderiv ℝ ψ u‖ < ε_rem := lt_of_lt_of_le (hψ_bd u).2 (min_le_right _ _)
        refine ⟨(norm_add_le (φ u) (ψ u)).trans_lt (by linarith), ?_⟩
        have hfd : fderiv ℝ φ' u = fderiv ℝ φ u + fderiv ℝ ψ u :=
          ((hφ_cd.differentiable (by simp) u).hasFDerivAt.add
            (hψ_cd.differentiable (by simp) u).hasFDerivAt).fderiv
        rw [hfd]; exact (norm_add_le _ _).trans_lt (by linarith)
      refine ⟨φ', hφ'_cd, hφ'_Vf, hφ'_bd, fun p hp => ?_⟩
      rcases hp.1 with ⟨j, hj_lt, hp1_mem⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hj_prev | hj_eq
      · have hprev := hε_prev_spec ψ hψ_cd
          (fun u => ⟨lt_of_lt_of_le (hψ_bd u).1 (min_le_left _ _),
            lt_of_lt_of_le (hψ_bd u).2 (min_le_left _ _)⟩)
          p ⟨⟨j, hj_prev, hp1_mem⟩, hp.2⟩
        simpa only [hG_eq, φ'] using hprev
      · have hj_is : j = j₀ := Fin.ext hj_eq; subst hj_is
        intro hEq
        have hp2_Ubuf : p.2.1 ∈ U_buf := by
          by_contra hnot
          exact hε_out_spec p ⟨hp.2, Or.inr hnot⟩ (φ' p.1.1) (φ' p.2.1)
            (lt_of_lt_of_le (hφ'_bd p.1.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            (lt_of_lt_of_le (hφ'_bd p.2.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
            hEq
        have hp2_lt : ‖(p.2 : Euc 2)‖ < 1 :=
          lt_of_le_of_lt (hKsupp_sub_r₀ p.2.1 (hUbuf_sub_Ksupp hp2_Ubuf)) (hr₀_lt.trans_le hR_le)
        have hp2_gt : 3 * ρ j₀ < ‖p.2.1 - c j₀‖ := by
          have h1 : ‖p.1.1 - c j₀‖ ≤ ρ j₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp1_mem
          have htri := norm_add_le (p.1.1 - c j₀) (c j₀ - p.2.1)
          rw [sub_add_sub_cancel, norm_sub_rev (c j₀) p.2.1] at htri
          linarith [hp.2, hρ_inj j₀]
        have hp2_V0 : p.2.1 ∈ V0 := ⟨mem_ball_zero_iff.mpr hp2_lt, by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact not_le.mpr hp2_gt⟩
        have hev1 : (fun u => D.extMap (euc2ProdToEuc4 (u, φ' u))) =ᶠ[𝓝 p.1.1]
            fun u => G (euc2ProdToEuc4 (u, cv)) := by
          have hlt1 : ‖p.1.1 - c j₀‖ < (3 / 2 : ℝ) * ρ j₀ := by
            have h1 : ‖p.1.1 - c j₀‖ ≤ ρ j₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp1_mem
            linarith [hρ_pos j₀]
          filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt1]
            with u hu
          dsimp only [Pi.sub_apply, id_eq] at hu
          rw [hG_eq]; congr 2; dsimp only [φ', ψ]
          rw [radialBump2D_one_of_le h3ρ_pos (by linarith : ‖u - c j₀‖ ≤ (3 * ρ j₀) / 2), one_smul]
        have hev2 : (fun v => D.extMap (euc2ProdToEuc4 (v, φ' v))) =ᶠ[𝓝 p.2.1]
            fun v => G (euc2ProdToEuc4 (v, 0)) := by
          filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hp2_gt]
            with v hv
          dsimp only [Pi.sub_apply, id_eq] at hv
          rw [hG_eq, add_zero]; congr 2; dsimp only [φ', ψ]
          rw [radialBump2D_zero_of_ge h3ρ_pos (by linarith : (3 / 4 : ℝ) * (3 * ρ j₀) ≤ ‖v - c j₀‖),
            zero_smul, add_zero]
        have hEqG : G (euc2ProdToEuc4 (p.1.1, cv)) = G (euc2ProdToEuc4 (p.2.1, 0)) :=
          (hev1.self_of_nhds).symm.trans (hEq.trans hev2.self_of_nhds)
        have htrG := hcv_tr 0 p.1.1 hp1_mem p.2.1 hp2_V0 hEqG
        let e := chartAt Euc4 (D.extMap (euc2ProdToEuc4 (p.1.1, φ' p.1.1)))
        have he_eq : e = chartAt Euc4 (G (euc2ProdToEuc4 (p.1.1, cv))) := congrArg (chartAt Euc4) hev1.self_of_nhds
        change LinearMap.range (fderiv ℝ (e ∘ fun u => D.extMap (euc2ProdToEuc4 (u, φ' u))) p.1.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e ∘ fun v => D.extMap (euc2ProdToEuc4 (v, φ' v))) p.2.1).toLinearMap = ⊤
        rw [(hev1.fun_comp e).fderiv_eq, (hev2.fun_comp e).fderiv_eq, he_eq]; exact htrG
  obtain ⟨φ, hφ_cd, hφ_Vf, hφ_bd, hφ_tr⟩ := hind N le_rfl
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu =>
    hφ_Vf u (fun hsupp => not_le.mpr hu (hKsupp_sub_r₀ u hsupp))
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u =>
    (hφ_bd u).1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hφ_eb : ∀ u : Euc 2, ‖φ u‖ < ε_bound ∧ ‖fderiv ℝ φ u‖ < ε_bound := fun u =>
    ⟨lt_of_lt_of_le (hφ_bd u).1 ((min_le_left _ _).trans (min_le_left _ _)),
     lt_of_lt_of_le (hφ_bd u).2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm hD_bij
  have hD'_core := collarShearDisc_core_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm hD_bij
  have hD'_map := collarShearDisc_discCoreMap4D_eq D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm hD_bij
  have hD'_sep : ∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → δ_inj ≤ ‖x.1 - y.1‖ := fun x y hne hEq => by
    by_contra hlt; push Not at hlt
    rw [hD'_core x, hD'_core y] at hEq
    exact hinj φ hφ_cd
      (fun u _ => lt_of_lt_of_le (hφ_bd u).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (fun u _ => lt_of_lt_of_le (hφ_bd u).2 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      x y hlt hne hEq
  have hD'_buf : ∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → x.1 ∈ U_buf ∧ y.1 ∈ U_buf := fun x y hne hEq => by
    have hsep := hD'_sep x y hne hEq
    rw [hD'_core x, hD'_core y] at hEq
    refine ⟨?_, ?_⟩
    · by_contra hnot
      exact hε_out_spec (x, y) ⟨hsep, Or.inl hnot⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_bd x.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        (lt_of_lt_of_le (hφ_bd y.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hEq
    · by_contra hnot
      exact hε_out_spec (x, y) ⟨hsep, Or.inr hnot⟩ (φ x.1) (φ y.1)
        (lt_of_lt_of_le (hφ_bd x.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        (lt_of_lt_of_le (hφ_bd y.1).1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hEq
  refine ⟨r₀, hr₀_pos, hr₀_lt, V_fix, hVf_open, hKf_sub_Vf, φ, hφ_cd, hφ_supp, hφ_norm, hφ_Vf, hφ_eb, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    obtain ⟨hxU, hyU⟩ := hD'_buf x y hne hEq
    have hxC := hKsupp_sub_compl (hUbuf_sub_Ksupp hxU)
    have hyC := hKsupp_sub_compl (hUbuf_sub_Ksupp hyU)
    exact ⟨lt_of_not_ge fun h => hxC (Or.inr h), lt_of_not_ge fun h => hyC (Or.inr h),
      fun h => hxC (Or.inl h), fun h => hyC (Or.inl h)⟩
  · intro x y hne hEq
    have hsep := hD'_sep x y hne hEq
    obtain ⟨hxU, _⟩ := hD'_buf x y hne hEq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
    have htr := hφ_tr (x, y) ⟨⟨j, j.2, Metric.ball_subset_closedBall hj⟩, hsep⟩
    have hEq' : discCoreMap4D D' x.1 = discCoreMap4D D' y.1 := by
      rw [hD'_map]; dsimp only; rw [← hD'_core x, ← hD'_core y]; exact hEq
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq', hD'_map]; exact htr
  · intro x hx1 hx2
    by_cases hsupp : x.1 ∈ K_supp
    · rw [hD'_core x]
      exact hε_cl_spec ⟨x, hsupp⟩ (φ x.1)
        (lt_of_lt_of_le (hφ_bd x.1).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · rw [hD'_core x, hφ_Vf x.1 hsupp, swarmV5M2_disc_extMap_core_eq]; exact hCl_avoid x hx1 hx2
  · intro l
    exact hstab_S l hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_norm fun u _ =>
      ⟨lt_of_lt_of_le (hφ_bd u).1 (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l)),
       lt_of_lt_of_le (hφ_bd u).2 (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hε_S_all_le l))⟩

end FixedCompactSelfTransverse

end Poincare4DModern.Core
