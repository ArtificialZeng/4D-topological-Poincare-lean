import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2B2a_CutoffCrossGenericEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B2_ContractionAndHomotopy4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 2C0a) — 2-Parameter Constant-Offset Disc Transverse Stability

Spec-independent analytic engine producing finite pairwise-disjoint stability boxes, unique
sign-preserving transverse intersections under 2-parameter constant normal shifts `(w₁, w₂)`,
and local convex chart-ball `SwarmW09BSegHomotopy` fillers avoiding closed `Obs`:
- `swarmW13_part2C_compact_compl_disj_c0`
- `swarmW13_part2C_disc_framing_diag_inj`
- `swarmW13_part2C_exists_small_convex_chartBall`
- `swarmW13_part2C_twoDisc_constOffset_stability_ne`
- `swarmW13_part2C_twoDisc_constOffset_stability_self`

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SmallEpsStability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compact non-intersection persists under uniformly small normal shifts `(w₁, w₂)`. -/
lemma swarmW13_part2C_compact_compl_disj_c0
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₁ : X × Euc 2 → M} {F₂ : Y × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {K_XY : Set (X × Y)} (hK : IsCompact K_XY)
    (h0 : ∀ z ∈ K_XY, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K_XY, ∀ w₁ w₂ : Euc 2, ‖w₁‖ < ε → ‖w₂‖ < ε →
      F₁ (z.1, w₁) ≠ F₂ (z.2, w₂) := by
  classical
  let G : (X × Y) × (Euc 2 × Euc 2) → M × M := fun p => (F₁ (p.1.1, p.2.1), F₂ (p.1.2, p.2.2))
  have hG : Continuous G :=
    (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have hopen : IsOpen (G ⁻¹' (Set.diagonal M)ᶜ) := isClosed_diagonal.isOpen_compl.preimage hG
  have hpt : ∀ z ∈ K_XY, ∃ (U : Set (X × Y)) (δ : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < δ ∧
      ∀ w ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < δ → ‖v₂‖ < δ → F₁ (w.1, v₁) ≠ F₂ (w.2, v₂) := fun z hz => by
    obtain ⟨U, V, hU, hV, hzU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen z ((0 : Euc 2), (0 : Euc 2)) (h0 z hz)
    obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hV (0, 0) h0V
    refine ⟨U, δ, hU, hzU, hδ0, fun w hw v₁ v₂ hv₁ hv₂ => ?_⟩
    have hv : (v₁, v₂) ∈ V := hδV (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hv₁ hv₂))
    exact hUV (show (w, (v₁, v₂)) ∈ U ×ˢ V from ⟨hw, hv⟩)
  choose U δ hU hzU hδ0 hspec using fun z : K_XY => hpt z.1 z.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun z _ => hδ0 z,
      fun z hz v₁ v₂ hv₁ hv₂ => ?_⟩
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht hz)
    exact hspec w z hzw v₁ v₂ (lt_of_lt_of_le hv₁ (Finset.inf'_le δ hwt))
      (lt_of_lt_of_le hv₂ (Finset.inf'_le δ hwt))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun z hz _ _ _ _ => by have := ht hz; simp [hne] at this⟩

omit [SecondCountableTopology M] in
/-- Uniform near-diagonal injectivity of `D.framing` near the core `ClosedD2 × {0}`. -/
lemma swarmW13_part2C_disc_framing_diag_inj
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u₁ u₂ w₁ w₂ : ClosedD2),
        dist u₁.1 u₂.1 < δ → ‖(w₁ : Euc 2)‖ < δ → ‖(w₂ : Euc 2)‖ < δ →
        D.framing (u₁, w₁) = D.framing (u₂, w₂) → u₁ = u₂ ∧ w₁ = w₂ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hloc : ∀ u : ClosedD2, ∃ r : ℝ, 0 < r ∧
      ∀ (a₁ a₂ w₁ w₂ : ClosedD2),
        dist a₁.1 u.1 < r → dist a₂.1 u.1 < r → ‖(w₁ : Euc 2)‖ < r → ‖(w₂ : Euc 2)‖ < r →
        D.framing (a₁, w₁) = D.framing (a₂, w₂) → a₁ = a₂ ∧ w₁ = w₂ := fun u => by
    obtain ⟨U, hU, hInj⟩ := D.locally_injective (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr_pos, fun a₁ a₂ w₁ w₂ ha₁ ha₂ hw₁ hw₂ hEq => ?_⟩
    have hm1 : (a₁, w₁) ∈ U := hr_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_zero_right]; exact max_lt ha₁ hw₁))
    have hm2 : (a₂, w₂) ∈ U := hr_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_zero_right]; exact max_lt ha₂ hw₂))
    have hp := hInj hm1 hm2 hEq
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  choose r hr_pos hr_inj using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun u : ClosedD2 => Metric.ball u (r u / 2))
    (fun _ => Metric.isOpen_ball)
    (fun u _ => Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos (hr_pos u))⟩)
  have hne : t.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ht (Set.mem_univ (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)); simp [h] at this
  refine ⟨t.inf' hne (fun u => r u / 2),
    (Finset.lt_inf'_iff hne).mpr fun u _ => half_pos (hr_pos u),
    fun u₁ u₂ w₁ w₂ h12 hw₁ hw₂ hEq => ?_⟩
  obtain ⟨u₀, hu₀t, hu₁_b⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ u₁))
  have hδ_le : t.inf' hne (fun u => r u / 2) ≤ r u₀ / 2 := Finset.inf'_le _ hu₀t
  have hr0 : 0 < r u₀ := hr_pos u₀
  have h1 : dist u₁.1 u₀.1 < r u₀ / 2 := by simpa [Metric.mem_ball, Subtype.dist_eq] using hu₁_b
  have h2 : dist u₂.1 u₀.1 < r u₀ :=
    (dist_triangle u₂.1 u₁.1 u₀.1).trans_lt (by rw [dist_comm u₂.1 u₁.1]; linarith)
  exact hr_inj u₀ u₁ u₂ w₁ w₂ (by linarith) h2 (by linarith) (by linarith) hEq

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Local convex chart ball around `m₀ ∉ Obs` avoiding closed `Obs` with control diameter `η_loc`. -/
lemma swarmW13_part2C_exists_small_convex_chartBall
    {r : M → HalfLine} (hr_cont : Continuous r) {η_loc : ControlRadius}
    {Obs : Set M} (hObs : IsClosed Obs) {m₀ : M} (hm₀ : m₀ ∉ Obs) :
    ∃ (R : ℝ), 0 < R ∧
      Metric.closedBall (chartAt Euc4 m₀ m₀) R ⊆ (chartAt Euc4 m₀).target ∧
      Disjoint ((chartAt Euc4 m₀).symm '' Metric.closedBall (chartAt Euc4 m₀ m₀) R) Obs ∧
      HasControlDiameter r η_loc
        ((chartAt Euc4 m₀).symm '' Metric.closedBall (chartAt Euc4 m₀ m₀) R) := by
  let e := chartAt Euc4 m₀
  let y₀ : Euc4 := e m₀
  have hη₀ : 0 < η_loc (r m₀) := η_loc.pos (r m₀)
  let V : Set M := Obsᶜ ∩ {m : M | η_loc (r m₀) / 2 < η_loc (r m) ∧ dist (r m) (r m₀) < η_loc (r m₀) / 4}
  have hV_open : IsOpen V :=
    hObs.isOpen_compl.inter
      ((isOpen_lt continuous_const (η_loc.continuous_toFun.comp hr_cont)).inter
        (isOpen_lt (hr_cont.dist continuous_const) continuous_const))
  have hm₀_V : m₀ ∈ V := ⟨hm₀, by linarith, by rw [dist_self]; positivity⟩
  have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hy₀_in : y₀ ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨mem_chart_target Euc4 m₀, by simpa [y₀, e, e.left_inv (mem_chart_source Euc4 m₀)] using hm₀_V⟩
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀_in
  have hcl_sub : Metric.closedBall y₀ (R₀ / 2) ⊆ e.target ∩ e.symm ⁻¹' V :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀_pos)).trans hR₀_sub
  refine ⟨R₀ / 2, half_pos hR₀_pos, hcl_sub.trans Set.inter_subset_left, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hO; exact (hcl_sub hy).2.1 hO
  · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    have h1 := (hcl_sub hy₁).2.2; have h2 := (hcl_sub hy₂).2.2
    have htri := dist_triangle (r (e.symm y₁)) (r m₀) (r (e.symm y₂))
    rw [dist_comm (r m₀)] at htri; linarith [h1.1, h1.2, h2.2]

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private def part2C_chartBall_homotopy
    {m₀ : M} {R : ℝ} (hR_tgt : Metric.closedBall (chartAt Euc4 m₀ m₀) R ⊆ (chartAt Euc4 m₀).target)
    (α β : C(Set.Icc (0 : ℝ) 1, M))
    (hα : ∀ t, α t ∈ (chartAt Euc4 m₀).source ∧
      chartAt Euc4 m₀ (α t) ∈ Metric.closedBall (chartAt Euc4 m₀ m₀) R)
    (hβ : ∀ t, β t ∈ (chartAt Euc4 m₀).source ∧
      chartAt Euc4 m₀ (β t) ∈ Metric.closedBall (chartAt Euc4 m₀ m₀) R)
    (h0 : α swarmUnitI0 = β swarmUnitI0) (h1 : α swarmUnitI1 = β swarmUnitI1) :
    {H : SwarmW09BSegHomotopy M α β //
      Set.range H.toContinuousMap ⊆
        (chartAt Euc4 m₀).symm '' Metric.closedBall (chartAt Euc4 m₀ m₀) R} := by
  let e := chartAt Euc4 m₀
  let y₀ := e m₀
  have hαe_cont : Continuous (fun t => e (α t)) :=
    e.continuousOn.comp_continuous α.continuous (fun t => (hα t).1)
  have hβe_cont : Continuous (fun t => e (β t)) :=
    e.continuousOn.comp_continuous β.continuous (fun t => (hβ t).1)
  let hEuc : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Euc4 :=
    fun p => (1 - p.1.1) • e (α p.2) + p.1.1 • e (β p.2)
  have hEuc_cont : Continuous hEuc :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hαe_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hβe_cont.comp continuous_snd))
  have hEuc_mem : ∀ p, hEuc p ∈ Metric.closedBall y₀ R := fun p =>
    (convex_closedBall y₀ R) (hα p.2).2 (hβ p.2).2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)
  let H : SwarmW09BSegHomotopy M α β := {
    toContinuousMap := ⟨fun p => e.symm (hEuc p),
      e.continuousOn_symm.comp_continuous hEuc_cont (fun p => hR_tgt (hEuc_mem p))⟩
    top_eq := fun t => by
      change e.symm ((1 - (0 : ℝ)) • e (α t) + (0 : ℝ) • e (β t)) = α t
      simp [e.left_inv (hα t).1]
    bot_eq := fun t => by
      change e.symm ((1 - (1 : ℝ)) • e (α t) + (1 : ℝ) • e (β t)) = β t
      simp [e.left_inv (hβ t).1]
    left_eq := fun s => by
      change e.symm ((1 - s.1) • e (α swarmUnitI0) + s.1 • e (β swarmUnitI0)) = α swarmUnitI0
      rw [← h0, ← add_smul, sub_add_cancel, one_smul, e.left_inv (hα swarmUnitI0).1]
    right_eq := fun s => by
      change e.symm ((1 - s.1) • e (α swarmUnitI1) + s.1 • e (β swarmUnitI1)) = α swarmUnitI1
      rw [← h1, ← add_smul, sub_add_cancel, one_smul, e.left_inv (hα swarmUnitI1).1] }
  exact ⟨H, by rintro _ ⟨p, rfl⟩; exact ⟨hEuc p, hEuc_mem p, rfl⟩⟩

omit [SecondCountableTopology M] in
private lemma part2C_perHit_constOffset
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr_cont : Continuous r) {η_loc : ControlRadius}
    {Obs K : Set M} (hObs : IsClosed Obs)
    {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    {r₁ r₂ : ℝ} (hr₁_le : r₁ ≤ 1) (hr₂_le : r₂ ≤ 1)
    (p : ClosedD2 × ClosedD2)
    (hp_eq : D₁.core p.1 = D₂.core p.2)
    (hp_int : ‖(p.1 : Euc 2)‖ < r₁ ∧ ‖(p.2 : Euc 2)‖ < r₂)
    (hp_tr : IsManifoldTransverseAt 4 (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1 p.2.1)
    (hp_obs : D₁.core p.1 ∉ Obs)
    {ρ_cap : ℝ} (hρ_cap : 0 < ρ_cap) :
    ∃ (ρ ε R : ℝ), 0 < ρ ∧ ρ ≤ ρ_cap ∧ 0 < ε ∧ 0 < R ∧
      ‖(p.1 : Euc 2)‖ + ρ < r₁ ∧ ‖(p.2 : Euc 2)‖ + ρ < r₂ ∧
      Metric.closedBall (chartAt Euc4 (D₁.core p.1) (D₁.core p.1)) R ⊆ (chartAt Euc4 (D₁.core p.1)).target ∧
      Disjoint ((chartAt Euc4 (D₁.core p.1)).symm '' Metric.closedBall (chartAt Euc4 (D₁.core p.1) (D₁.core p.1)) R) Obs ∧
      HasControlDiameter r η_loc
        ((chartAt Euc4 (D₁.core p.1)).symm '' Metric.closedBall (chartAt Euc4 (D₁.core p.1) (D₁.core p.1)) R) ∧
      (∀ (u₁ w₁ : ClosedD2), u₁.1 ∈ Metric.closedBall p.1.1 ρ → ‖(w₁ : Euc 2)‖ < ε →
        D₁.framing (u₁, w₁) ∈ (chartAt Euc4 (D₁.core p.1)).source ∧
        chartAt Euc4 (D₁.core p.1) (D₁.framing (u₁, w₁)) ∈
          Metric.closedBall (chartAt Euc4 (D₁.core p.1) (D₁.core p.1)) R) ∧
      (∀ (u₂ w₂ : ClosedD2), u₂.1 ∈ Metric.closedBall p.2.1 ρ → ‖(w₂ : Euc 2)‖ < ε →
        D₂.framing (u₂, w₂) ∈ (chartAt Euc4 (D₁.core p.1)).source ∧
        chartAt Euc4 (D₁.core p.1) (D₂.framing (u₂, w₂)) ∈
          Metric.closedBall (chartAt Euc4 (D₁.core p.1) (D₁.core p.1)) R) ∧
      (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < ε → ‖(w₂ : Euc 2)‖ < ε →
        ∃ (u₁ u₂ : ClosedD2),
          u₁.1 ∈ Metric.ball p.1.1 ρ ∧ u₂.1 ∈ Metric.ball p.2.1 ρ ∧
          D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) ∧
          manifoldTransverseSign4D orient
            (fun x => D₁.extMap (euc2ProdToEuc4 (x, w₁.1)))
            (fun y => D₂.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1 p.2.1 ∧
          ∀ (v₁ v₂ : ClosedD2),
            v₁.1 ∈ Metric.closedBall p.1.1 ρ → v₂.1 ∈ Metric.closedBall p.2.1 ρ →
            D₁.framing (v₁, w₁) = D₂.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂) := by
  let m₀ := D₁.core p.1
  let e := chartAt Euc4 m₀
  obtain ⟨R, hR_pos, hR_tgt, hR_obs, hR_sm⟩ :=
    swarmW13_part2C_exists_small_convex_chartBall hr_cont hObs hp_obs
  have hEq_euc : D₁.extMap (euc2ProdToEuc4 (p.1.1, 0)) = D₂.extMap (euc2ProdToEuc4 (p.2.1, 0)) := by
    rw [swarmW13_disc_extMap_core D₁ p.1, swarmW13_disc_extMap_core D₂ p.2]; exact hp_eq
  have hsgn_ne := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_euc).mpr hp_tr
  obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
    local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
      D₁.contMDiff_extMap D₂.contMDiff_extMap hEq_euc hsgn_ne
  let W_ch : Set M := e.source ∩ e ⁻¹' Metric.ball (e m₀) R
  have hWch_open : IsOpen W_ch := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hm₀_W : m₀ ∈ W_ch := ⟨mem_chart_source Euc4 m₀, Metric.mem_ball_self hR_pos⟩
  have h1_at : D₁.extMap (euc2ProdToEuc4 (p.1.1, 0)) ∈ W_ch := by
    rw [swarmW13_disc_extMap_core D₁ p.1]; exact hm₀_W
  have h2_at : D₂.extMap (euc2ProdToEuc4 (p.2.1, 0)) ∈ W_ch := by
    rw [swarmW13_disc_extMap_core D₂ p.2, ← hp_eq]; exact hm₀_W
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp <|
    (D₁.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous).continuousAt.preimage_mem_nhds
      (hWch_open.mem_nhds h1_at)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp <|
    (D₂.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous).continuousAt.preimage_mem_nhds
      (hWch_open.mem_nhds h2_at)
  let ρ : ℝ := min ρ_cap (min (min ρ_st (min ((r₁ - ‖(p.1 : Euc 2)‖) / 2) ((r₂ - ‖(p.2 : Euc 2)‖) / 2)))
    (min (δ₁ / 2) (δ₂ / 2)))
  have hρ_pos : 0 < ρ :=
    lt_min hρ_cap (lt_min (lt_min hρ_st (lt_min (by linarith [hp_int.1]) (by linarith [hp_int.2])))
      (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)))
  have hρ_le_st : ρ ≤ ρ_st := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_r1 : ‖(p.1 : Euc 2)‖ + ρ < r₁ := by
    have hle : ρ ≤ (r₁ - ‖(p.1 : Euc 2)‖) / 2 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [hp_int.1, hle]
  have hρ_r2 : ‖(p.2 : Euc 2)‖ + ρ < r₂ := by
    have hle : ρ ≤ (r₂ - ‖(p.2 : Euc 2)‖) / 2 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [hp_int.2, hle]
  have hρ_δ1 : ρ < δ₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hδ₁_pos)
  have hρ_δ2 : ρ < δ₂ :=
    lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hδ₂_pos)
  let K_ann : Set (Euc 2 × Euc 2) :=
    (Metric.closedBall p.1.1 ρ_st ×ˢ Metric.closedBall p.2.1 ρ_st) \
      (Metric.ball p.1.1 ρ ×ˢ Metric.ball p.2.1 ρ)
  have hKann_ne : ∀ z ∈ K_ann, D₁.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D₂.extMap (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    obtain ⟨q, _, _, _, _, hq_uniq⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
    have hz_eq := (hq_uniq z hz.1.1 hz.1.2 hEqz).trans
      (hq_uniq (p.1.1, p.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq_euc).symm
    exact hz.2 (hz_eq ▸ ⟨Metric.mem_ball_self hρ_pos, Metric.mem_ball_self hρ_pos⟩)
  obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := swarmW13_part2C_compact_compl_disj_c0
    (F₁ := fun zv : Euc 2 × Euc 2 => D₁.extMap (euc2ProdToEuc4 zv))
    (F₂ := fun zv : Euc 2 × Euc 2 => D₂.extMap (euc2ProdToEuc4 zv))
    (D₁.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    (D₂.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball))
    hKann_ne
  let ε : ℝ := min (min ε_st ε_ann) (min δ₁ δ₂)
  have hε_pos : 0 < ε := lt_min (lt_min hε_st hε_ann_pos) (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨ρ, ε, R, hρ_pos, min_le_left _ _, hε_pos, hR_pos, hρ_r1, hρ_r2, hR_tgt, hR_obs, hR_sm, ?_, ?_, ?_⟩
  · intro u₁ w₁ hu₁ hw₁
    have hball : (u₁.1, w₁.1) ∈ Metric.ball (p.1.1, (0 : Euc 2)) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hu₁) hρ_δ1)
        (lt_of_lt_of_le hw₁ ((min_le_right _ _).trans (min_le_left _ _)))
    have hm : D₁.extMap (euc2ProdToEuc4 (u₁.1, w₁.1)) ∈ W_ch := hδ₁_sub hball
    have heq : D₁.extMap (euc2ProdToEuc4 (u₁.1, w₁.1)) = D₁.framing (u₁, w₁) := D₁.extMap_eq (u₁, w₁)
    rw [heq] at hm; exact ⟨hm.1, Metric.ball_subset_closedBall hm.2⟩
  · intro u₂ w₂ hu₂ hw₂
    have hball : (u₂.1, w₂.1) ∈ Metric.ball (p.2.1, (0 : Euc 2)) δ₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
      exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hu₂) hρ_δ2)
        (lt_of_lt_of_le hw₂ ((min_le_right _ _).trans (min_le_right _ _)))
    have hm : D₂.extMap (euc2ProdToEuc4 (u₂.1, w₂.1)) ∈ W_ch := hδ₂_sub hball
    have heq : D₂.extMap (euc2ProdToEuc4 (u₂.1, w₂.1)) = D₂.framing (u₂, w₂) := D₂.extMap_eq (u₂, w₂)
    rw [heq] at hm; exact ⟨hm.1, Metric.ball_subset_closedBall hm.2⟩
  · intro w₁ w₂ hw₁ hw₂
    have hw1_st : ‖(w₁ : Euc 2)‖ < ε_st := lt_of_lt_of_le hw₁ ((min_le_left _ _).trans (min_le_left _ _))
    have hw2_st : ‖(w₂ : Euc 2)‖ < ε_st := lt_of_lt_of_le hw₂ ((min_le_left _ _).trans (min_le_left _ _))
    have hw1_ann : ‖(w₁ : Euc 2)‖ < ε_ann := lt_of_lt_of_le hw₁ ((min_le_left _ _).trans (min_le_right _ _))
    have hw2_ann : ‖(w₂ : Euc 2)‖ < ε_ann := lt_of_lt_of_le hw₂ ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨q, hq1, hq2, hqEq, hqSgn, hqUniq⟩ := hstab (fun _ => w₁.1) (fun _ => w₂.1)
      contDiff_const contDiff_const
      (fun _ _ => ⟨hw1_st, by simp [hε_st]⟩) (fun _ _ => ⟨hw2_st, by simp [hε_st]⟩)
    have hq_in : q.1 ∈ Metric.ball p.1.1 ρ ∧ q.2 ∈ Metric.ball p.2.1 ρ := by
      by_contra hnot
      exact hε_ann_spec q ⟨⟨Metric.ball_subset_closedBall hq1, Metric.ball_subset_closedBall hq2⟩, hnot⟩
        w₁.1 w₂.1 hw1_ann hw2_ann hqEq
    have hq1_D : q.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
      have ht := dist_triangle q.1 p.1.1 0; simp only [dist_zero_right] at ht
      linarith [Metric.mem_ball.mp hq_in.1, hρ_r1]
    have hq2_D : q.2 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
      have ht := dist_triangle q.2 p.2.1 0; simp only [dist_zero_right] at ht
      linarith [Metric.mem_ball.mp hq_in.2, hρ_r2]
    let u₁ : ClosedD2 := ⟨q.1, hq1_D⟩
    let u₂ : ClosedD2 := ⟨q.2, hq2_D⟩
    refine ⟨u₁, u₂, hq_in.1, hq_in.2, ?_, hqSgn, fun v₁ v₂ hv₁ hv₂ hvEq => ?_⟩
    · rw [← D₁.extMap_eq (u₁, w₁), ← D₂.extMap_eq (u₂, w₂)]; exact hqEq
    · have hv_euc : D₁.extMap (euc2ProdToEuc4 (v₁.1, w₁.1)) = D₂.extMap (euc2ProdToEuc4 (v₂.1, w₂.1)) :=
        (D₁.extMap_eq (v₁, w₁)).trans (hvEq.trans (D₂.extMap_eq (v₂, w₂)).symm)
      have heq := hqUniq (v₁.1, v₂.1)
        (Metric.closedBall_subset_closedBall hρ_le_st hv₁)
        (Metric.closedBall_subset_closedBall hρ_le_st hv₂) hv_euc
      exact ⟨Subtype.ext (congrArg Prod.fst heq), Subtype.ext (congrArg Prod.snd heq)⟩

omit [SecondCountableTopology M] in
/-- **2-Parameter Constant-Offset Disc Transverse Stability (Distinct Discs `D₁, D₂`)**. -/
theorem swarmW13_part2C_twoDisc_constOffset_stability_ne
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr_cont : Continuous r) {η_loc : ControlRadius}
    {Obs K : Set M} (hObs : IsClosed Obs)
    {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hD₁_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₁.extMap (handleToEuc4 p)) ∘ D₁.extMap) (handleToEuc4 p)))
    {r₁ r₂ : ℝ} (hr₁_le : r₁ ≤ 1) (hr₂_le : r₂ ≤ 1)
    (hHit_int : ∀ x y : ClosedD2, D₁.core x = D₂.core y → ‖(x : Euc 2)‖ < r₁ ∧ ‖(y : Euc 2)‖ < r₂)
    (hHit_tr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D D₁) (discCoreMap4D D₂) x.1 y.1)
    (hHit_obs : ∀ x y : ClosedD2, D₁.core x = D₂.core y → D₁.core x ∉ Obs) :
    let S_core : Set (ClosedD2 × ClosedD2) := {p | D₁.core p.1 = D₂.core p.2}
    S_core.Finite ∧
    ∃ (r_box : S_core → ℝ) (δ_off : ℝ), (∀ p, 0 < r_box p) ∧ 0 < δ_off ∧ δ_off ≤ 1 / 4 ∧
      (∀ p : S_core, ‖(p.1.1 : Euc 2)‖ + r_box p < r₁ ∧ ‖(p.1.2 : Euc 2)‖ + r_box p < r₂) ∧
      (∀ p : S_core, (p.1.1.1 ≠ 0 → (0 : Euc 2) ∉ Metric.closedBall p.1.1.1 (r_box p)) ∧
        (p.1.2.1 ≠ 0 → (0 : Euc 2) ∉ Metric.closedBall p.1.2.1 (r_box p))) ∧
      (∀ p₁ p₂ : S_core, p₁ ≠ p₂ →
        Disjoint (Metric.closedBall p₁.1.1.1 (r_box p₁) ×ˢ Metric.closedBall p₁.1.2.1 (r_box p₁))
                 (Metric.closedBall p₂.1.1.1 (r_box p₂) ×ˢ Metric.closedBall p₂.1.2.1 (r_box p₂))) ∧
      (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        (∀ (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ ≤ r₁ → ‖(u₂ : Euc 2)‖ ≤ r₂ →
          D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) →
          ∃ p : S_core, u₁.1 ∈ Metric.ball p.1.1.1 (r_box p) ∧ u₂.1 ∈ Metric.ball p.1.2.1 (r_box p)) ∧
        (∀ p : S_core, ∃ (u₁ u₂ : ClosedD2),
          u₁.1 ∈ Metric.ball p.1.1.1 (r_box p) ∧ u₂.1 ∈ Metric.ball p.1.2.1 (r_box p) ∧
          D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) ∧
          manifoldTransverseSign4D orient
            (fun x => D₁.extMap (euc2ProdToEuc4 (x, w₁.1)))
            (fun y => D₂.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1.1 p.1.2.1 ∧
          ∀ (v₁ v₂ : ClosedD2),
            v₁.1 ∈ Metric.closedBall p.1.1.1 (r_box p) → v₂.1 ∈ Metric.closedBall p.1.2.1 (r_box p) →
            D₁.framing (v₁, w₁) = D₂.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂)) ∧
      (∀ p : S_core, ∀ (w₁p w₁m w₂ : ClosedD2),
        ‖(w₁p : Euc 2)‖ < δ_off → ‖(w₁m : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        ∀ (u₁p u₁m : ClosedD2) (u₂ : C(Set.Icc (0 : ℝ) 1, ClosedD2)),
        u₁p.1 ∈ Metric.closedBall p.1.1.1 (r_box p) → u₁m.1 ∈ Metric.closedBall p.1.1.1 (r_box p) →
        (∀ t, (u₂ t).1 ∈ Metric.closedBall p.1.2.1 (r_box p)) →
        D₁.framing (u₁p, w₁p) = D₂.framing (u₂ swarmUnitI0, w₂) →
        D₁.framing (u₁m, w₁m) = D₂.framing (u₂ swarmUnitI1, w₂) →
        ∃ H : SwarmW09BSegHomotopy M
          (D₁.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m)))
          (D₂.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))),
          Disjoint (Set.range H.toContinuousMap) Obs ∧
          HasControlDiameter r η_loc (Set.range H.toContinuousMap)) := by
  classical
  intro S_core
  have hS_fin : S_core.Finite :=
    (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      D₁ hD₁_bij D₂
      (fun x y hEq => ⟨(hHit_int x y hEq).1.trans_le hr₁_le, (hHit_int x y hEq).2.trans_le hr₂_le⟩)
      (fun x y hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (hHit_tr x y))).1
  refine ⟨hS_fin, ?_⟩
  let : Fintype S_core := hS_fin.fintype
  let pairGap : S_core × S_core → ℝ := fun pq =>
    if pq.1 = pq.2 then 1 else dist (pq.1.1.1.1, pq.1.1.2.1) (pq.2.1.1.1, pq.2.1.2.1) / 4
  have hpg_pos : ∀ pq, 0 < pairGap pq := fun pq => by
    dsimp only [pairGap]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun heq => h (Subtype.ext (Prod.ext
        (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))))) (by norm_num)
  let zeroGap : S_core → ℝ := fun p =>
    min (if p.1.1.1 = 0 then 1 else ‖p.1.1.1‖ / 2) (if p.1.2.1 = 0 then 1 else ‖p.1.2.1‖ / 2)
  have hzg_pos : ∀ p, 0 < zeroGap p := fun p => lt_min
    (by split_ifs with h; exact zero_lt_one; exact half_pos (norm_pos_iff.mpr h))
    (by split_ifs with h; exact zero_lt_one; exact half_pos (norm_pos_iff.mpr h))
  obtain ⟨hpg_m_pos, _, hpg_m_le⟩ := swarmW13_finset_fold_min (1 : ℝ) pairGap zero_lt_one hpg_pos
  obtain ⟨hzg_m_pos, _, hzg_m_le⟩ := swarmW13_finset_fold_min (1 : ℝ) zeroGap zero_lt_one hzg_pos
  let ρ_cap : ℝ := (Finset.univ.fold min (1 : ℝ) pairGap) ⊓ (Finset.univ.fold min (1 : ℝ) zeroGap)
  have hρcap_pos : 0 < ρ_cap := lt_min hpg_m_pos hzg_m_pos
  choose ρ ε R hρ hρ_le hε hR hρ1 hρ2 hRtgt hRobs hRsm hch1 hch2 hloc using
    fun p : S_core => part2C_perHit_constOffset (η_loc := η_loc) orient hr_cont hObs D₁ D₂ hr₁_le hr₂_le
      p.1 p.2 (hHit_int p.1.1 p.1.2 p.2) (hHit_tr p.1.1 p.1.2) (hHit_obs p.1.1 p.1.2 p.2) hρcap_pos
  let K_out : Set (Euc 2 × Euc 2) :=
    (Metric.closedBall (0 : Euc 2) r₁ ×ˢ Metric.closedBall (0 : Euc 2) r₂) \
      ⋃ p : S_core, Metric.ball p.1.1.1 (ρ p) ×ˢ Metric.ball p.1.2.1 (ρ p)
  have hKout_cpt : IsCompact K_out :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hKout_ne : ∀ z ∈ K_out, D₁.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D₂.extMap (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    let u₁ : ClosedD2 := ⟨z.1, Metric.closedBall_subset_closedBall hr₁_le hz.1.1⟩
    let u₂ : ClosedD2 := ⟨z.2, Metric.closedBall_subset_closedBall hr₂_le hz.1.2⟩
    have hcore : D₁.core u₁ = D₂.core u₂ := by
      rw [← swarmW13_disc_extMap_core D₁ u₁, ← swarmW13_disc_extMap_core D₂ u₂]; exact hEqz
    exact hz.2 (mem_iUnion.mpr ⟨⟨(u₁, u₂), hcore⟩,
      Metric.mem_ball_self (hρ _), Metric.mem_ball_self (hρ _)⟩)
  obtain ⟨ε_out, hεout_pos, hεout_spec⟩ := swarmW13_part2C_compact_compl_disj_c0
    (F₁ := fun zv : Euc 2 × Euc 2 => D₁.extMap (euc2ProdToEuc4 zv))
    (F₂ := fun zv : Euc 2 × Euc 2 => D₂.extMap (euc2ProdToEuc4 zv))
    (D₁.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    (D₂.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    hKout_cpt hKout_ne
  obtain ⟨hε_m_pos, _, hε_m_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε zero_lt_one hε
  let δ_off : ℝ := min (1 / 4 : ℝ) (min ε_out (Finset.univ.fold min (1 : ℝ) ε))
  have hδ_pos : 0 < δ_off := lt_min (by norm_num) (lt_min hεout_pos hε_m_pos)
  have hδ_le_out : δ_off ≤ ε_out := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_ε : ∀ p : S_core, δ_off ≤ ε p := fun p =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (hε_m_le p))
  refine ⟨ρ, δ_off, hρ, hδ_pos, min_le_left _ _, fun p => ⟨hρ1 p, hρ2 p⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    have hzg : ρ p ≤ zeroGap p := (hρ_le p).trans ((min_le_right _ _).trans (hzg_m_le p))
    refine ⟨fun hp0 h0mem => ?_, fun hp0 h0mem => ?_⟩
    · have h1 : ‖p.1.1.1‖ ≤ ρ p := by simpa [Metric.mem_closedBall, dist_zero_left] using h0mem
      have h2 : ρ p ≤ ‖p.1.1.1‖ / 2 := by simpa [zeroGap, hp0] using hzg.trans (min_le_left _ _)
      linarith [norm_pos_iff.mpr hp0]
    · have h1 : ‖p.1.2.1‖ ≤ ρ p := by simpa [Metric.mem_closedBall, dist_zero_left] using h0mem
      have h2 : ρ p ≤ ‖p.1.2.1‖ / 2 := by simpa [zeroGap, hp0] using hzg.trans (min_le_right _ _)
      linarith [norm_pos_iff.mpr hp0]
  · intro p₁ p₂ hne
    rw [Set.disjoint_left]; rintro z ⟨hz1a, hz1b⟩ ⟨hz2a, hz2b⟩
    have hd1 : dist z (p₁.1.1.1, p₁.1.2.1) ≤ ρ_cap :=
      le_trans (show dist z (p₁.1.1.1, p₁.1.2.1) ≤ ρ p₁ by
        rw [Prod.dist_eq]; exact max_le (Metric.mem_closedBall.mp hz1a) (Metric.mem_closedBall.mp hz1b)) (hρ_le p₁)
    have hd2 : dist z (p₂.1.1.1, p₂.1.2.1) ≤ ρ_cap :=
      le_trans (show dist z (p₂.1.1.1, p₂.1.2.1) ≤ ρ p₂ by
        rw [Prod.dist_eq]; exact max_le (Metric.mem_closedBall.mp hz2a) (Metric.mem_closedBall.mp hz2b)) (hρ_le p₂)
    have htri := dist_triangle (p₁.1.1.1, p₁.1.2.1) z (p₂.1.1.1, p₂.1.2.1)
    rw [dist_comm (p₁.1.1.1, p₁.1.2.1) z] at htri
    have hgap : ρ_cap ≤ dist (p₁.1.1.1, p₁.1.2.1) (p₂.1.1.1, p₂.1.2.1) / 4 := by
      have hle : ρ_cap ≤ pairGap (p₁, p₂) := (min_le_left _ _).trans (hpg_m_le (p₁, p₂))
      simpa [pairGap, hne] using hle
    have hdp : 0 < dist (p₁.1.1.1, p₁.1.2.1) (p₂.1.1.1, p₂.1.2.1) :=
      dist_pos.mpr fun heq => hne (Subtype.ext (Prod.ext
        (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))))
    linarith
  · intro w₁ w₂ hw₁ hw₂
    refine ⟨fun u₁ u₂ hu₁ hu₂ hEq => ?_, fun p =>
      hloc p w₁ w₂ (lt_of_lt_of_le hw₁ (hδ_le_ε p)) (lt_of_lt_of_le hw₂ (hδ_le_ε p))⟩
    by_contra hnot
    have hmem : (u₁.1, u₂.1) ∈ K_out :=
      ⟨⟨mem_closedBall_zero_iff.mpr hu₁, mem_closedBall_zero_iff.mpr hu₂⟩, fun hu => by
        obtain ⟨p, hp⟩ := mem_iUnion.mp hu; exact hnot ⟨p, hp⟩⟩
    exact hεout_spec (u₁.1, u₂.1) hmem w₁.1 w₂.1 (lt_of_lt_of_le hw₁ hδ_le_out)
      (lt_of_lt_of_le hw₂ hδ_le_out) ((D₁.extMap_eq (u₁, w₁)).trans (hEq.trans (D₂.extMap_eq (u₂, w₂)).symm))
  · intro p w₁p w₁m w₂ hwp hwm hw2 u₁p u₁m u₂ hup hum hu2 h0 h1
    let α : C(Set.Icc (0 : ℝ) 1, M) :=
      D₁.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m))
    let β : C(Set.Icc (0 : ℝ) 1, M) := D₂.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))
    have hα_in : ∀ t, α t ∈ (chartAt Euc4 (D₁.core p.1.1)).source ∧
        chartAt Euc4 (D₁.core p.1.1) (α t) ∈ Metric.closedBall (chartAt Euc4 (D₁.core p.1.1) (D₁.core p.1.1)) (R p) := by
      intro t
      have hu_mem : (closedD2SegPath u₁p u₁m t).1 ∈ Metric.closedBall p.1.1.1 (ρ p) :=
        (convex_closedBall p.1.1.1 (ρ p)) hup hum (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      have hw_mem : (closedD2SegPath w₁p w₁m t).1 ∈ Metric.ball (0 : Euc 2) δ_off :=
        (convex_ball (0 : Euc 2) δ_off) (mem_ball_zero_iff.mpr hwp) (mem_ball_zero_iff.mpr hwm)
          (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      exact hch1 p (closedD2SegPath u₁p u₁m t) (closedD2SegPath w₁p w₁m t) hu_mem
        (lt_of_lt_of_le (mem_ball_zero_iff.mp hw_mem) (hδ_le_ε p))
    have hβ_in : ∀ t, β t ∈ (chartAt Euc4 (D₁.core p.1.1)).source ∧
        chartAt Euc4 (D₁.core p.1.1) (β t) ∈ Metric.closedBall (chartAt Euc4 (D₁.core p.1.1) (D₁.core p.1.1)) (R p) :=
      fun t => hch2 p (u₂ t) w₂ (hu2 t) (lt_of_lt_of_le hw2 (hδ_le_ε p))
    have h0' : α swarmUnitI0 = β swarmUnitI0 := by
      change D₁.framing (closedD2SegPath u₁p u₁m swarmUnitI0, closedD2SegPath w₁p w₁m swarmUnitI0) =
        D₂.framing (u₂ swarmUnitI0, w₂)
      rw [closedD2SegPath_zero, closedD2SegPath_zero]; exact h0
    have h1' : α swarmUnitI1 = β swarmUnitI1 := by
      change D₁.framing (closedD2SegPath u₁p u₁m swarmUnitI1, closedD2SegPath w₁p w₁m swarmUnitI1) =
        D₂.framing (u₂ swarmUnitI1, w₂)
      rw [closedD2SegPath_one, closedD2SegPath_one]; exact h1
    obtain ⟨H, hH_sub⟩ := part2C_chartBall_homotopy (hRtgt p) α β hα_in hβ_in h0' h1'
    exact ⟨H, (hRobs p).mono_left hH_sub, (hRsm p).mono hH_sub⟩

omit [SecondCountableTopology M] in
/-- **2-Parameter Constant-Offset Disc Transverse Stability (Self `D` vs `D`)**. -/
theorem swarmW13_part2C_twoDisc_constOffset_stability_self
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr_cont : Continuous r) {η_loc : ControlRadius}
    {Obs K : Set M} (hObs : IsClosed Obs)
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {r₀ : ℝ} (hr₀_le : r₀ ≤ 1)
    (hHit_int : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < r₀ ∧ ‖(y : Euc 2)‖ < r₀)
    (hHit_tr : ∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D D) x.1 y.1)
    (hHit_obs : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → D.core x ∉ Obs) :
    let S_core : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
    S_core.Finite ∧
    ∃ (r_box : S_core → ℝ) (δ_off : ℝ), (∀ p, 0 < r_box p) ∧ 0 < δ_off ∧ δ_off ≤ 1 / 4 ∧
      (∀ p : S_core, ‖(p.1.1 : Euc 2)‖ + r_box p < r₀ ∧ ‖(p.1.2 : Euc 2)‖ + r_box p < r₀) ∧
      (∀ p : S_core, Disjoint (Metric.closedBall p.1.1.1 (r_box p)) (Metric.closedBall p.1.2.1 (r_box p))) ∧
      (∀ p : S_core, (p.1.1.1 ≠ 0 → (0 : Euc 2) ∉ Metric.closedBall p.1.1.1 (r_box p)) ∧
        (p.1.2.1 ≠ 0 → (0 : Euc 2) ∉ Metric.closedBall p.1.2.1 (r_box p))) ∧
      (∀ p₁ p₂ : S_core, p₁ ≠ p₂ →
        Disjoint (Metric.closedBall p₁.1.1.1 (r_box p₁) ×ˢ Metric.closedBall p₁.1.2.1 (r_box p₁))
                 (Metric.closedBall p₂.1.1.1 (r_box p₂) ×ˢ Metric.closedBall p₂.1.2.1 (r_box p₂))) ∧
      (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        (∀ (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ ≤ r₀ → ‖(u₂ : Euc 2)‖ ≤ r₀ →
          (u₁, w₁) ≠ (u₂, w₂) → D.framing (u₁, w₁) = D.framing (u₂, w₂) →
          ∃ p : S_core, u₁.1 ∈ Metric.ball p.1.1.1 (r_box p) ∧ u₂.1 ∈ Metric.ball p.1.2.1 (r_box p)) ∧
        (∀ p : S_core, ∃ (u₁ u₂ : ClosedD2),
          u₁.1 ∈ Metric.ball p.1.1.1 (r_box p) ∧ u₂.1 ∈ Metric.ball p.1.2.1 (r_box p) ∧
          D.framing (u₁, w₁) = D.framing (u₂, w₂) ∧
          manifoldTransverseSign4D orient
            (fun x => D.extMap (euc2ProdToEuc4 (x, w₁.1)))
            (fun y => D.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 ∧
          ∀ (v₁ v₂ : ClosedD2),
            v₁.1 ∈ Metric.closedBall p.1.1.1 (r_box p) → v₂.1 ∈ Metric.closedBall p.1.2.1 (r_box p) →
            D.framing (v₁, w₁) = D.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂)) ∧
      (∀ p : S_core, ∀ (w₁p w₁m w₂ : ClosedD2),
        ‖(w₁p : Euc 2)‖ < δ_off → ‖(w₁m : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        ∀ (u₁p u₁m : ClosedD2) (u₂ : C(Set.Icc (0 : ℝ) 1, ClosedD2)),
        u₁p.1 ∈ Metric.closedBall p.1.1.1 (r_box p) → u₁m.1 ∈ Metric.closedBall p.1.1.1 (r_box p) →
        (∀ t, (u₂ t).1 ∈ Metric.closedBall p.1.2.1 (r_box p)) →
        D.framing (u₁p, w₁p) = D.framing (u₂ swarmUnitI0, w₂) →
        D.framing (u₁m, w₁m) = D.framing (u₂ swarmUnitI1, w₂) →
        ∃ H : SwarmW09BSegHomotopy M
          (D.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m)))
          (D.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))),
          Disjoint (Set.range H.toContinuousMap) Obs ∧
          HasControlDiameter r η_loc (Set.range H.toContinuousMap)) := by
  classical
  intro S_core
  have hS_fin : S_core.Finite :=
    (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
      D hD_bij
      (fun x y hne hEq => ⟨(hHit_int x y hne hEq).1.trans_le hr₀_le, (hHit_int x y hne hEq).2.trans_le hr₀_le⟩)
      (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (hHit_tr x y hne))).1
  refine ⟨hS_fin, ?_⟩
  let : Fintype S_core := hS_fin.fintype
  obtain ⟨δ_diag, hδdiag_pos, hδdiag_inj⟩ := swarmW13_part2C_disc_framing_diag_inj D
  let pairGap : S_core × S_core → ℝ := fun pq =>
    if pq.1 = pq.2 then 1 else dist (pq.1.1.1.1, pq.1.1.2.1) (pq.2.1.1.1, pq.2.1.2.1) / 4
  have hpg_pos : ∀ pq, 0 < pairGap pq := fun pq => by
    dsimp only [pairGap]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun heq => h (Subtype.ext (Prod.ext
        (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))))) (by norm_num)
  let selfGap : S_core → ℝ := fun p => dist p.1.1.1 p.1.2.1 / 4
  have hsg_pos : ∀ p : S_core, 0 < selfGap p := fun p =>
    div_pos (dist_pos.mpr fun h => p.2.1 (Subtype.ext h)) (by norm_num)
  let zeroGap : S_core → ℝ := fun p =>
    min (if p.1.1.1 = 0 then 1 else ‖p.1.1.1‖ / 2) (if p.1.2.1 = 0 then 1 else ‖p.1.2.1‖ / 2)
  have hzg_pos : ∀ p, 0 < zeroGap p := fun p => lt_min
    (by split_ifs with h; exact zero_lt_one; exact half_pos (norm_pos_iff.mpr h))
    (by split_ifs with h; exact zero_lt_one; exact half_pos (norm_pos_iff.mpr h))
  obtain ⟨hpg_m_pos, _, hpg_m_le⟩ := swarmW13_finset_fold_min (1 : ℝ) pairGap zero_lt_one hpg_pos
  obtain ⟨hsg_m_pos, _, hsg_m_le⟩ := swarmW13_finset_fold_min (1 : ℝ) selfGap zero_lt_one hsg_pos
  obtain ⟨hzg_m_pos, _, hzg_m_le⟩ := swarmW13_finset_fold_min (1 : ℝ) zeroGap zero_lt_one hzg_pos
  let ρ_cap : ℝ :=
    (Finset.univ.fold min (1 : ℝ) pairGap) ⊓
    ((Finset.univ.fold min (1 : ℝ) selfGap) ⊓ (Finset.univ.fold min (1 : ℝ) zeroGap))
  have hρcap_pos : 0 < ρ_cap := lt_min hpg_m_pos (lt_min hsg_m_pos hzg_m_pos)
  choose ρ ε R hρ hρ_le hε hR hρ1 hρ2 hRtgt hRobs hRsm hch1 hch2 hloc using
    fun p : S_core => part2C_perHit_constOffset (η_loc := η_loc) orient hr_cont hObs D D hr₀_le hr₀_le
      p.1 p.2.2 (hHit_int p.1.1 p.1.2 p.2.1 p.2.2) (hHit_tr p.1.1 p.1.2 p.2.1)
      (hHit_obs p.1.1 p.1.2 p.2.1 p.2.2) hρcap_pos
  let K_out : Set (Euc 2 × Euc 2) :=
    ((Metric.closedBall (0 : Euc 2) r₀ ×ˢ Metric.closedBall (0 : Euc 2) r₀) ∩
      {z : Euc 2 × Euc 2 | δ_diag ≤ dist z.1 z.2}) \
      ⋃ p : S_core, Metric.ball p.1.1.1 (ρ p) ×ˢ Metric.ball p.1.2.1 (ρ p)
  have hKout_cpt : IsCompact K_out :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))).diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hKout_ne : ∀ z ∈ K_out, D.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    let u₁ : ClosedD2 := ⟨z.1, Metric.closedBall_subset_closedBall hr₀_le hz.1.1.1⟩
    let u₂ : ClosedD2 := ⟨z.2, Metric.closedBall_subset_closedBall hr₀_le hz.1.1.2⟩
    have hne : u₁ ≠ u₂ := fun h => by
      have : z.1 = z.2 := congrArg Subtype.val h
      have hd : δ_diag ≤ dist z.1 z.2 := hz.1.2
      rw [this, dist_self] at hd; linarith
    have hcore : D.core u₁ = D.core u₂ := by
      rw [← swarmW13_disc_extMap_core D u₁, ← swarmW13_disc_extMap_core D u₂]; exact hEqz
    exact hz.2 (mem_iUnion.mpr ⟨⟨(u₁, u₂), hne, hcore⟩,
      Metric.mem_ball_self (hρ _), Metric.mem_ball_self (hρ _)⟩)
  obtain ⟨ε_out, hεout_pos, hεout_spec⟩ := swarmW13_part2C_compact_compl_disj_c0
    (F₁ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
    (F₂ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
    (D.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    (D.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
    hKout_cpt hKout_ne
  obtain ⟨hε_m_pos, _, hε_m_le⟩ := swarmW13_finset_fold_min (1 : ℝ) ε zero_lt_one hε
  let δ_off : ℝ := min (min (1 / 4 : ℝ) δ_diag) (min ε_out (Finset.univ.fold min (1 : ℝ) ε))
  have hδ_pos : 0 < δ_off := lt_min (lt_min (by norm_num) hδdiag_pos) (lt_min hεout_pos hε_m_pos)
  have hδ_le_diag : δ_off ≤ δ_diag := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_out : δ_off ≤ ε_out := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_ε : ∀ p : S_core, δ_off ≤ ε p := fun p =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (hε_m_le p))
  refine ⟨ρ, δ_off, hρ, hδ_pos, (min_le_left _ _).trans (min_le_left _ _),
    fun p => ⟨hρ1 p, hρ2 p⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; rw [Set.disjoint_left]; intro z hz1 hz2
    have htri := dist_triangle p.1.1.1 z p.1.2.1
    rw [dist_comm p.1.1.1 z] at htri
    have hsg : ρ p ≤ dist p.1.1.1 p.1.2.1 / 4 :=
      (hρ_le p).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hsg_m_le p)))
    have hdp : 0 < dist p.1.1.1 p.1.2.1 := dist_pos.mpr fun h => p.2.1 (Subtype.ext h)
    linarith [Metric.mem_closedBall.mp hz1, Metric.mem_closedBall.mp hz2]
  · intro p
    have hzg : ρ p ≤ zeroGap p :=
      (hρ_le p).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (hzg_m_le p)))
    refine ⟨fun hp0 h0mem => ?_, fun hp0 h0mem => ?_⟩
    · have h1 : ‖p.1.1.1‖ ≤ ρ p := by simpa [Metric.mem_closedBall, dist_zero_left] using h0mem
      have h2 : ρ p ≤ ‖p.1.1.1‖ / 2 := by simpa [zeroGap, hp0] using hzg.trans (min_le_left _ _)
      linarith [norm_pos_iff.mpr hp0]
    · have h1 : ‖p.1.2.1‖ ≤ ρ p := by simpa [Metric.mem_closedBall, dist_zero_left] using h0mem
      have h2 : ρ p ≤ ‖p.1.2.1‖ / 2 := by simpa [zeroGap, hp0] using hzg.trans (min_le_right _ _)
      linarith [norm_pos_iff.mpr hp0]
  · intro p₁ p₂ hne
    rw [Set.disjoint_left]; rintro z ⟨hz1a, hz1b⟩ ⟨hz2a, hz2b⟩
    have hd1 : dist z (p₁.1.1.1, p₁.1.2.1) ≤ ρ_cap :=
      le_trans (show dist z (p₁.1.1.1, p₁.1.2.1) ≤ ρ p₁ by
        rw [Prod.dist_eq]; exact max_le (Metric.mem_closedBall.mp hz1a) (Metric.mem_closedBall.mp hz1b)) (hρ_le p₁)
    have hd2 : dist z (p₂.1.1.1, p₂.1.2.1) ≤ ρ_cap :=
      le_trans (show dist z (p₂.1.1.1, p₂.1.2.1) ≤ ρ p₂ by
        rw [Prod.dist_eq]; exact max_le (Metric.mem_closedBall.mp hz2a) (Metric.mem_closedBall.mp hz2b)) (hρ_le p₂)
    have htri := dist_triangle (p₁.1.1.1, p₁.1.2.1) z (p₂.1.1.1, p₂.1.2.1)
    rw [dist_comm (p₁.1.1.1, p₁.1.2.1) z] at htri
    have hgap : ρ_cap ≤ dist (p₁.1.1.1, p₁.1.2.1) (p₂.1.1.1, p₂.1.2.1) / 4 := by
      have hle : ρ_cap ≤ pairGap (p₁, p₂) := (min_le_left _ _).trans (hpg_m_le (p₁, p₂))
      simpa [pairGap, hne] using hle
    have hdp : 0 < dist (p₁.1.1.1, p₁.1.2.1) (p₂.1.1.1, p₂.1.2.1) :=
      dist_pos.mpr fun heq => hne (Subtype.ext (Prod.ext
        (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))))
    linarith
  · intro w₁ w₂ hw₁ hw₂
    refine ⟨fun u₁ u₂ hu₁ hu₂ hne hEq => ?_, fun p =>
      hloc p w₁ w₂ (lt_of_lt_of_le hw₁ (hδ_le_ε p)) (lt_of_lt_of_le hw₂ (hδ_le_ε p))⟩
    have hsep : δ_diag ≤ dist u₁.1 u₂.1 := by
      by_contra hlt; push Not at hlt
      have hpair := hδdiag_inj u₁ u₂ w₁ w₂ hlt
        (lt_of_lt_of_le hw₁ hδ_le_diag) (lt_of_lt_of_le hw₂ hδ_le_diag) hEq
      exact hne (Prod.ext hpair.1 hpair.2)
    by_contra hnot
    have hmem : (u₁.1, u₂.1) ∈ K_out :=
      ⟨⟨⟨mem_closedBall_zero_iff.mpr hu₁, mem_closedBall_zero_iff.mpr hu₂⟩, hsep⟩, fun hu => by
        obtain ⟨p, hp⟩ := mem_iUnion.mp hu; exact hnot ⟨p, hp⟩⟩
    exact hεout_spec (u₁.1, u₂.1) hmem w₁.1 w₂.1 (lt_of_lt_of_le hw₁ hδ_le_out)
      (lt_of_lt_of_le hw₂ hδ_le_out) ((D.extMap_eq (u₁, w₁)).trans (hEq.trans (D.extMap_eq (u₂, w₂)).symm))
  · intro p w₁p w₁m w₂ hwp hwm hw2 u₁p u₁m u₂ hup hum hu2 h0 h1
    let α : C(Set.Icc (0 : ℝ) 1, M) :=
      D.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m))
    let β : C(Set.Icc (0 : ℝ) 1, M) := D.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))
    have hα_in : ∀ t, α t ∈ (chartAt Euc4 (D.core p.1.1)).source ∧
        chartAt Euc4 (D.core p.1.1) (α t) ∈ Metric.closedBall (chartAt Euc4 (D.core p.1.1) (D.core p.1.1)) (R p) := by
      intro t
      have hu_mem : (closedD2SegPath u₁p u₁m t).1 ∈ Metric.closedBall p.1.1.1 (ρ p) :=
        (convex_closedBall p.1.1.1 (ρ p)) hup hum (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      have hw_mem : (closedD2SegPath w₁p w₁m t).1 ∈ Metric.ball (0 : Euc 2) δ_off :=
        (convex_ball (0 : Euc 2) δ_off) (mem_ball_zero_iff.mpr hwp) (mem_ball_zero_iff.mpr hwm)
          (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      exact hch1 p (closedD2SegPath u₁p u₁m t) (closedD2SegPath w₁p w₁m t) hu_mem
        (lt_of_lt_of_le (mem_ball_zero_iff.mp hw_mem) (hδ_le_ε p))
    have hβ_in : ∀ t, β t ∈ (chartAt Euc4 (D.core p.1.1)).source ∧
        chartAt Euc4 (D.core p.1.1) (β t) ∈ Metric.closedBall (chartAt Euc4 (D.core p.1.1) (D.core p.1.1)) (R p) :=
      fun t => hch2 p (u₂ t) w₂ (hu2 t) (lt_of_lt_of_le hw2 (hδ_le_ε p))
    have h0' : α swarmUnitI0 = β swarmUnitI0 := by
      change D.framing (closedD2SegPath u₁p u₁m swarmUnitI0, closedD2SegPath w₁p w₁m swarmUnitI0) =
        D.framing (u₂ swarmUnitI0, w₂)
      rw [closedD2SegPath_zero, closedD2SegPath_zero]; exact h0
    have h1' : α swarmUnitI1 = β swarmUnitI1 := by
      change D.framing (closedD2SegPath u₁p u₁m swarmUnitI1, closedD2SegPath w₁p w₁m swarmUnitI1) =
        D.framing (u₂ swarmUnitI1, w₂)
      rw [closedD2SegPath_one, closedD2SegPath_one]; exact h1
    obtain ⟨H, hH_sub⟩ := part2C_chartBall_homotopy (hRtgt p) α β hα_in hβ_in h0' h1'
    exact ⟨H, (hRobs p).mono_left hH_sub, (hRsm p).mono hH_sub⟩

end SmallEpsStability

end Poincare4DModern.Core
