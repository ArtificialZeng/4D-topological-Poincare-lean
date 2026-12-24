import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_SkeletonV2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 1: Scale Budgets, Rooms, Local Finiteness & End-Game Assembly

Genuine foundational infrastructure for `Poincare4DModern.Core.P1BDirectV2Step3`:
1. Exact scale-ladder inequalities (`p1bDeltaOut ≤ p1bEta0 ≤ p1bEtaFill ≤ p1bEps1 ≤ p1bEpsInt`)
   and 6-level base-carrier geometry (`p1bStep3_t6_baseCarrier_pairwise_disjoint`,
   `p1bStep3_t6_baseCarrier_twoHop_eps1`, `p1bStep3_t6_collar_sub_N0`).
2. Open room thickening preserving the `≤ 99`-hop `attack3_p1bEps1_chain_budget`
   (`p1bStep3_openRoom_of_chain_budget`), plus unconditional `LocallyFinite` propagation from
   `P.proper_r` + `H5.U_lf` + `HasControlDiameter r (p1bEpsInt ε)`
   (`p1bStep3_locallyFinite_of_epsInt_rooms`).
3. Per-index open disk interior rooms `V_t k t` (`p1bStep3_build_Vt_rooms`) via
   `exists_separated_open_nbhds_of_closure_disjoint_A8`.
4. Unconditional end-game assembly (`p1bStep3_assemble_separatedSevenLevel`) constructing literal
   `P1BDirectSeparatedSevenLevelPreData D H5` from separated 6-level bodies `T6'` and globally
   pairwise core-disjoint, body-clear, obstacle-clear, `≤ 46`-hop `p1bEps1 ε`-controlled
   `SwarmLevel4OutletDisk`s `F7` (plus the trivial `IsEmpty Terminal` witness).
5. Global local finiteness and countability of the Level-7 cap family
   `Σ k : OG.κ, (C1.T6 k).tower.Terminal` (`p1bStep3_cap7_locallyFinite`,
   `p1bStep3_terminals_countable`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Scale-Ladder Inequalities & 6-Level Base-Carrier Geometry -/

section ScaleAndBaseCarrier

lemma p1bStep3_etaFill_le_eps1 (ε : ControlRadius) (x : HalfLine) :
    p1bEtaFill ε x ≤ p1bEps1 ε x :=
  chainControlRadius_le_self (p1bEps1 ε) (by omega) x

lemma p1bStep3_eta0_le_etaFill (ε : ControlRadius) (x : HalfLine) :
    p1bEta0 ε x ≤ p1bEtaFill ε x :=
  (chainControlRadius_le_self _ (by omega) x).trans
    (chainControlRadius_le_self (p1bEtaFill ε) (by omega) x)

lemma p1bStep3_deltaOut_le_eta0 (ε : ControlRadius) (x : HalfLine) :
    p1bDeltaOut ε x ≤ p1bEta0 ε x :=
  chainControlRadius_le_self (p1bEta0 ε) (by omega) x

lemma p1bStep3_deltaOut_le_eps1 (ε : ControlRadius) (x : HalfLine) :
    p1bDeltaOut ε x ≤ p1bEps1 ε x :=
  (p1bStep3_deltaOut_le_eta0 ε x).trans
    ((p1bStep3_eta0_le_etaFill ε x).trans (p1bStep3_etaFill_le_eps1 ε x))

lemma p1bStep3_hr_deltaOut_le_deltaOut (ε : ControlRadius) (x : HalfLine) :
    gropeHeightRaisingRadius (p1bDeltaOut ε) x ≤ p1bDeltaOut ε x := by
  have h := (attack4_gropeHeightRaisingRadius_exact_collapse (p1bDeltaOut ε) x).2
  have hpos := (p1bDeltaOut ε).pos x
  have hge : (1 : ℝ) ≤ 64 * (20 : ℝ) ^ 8 := by norm_num
  have hdiv : p1bDeltaOut ε x / (64 * (20 : ℝ) ^ 8) ≤ p1bDeltaOut ε x :=
    div_le_self hpos.le hge
  exact h.trans hdiv

lemma p1bStep3_hr_deltaOut_le_eps1 (ε : ControlRadius) (x : HalfLine) :
    gropeHeightRaisingRadius (p1bDeltaOut ε) x ≤ p1bEps1 ε x :=
  (p1bStep3_hr_deltaOut_le_deltaOut ε x).trans (p1bStep3_deltaOut_le_eps1 ε x)

lemma p1bStep3_eps1_le_epsInt (ε : ControlRadius) (x : HalfLine) :
    p1bEps1 ε x ≤ p1bEpsInt ε x :=
  (chainControlRadius_le_self (p1bEpsT ε) (by omega) x).trans
    (chainControlRadius_le_self (p1bEpsInt ε) (by omega) x)

lemma p1bStep3_epsInt_lipschitz (ε : ControlRadius) (x y : HalfLine) :
    |p1bEpsInt ε x - p1bEpsInt ε y| ≤ (1 / 12 : ℝ) * dist x y := by
  simpa [p1bEpsInt, show (4 : ℝ) * 3 = 12 by norm_num] using
    chainControlRadius_lipschitz (p1bEpsW ε) (N := 3) (by omega) x y

section PerFamily
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Every `T6 : P1BDirectRerootedSixLevel D H5.U k` has its re-rooted collar inside `D.N₀ k`. -/
lemma p1bStep3_t6_collar_sub_N0 {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k) :
    range T6.collar.collarMap ⊆ D.N₀ k :=
  T6.collar_sub_stage1.trans
    ((subset_union_left.trans subset_union_left).trans
      ((D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (D.hGW_sub k)))

/-- Every `T6 : P1BDirectRerootedSixLevel D H5.U k` has `T6.Φ '' (tower.support ∪ L) ⊆ H5.U k`. -/
lemma p1bStep3_t6_chart_sub_U {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k) :
    T6.Φ '' (T6.tower.support ∪ T6.L) ⊆ H5.U k :=
  (image_mono T6.base_sub).trans T6.image_sub

/-- Canonical anchor point shared by `T6.Φ '' (tower.support ∪ L)` and `range T6.collar.collarMap`
(at outer collar radius `‖u‖ = 1 / 2`, `v = 0`). -/
def p1bStep3_t6_anchorCollarPt : outerCollarAnnulus :=
  ⟨(⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      simp; norm_num⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), by
      change (1 / 4 : ℝ) ≤ ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 0]‖
      rw [EuclideanSpace.norm_eq]
      simp; norm_num⟩

lemma p1bStep3_t6_anchorCollarPt_norm :
    ‖(p1bStep3_t6_anchorCollarPt.1.1 : Euc2)‖ = 1 / 2 := by
  change ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 0]‖ = 1 / 2
  rw [EuclideanSpace.norm_eq]
  simp

/-- `T6.Φ '' (tower.support ∪ L)` and `range T6.collar.collarMap` share an explicit anchor point
in `H5.U k ∩ D.N₀ k`. -/
lemma p1bStep3_t6_anchor_mem {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k) :
    let x₀ := T6.collar.collarMap p1bStep3_t6_anchorCollarPt
    x₀ ∈ T6.Φ '' (T6.tower.support ∪ T6.L) ∧
    x₀ ∈ range T6.collar.collarMap ∧
    x₀ ∈ H5.U k ∧
    x₀ ∈ D.N₀ k := by
  have hnorm := p1bStep3_t6_anchorCollarPt_norm
  have hprod := T6.product_eq p1bStep3_t6_anchorCollarPt
    (by rw [hnorm]; exact le_of_lt T6.t₀_lt) (by rw [hnorm])
  have hchart : T6.collar.collarMap p1bStep3_t6_anchorCollarPt ∈
      T6.Φ '' (T6.tower.support ∪ T6.L) :=
    ⟨_, Or.inr hprod.1, hprod.2⟩
  exact ⟨hchart, mem_range_self _, p1bStep3_t6_chart_sub_U T6 hchart,
    p1bStep3_t6_collar_sub_N0 T6 (mem_range_self _)⟩

/-- `T6.baseCarrier` has `< p1bEps1 ε` diameter on both its chart part and its collar part,
so any two points of `T6.baseCarrier` are connected by a `2`-hop `< p1bEps1 ε` chain. -/
lemma p1bStep3_t6_baseCarrier_twoHop_eps1 {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k) :
    ∀ x ∈ T6.baseCarrier, ∀ y ∈ T6.baseCarrier,
      ∃ p : Fin 3 → M, p 0 = x ∧ p 2 = y ∧
        ∀ i : Fin 2, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc)) := by
  let x₀ := T6.collar.collarMap p1bStep3_t6_anchorCollarPt
  obtain ⟨_, _, hx₀U, hx₀N⟩ := p1bStep3_t6_anchor_mem T6
  have hU_eps1 : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
    hasControlDiameter_mono_radius (p1bStep3_deltaOut_le_eps1 ε) (H5.U_small k)
  have hN_eps1 : HasControlDiameter r (p1bEps1 ε) (D.N₀ k) :=
    hasControlDiameter_mono_radius (p1bStep3_hr_deltaOut_le_eps1 ε) (D.hN₀_small k)
  have hstep_to_x0 : ∀ z ∈ T6.baseCarrier,
      dist (r z) (r x₀) < p1bEps1 ε (r z) ∧ dist (r x₀) (r z) < p1bEps1 ε (r x₀) := by
    intro z hz
    rcases hz with hzC | hzCol
    · have hzU := p1bStep3_t6_chart_sub_U T6 hzC
      exact ⟨hU_eps1 z hzU x₀ hx₀U, hU_eps1 x₀ hx₀U z hzU⟩
    · have hzN := p1bStep3_t6_collar_sub_N0 T6 hzCol
      exact ⟨hN_eps1 z hzN x₀ hx₀N, hN_eps1 x₀ hx₀N z hzN⟩
  intro x hx y hy
  refine ⟨![x, x₀, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact (hstep_to_x0 x hx).1
  · exact (hstep_to_x0 y hy).2

/-- Height-5 generalization of `attack6_t5_baseCarrier_pairwise_disjoint`:
for ANY family `T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k`, the compact base carriers
`(T6' k).baseCarrier` are automatically pairwise disjoint across `k ≠ l`. -/
theorem p1bStep3_t6_baseCarrier_pairwise_disjoint
    (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k) :
    Pairwise (fun k l => Disjoint (T6' k).baseCarrier (T6' l).baseCarrier) := by
  have hU_disj_stage1 : ∀ k l, k ≠ l → Disjoint (H5.U k) (D.G_W l).stage1.toThickened.thickening := by
    intro k l hne
    rw [Set.disjoint_left]
    intro x hxU hxS1
    by_cases hxb : x ∈ range (OG.b_W l).map
    · obtain ⟨p, rfl⟩ := hxb
      have hmemExt : (OG.b_W l).map p ∈ OG.obstacleWExt := by
        refine Or.inr (mem_iUnion.mpr ⟨l, ?_⟩)
        let q : outerCollarAnnulus :=
          ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
            change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
            norm_num⟩
        exact ⟨q, by
          change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
          norm_num, (OG.outerCollar l).seam_eq p⟩
      exact H5.U_sub_ext k hxU hmemExt
    · have hcar : x ∈ SmoothModelGrope4D.carrier (h := 5) (H5.G5 l) :=
        Or.inl (Or.inl (Or.inl (by rw [H5.stage1_eq l]; exact hxS1)))
      exact disjoint_left.mp (H5.U_pw hne) hxU (H5.carrier_sdiff_sub l ⟨hcar, hxb⟩)
  intro k l hne
  unfold P1BDirectRerootedSixLevel.baseCarrier
  have hΦk := p1bStep3_t6_chart_sub_U (T6' k)
  have hΦl := p1bStep3_t6_chart_sub_U (T6' l)
  have hBodyDisj : Disjoint (D.G_W k).stage1.toThickened.thickening
      (D.G_W l).stage1.toThickened.thickening :=
    (D.hBody_pw hne).mono (subset_union_left.trans subset_union_left)
      (subset_union_left.trans subset_union_left)
  exact Disjoint.union_left
    (Disjoint.union_right ((H5.U_pw hne).mono hΦk hΦl)
      ((hU_disj_stage1 k l hne).mono hΦk (T6' l).collar_sub_stage1))
    (Disjoint.union_right (((hU_disj_stage1 l k hne.symm).symm).mono (T6' k).collar_sub_stage1 hΦl)
      (hBodyDisj.mono (T6' k).collar_sub_stage1 (T6' l).collar_sub_stage1))

end PerFamily
end ScaleAndBaseCarrier

/-! ## Section 2 — Chain-Budget Open Room Thickening & Automatic Local Finiteness -/

section RoomsAndLocalFiniteness

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Chain-Budget Open Room Thickening (`p1bStep3_openRoom_of_chain_budget`)**:
Given compact `K_int ⊆ OG.obstacleWExtᶜ` and collar set `K_col ⊆ D.N₀ k` such that every pair
`x, y ∈ K_int ∪ K_col` is linked by an `m`-hop `< p1bEps1 ε` chain with `m ≤ 97`, builds an
open neighborhood `Ω ⊇ K_int` inside `OG.obstacleWExtᶜ` such that:
1. `Ω ∪ K_col ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ`, and
2. `HasControlDiameter r (p1bEpsInt ε) (Ω ∪ K_col)` (via `attack3_p1bEps1_chain_budget`
   with `m + 2 ≤ 99` hops!). -/
theorem p1bStep3_openRoom_of_chain_budget
    {k : OG.κ} {K_int K_col : Set M}
    (hKint_sub : K_int ⊆ OG.obstacleWExtᶜ)
    (hKcol_sub : K_col ⊆ D.N₀ k)
    {m : ℕ} (hm : m ≤ 97)
    (hchain : ∀ x ∈ K_int ∪ K_col, ∀ y ∈ K_int ∪ K_col,
      ∃ p : Fin (m + 1) → M, p 0 = x ∧ p ⟨m, Nat.lt_succ_self m⟩ = y ∧
        ∀ i : Fin m, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc))) :
    ∃ Ω : Set M,
      IsOpen Ω ∧
      K_int ⊆ Ω ∧
      Ω ⊆ OG.obstacleWExtᶜ ∧
      Ω ∪ K_col ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ ∧
      HasControlDiameter r (p1bEpsInt ε) (Ω ∪ K_col) := by
  let U_pt : M → Set M := fun z =>
    OG.obstacleWExtᶜ ∩
      {x : M | dist (r x) (r z) < p1bEps1 ε (r x) ∧ dist (r z) (r x) < p1bEps1 ε (r z)}
  have hU_open : ∀ z, IsOpen (U_pt z) := fun z =>
    OG.isClosed_obstacleWExt.isOpen_compl.inter
      ((isOpen_lt (P.continuous_r.dist continuous_const) ((p1bEps1 ε).continuous_toFun.comp P.continuous_r)).inter
        (isOpen_lt (continuous_const.dist P.continuous_r) continuous_const))
  have hU_mem : ∀ z ∈ K_int, z ∈ U_pt z := fun z hz =>
    ⟨hKint_sub hz, by simp [dist_self, (p1bEps1 ε).pos], by simp [dist_self, (p1bEps1 ε).pos]⟩
  let Ω : Set M := ⋃ z ∈ K_int, U_pt z
  have hΩ_open : IsOpen Ω := isOpen_biUnion fun z _ => hU_open z
  have hKint_Ω : K_int ⊆ Ω := fun z hz => mem_biUnion hz (hU_mem z hz)
  have hΩ_ext : Ω ⊆ OG.obstacleWExtᶜ := iUnion₂_subset fun _ _ => inter_subset_left
  have hΩ_allow : Ω ∪ K_col ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ :=
    union_subset (hΩ_ext.trans subset_union_right) (hKcol_sub.trans subset_union_left)
  have hΩ_small : HasControlDiameter r (p1bEpsInt ε) (Ω ∪ K_col) := by
    refine attack3_p1bEps1_chain_budget (k := m + 2) (by omega) ?_
    intro x hx y hy
    have hsnap : ∀ w ∈ Ω ∪ K_col, ∃ z ∈ K_int ∪ K_col,
        dist (r w) (r z) < p1bEps1 ε (r w) ∧ dist (r z) (r w) < p1bEps1 ε (r z) := by
      intro w hw
      rcases hw with hwΩ | hwC
      · obtain ⟨z, hzK, hwU⟩ := mem_iUnion₂.mp hwΩ
        exact ⟨z, Or.inl hzK, hwU.2.1, hwU.2.2⟩
      · exact ⟨w, Or.inr hwC, by simp [dist_self, (p1bEps1 ε).pos], by simp [dist_self, (p1bEps1 ε).pos]⟩
    obtain ⟨zx, hzx, hx_zx, _⟩ := hsnap x hx
    obtain ⟨zy, hzy, _, zy_hy⟩ := hsnap y hy
    obtain ⟨p, hp0, hpm, hstep⟩ := hchain zx hzx zy hzy
    let q : Fin (m + 3) → M := fun i =>
      if h0 : i.1 = 0 then x
      else if hle : i.1 ≤ m + 1 then p ⟨i.1 - 1, by omega⟩
      else y
    refine ⟨q, ?_, ?_, fun i => ?_⟩
    · simp [q]
    · simp [q]
    · by_cases hi0 : i.1 = 0
      · have hq0 : q i.castSucc = x := by
          dsimp only [q]; rw [dite_eq_left (by simp [hi0])]
        have hq1 : q i.succ = zx := by
          dsimp only [q]
          rw [dite_eq_right (by simp), dite_eq_left (by simp [hi0])]
          simpa [hi0] using hp0
        rw [hq0, hq1]; exact hx_zx
      · by_cases him : i.1 = m + 1
        · have hq0 : q i.castSucc = zy := by
            dsimp only [q]
            rw [dite_eq_right (by simp [him]), dite_eq_left (by simp [him])]
            simpa [him] using hpm
          have hq1 : q i.succ = y := by
            dsimp only [q]
            rw [dite_eq_right (by simp), dite_eq_right (by simp [him])]
          rw [hq0, hq1]; exact zy_hy
        · have hlt : i.1 < m + 1 := by omega
          have hq0 : q i.castSucc = p ⟨i.1 - 1, by omega⟩ := by
            dsimp only [q]
            rw [dite_eq_right (by simp [hi0]), dite_eq_left (by simp; omega)]
            rfl
          have hq1 : q i.succ = p ⟨i.1, by omega⟩ := by
            dsimp only [q]
            rw [dite_eq_right (by simp), dite_eq_left (by simp; omega)]
            congr 1
          rw [hq0, hq1]
          let j : Fin m := ⟨i.1 - 1, by omega⟩
          have hj0 : j.castSucc = ⟨i.1 - 1, by omega⟩ := rfl
          have hj1 : j.succ = ⟨i.1, by omega⟩ := by ext; simp [j]; omega
          rw [← hj0, ← hj1]
          exact hstep j
  exact ⟨Ω, hΩ_open, hKint_Ω, hΩ_ext, hΩ_allow, hΩ_small⟩

/-- **Unconditional Local Finiteness from `p1bEpsInt ε` Control Diameter + `P.proper_r` + `H5.U_lf`**:
If each set `A k` has `HasControlDiameter r (p1bEpsInt ε) (A k)` and meets
`H5.U k ∪ range (OG.outerCollar k).collarMap`, then `LocallyFinite A` holds automatically! -/
theorem p1bStep3_locallyFinite_of_epsInt_rooms
    (A : OG.κ → Set M)
    (hsmall : ∀ k, HasControlDiameter r (p1bEpsInt ε) (A k))
    (hanchor : ∀ k, (A k ∩ (H5.U k ∪ range (OG.outerCollar k).collarMap)).Nonempty) :
    LocallyFinite A := by
  intro x
  -- Take a small open ball `V` around `x` whose `r`-image lies inside `[0, R₀]`.
  let V : Set M := r ⁻¹' {t : HalfLine | t.1 < (r x).1 + 1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_subtype_val continuous_const).preimage P.continuous_r
  have hV_mem : x ∈ V := by change (r x).1 < (r x).1 + 1; linarith
  -- Compute an upper bound `B` on `p1bEpsInt ε t` for `t ∈ [0, (r x).1 + 1]`.
  let R₀ : ℝ := (r x).1 + 1
  have hR₀_nonneg : 0 ≤ R₀ := by linarith [(r x).2]
  let I₀ : Set HalfLine := {t : HalfLine | t.1 ≤ R₀}
  have hI₀_cpt : IsCompact I₀ := by
    have hsub : I₀ = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R₀ := by
      ext t; simp [I₀, t.2]
    rw [hsub]
    exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  have hI₀_ne : I₀.Nonempty := ⟨r x, by change (r x).1 ≤ (r x).1 + 1; linarith⟩
  obtain ⟨t_max, _, ht_max⟩ := hI₀_cpt.exists_isMaxOn hI₀_ne (p1bEpsInt ε).continuous_toFun.continuousOn
  let M_rad : ℝ := p1bEpsInt ε t_max
  let R₁ : ℝ := R₀ + M_rad
  let I₁ : Set HalfLine := {t : HalfLine | t.1 ≤ R₁}
  have hI₁_cpt : IsCompact I₁ := by
    have hsub : I₁ = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R₁ := by
      ext t; simp [I₁, t.2]
    rw [hsub]
    exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  -- By `P.proper_r`, `K₁ := r ⁻¹' I₁` is compact in `M`!
  have hK₁_cpt : IsCompact (r ⁻¹' I₁) :=
    (isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩).isCompact_preimage hI₁_cpt
  -- By `H5.U_lf`, only finitely many `k` have `H5.U k ∪ range (OG.outerCollar k).collarMap` meeting `K₁`.
  have hfin_K₁ : {k : OG.κ | ((H5.U k ∪ range (OG.outerCollar k).collarMap) ∩ (r ⁻¹' I₁)).Nonempty}.Finite :=
    H5.U_lf.finite_nonempty_inter_compact hK₁_cpt
  refine ⟨V, hV_open.mem_nhds hV_mem, hfin_K₁.subset fun k hk => ?_⟩
  obtain ⟨y, hyA, hyV⟩ := hk
  obtain ⟨z, hzA, hzU⟩ := hanchor k
  have hyI₀ : r y ∈ I₀ := le_of_lt (show (r y).1 < R₀ from hyV)
  have hdist : dist (r y) (r z) < p1bEpsInt ε (r y) := hsmall k y hyA z hzA
  have hrad_le : p1bEpsInt ε (r y) ≤ M_rad := ht_max hyI₀
  have hrz_le : (r z).1 ≤ R₁ := by
    have hsub_le : (r z).1 - (r y).1 ≤ dist (r y) (r z) := by
      have habs : |(r y).1 - (r z).1| = dist (r y) (r z) := by
        rw [Subtype.dist_eq, Real.dist_eq]
      linarith [neg_abs_le ((r y).1 - (r z).1)]
    have hy_le : (r y).1 ≤ R₀ := hyI₀
    linarith
  exact ⟨z, hzU, hrz_le⟩

end RoomsAndLocalFiniteness

/-! ## Section 3 — Per-Index Disk Interior Rooms `V_t k t` & End-Game Assembly -/

section EndGameAssembly

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Per-Index Open Disk Interior Rooms (`p1bStep3_build_Vt_rooms`)**:
Given a 6-level body chart `T6'` and pairwise core-disjoint `SwarmLevel4OutletDisk`s `F7`
whose open disk interiors avoid `T6'.baseCarrier` and whose cores avoid `OG.obstacleWExt`,
constructs pairwise-disjoint open rooms `V_t t` satisfying all six `V_*` fields of
`P1BDirectSeparatedSevenLevelPreData`. -/
theorem p1bStep3_build_Vt_rooms
    {k : OG.κ} (T6' : P1BDirectRerootedSixLevel D H5.U k)
    (F7 : ∀ t : T6'.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6'.tower.terminalBoundary t) T6'.Φ (T6'.D_o t) (T6'.U_mod t))
    (hF_open_base : ∀ t (u : Euc2), ‖u‖ < 1 →
      (F7 t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6'.baseCarrier)
    (hF_core_obs : ∀ t, Disjoint (range (F7 t).disc.disc.core) OG.obstacleWExt)
    (hF_pair : Pairwise (fun t s =>
      Disjoint (range (F7 t).disc.disc.core) (range (F7 s).disc.disc.core))) :
    ∃ V_t : T6'.tower.Terminal → Set M,
      (∀ t, IsOpen (V_t t)) ∧
      (∀ t, Disjoint (V_t t) (T6'.Φ '' (T6'.tower.support ∪ T6'.L))) ∧
      Pairwise (fun t s => Disjoint (V_t t) (V_t s)) ∧
      (∀ t, Disjoint (V_t t) (T6'.collar.collarMap '' outerCollarClosedHalf)) ∧
      (∀ t, Disjoint (V_t t) OG.obstacleWExt) ∧
      (∀ t (u : Euc2), ‖u‖ < 1 →
        (F7 t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t) := by
  have hB_closed : IsClosed (T6'.baseCarrier ∪ OG.obstacleWExt) :=
    T6'.isCompact_baseCarrier.isClosed.union OG.isClosed_obstacleWExt
  let A : T6'.tower.Terminal → Set M := fun t =>
    (fun u : Euc2 => (F7 t).disc.disc.extMap (euc2ProdToEuc4 (u, 0))) '' OpenD2
  have hA_sub_core : ∀ t, A t ⊆ range (F7 t).disc.disc.core := by
    rintro t _ ⟨u, hu, rfl⟩
    let u' : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hu).le⟩
    exact ⟨u', ((F7 t).disc.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  have hcl_sub_core : ∀ t, closure (A t) ⊆ range (F7 t).disc.disc.core := fun t => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact closure_minimal (hA_sub_core t) (isCompact_range (F7 t).disc.disc.core.continuous).isClosed
  have hAB : ∀ t, Disjoint (A t) (T6'.baseCarrier ∪ OG.obstacleWExt) := by
    intro t
    refine disjoint_union_right.mpr ⟨?_, (hF_core_obs t).mono_left (hA_sub_core t)⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hmem
    exact hF_open_base t u (mem_ball_zero_iff.mp hu) hmem
  have hAA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A t₁)) (A t₂) := fun t₁ t₂ hne =>
    (hF_pair hne).mono (hcl_sub_core t₁) (hA_sub_core t₂)
  obtain ⟨V_t, hVo, hAV, hVB, hVp⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hB_closed A hAB hAA
  refine ⟨V_t, hVo,
    fun t => (hVB t).mono_right (subset_union_left.trans subset_union_left),
    hVp,
    fun t => (hVB t).mono_right
      (((image_subset_range _ _).trans subset_union_right).trans subset_union_left),
    fun t => (hVB t).mono_right subset_union_right,
    fun t u hu => hAV t ⟨u, mem_ball_zero_iff.mpr hu, rfl⟩⟩

/-- **Unconditional End-Game Assembly (`p1bStep3_assemble_separatedSevenLevel`)**:
Given updated 6-level bodies `T6' k` and globally pairwise core-disjoint, body-clear,
obstacle-clear, `≤ 47`-hop `< p1bEps1 ε`-anchored Level-7 outlet disks `F7 k t`, constructs
literal `P1BDirectSeparatedSevenLevelPreData D H5` (building `Ω k`, `V_t k t`, `Ω_allowed`,
`Ω_small`, `Ω_lf`, and `preCarrier_pw` unconditionally!). -/
theorem p1bStep3_assemble_separatedSevenLevel
    (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (F7 : ∀ k (t : (T6' k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((T6' k).tower.terminalBoundary t) (T6' k).Φ ((T6' k).D_o t) ((T6' k).U_mod t))
    (hF_open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
      (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6' k).baseCarrier)
    (hF_foreign_base : ∀ k t l, k ≠ l →
      Disjoint (range (F7 k t).disc.disc.core) (T6' l).baseCarrier)
    (hF_obs : ∀ k t, Disjoint (range (F7 k t).disc.disc.core) OG.obstacleWExt)
    (hF_pair_same : ∀ k, Pairwise (fun t s : (T6' k).tower.Terminal =>
      Disjoint (range (F7 k t).disc.disc.core) (range (F7 k s).disc.disc.core)))
    (hF_pair_cross : ∀ k l, k ≠ l → ∀ (t : (T6' k).tower.Terminal) (s : (T6' l).tower.Terminal),
      Disjoint (range (F7 k t).disc.disc.core) (range (F7 l s).disc.disc.core))
    {m_rad : ℕ} (hm_rad : m_rad ≤ 47)
    (hF_anchor_chain : ∀ k (t : (T6' k).tower.Terminal) (x : M),
      x ∈ range (F7 k t).disc.disc.core →
      ∃ p : Fin (m_rad + 1) → M,
        p 0 = x ∧
        p ⟨m_rad, Nat.lt_succ_self m_rad⟩ = (T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt ∧
        (∀ i : Fin m_rad, dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc))) ∧
        (∀ i : Fin m_rad, dist (r (p i.succ)) (r (p i.castSucc)) < p1bEps1 ε (r (p i.succ)))) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) := by
  classical
  -- Step 1: Build `Ω k` for each `k` via `p1bStep3_openRoom_of_chain_budget` with `2 * m_rad + 2 ≤ 96 ≤ 97` hops!
  have hΩ_ex : ∀ k : OG.κ, ∃ Ωk : Set M,
      IsOpen Ωk ∧
      (T6' k).Φ '' ((T6' k).tower.support ∪ (T6' k).L) ⊆ Ωk ∧
      (∀ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core ⊆ Ωk) ∧
      Ωk ∪ range (T6' k).collar.collarMap ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ ∧
      HasControlDiameter r (p1bEpsInt ε) (Ωk ∪ range (T6' k).collar.collarMap) := by
    intro k
    let K_int : Set M := (T6' k).Φ '' ((T6' k).tower.support ∪ (T6' k).L) ∪
      ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core
    let K_col : Set M := range (T6' k).collar.collarMap
    have hKint_ext : K_int ⊆ OG.obstacleWExtᶜ :=
      union_subset ((p1bStep3_t6_chart_sub_U (T6' k)).trans (H5.U_sub_ext k))
        (iUnion_subset fun t => (hF_obs k t).subset_compl_right)
    let x₀ := (T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt
    obtain ⟨_, _, hx₀U, hx₀N⟩ := p1bStep3_t6_anchor_mem (T6' k)
    have hU_eps1 : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
      hasControlDiameter_mono_radius (p1bStep3_deltaOut_le_eps1 ε) (H5.U_small k)
    have hN_eps1 : HasControlDiameter r (p1bEps1 ε) (D.N₀ k) :=
      hasControlDiameter_mono_radius (p1bStep3_hr_deltaOut_le_eps1 ε) (D.hN₀_small k)
    -- Every point `x ∈ K_int ∪ K_col` reaches `x₀` in `m_rad + 1` hops (both forward and backward).
    have hto_x0 : ∀ x ∈ K_int ∪ K_col,
        ∃ q : Fin (m_rad + 2) → M, q 0 = x ∧ q ⟨m_rad + 1, Nat.lt_succ_self _⟩ = x₀ ∧
          (∀ i : Fin (m_rad + 1), dist (r (q i.castSucc)) (r (q i.succ)) < p1bEps1 ε (r (q i.castSucc))) ∧
          (∀ i : Fin (m_rad + 1), dist (r (q i.succ)) (r (q i.castSucc)) < p1bEps1 ε (r (q i.succ))) := by
      intro x hx
      have hsingle (h1 : dist (r x) (r x₀) < p1bEps1 ε (r x))
          (h2 : dist (r x₀) (r x) < p1bEps1 ε (r x₀)) :
          ∃ q : Fin (m_rad + 2) → M, q 0 = x ∧ q ⟨m_rad + 1, Nat.lt_succ_self _⟩ = x₀ ∧
            (∀ i : Fin (m_rad + 1), dist (r (q i.castSucc)) (r (q i.succ)) < p1bEps1 ε (r (q i.castSucc))) ∧
            (∀ i : Fin (m_rad + 1), dist (r (q i.succ)) (r (q i.castSucc)) < p1bEps1 ε (r (q i.succ))) := by
        let q : Fin (m_rad + 2) → M := fun i => if i.1 = 0 then x else x₀
        refine ⟨q, by simp [q], by simp [q], fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.1 = 0
          · have hq0 : q i.castSucc = x := by dsimp only [q]; rw [ite_eq_left (by simp [hi])]
            have hq1 : q i.succ = x₀ := by dsimp only [q]; rw [ite_eq_right (by simp)]
            rw [hq0, hq1]; exact h1
          · have hq0 : q i.castSucc = x₀ := by dsimp only [q]; rw [ite_eq_right (by simp [hi])]
            have hq1 : q i.succ = x₀ := by dsimp only [q]; rw [ite_eq_right (by simp)]
            rw [hq0, hq1, dist_self]; exact (p1bEps1 ε).pos _
        · by_cases hi : i.1 = 0
          · have hq0 : q i.castSucc = x := by dsimp only [q]; rw [ite_eq_left (by simp [hi])]
            have hq1 : q i.succ = x₀ := by dsimp only [q]; rw [ite_eq_right (by simp)]
            rw [hq0, hq1]; exact h2
          · have hq0 : q i.castSucc = x₀ := by dsimp only [q]; rw [ite_eq_right (by simp [hi])]
            have hq1 : q i.succ = x₀ := by dsimp only [q]; rw [ite_eq_right (by simp)]
            rw [hq0, hq1, dist_self]; exact (p1bEps1 ε).pos _
      rcases hx with (hxC | hxF) | hxCol
      · have hxU := p1bStep3_t6_chart_sub_U (T6' k) hxC
        exact hsingle (hU_eps1 x hxU x₀ hx₀U) (hU_eps1 x₀ hx₀U x hxU)
      · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxF
        obtain ⟨p, hp0, hpm, hfwd, hbwd⟩ := hF_anchor_chain k t x hxt
        let q : Fin (m_rad + 2) → M := fun i =>
          if h : i.1 ≤ m_rad then p ⟨i.1, by omega⟩ else x₀
        refine ⟨q, by simp [q, hp0], by simp [q], fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.1 < m_rad
          · have hq0 : q i.castSucc = p ⟨i.1, by omega⟩ := by
              dsimp only [q]; rw [dite_eq_left (by simp; omega)]; rfl
            have hq1 : q i.succ = p ⟨i.1 + 1, by omega⟩ := by
              dsimp only [q]; rw [dite_eq_left (by simp; omega)]; rfl
            rw [hq0, hq1]
            exact hfwd ⟨i.1, hi⟩
          · have heq : i.1 = m_rad := by omega
            have hq0 : q i.castSucc = x₀ := by
              dsimp only [q]; rw [dite_eq_left (by simp [heq])]; simpa [heq] using hpm
            have hq1 : q i.succ = x₀ := by dsimp only [q]; rw [dite_eq_right (by simp [heq])]
            rw [hq0, hq1, dist_self]; exact (p1bEps1 ε).pos _
        · by_cases hi : i.1 < m_rad
          · have hq0 : q i.castSucc = p ⟨i.1, by omega⟩ := by
              dsimp only [q]; rw [dite_eq_left (by simp; omega)]; rfl
            have hq1 : q i.succ = p ⟨i.1 + 1, by omega⟩ := by
              dsimp only [q]; rw [dite_eq_left (by simp; omega)]; rfl
            rw [hq0, hq1]
            exact hbwd ⟨i.1, hi⟩
          · have heq : i.1 = m_rad := by omega
            have hq0 : q i.castSucc = x₀ := by
              dsimp only [q]; rw [dite_eq_left (by simp [heq])]; simpa [heq] using hpm
            have hq1 : q i.succ = x₀ := by dsimp only [q]; rw [dite_eq_right (by simp [heq])]
            rw [hq0, hq1, dist_self]; exact (p1bEps1 ε).pos _
      · have hxN := p1bStep3_t6_collar_sub_N0 (T6' k) hxCol
        exact hsingle (hN_eps1 x hxN x₀ hx₀N) (hN_eps1 x₀ hx₀N x hxN)
    have hchain_all : ∀ x ∈ K_int ∪ K_col, ∀ y ∈ K_int ∪ K_col,
        ∃ p : Fin (2 * m_rad + 2 + 1) → M, p 0 = x ∧ p ⟨2 * m_rad + 2, Nat.lt_succ_self _⟩ = y ∧
          ∀ i : Fin (2 * m_rad + 2), dist (r (p i.castSucc)) (r (p i.succ)) < p1bEps1 ε (r (p i.castSucc)) := by
      intro x hx y hy
      obtain ⟨qx, hqx0, hqxm, hqxf, _⟩ := hto_x0 x hx
      obtain ⟨qy, hqy0, hqym, _, hqyb⟩ := hto_x0 y hy
      let p : Fin (2 * m_rad + 3) → M := fun i =>
        if h : i.1 ≤ m_rad + 1 then qx ⟨i.1, by omega⟩
        else qy ⟨2 * m_rad + 2 - i.1, by omega⟩
      refine ⟨p, ?_, ?_, fun i => ?_⟩
      · dsimp only [p]; rw [dite_eq_left (by simp)]; exact hqx0
      · dsimp only [p]; rw [dite_eq_right (by simp; omega)]
        simpa [show 2 * m_rad + 2 - (2 * m_rad + 2) = 0 by omega] using hqy0
      · by_cases hi : i.1 < m_rad + 1
        · have hp0 : p i.castSucc = qx ⟨i.1, by omega⟩ := by
            dsimp only [p]; rw [dite_eq_left (by simp; omega)]; rfl
          have hp1 : p i.succ = qx ⟨i.1 + 1, by omega⟩ := by
            dsimp only [p]; rw [dite_eq_left (by simp; omega)]; rfl
          rw [hp0, hp1]
          exact hqxf ⟨i.1, hi⟩
        · by_cases heq : i.1 = m_rad + 1
          · have hp0 : p i.castSucc = qy ⟨m_rad + 1, Nat.lt_succ_self _⟩ := by
              dsimp only [p]; rw [dite_eq_left (by simp [heq])]
              rw [hqym]; simpa [heq] using hqxm
            have hp1 : p i.succ = qy ⟨m_rad, by omega⟩ := by
              dsimp only [p]; rw [dite_eq_right (by simp [heq])]
              congr 1; ext; simp [heq]; omega
            rw [hp0, hp1]
            exact hqyb ⟨m_rad, by omega⟩
          · have hp0 : p i.castSucc = qy ⟨2 * m_rad + 2 - i.1, by omega⟩ := by
              dsimp only [p]; rw [dite_eq_right (by simp; omega)]; rfl
            have hp1 : p i.succ = qy ⟨2 * m_rad + 2 - (i.1 + 1), by omega⟩ := by
              dsimp only [p]; rw [dite_eq_right (by simp; omega)]; rfl
            rw [hp0, hp1]
            let j : Fin (m_rad + 1) := ⟨2 * m_rad + 2 - (i.1 + 1), by omega⟩
            have hj0 : j.castSucc = ⟨2 * m_rad + 2 - (i.1 + 1), by omega⟩ := rfl
            have hj1 : j.succ = ⟨2 * m_rad + 2 - i.1, by omega⟩ := by ext; simp [j]; omega
            rw [← hj0, ← hj1]
            exact hqyb j
    obtain ⟨Ωk, hΩo, hKΩ, _, hΩall, hΩsm⟩ :=
      p1bStep3_openRoom_of_chain_budget (D := D) (k := k)
        hKint_ext (p1bStep3_t6_collar_sub_N0 (T6' k)) (m := 2 * m_rad + 2) (by omega) hchain_all
    exact ⟨Ωk, hΩo, subset_union_left.trans hKΩ,
      fun t => ((subset_iUnion _ t).trans subset_union_right).trans hKΩ, hΩall, hΩsm⟩
  choose Ω hΩ_open hΩ_chart hΩ_core hΩ_allow hΩ_small using hΩ_ex
  -- Step 2: Automatic `Ω_lf` via `p1bStep3_locallyFinite_of_epsInt_rooms`.
  have hΩ_lf : LocallyFinite (fun k => Ω k ∪ range (T6' k).collar.collarMap) :=
    p1bStep3_locallyFinite_of_epsInt_rooms (H5 := H5)
      (fun k => Ω k ∪ range (T6' k).collar.collarMap) hΩ_small fun k => by
        obtain ⟨_, hcol, hxU, _⟩ := p1bStep3_t6_anchor_mem (T6' k)
        exact ⟨_, Or.inr hcol, Or.inl hxU⟩
  -- Step 3: Build per-index disk interior rooms `V_t k t`.
  choose V_t hVo hVbase hVp hVcol hVobs hVint using fun k =>
    p1bStep3_build_Vt_rooms (D := D) (H5 := H5) (T6' k) (F7 k)
      (hF_open_own k) (hF_obs k) (hF_pair_same k)
  -- Step 4: Global `preCarrier_pw`.
  have hBase_pw := p1bStep3_t6_baseCarrier_pairwise_disjoint (D := D) (H5 := H5) T6'
  have hPre_pw : Pairwise (fun k l =>
      Disjoint
        ((T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core)
        ((T6' l).baseCarrier ∪ ⋃ t : (T6' l).tower.Terminal, range (F7 l t).disc.disc.core)) := by
    intro k l hne
    exact Disjoint.union_left
      (Disjoint.union_right (hBase_pw hne)
        (disjoint_iUnion_right.mpr fun s => (hF_foreign_base l s k hne.symm).symm))
      (Disjoint.union_right
        (disjoint_iUnion_left.mpr fun t => hF_foreign_base k t l hne)
        (disjoint_iUnion_left.mpr fun t => disjoint_iUnion_right.mpr fun s => hF_pair_cross k l hne t s))
  exact ⟨{
    T6' := T6', F7 := F7,
    Ω := Ω, openΩ := hΩ_open, chart_sub_Ω := hΩ_chart, core_sub_Ω := hΩ_core,
    Ω_allowed := hΩ_allow, Ω_small := hΩ_small, Ω_lf := hΩ_lf,
    V_t := V_t, V_open := hVo, V_avoid_base := hVbase, V_pair := hVp,
    V_collar := hVcol, V_obs := hVobs, disk_interior := hVint,
    preCarrier_pw := hPre_pw }⟩

/-- Trivial special case: if every `(C1.T6 k).tower.Terminal` is empty, `C1` ALREADY yields
`P1BDirectSeparatedSevenLevelPreData D H5` unconditionally. -/
theorem p1bStep3_emptyTerminal_preData
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hEmpty : ∀ k, IsEmpty (C1.T6 k).tower.Terminal) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) :=
  p1bStep3_assemble_separatedSevenLevel C1.T6 C1.cap7
    (fun k t => (hEmpty k).elim t)
    (fun k t => (hEmpty k).elim t)
    (fun k t => (hEmpty k).elim t)
    (fun k t => (hEmpty k).elim t)
    (fun k _ _ t => (hEmpty k).elim t)
    (m_rad := 0) (by omega) (fun k t => (hEmpty k).elim t)

end EndGameAssembly

/-! ## Section 4 — Global Local Finiteness & Countability of `C1.cap7` -/

section Cap7LocalFiniteness

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Each `(C1.cap7 k t)` meets `H5.U k` at its attaching boundary on `(C1.T6 k).tower`. -/
lemma p1bStep3_cap7_meets_U (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (k : OG.κ) (t : (C1.T6 k).tower.Terminal) :
    (range (C1.cap7 k t).disc.disc.framing ∩ H5.U k).Nonempty := by
  let z₀ : complexTwoSpace := ((1 : ℂ), (0 : ℂ))
  have hz₀ : z₀ ∈ attachingCircle := attachingCircle_iff.mpr ⟨by simp [z₀], rfl⟩
  have hcol := (C1.cap7 k t).collar.self_of_nhdsSet hz₀
  change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart z₀) =
      (C1.cap7 k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 z₀) at hcol
  have hz_supp : ((C1.T6 k).tower.terminalBoundary t).chart z₀ ∈ (C1.T6 k).tower.support :=
    (C1.T6 k).tower.outlet_subset t ⟨z₀, hz₀, rfl⟩
  have hU : (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart z₀) ∈ H5.U k :=
    p1bStep3_t6_chart_sub_U (C1.T6 k) ⟨_, Or.inl hz_supp, rfl⟩
  let u₀ : ClosedD2 := ⟨complexToEuc2CLE_A8 1, by
    rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm]; simp⟩
  let p₀ : StandardHandle := (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hpeq : handleToEuc4 p₀ = complexTwoToEuc4CLE_A8 z₀ := by
    simp [handleToEuc4, p₀, u₀, z₀]
  have hfr : (C1.cap7 k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 z₀) ∈
      range (C1.cap7 k t).disc.disc.framing :=
    ⟨p₀, by rw [← (C1.cap7 k t).disc.disc.extMap_eq p₀, hpeq]⟩
  exact ⟨_, hcol ▸ hfr, hU⟩

/-- The union of all Level-7 cap framings attached to `k` is locally finite across `k : OG.κ`. -/
theorem p1bStep3_cap7_union_locallyFinite (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    LocallyFinite (fun k : OG.κ =>
      H5.U k ∪ ⋃ t : (C1.T6 k).tower.Terminal, range (C1.cap7 k t).disc.disc.framing) := by
  refine p1bStep3_locallyFinite_of_epsInt_rooms (H5 := H5) _ (fun k => ?_) (fun k => ?_)
  · refine attack3_p1bEps1_chain_budget (k := 3) (by omega) fun x hx y hy => ?_
    obtain ⟨_, _, hx₀U, _⟩ := p1bStep3_t6_anchor_mem (C1.T6 k)
    let x₀ := (C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt
    have hU_eps1 : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
      hasControlDiameter_mono_radius (p1bStep3_deltaOut_le_eps1 ε) (H5.U_small k)
    have hsnap : ∀ w ∈ H5.U k ∪ ⋃ t : (C1.T6 k).tower.Terminal, range (C1.cap7 k t).disc.disc.framing,
        ∃ u ∈ H5.U k, dist (r w) (r u) < p1bEps1 ε (r w) ∧ dist (r u) (r w) < p1bEps1 ε (r u) := by
      intro w hw
      rcases hw with hwU | hwC
      · exact ⟨w, hwU, by simp [dist_self, (p1bEps1 ε).pos], by simp [dist_self, (p1bEps1 ε).pos]⟩
      · obtain ⟨t, hwt⟩ := mem_iUnion.mp hwC
        obtain ⟨u, huC, huU⟩ := p1bStep3_cap7_meets_U C1 k t
        exact ⟨u, huU, C1.cap7_small k t w hwt u huC, C1.cap7_small k t u huC w hwt⟩
    obtain ⟨ux, huxU, hwx, _⟩ := hsnap x hx
    obtain ⟨uy, huyU, _, huyw⟩ := hsnap y hy
    refine ⟨![x, ux, uy, y], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact hwx
    · exact hU_eps1 ux huxU uy huyU
    · exact huyw
  · obtain ⟨_, _, hx₀U, _⟩ := p1bStep3_t6_anchor_mem (C1.T6 k)
    exact ⟨_, Or.inl hx₀U, Or.inl hx₀U⟩

/-- The indexed family of all Level-7 cap framings over `(k, t) : Σ k, (C1.T6 k).tower.Terminal`
is globally `LocallyFinite`! -/
theorem p1bStep3_cap7_locallyFinite (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    LocallyFinite (fun p : Σ k : OG.κ, (C1.T6 k).tower.Terminal =>
      range (C1.cap7 p.1 p.2).disc.disc.framing) := by
  intro x
  obtain ⟨V, hVx, hfinK⟩ := p1bStep3_cap7_union_locallyFinite C1 x
  refine ⟨V, hVx, ?_⟩
  have hsub : {p : Σ k : OG.κ, (C1.T6 k).tower.Terminal |
        (range (C1.cap7 p.1 p.2).disc.disc.framing ∩ V).Nonempty} ⊆
      ⋃ k ∈ {k : OG.κ | ((H5.U k ∪ ⋃ t : (C1.T6 k).tower.Terminal,
          range (C1.cap7 k t).disc.disc.framing) ∩ V).Nonempty},
        (fun t : (C1.T6 k).tower.Terminal => (⟨k, t⟩ : Σ k, (C1.T6 k).tower.Terminal)) '' univ := by
    rintro ⟨k, t⟩ ⟨y, hyC, hyV⟩
    refine mem_biUnion ?_ (mem_image_of_mem _ (mem_univ t))
    exact ⟨y, Or.inr (mem_iUnion.mpr ⟨t, hyC⟩), hyV⟩
  exact (hfinK.biUnion fun k _ => Set.toFinite _).subset hsub

/-- The index type `OG.κ` is `Countable` (since `H5.U k` are pairwise disjoint nonempty open sets
in the second-countable manifold `M`), and hence `Σ k : OG.κ, (C1.T6 k).tower.Terminal` is `Countable`! -/
theorem p1bStep3_kappa_countable (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Countable OG.κ := by
  obtain ⟨B, hBc, -, hBbasis⟩ := TopologicalSpace.exists_countable_basis M
  have hpick : ∀ k : OG.κ, ∃ b : B, b.1.Nonempty ∧ b.1 ⊆ H5.U k := fun k => by
    obtain ⟨_, _, hxU, _⟩ := p1bStep3_t6_anchor_mem (C1.T6 k)
    obtain ⟨b, hbB, hxb, hbU⟩ := hBbasis.mem_nhds_iff.mp ((H5.U_open k).mem_nhds hxU)
    exact ⟨⟨b, hbB⟩, ⟨_, hxb⟩, hbU⟩
  choose f hfne hfsub using hpick
  have hinj : Function.Injective f := fun k l hkl => by
    by_contra hne
    obtain ⟨x, hx⟩ := hfne k
    exact disjoint_left.mp (H5.U_pw hne) (hfsub k hx) (hfsub l (hkl ▸ hx))
  have : Countable B := hBc.to_subtype
  exact hinj.countable

theorem p1bStep3_terminals_countable (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) :
    Countable (Σ k : OG.κ, (C1.T6 k).tower.Terminal) := by
  have : Countable OG.κ := p1bStep3_kappa_countable C1
  have : ∀ k : OG.κ, Countable (C1.T6 k).tower.Terminal := fun _ => inferInstance
  infer_instance

end Cap7LocalFiniteness

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_t6_baseCarrier_pairwise_disjoint
#print axioms Poincare4DModern.Core.p1bStep3_openRoom_of_chain_budget
#print axioms Poincare4DModern.Core.p1bStep3_locallyFinite_of_epsInt_rooms
#print axioms Poincare4DModern.Core.p1bStep3_build_Vt_rooms
#print axioms Poincare4DModern.Core.p1bStep3_assemble_separatedSevenLevel
#print axioms Poincare4DModern.Core.p1bStep3_cap7_locallyFinite
#print axioms Poincare4DModern.Core.p1bStep3_terminals_countable
