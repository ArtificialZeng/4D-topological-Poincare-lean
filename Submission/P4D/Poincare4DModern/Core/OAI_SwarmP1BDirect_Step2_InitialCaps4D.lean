import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SixLevelReroot4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Attack_Findings4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4DualElim_BodyClearCaps4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 3: Quantitative `OG.one_connected_compl_eta` Controlled Fills, Two-Sided Smooth Relative Caps & `3`-Hop `p1bEps1` Scale Budget (`OAI_SwarmP1BDirect_Step2_InitialCaps4D`)

Builds initial controlled Level-7 caps and spatial separation / scale infrastructure for
`P1BDirectOneStoreyCappedTowerV2` with ZERO reliance on `AmbientTowerDomain` or `InessentialIn V V`.
Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Openness of Control Diameter & `3`-Hop `p1bEps1` Budget -/

section ScaleAndLocalFiniteness

/-- If a compact set `A` has `HasControlDiameter r η A` and `r : M → HalfLine` is continuous,
then there is an open neighborhood `W ⊇ A` with the SAME `HasControlDiameter r η W`. -/
theorem p1bStep2_exists_open_hasControlDiameter_of_compact
    {M : Type*} [MetricSpace M] {r : M → HalfLine} (hr : Continuous r)
    {η : ControlRadius} {A : Set M} (hA_cpt : IsCompact A) (hA_ctrl : HasControlDiameter r η A) :
    ∃ W : Set M, IsOpen W ∧ A ⊆ W ∧ HasControlDiameter r η W := by
  by_cases hne : A.Nonempty
  · let f : M × M → ℝ := fun p => η (r p.1) - dist (r p.1) (r p.2)
    have hf_cont : Continuous f :=
      (η.continuous_toFun.comp (hr.comp continuous_fst)).sub
        ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      (hA_cpt.prod hA_cpt).exists_isMinOn (hne.prod hne) hf_cont.continuousOn
    let m : ℝ := f p₀
    have hm_pos : 0 < m := sub_pos.mpr (hA_ctrl p₀.1 hp₀_mem.1 p₀.2 hp₀_mem.2)
    have hpt : ∀ x ∈ A, ∃ ρ > 0, ∀ x' ∈ Metric.ball x ρ,
        dist (r x') (r x) < m / 4 ∧ |η (r x') - η (r x)| < m / 4 := by
      intro x _
      have hr_at := Metric.continuousAt_iff.mp (hr.continuousAt (x := x)) (m / 4) (by positivity)
      have hη_at := Metric.continuousAt_iff.mp ((η.continuous_toFun.comp hr).continuousAt (x := x)) (m / 4) (by positivity)
      obtain ⟨ρ₁, hρ₁, h1⟩ := hr_at
      obtain ⟨ρ₂, hρ₂, h2⟩ := hη_at
      refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun x' hx' => ?_⟩
      have hd : dist x' x < min ρ₁ ρ₂ := mem_ball.mp hx'
      exact ⟨h1 (lt_of_lt_of_le hd (min_le_left _ _)),
        by simpa [Real.dist_eq] using h2 (lt_of_lt_of_le hd (min_le_right _ _))⟩
    choose ρ hρ_pos hρ_bound using fun x : A => hpt x.1 x.2
    let W : Set M := ⋃ x : A, Metric.ball x.1 (ρ x)
    refine ⟨W, isOpen_iUnion fun _ => Metric.isOpen_ball,
      fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩, ?_⟩
    intro x' hx' y' hy'
    obtain ⟨x, hxB⟩ := mem_iUnion.mp hx'
    obtain ⟨y, hyB⟩ := mem_iUnion.mp hy'
    have hx := hρ_bound x x' hxB
    have hy := hρ_bound y y' hyB
    have hxy : m ≤ η (r x.1) - dist (r x.1) (r y.1) := hp₀_min (show (x.1, y.1) ∈ A ×ˢ A from ⟨x.2, y.2⟩)
    have hη_le : η (r x.1) - η (r x') < m / 4 := by
      have := (abs_lt.mp hx.2).1; linarith
    linarith [dist_triangle (r x') (r x.1) (r y.1), dist_triangle (r x') (r y.1) (r y'),
      dist_comm (r y.1) (r y'), hx.1, hy.1, hxy, hη_le]
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨∅, isOpen_empty, hne.subset, fun _ hx => hx.elim⟩

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

lemma p1bStep2_deltaOut_le_ccr3_etaFill (t : HalfLine) :
    p1bDeltaOut ε t ≤ chainControlRadius (p1bEtaFill ε) 3 (by omega) t :=
  (chainControlRadius_le_self (p1bEta0 ε) (by omega) t).trans
    (chainControlRadius_le_self (chainControlRadius (p1bEtaFill ε) 3 (by omega)) (by omega) t)

lemma p1bStep2_gropeHeightRaising_le_ccr3_etaFill (t : HalfLine) :
    gropeHeightRaisingRadius (p1bDeltaOut ε) t ≤ chainControlRadius (p1bEtaFill ε) 3 (by omega) t := by
  have h := (attack4_gropeHeightRaisingRadius_exact_collapse (p1bDeltaOut ε) t).2
  have hpos : (0 : ℝ) < p1bDeltaOut ε t := (p1bDeltaOut ε).pos t
  have h1 : p1bDeltaOut ε t / (64 * (20 : ℝ) ^ 8) ≤ p1bDeltaOut ε t :=
    div_le_self hpos.le (by norm_num)
  exact (h.trans h1).trans (p1bStep2_deltaOut_le_ccr3_etaFill t)

/-- Every index's combined room `H5.U l ∪ D.N₀ l` has `HasControlDiameter r (p1bEtaFill ε)`. -/
theorem p1bStep2_U_union_N₀_etaFill
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D)
    (E : ∀ l, P1BDirectRerootedSixLevelExtra D H5 l)
    (l : OG.κ) :
    HasControlDiameter r (p1bEtaFill ε) (H5.U l ∪ D.N₀ l) := by
  have hU : HasControlDiameter r (chainControlRadius (p1bEtaFill ε) 3 (by omega)) (H5.U l) :=
    hasControlDiameter_mono_radius p1bStep2_deltaOut_le_ccr3_etaFill (H5.U_small l)
  have hN : HasControlDiameter r (chainControlRadius (p1bEtaFill ε) 3 (by omega)) (D.N₀ l) :=
    hasControlDiameter_mono_radius p1bStep2_gropeHeightRaising_le_ccr3_etaFill (D.hN₀_small l)
  have hMeet : (H5.U l ∩ D.N₀ l).Nonempty := by
    let p0 : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    let q : outerCollarAnnulus := ⟨(⟨(1 / 2 : ℝ) • p0.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mem_sphere_zero_iff_norm.mp p0.2]; norm_num⟩, p0.1.2), by
      change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • p0.1.1.1‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mem_sphere_zero_iff_norm.mp p0.2]; norm_num⟩
    have hq_norm : ‖(q.1.1 : Euc2)‖ = 1 / 2 := by
      change ‖(1 / 2 : ℝ) • p0.1.1.1‖ = 1 / 2
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mem_sphere_zero_iff_norm.mp p0.2]; norm_num
    have hP := (E l).T6.product_eq q (by rw [hq_norm]; exact (E l).T6.t₀_lt.le) (by rw [hq_norm])
    refine ⟨(E l).T6.collar.collarMap q, ?_, ?_⟩
    · rw [← hP.2]
      exact (E l).T6.image_sub (mem_image_of_mem _ ((E l).T6.base_sub (Or.inr hP.1)))
    · exact D.hGW_sub l (Or.inl (Or.inl ((E l).T6.collar_sub_stage1 (mem_range_self q))))
  have hStar : HasControlDiameter r (p1bEtaFill ε) (H5.U l ∪ ⋃ _ : Unit, D.N₀ l) :=
    hasControlDiameter_star_union hU (fun _ => hN) (fun _ => hMeet)
  exact hStar.mono (union_subset subset_union_left
    ((subset_iUnion (fun _ : Unit => D.N₀ l) ()).trans subset_union_right))

/-- **3-Hop `p1bEps1` Star Budget**: Any set `S ⊆ A ∪ ⋃ l ∈ F, (H5.U l ∪ D.N₀ l)` where `A` is
`p1bEtaFill ε`-small and every `l ∈ F` meets `A` has `HasControlDiameter r (p1bEps1 ε) S`! -/
theorem p1bStep2_three_hop_eps1_of_star
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D)
    (E : ∀ l, P1BDirectRerootedSixLevelExtra D H5 l)
    {A : Set M} (hA : HasControlDiameter r (p1bEtaFill ε) A)
    {F : Set OG.κ} (hF_meet : ∀ l ∈ F, ((H5.U l ∪ D.N₀ l) ∩ A).Nonempty)
    {S : Set M} (hS : S ⊆ A ∪ ⋃ l ∈ F, (H5.U l ∪ D.N₀ l)) :
    HasControlDiameter r (p1bEps1 ε) S := by
  refine attack4_step2_three_hop_in_eps1 fun x hx y hy => ?_
  have hToA : ∀ z ∈ S, ∃ z₀ ∈ A, dist (r z) (r z₀) < p1bEtaFill ε (r z) ∧
      dist (r z₀) (r z) < p1bEtaFill ε (r z₀) := by
    intro z hz
    rcases hS hz with hzA | hzU
    · exact ⟨z, hzA, by simp [(p1bEtaFill ε).pos], by simp [(p1bEtaFill ε).pos]⟩
    · obtain ⟨l, hlF, hzl⟩ := mem_iUnion₂.mp hzU
      obtain ⟨z₀, hz₀_l, hz₀_A⟩ := hF_meet l hlF
      have hUN := p1bStep2_U_union_N₀_etaFill D H5 E l
      exact ⟨z₀, hz₀_A, hUN z hzl z₀ hz₀_l, hUN z₀ hz₀_l z hzl⟩
  obtain ⟨x₀, hx₀A, hxx₀, _⟩ := hToA x hx
  obtain ⟨y₀, hy₀A, _, hy₀y⟩ := hToA y hy
  refine ⟨![x, x₀, y₀, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact hxx₀
  · exact hA x₀ hx₀A y₀ hy₀A
  · exact hy₀y

/-- Pairwise disjointness of `(E k).T6.baseCarrier` across distinct indices `k ≠ l`. -/
theorem p1bStep2_baseCarrier_pairwise_disjoint
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D)
    (E : ∀ k, P1BDirectRerootedSixLevelExtra D H5 k) :
    Pairwise fun k l => Disjoint (E k).T6.baseCarrier (E l).T6.baseCarrier := by
  have hU_disj_col : ∀ k l, k ≠ l → Disjoint (H5.U k) (range (E l).T6.collar.collarMap) := by
    intro k l hkl
    rw [disjoint_left]
    intro x hxU hxC
    have hxSt : x ∈ (D.G_W l).stage1.toThickened.thickening := (E l).T6.collar_sub_stage1 hxC
    have hxNotB : x ∉ range (OG.b_W l).map := by
      rintro ⟨p, rfl⟩
      have hq : oaiSeamPoint p ∈ outerCollarClosedHalf := by
        change (1 / 2 : ℝ) ≤ ‖((oaiSeamPoint p).1.1 : Euc2)‖; rw [oaiSeamPoint_norm p]
      have hExt : (OG.b_W l).map p ∈ OG.obstacleWExt :=
        Or.inr (mem_iUnion.mpr ⟨l, oaiSeamPoint p, hq, (OG.outerCollar l).seam_eq p⟩)
      exact H5.U_sub_ext k hxU hExt
    have hxUl : x ∈ H5.U l :=
      H5.carrier_sdiff_sub l ⟨Or.inl (Or.inl (Or.inl (H5.stage1_eq l ▸ hxSt))), hxNotB⟩
    exact disjoint_left.mp (H5.U_pw hkl) hxU hxUl
  intro k l hkl
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩, disjoint_union_right.mpr ⟨?_, ?_⟩⟩
  · exact (H5.U_pw hkl).mono ((image_mono (E k).T6.base_sub).trans (E k).T6.image_sub)
      ((image_mono (E l).T6.base_sub).trans (E l).T6.image_sub)
  · exact (hU_disj_col k l hkl).mono_left ((image_mono (E k).T6.base_sub).trans (E k).T6.image_sub)
  · exact (hU_disj_col l k hkl.symm).symm.mono_right ((image_mono (E l).T6.base_sub).trans (E l).T6.image_sub)
  · exact (D.hBody_pw hkl).mono
      ((E k).T6.collar_sub_stage1.trans (fun _ hx => Or.inl (Or.inl hx)))
      ((E l).T6.collar_sub_stage1.trans (fun _ hx => Or.inl (Or.inl hx)))

/-- Local finiteness of `fun l => H5.U l ∪ D.N₀ l` (and hence of `(E l).T6.baseCarrier`). -/
theorem p1bStep2_U_union_N₀_locallyFinite
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D) :
    LocallyFinite (fun l : OG.κ => H5.U l ∪ D.N₀ l) := by
  intro x
  obtain ⟨U₁, hU₁, hfin₁⟩ := H5.U_lf x
  obtain ⟨U₂, hU₂, hfin₂⟩ := D.hNlf x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hfin₁.union hfin₂).subset fun l hl => ?_⟩
  rcases hl with ⟨y, hyU | hyN, hy1, hy2⟩
  · exact Or.inl ⟨y, Or.inl hyU, hy1⟩
  · exact Or.inr ⟨y, hyN, hy2⟩

theorem p1bStep2_baseCarrier_locallyFinite
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D)
    (E : ∀ k, P1BDirectRerootedSixLevelExtra D H5 k) :
    LocallyFinite (fun k : OG.κ => (E k).T6.baseCarrier) :=
  (p1bStep2_U_union_N₀_locallyFinite D H5).subset fun k =>
    union_subset (((image_mono (E k).T6.base_sub).trans (E k).T6.image_sub).trans subset_union_left)
      (((E k).T6.collar_sub_stage1.trans fun _ hx => D.hGW_sub k (Or.inl (Or.inl hx))).trans subset_union_right)

lemma p1bStep2_finite_hits_of_compact
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D)
    {A : Set M} (hA : IsCompact A) :
    {l : OG.κ | ((H5.U l ∪ D.N₀ l) ∩ A).Nonempty}.Finite := by
  have hlf := p1bStep2_U_union_N₀_locallyFinite D H5
  have hcov : ∀ x ∈ A, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {l : OG.κ | ((H5.U l ∪ D.N₀ l) ∩ U).Nonempty}.Finite := by
    intro x _
    obtain ⟨V, hV, hfin⟩ := hlf x
    obtain ⟨U, hUV, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hV
    exact ⟨U, hUo, hxU, hfin.subset fun l ⟨y, hy1, hy2⟩ => ⟨y, hy1, hUV hy2⟩⟩
  choose U hUo hxU hfin using fun x : A => hcov x.1 x.2
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A => U x) (fun x => hUo x)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  refine (s.finite_toSet.biUnion fun a _ => hfin a).subset fun l ⟨y, hyl, hyA⟩ => ?_
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp (hs hyA)
  exact mem_iUnion₂.mpr ⟨a, ha, y, hyl, hya⟩

end ScaleAndLocalFiniteness

/-! ## Section 2 — 6-Level Local Collar Chart & Direct `OG.one_connected_compl_eta` Fills -/

section InitialControlledCaps

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- 6-level local collar inverse chart (direct port of `l4DualElim_rerooted_local_collar_chart`). -/
theorem p1bStep2_rerootedSixLevel_local_collar_chart
    {D : P1BDirectPreparedData ε P OG} {U : OG.κ → Set M} {k : OG.κ}
    (T : P1BDirectRerootedSixLevel D U k) (t : T.tower.Terminal) :
    ∃ (U_col : Set Euc4) (V_col : Set M) (Φ_inv : M → Euc4) (d R_col ε_col : ℝ),
      IsOpen U_col ∧ IsOpen V_col ∧
      0 < d ∧ d < 1 ∧ 1 < R_col ∧ 0 < ε_col ∧
      {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
        ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col ∧
      (∀ q ∈ U_col, Function.Bijective
        (fderiv ℝ (chartAt Euc4
          ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
          (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q)) ∧
      MapsTo (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col ∧
      (∀ q ∈ U_col, Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q) ∧
      (∀ y ∈ V_col, (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y) := by
  let bc := T.tower.terminalBoundary t
  obtain ⟨H, hHo, hHcont, hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
  let U_c := H ∩ bc.chart ⁻¹' T.W
  have hUc_o : IsOpen U_c := hHd.cont.isOpen_inter_preimage hHo T.openW
  have hAtt_sub : attachingCircle ⊆ U_c := fun z hz =>
    ⟨hHcont hz, T.base_sub (Or.inl (T.tower.outlet_subset t (mem_image_of_mem _ hz)))⟩
  let F : Euc4 → M := T.Φ ∘ bc.chart ∘ complexTwoToEuc4CLE_A8.symm
  let U_e : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' U_c
  let K_e : Set Euc4 := complexTwoToEuc4CLE_A8 '' attachingCircle
  have hUe_o : IsOpen U_e := hUc_o.preimage complexTwoToEuc4CLE_A8.symm.continuous
  have hKe_cpt : IsCompact K_e := isCompact_attachingCircle.image complexTwoToEuc4CLE_A8.continuous
  have hKe_sub : K_e ⊆ U_e := by
    rintro _ ⟨z, hz, rfl⟩
    change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 z) ∈ U_c
    rw [complexTwoToEuc4CLE_A8.symm_apply_apply]; exact hAtt_sub hz
  have hbc_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc.chart H := fun x hx =>
    (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_e :=
    T.smooth.comp
      (hbc_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun q hq => hq.1))
      (fun q hq => hq.2)
  have hF_bij : ∀ q ∈ U_e, Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q) := by
    intro q hq
    let x := complexTwoToEuc4CLE_A8.symm q; let y := bc.chart x
    have hbc_d : DifferentiableAt ℝ bc.chart x := (hHd.smoothAt x hq.1).contDiffAt.differentiableAt (by simp)
    have hΦ_at := T.smooth.contMDiffAt (T.openW.mem_nhds hq.2)
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (T.Φ y)) (T.Φ y) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hch_at.comp y hΦ_at)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hbc_d.hasFDerivAt).comp q complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    have hEq : chartAt Euc4 (F q) ∘ F = ((chartAt Euc4 (T.Φ y) ∘ T.Φ) ∘ bc.chart) ∘ complexTwoToEuc4CLE_A8.symm := rfl
    rw [hEq, hcomp.fderiv]
    have hbc_bij : Function.Bijective (fderiv ℝ bc.chart x) := by
      rw [← differential_eq_fderiv]; exact (hHd.localDiffeoAt x hq.1).iso.bijective
    exact (T.regular y hq.2).comp (hbc_bij.comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hF_inj : InjOn F K_e := fun q₁ hq₁ q₂ hq₂ heq =>
    complexTwoToEuc4CLE_A8.symm.injective
      (hHd.injOn (hKe_sub hq₁).1 (hKe_sub hq₂).1 (T.injective (hKe_sub hq₁).2 (hKe_sub hq₂).2 heq))
  obtain ⟨U_col, Φ_inv, hUcol_o, hKe_sub_U, hUcol_sub, _, hVcol_o, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUe_o hKe_cpt hKe_sub hF_cd hF_bij hF_inj
  have hNear : (fun z : complexTwoSpace => complexTwoToEuc4CLE_A8 z ∈ U_col) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    filter_upwards [(hUcol_o.preimage complexTwoToEuc4CLE_A8.continuous).mem_nhdsSet.mpr
      (fun z hz => hKe_sub_U ⟨z, hz, rfl⟩)] with z hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q, s, hq0, hq4, hs0, _, hbox⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
  refine ⟨U_col, F '' U_col, Φ_inv, 1 - q, 1 + q, s, hUcol_o, hVcol_o,
    by linarith, by linarith, by linarith, hs0, ?_, hF_cd.mono hUcol_sub,
    fun x hx => hF_bij x (hUcol_sub hx), mapsTo_image F U_col, hΦinv_cd, hΦ_left, hΦ_right⟩
  intro x hx
  have hx_eq : x = complexTwoToEuc4CLE_A8 (complexTwoToEuc4CLE_A8.symm x) :=
    (complexTwoToEuc4CLE_A8.apply_symm_apply x).symm
  rw [hx_eq]
  apply (hbox (complexTwoToEuc4CLE_A8.symm x) ?_ ?_ ?_).mpr trivial
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.1
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.2.1
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.2.2

/-- **Direct Quantitative Fill via `OG.one_connected_compl_eta`** (ZERO `AmbientTowerDomain` /
ZERO `InessentialIn V V`!): fills any Level-6 terminal boundary circle inside `OG.obstacleWExtᶜ`
with `HasControlDiameter r (p1bEtaFill ε)`. -/
theorem p1bStep2_initial_controlled_fill
    {D : P1BDirectPreparedData ε P OG}
    (H5 : P1BDirectHeight5GropeFamily D)
    {k : OG.κ} (T : P1BDirectRerootedSixLevel D H5.U k)
    (t : T.tower.Terminal) :
    ∃ F₀ : C(ClosedD2, M),
      (∀ z : BoundaryS1, F₀ (boundaryS1ToD2 z) =
        T.Φ ((T.tower.terminalBoundary t).circle (l4BoundaryUnit_A8 z))) ∧
      Disjoint (range F₀) OG.obstacleWExt ∧
      HasControlDiameter r (p1bEtaFill ε) (range F₀) := by
  have hγ_cont : Continuous (T.Φ ∘ (T.tower.terminalBoundary t).circle ∘ l4BoundaryUnit_A8) :=
    (T.smooth.continuousOn.comp_continuous (T.tower.terminalBoundary t).continuous_circle
      (fun s => T.base_sub (Or.inl (T.tower.outlet_subset t (FramedCircle.circle_mem_image _ s))))).comp
      continuous_l4BoundaryUnit_A8
  have hγ_in_U : ∀ z : BoundaryS1,
      T.Φ ((T.tower.terminalBoundary t).circle (l4BoundaryUnit_A8 z)) ∈ H5.U k := fun z =>
    T.image_sub (mem_image_of_mem _ (T.base_sub (Or.inl (T.tower.outlet_subset t
      (FramedCircle.circle_mem_image _ (l4BoundaryUnit_A8 z))))))
  let ObsType := {y : M // y ∉ K ∪ (⋃ i : ι, range (P.boundary i).map) ∪
      (⋃ i : ι, range (OG.disc' i).core) ∪
      (⋃ l : OG.κ, (OG.outerCollar l).collarMap '' outerCollarClosedHalf)}
  let γ_sub : C(BoundaryS1, ObsType) :=
    ⟨fun z => ⟨T.Φ ((T.tower.terminalBoundary t).circle (l4BoundaryUnit_A8 z)),
      H5.U_sub_ext k (hγ_in_U z)⟩, hγ_cont.subtype_mk _⟩
  have hγ_small : HasControlDiameter (fun x : ObsType => r x.1) (p1bDeltaOut ε) (range γ_sub) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact H5.U_small k _ (hγ_in_U z₁) _ (hγ_in_U z₂)
  obtain ⟨F_sub, hFb, hF_ctrl⟩ := OG.one_connected_compl_eta γ_sub hγ_small
  let F₀ : C(ClosedD2, M) := ⟨fun u => (F_sub u).1, continuous_subtype_val.comp F_sub.continuous⟩
  refine ⟨F₀, fun z => congrArg Subtype.val (hFb z), ?_, ?_⟩
  · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ho; exact (F_sub u).2 ho
  · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    exact hF_ctrl (F_sub u₁) ⟨u₁, rfl⟩ (F_sub u₂) ⟨u₂, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Initial Smooth Two-Sided Relative Generic Level-7 Cap**: upgrades the `OG.one_connected_compl_eta`
fill via `l4Disk_relative_generic_core_with_targets` + `R₁`-rescaled `l4Disk_smoothCap_of_relative_core`
into a smooth regular self-transverse finite-DP `SmoothCap4D b` avoiding `OG.obstacleWExt`, with
**two-sided** core match `d₀ < ‖u‖ < R₀` (`0 < d₀ < 1 < R₀`), `collar_reg`, and
`HasControlDiameter r (p1bEtaFill ε) (range framing)`! -/
theorem p1bStep2_initial_relative_smoothCap
    {D : P1BDirectPreparedData ε P OG}
    (H5 : P1BDirectHeight5GropeFamily D)
    {k : OG.κ} (T : P1BDirectRerootedSixLevel D H5.U k)
    (t : T.tower.Terminal) :
    ∃ (b : FramedDiskBoundary M OG.obstacleWExt) (C₀ : SmoothCap4D b) (d₀ R₀ : ℝ),
      0 < d₀ ∧ d₀ < 1 ∧ 1 < R₀ ∧
      (∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
        C₀.disc.extMap (euc2ProdToEuc4 (u, 0)) =
          (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)
            (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C₀.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C₀.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      HasControlDiameter r (p1bEtaFill ε) (range C₀.disc.framing) ∧
      Disjoint (range C₀.disc.framing) OG.obstacleWExt ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C₀.disc u = discCoreMap4D C₀.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C₀.disc u = discCoreMap4D C₀.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C₀.disc) (discCoreMap4D C₀.disc) u v) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₀.disc.core p.1 = C₀.disc.core p.2}.Finite := by
  classical
  obtain ⟨F₀, hF₀_bdy, hF₀_obs, hF₀_ctrl⟩ := p1bStep2_initial_controlled_fill H5 T t
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨W_fill, hWfill_o, hF₀_sub_Wfill, hWfill_ctrl⟩ :=
    p1bStep2_exists_open_hasControlDiameter_of_compact P.continuous_r
      (isCompact_range F₀.continuous) hF₀_ctrl
  let bc := T.tower.terminalBoundary t
  obtain ⟨H, hHo, hHcont, hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
  let O_col := T.W ∩ T.Φ ⁻¹' (W_fill ∩ OG.obstacleWExtᶜ)
  have hOcol_o : IsOpen O_col := T.smooth.continuousOn.isOpen_inter_preimage T.openW
    (hWfill_o.inter OG.isClosed_obstacleWExt.isOpen_compl)
  let U := H ∩ bc.chart ⁻¹' O_col
  have hUo : IsOpen U := hHd.cont.isOpen_inter_preimage hHo hOcol_o
  have hUa : attachingCircle ⊆ U := by
    intro z hz
    have hb : bc.chart z ∈ bc.support := mem_image_of_mem _ hz
    have hWmem : bc.chart z ∈ T.W := T.base_sub (Or.inl (T.tower.outlet_subset t hb))
    obtain ⟨hz1, hz2⟩ := attachingCircle_iff.mp hz
    let zS1 : BoundaryS1 := ⟨complexToEuc2CLE_A8 z.1, mem_sphere_zero_iff_norm.mpr (by simpa using hz1)⟩
    have hFpt : T.Φ (bc.chart z) = F₀ (boundaryS1ToD2 zS1) := by
      rw [hF₀_bdy zS1]
      congr 1; change bc.chart z = bc.chart (l4BoundaryUnit_A8 zS1, 0)
      congr 1; apply Prod.ext
      · change z.1 = complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 z.1)
        rw [complexToEuc2CLE_A8.symm_apply_apply]
      · exact hz2
    refine ⟨hHcont hz, hWmem, hFpt ▸ hF₀_sub_Wfill ⟨boundaryS1ToD2 zS1, rfl⟩,
      fun ho => disjoint_left.mp hF₀_obs (hFpt ▸ ⟨boundaryS1ToD2 zS1, rfl⟩) ho⟩
  have hNear : (fun z : complexTwoSpace => z ∈ U) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [hUo.mem_nhdsSet.mpr hUa] with z hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q, s, hq, hq4, hs, _, hbox⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
  let L : Euc2 →L[ℝ] complexTwoSpace := complexToEuc2CLE_A8.symm.toContinuousLinearMap.prod 0
  have hL (u : Euc2) : L u = (complexToEuc2CLE_A8.symm u, 0) := rfl
  have hLi : Injective L := fun _ _ he => complexToEuc2CLE_A8.symm.injective (congrArg Prod.fst he)
  let V₀ : Set Euc2 := {u | 1 - q < ‖u‖ ∧ ‖u‖ < 1 + q}
  have hLU : MapsTo L V₀ U := fun u hu => by
    apply (hbox (L u) ?_ ?_ ?_).mpr trivial
    · rw [hL, complexToEuc2CLE_A8_symm_norm]; exact hu.1
    · rw [hL, complexToEuc2CLE_A8_symm_norm]; exact hu.2
    · rw [hL]; simpa using hs
  let raw : Euc2 → M := T.Φ ∘ bc.chart ∘ L
  have hbcCD : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc.chart H := fun x hx =>
    (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hRawCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw V₀ :=
    T.smooth.comp (hbcCD.comp L.contDiff.contMDiff.contMDiffOn (fun _ hu => (hLU hu).1))
      (fun _ hu => (hLU hu).2.1)
  have hRawInj : InjOn raw V₀ := fun _ hu _ hv he =>
    hLi (hHd.injOn (hLU hu).1 (hLU hv).1 (T.injective (hLU hu).2.1 (hLU hv).2.1 he))
  have hRawImm (u : Euc2) (hu : u ∈ V₀) : IsManifoldImmersionAt 2 4 raw u := by
    let x := L u; let y := bc.chart x; have hx := hLU hu
    have hbc_d : DifferentiableAt ℝ bc.chart x := (hHd.smoothAt x hx.1).contDiffAt.differentiableAt (by simp)
    have hφ := T.smooth.contMDiffAt (T.openW.mem_nhds hx.2.1)
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (T.Φ y)) (T.Φ y) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hch.comp y hφ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hbc_d.hasFDerivAt).comp u L.hasFDerivAt
    change Injective (fderiv ℝ (chartAt Euc4 (T.Φ (bc.chart (L u))) ∘ raw) u)
    have he : chartAt Euc4 (T.Φ (bc.chart (L u))) ∘ raw = ((chartAt Euc4 (T.Φ y) ∘ T.Φ) ∘ bc.chart) ∘ L := rfl
    rw [he, hcomp.fderiv]
    have hbcinj : Injective (fderiv ℝ bc.chart x) := by
      rw [← differential_eq_fderiv]; exact (hHd.localDiffeoAt x hx.1).iso.injective
    exact ((T.regular y hx.2.1).injective.comp hbcinj).comp hLi
  let a := 1 - q / 2; let b_r := 1 - q / 3; let c_r := 1 - q / 4; let d_r := 1 - q / 8
  let R_r := 1 + q / 4; let S_r := 1 + q / 2; let T_r := 1 + 3 * q / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b_r := by dsimp [a, b_r]; linarith
  have hbc : b_r < c_r := by dsimp [b_r, c_r]; linarith
  have hcd : c_r < d_r := by dsimp [c_r, d_r]; linarith
  have hd : d_r < 1 := by dsimp [d_r]; linarith
  have hR : 1 < R_r := by dsimp [R_r]; linarith
  have hRS : R_r < S_r := by dsimp [R_r, S_r]; linarith
  have hST : S_r < T_r := by dsimp [S_r, T_r]; linarith
  let clip (u : Euc2) := (min 1 (T_r / ‖u‖)) • u
  have hclipEq (u : Euc2) (hu : ‖u‖ ≤ T_r) (hpos : 0 < ‖u‖) : clip u = u := by
    dsimp [clip]; rw [min_eq_left ((le_div_iff₀ hpos).mpr (by simpa using hu)), one_smul]
  have hclipCont : ContinuousOn clip {u : Euc2 | a ≤ ‖u‖} :=
    ((ContinuousOn.inf continuousOn_const (continuousOn_const.div continuous_norm.continuousOn
      (fun u hu => (ha.trans_le hu).ne'))).smul continuousOn_id)
  have hclipV : MapsTo clip {u : Euc2 | a ≤ ‖u‖} V₀ := fun u hu => by
    have hu0 : 0 < ‖u‖ := ha.trans_le hu
    have hnorm : ‖clip u‖ = min ‖u‖ T_r := by
      dsimp [clip]; rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (by dsimp [T_r]; linarith) hu0.le)),
        min_mul_of_nonneg _ _ hu0.le, one_mul, div_mul_cancel₀ _ hu0.ne']
    change 1 - q < ‖clip u‖ ∧ ‖clip u‖ < 1 + q
    rw [hnorm]; exact ⟨lt_min (by dsimp [a] at hu; linarith) (by dsimp [T_r]; linarith),
      (min_le_right _ _).trans_lt (by dsimp [T_r]; linarith)⟩
  let col := raw ∘ clip
  have hColEq (u : Euc2) (hu : a ≤ ‖u‖) (hv : ‖u‖ ≤ T_r) : col u = raw u :=
    congrArg raw (hclipEq u hv (ha.trans_le hu))
  have hColSub : col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ W_fill ∩ OG.obstacleWExtᶜ := by
    rintro _ ⟨u, hu, rfl⟩; exact (hLU (hclipV hu.1)).2.2
  have hColCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ col {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S_r} :=
    (hRawCD.mono fun u hu => ⟨by dsimp [a] at hu; linarith [hu.1], by dsimp [S_r] at hu; linarith [hu.2]⟩).congr
      fun u hu => hColEq u hu.1.le (hu.2.trans hST).le
  have hColImm (u : Euc2) (hu : c_r ≤ ‖u‖) (h1 : ‖u‖ ≤ 1) : IsManifoldImmersionAt 2 4 col u := by
    have he : col =ᶠ[𝓝 u] raw := Filter.eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨(hab.trans hbc).trans_le hu, h1.trans_lt (by dsimp [T_r]; linarith)⟩)
      fun v hv => hColEq v hv.1.le hv.2.le
    have he' : chartAt Euc4 (col u) ∘ col =ᶠ[𝓝 u] chartAt Euc4 (raw u) ∘ raw := by
      rw [he.eq_of_nhds]; exact he.fun_comp _
    unfold IsManifoldImmersionAt; rw [he'.fderiv_eq]
    exact hRawImm u ⟨by dsimp [c_r] at hu; linarith, h1.trans_lt (by linarith)⟩
  have hColInj : InjOn col {u : Euc2 | c_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv he => by
    have hT1 : 1 ≤ T_r := by dsimp [T_r]; linarith
    rw [hColEq u ((hab.trans hbc).le.trans hu.1) (hu.2.trans hT1),
        hColEq v ((hab.trans hbc).le.trans hv.1) (hv.2.trans hT1)] at he
    exact hRawInj ⟨by dsimp [c_r] at hu; linarith [hu.1], hu.2.trans_lt (by linarith)⟩
      ⟨by dsimp [c_r] at hv; linarith [hv.1], hv.2.trans_lt (by linarith)⟩ he
  have hClear : Disjoint (range F₀ ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) OG.obstacleWExt :=
    disjoint_union_left.mpr ⟨hF₀_obs, disjoint_left.mpr fun _ hx ho => (hColSub hx).2 ho⟩
  have hCtrl : HasControlDiameter r (p1bEtaFill ε) (range F₀ ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    hWfill_ctrl.mono (union_subset hF₀_sub_Wfill (hColSub.trans inter_subset_left))
  obtain ⟨g, Vg, hVg_o, hD2_Vg, hg_cd, hg_col_raw, _, hg_clear, hg_ctrl, hg_imm, hg_tr, hg_fin, hg_open, _, _, _⟩ :=
    l4Disk_relative_generic_core_with_targets P.continuous_r OG.isClosed_obstacleWExt
      ha hab hbc hcd hd hR hRS col (hRawCD.continuousOn.comp hclipCont hclipV) hColCD hColImm hColInj
      F₀ (fun z => by
        rw [hF₀_bdy z, hColEq z.1 (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [a]; linarith)
          (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [T_r]; linarith)]; rfl)
      hClear hCtrl (B := 0) (surf := Fin.elim0) (fun j => Fin.elim0 j) (P_pts := ∅) finite_empty
      (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      zero_lt_one
  have hg_col (u : Euc2) (hud : d_r ≤ ‖u‖) (huR : ‖u‖ ≤ R_r) : g u = raw u :=
    (hg_col_raw u hud huR).trans (hColEq u ((hab.trans (hbc.trans hcd)).le.trans hud) (huR.trans (hRS.trans hST).le))
  -- Shrink `R₁ ∈ (1, R_r)` so `closedBall 0 R₁ ⊆ Vg`, `g '' closedBall 0 R₁ ⊆ W_g ∩ OG.obstacleWExtᶜ`,
  -- AND `g '' {1 ≤ ‖u‖ ≤ R₁}` is disjoint from `g '' closedBall 0 d_r`!
  obtain ⟨W_g, hWg_o, hgD2_Wg, hWg_ctrl⟩ :=
    p1bStep2_exists_open_hasControlDiameter_of_compact P.continuous_r
      ((isCompact_closedBall (0 : Euc2) 1).image_of_continuousOn (hg_cd.continuousOn.mono hD2_Vg)) hg_ctrl
  have hGd_cpt : IsCompact (g '' Metric.closedBall (0 : Euc2) d_r) :=
    (isCompact_closedBall (0 : Euc2) d_r).image_of_continuousOn
      (hg_cd.continuousOn.mono ((Metric.closedBall_subset_closedBall hd.le).trans hD2_Vg))
  let W_outer : Set M := (W_g ∩ OG.obstacleWExtᶜ) \ (g '' Metric.closedBall (0 : Euc2) d_r)
  have hWout_o : IsOpen W_outer :=
    (hWg_o.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff hGd_cpt.isClosed
  have hSph_in : Metric.sphere (0 : Euc2) 1 ⊆ Vg ∩ g ⁻¹' W_outer := fun u hu => by
    have huD : u ∈ ClosedD2 := Metric.sphere_subset_closedBall hu
    refine ⟨hD2_Vg huD, ⟨hgD2_Wg ⟨u, huD, rfl⟩,
      fun ho => disjoint_left.mp hg_clear ⟨u, huD, rfl⟩ ho⟩, ?_⟩
    rintro ⟨v, hv, hvEq⟩
    have hvD : v ∈ ClosedD2 := Metric.closedBall_subset_closedBall hd.le hv
    have hne : u ≠ v := fun h => by
      have h1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have h2 : ‖v‖ ≤ d_r := mem_closedBall_zero_iff.mp hv
      rw [h] at h1; linarith
    have hlt := (hg_open u huD v hvD hne hvEq.symm).1
    linarith [mem_sphere_zero_iff_norm.mp hu]
  have hO_g : IsOpen (Vg ∩ g ⁻¹' W_outer) := hg_cd.continuousOn.isOpen_inter_preimage hVg_o hWout_o
  obtain ⟨ρ_g, hρg_pos, hρg_sub⟩ :=
    (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open hO_g hSph_in
  let R₁ : ℝ := min ((1 + R_r) / 2) (1 + ρ_g / 2)
  have hR₁_gt1 : 1 < R₁ := lt_min (by linarith) (by linarith)
  have hR₁_ltR : R₁ < R_r := (min_le_left _ _).trans_lt (by linarith)
  have hR₁_pos : 0 < R₁ := by linarith
  have hOuter_mem : ∀ u : Euc2, 1 < ‖u‖ → ‖u‖ ≤ R₁ → u ∈ Vg ∧ g u ∈ W_outer := fun u h1 huR₁ => by
    let u1 : Euc2 := ‖u‖⁻¹ • u
    have hu1_s : u1 ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    have hdist : dist u u1 < ρ_g := by
      rw [dist_eq_norm, show u - u1 = (1 - ‖u‖⁻¹) • u by dsimp [u1]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      linarith [min_le_right ((1 + R_r) / 2) (1 + ρ_g / 2)]
    exact hρg_sub (Metric.mem_thickening_iff.mpr ⟨u1, hu1_s, hdist⟩)
  have hBall_R₁_Vg : Metric.closedBall (0 : Euc2) R₁ ⊆ Vg ∧
      g '' Metric.closedBall (0 : Euc2) R₁ ⊆ W_g ∩ OG.obstacleWExtᶜ := by
    have hpt : ∀ u ∈ Metric.closedBall (0 : Euc2) R₁, u ∈ Vg ∧ g u ∈ W_g ∩ OG.obstacleWExtᶜ := fun u hu => by
      by_cases h1 : ‖u‖ ≤ 1
      · exact ⟨hD2_Vg (mem_closedBall_zero_iff.mpr h1), hgD2_Wg ⟨u, mem_closedBall_zero_iff.mpr h1, rfl⟩,
          fun ho => disjoint_left.mp hg_clear ⟨u, mem_closedBall_zero_iff.mpr h1, rfl⟩ ho⟩
      · have h := hOuter_mem u (lt_of_not_ge h1) (mem_closedBall_zero_iff.mp hu)
        exact ⟨h.1, h.2.1⟩
    exact ⟨fun u hu => (hpt u hu).1, by rintro _ ⟨u, hu, rfl⟩; exact (hpt u hu).2⟩
  -- Rescale `g_big u := g (R₁ • u)` on `ClosedD2` and build `D_big : SmoothCap4D b_big` via `l4Disk_smoothCap_of_relative_core`!
  let g_big : Euc2 → M := fun u => g (R₁ • u)
  let V_big : Set Euc2 := (fun u : Euc2 => R₁ • u) ⁻¹' Vg
  have hVbig_o : IsOpen V_big := hVg_o.preimage (continuous_id.const_smul R₁)
  have hD2_Vbig : ClosedD2 ⊆ V_big := fun u hu => hBall_R₁_Vg.1 (mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]))
  have hgbig_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g_big V_big :=
    hg_cd.comp (contDiff_id.const_smul R₁).contMDiff.contMDiffOn fun _ h => h
  have hgbig_imm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g_big u := by
    intro u hu
    have hRu : ‖R₁ • u‖ ≤ R₁ := by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]
    have himm_Ru : IsManifoldImmersionAt 2 4 g (R₁ • u) := by
      by_cases h1 : ‖R₁ • u‖ ≤ 1
      · exact hg_imm _ (mem_closedBall_zero_iff.mpr h1)
      · push Not at h1
        have hev : g =ᶠ[𝓝 (R₁ • u)] raw := Filter.eventually_of_mem
          (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
            ⟨hd.trans h1, hRu.trans_lt hR₁_ltR⟩) fun v hv => hg_col v hv.1.le hv.2.le
        have he' : chartAt Euc4 (g (R₁ • u)) ∘ g =ᶠ[𝓝 (R₁ • u)] chartAt Euc4 (raw (R₁ • u)) ∘ raw := by
          rw [hev.eq_of_nhds]; exact hev.fun_comp _
        unfold IsManifoldImmersionAt; rw [he'.fderiv_eq]
        exact hRawImm (R₁ • u) ⟨by linarith, by linarith [hR₁_ltR, show R_r < 1 + q by dsimp [R_r]; linarith]⟩
    have hsm : DifferentiableAt ℝ (chartAt Euc4 (g (R₁ • u)) ∘ g) (R₁ • u) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hg_cd.contMDiffAt (hVg_o.mem_nhds (hD2_Vbig hu))))).differentiableAt (by simp)
    have hsc_diff : HasFDerivAt (fun x : Euc2 => R₁ • x) (R₁ • ContinuousLinearMap.id ℝ Euc2) u :=
      (hasFDerivAt_id u).const_smul R₁
    change Injective (fderiv ℝ ((chartAt Euc4 (g (R₁ • u)) ∘ g) ∘ fun x : Euc2 => R₁ • x) u)
    rw [(hsm.hasFDerivAt.comp u hsc_diff).fderiv]
    exact himm_Ru.comp fun x y hxy => smul_right_injective Euc2 hR₁_pos.ne'
      (by change R₁ • x = R₁ • y at hxy; exact hxy)
  let c_big : ℝ := (d_r + 1) / (2 * R₁)
  have hd_gt : 1 - q < d_r := by dsimp [d_r]; linarith
  have hR_lt : R_r < 1 + q := by dsimp [R_r]; linarith
  have hc_big_pos : 0 < c_big := div_pos (by dsimp [d_r]; linarith) (by positivity)
  have hc_big_lt1 : c_big < 1 := by dsimp [c_big]; rw [div_lt_one (by positivity)]; linarith
  have hcbig_gt_d : d_r < R₁ * c_big := by
    have he : R₁ * c_big = (d_r + 1) / 2 := by dsimp [c_big]; field_simp [hR₁_pos.ne']
    linarith
  have hgbig_colInj : InjOn g_big {u : Euc2 | c_big ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv hEq => by
    have hRu : d_r ≤ ‖R₁ • u‖ ∧ ‖R₁ • u‖ ≤ R_r := by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2, hR₁_ltR]⟩
    have hRv : d_r ≤ ‖R₁ • v‖ ∧ ‖R₁ • v‖ ≤ R_r := by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]
      exact ⟨by nlinarith [hv.1], by nlinarith [hv.2, hR₁_ltR]⟩
    change g (R₁ • u) = g (R₁ • v) at hEq
    rw [hg_col _ hRu.1 hRu.2, hg_col _ hRv.1 hRv.2] at hEq
    have hEqR := hRawInj ⟨by linarith [hRu.1], by linarith [hRu.2]⟩
      ⟨by linarith [hRv.1], by linarith [hRv.2]⟩ hEq
    exact smul_right_injective Euc2 hR₁_pos.ne' hEqR
  have hgbig_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g_big u = g_big v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    have hnot_eq1 : ∀ w₁ w₂ : Euc2, ‖w₁‖ ≤ R₁ → ‖w₂‖ ≤ R₁ → w₁ ≠ w₂ → g w₁ = g w₂ → ‖w₁‖ < R₁ := by
      intro w₁ w₂ hw₁ hw₂ hne12 hgw
      by_contra! hge
      have hw1_eq : ‖w₁‖ = R₁ := le_antisymm hw₁ hge
      by_cases hw2_d : d_r ≤ ‖w₂‖
      · rw [hg_col w₁ (by linarith) (by linarith), hg_col w₂ hw2_d (hw₂.trans hR₁_ltR.le)] at hgw
        exact hne12 (hRawInj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hgw)
      · exact (hOuter_mem w₁ (by linarith) hw₁).2.2 ⟨w₂, mem_closedBall_zero_iff.mpr (le_of_not_ge hw2_d), hgw.symm⟩
    intro u hu v hv hne hEq
    have hneR : R₁ • u ≠ R₁ • v := fun h => hne (smul_right_injective Euc2 hR₁_pos.ne' h)
    have hRu : ‖R₁ • u‖ = R₁ * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]
    have hRv : ‖R₁ • v‖ = R₁ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]
    have hlt1 := hnot_eq1 (R₁ • u) (R₁ • v) (by nlinarith [mem_closedBall_zero_iff.mp hu])
      (by nlinarith [mem_closedBall_zero_iff.mp hv]) hneR hEq
    have hlt2 := hnot_eq1 (R₁ • v) (R₁ • u) (by nlinarith [mem_closedBall_zero_iff.mp hv])
      (by nlinarith [mem_closedBall_zero_iff.mp hu]) hneR.symm hEq.symm
    exact ⟨by nlinarith, by nlinarith⟩
  have hgbig_img_sub : g_big '' ClosedD2 ⊆ W_g ∩ OG.obstacleWExtᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact hBall_R₁_Vg.2 ⟨R₁ • u, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]), rfl⟩
  obtain ⟨_, D_big, hDbig_core, hDbig_sub, _, hDbig_ctrl⟩ :=
    l4Disk_smoothCap_of_relative_core P.continuous_r OG.isClosed_obstacleWExt
      hVbig_o hD2_Vbig hc_big_pos hc_big_lt1 hgbig_cd hgbig_imm hgbig_colInj hgbig_open
      (disjoint_left.mpr fun _ hx ho => (hgbig_img_sub hx).2 ho)
      (hWg_ctrl.mono (hgbig_img_sub.trans inter_subset_left))
      hWg_o (hgbig_img_sub.trans inter_subset_left) isOpen_univ (subset_univ _)
  -- Rescale `E_base (u, v) := D_big.disc.extMap (R₁⁻¹ • u, v)`, then thin normal fiber `ρ` so `SmoothCap4D b` holds!
  let scaleU : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((R₁⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp euc4FstCLM).prod euc4SndCLM)
  have hscaleU_apply (u v : Euc2) : scaleU (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (R₁⁻¹ • u, v) := by
    simp [scaleU, euc4FstCLM, euc4SndCLM]; rfl
  have hscaleU_bij : Function.Bijective scaleU := by
    have hinj : Injective scaleU := fun z₁ z₂ hEq => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂] at hEq ⊢
      rw [hscaleU_apply, hscaleU_apply] at hEq
      have hp := congrArg euc4ToEuc2Prod hEq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact congrArg euc2ProdToEuc4 (Prod.ext (smul_right_injective Euc2 (inv_ne_zero hR₁_pos.ne') h1) h2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let E_base : Euc4 → M := D_big.disc.extMap ∘ scaleU
  have hEbase_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_base :=
    D_big.disc.contMDiff_extMap.comp scaleU.contDiff.contMDiff
  have hEbase_core (u : Euc2) (hu : ‖u‖ ≤ R₁) : E_base (euc2ProdToEuc4 (u, 0)) = g u := by
    change D_big.disc.extMap (scaleU (euc2ProdToEuc4 (u, 0))) = g u
    rw [hscaleU_apply]
    have hu' : ‖R₁⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁_pos.le), inv_mul_le_iff₀ hR₁_pos, mul_one]; exact hu
    have hc := hDbig_core ⟨R₁⁻¹ • u, mem_closedBall_zero_iff.mpr hu'⟩
    rw [← discCoreMap4D_eq_core] at hc
    change D_big.disc.extMap (euc2ProdToEuc4 (R₁⁻¹ • u, 0)) = g (R₁ • (R₁⁻¹ • u)) at hc
    rwa [smul_inv_smul₀ hR₁_pos.ne'] at hc
  have hEbase_bij (u v : Euc2) (hu : ‖u‖ ≤ R₁) (hv : ‖v‖ ≤ 1) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_base (euc2ProdToEuc4 (u, v))) ∘ E_base)
        (euc2ProdToEuc4 (u, v))) := by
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
    rw [hsc, hchain.fderiv]
    exact (D_big.bij_fderiv p_big).comp hscaleU_bij
  -- Thin normal fiber by `ρ ∈ (0, 1]` around `{d_r ≤ ‖u‖ ≤ 1} × {0}` (keeping `Eρ (u, 0) = g u` for ALL `‖u‖ ≤ R₁`!).
  let A_ann : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | d_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc2)})
  have hA_cpt : IsCompact A_ann :=
    (((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hA_inj : InjOn E_base A_ann := by
    rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
    rw [hEbase_core u (hu.2.trans hR₁_gt1.le), hEbase_core v (hv.2.trans hR₁_gt1.le),
      hg_col u hu.1 (hu.2.trans hR.le), hg_col v hv.1 (hv.2.trans hR.le)] at hEq
    have huv : u = v := hRawInj ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ hEq
    rw [huv]
  have hA_bij : ∀ z ∈ A_ann, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_base z) ∘ E_base) z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hEbase_bij u 0 (hu.2.trans hR₁_gt1.le) (by simp)
  obtain ⟨U_reg, hUreg_o, hA_sub_Ureg, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) hEbase_cd.contMDiffOn hA_bij
  obtain ⟨W_ann, _, hWann_o, hA_sub_W, _, hE_inj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hA_cpt hA_sub_Ureg hEbase_cd.contMDiffOn hUreg_bij hA_inj
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hA_cpt.exists_thickening_subset_open hWann_o hA_sub_W
  -- Separate `g '' closedBall 0 d_r` from `g '' sphere 0 1`:
  have hBdy_cpt : IsCompact (g '' Metric.sphere (0 : Euc2) 1) :=
    (isCompact_sphere (0 : Euc2) 1).image_of_continuousOn
      (hg_cd.continuousOn.mono (Metric.sphere_subset_closedBall.trans hD2_Vg))
  have hIn_disj_bdy : Disjoint (g '' Metric.closedBall (0 : Euc2) d_r) (g '' Metric.sphere (0 : Euc2) 1) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    exact (hSph_in hv).2.2 ⟨u, hu, hEq.symm⟩
  obtain ⟨η_sep, hη_pos, hη_sub⟩ :=
    hGd_cpt.exists_thickening_subset_open hBdy_cpt.isClosed.isOpen_compl
      (subset_compl_iff_disjoint_right.mpr hIn_disj_bdy)
  let O_in := Metric.thickening (η_sep / 2) (g '' Metric.closedBall (0 : Euc2) d_r)
  let O_bdy := Metric.thickening (η_sep / 2) (g '' Metric.sphere (0 : Euc2) 1)
  have hO_disj : Disjoint O_in O_bdy := by
    rw [disjoint_left]; intro y hy1 hy2
    obtain ⟨x1, hx1, hd1⟩ := Metric.mem_thickening_iff.mp hy1
    obtain ⟨x2, hx2, hd2⟩ := Metric.mem_thickening_iff.mp hy2
    exact hη_sub (Metric.mem_thickening_iff.mpr ⟨x1, hx1, (dist_triangle_left x2 x1 y).trans_lt (by linarith)⟩) hx2
  let K_in4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) d_r ×ˢ {(0 : Euc2)})
  let K_bdy4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKin4_sub : K_in4 ⊆ E_base ⁻¹' O_in := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    change E_base (euc2ProdToEuc4 (u, 0)) ∈ O_in
    rw [hEbase_core u ((mem_closedBall_zero_iff.mp hu).trans (hd.le.trans hR₁_gt1.le))]
    exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩
  have hKbdy4_sub : K_bdy4 ⊆ E_base ⁻¹' O_bdy := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    change E_base (euc2ProdToEuc4 (u, 0)) ∈ O_bdy
    rw [hEbase_core u ((mem_sphere_zero_iff_norm.mp hu).le.trans hR₁_gt1.le)]
    exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    ((isCompact_closedBall (0 : Euc2) d_r).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (Metric.isOpen_thickening.preimage hEbase_cd.continuous) hKin4_sub
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (Metric.isOpen_thickening.preimage hEbase_cd.continuous) hKbdy4_sub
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
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos] at h
    nlinarith
  have hEρ_in_Dbig : Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range D_big.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    let q_big : StandardHandle :=
      (⟨R₁⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁_pos.le), inv_mul_le_iff₀ hR₁_pos, mul_one]
        exact (mem_closedBall_zero_iff.mp p.1.2).trans hR₁_gt1.le)⟩,
       ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    refine ⟨q_big, ?_⟩
    rw [← D_big.disc.extMap_eq]
    exact congrArg D_big.disc.extMap (by unfold scaleV4D handleToEuc4 q_big; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hscaleU_apply])
  have hEρ_bij_of (u v : Euc2) (hu : ‖u‖ ≤ R₁) (hv : ‖v‖ ≤ 1) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (euc2ProdToEuc4 (u, v))) ∘ Eρ) (euc2ProdToEuc4 (u, v))) := by
    have hsc : scaleV4D ρ (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, ρ • v) := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (E_base (scaleV4D ρ (euc2ProdToEuc4 (u, v)))) ∘ E_base) (scaleV4D ρ (euc2ProdToEuc4 (u, v))) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        hEbase_cd.contMDiffAt
    have hchain := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (euc2ProdToEuc4 (u, v)) ((contDiff_scaleV4D ρ).differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E_base (scaleV4D ρ (euc2ProdToEuc4 (u, v)))) ∘ E_base) ∘
      scaleV4D ρ) (euc2ProdToEuc4 (u, v)))
    rw [hchain.fderiv, hsc]
    exact (hEbase_bij u (ρ • v) hu (by rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith)).comp
      (scaleV4D_bijective_fderiv hρ_pos.ne' (euc2ProdToEuc4 (u, v)))
  have hEρ_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (handleToEuc4 p)) ∘ Eρ) (handleToEuc4 p)) :=
    hEρ_bij_of p.1.1 p.2.1 ((mem_closedBall_zero_iff.mp p.1.2).trans hR₁_gt1.le) (mem_closedBall_zero_iff.mp p.2.2)
  have hscale_in_W (p : StandardHandle) (hc : d_r ≤ ‖(p.1 : Euc2)‖) : scaleV4D ρ (handleToEuc4 p) ∈ W_ann :=
    hρ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨⟨hc, mem_closedBall_zero_iff.mp p.1.2⟩, rfl⟩, rfl⟩,
      (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt1⟩)
  have hEρ_bdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := fun p q hEq => by
    have hsc := hE_inj_W (hscale_in_W p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hd.le))
      (hscale_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hd.le)) hEq
    have h1 := congrArg (scaleV4D ρ⁻¹) hsc
    rw [scaleV4D_leftInv hρ_pos.ne', scaleV4D_leftInv hρ_pos.ne'] at h1
    exact Subtype.ext (isEmbedding_handleToEuc4.injective h1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have hEρ_disjK : Disjoint (Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) OG.obstacleWExt :=
    D_big.disc.disjoint_K.mono_left hEρ_in_Dbig
  let b_cap : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := ((hEρ_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hEρ_bdy_inj).isEmbedding
      disjoint_obstacle := hEρ_disjK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc_cap : CInfFramedDisc b_cap :=
    cinfFramedDisc_of_global_smooth_l4 b_cap Eρ hEρ_cd (fun _ => rfl) hEρ_disjK hEρ_bij
  have hBdy_O (p : attachingRegion) : Eρ (handleToEuc4 p.1) ∈ O_bdy :=
    hρ₃_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0),
      ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩,
      (hscale_dist p.1.1.1 p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2)).trans_lt hρ_lt3⟩)
  have hOpen_disj : Disjoint (disc_cap.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_cap.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : Eρ (handleToEuc4 p) = Eρ (handleToEuc4 q.1) := hq.symm
    by_cases hpc : ‖(p.1 : Euc2)‖ ≤ d_r
    · have hp_in : Eρ (handleToEuc4 p) ∈ O_in :=
        hρ₂_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpc, rfl⟩, rfl⟩,
          (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt2⟩)
      exact disjoint_left.mp hO_disj hp_in (hEq ▸ hBdy_O q)
    · have hsc := hE_inj_W (hscale_in_W p (le_of_not_ge hpc))
        (hscale_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hd.le)) hEq
      have h1 := congrArg (scaleV4D ρ⁻¹) hsc
      rw [scaleV4D_leftInv hρ_pos.ne', scaleV4D_leftInv hρ_pos.ne'] at h1
      have hpq := isEmbedding_handleToEuc4.injective h1
      have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hlt; exact lt_irrefl _ hlt
  let C₀ : SmoothCap4D b_cap := ⟨disc_cap, hEρ_bij, hOpen_disj⟩
  have hC₀_core_eq (u : Euc2) (hu : ‖u‖ ≤ R₁) : C₀.disc.extMap (euc2ProdToEuc4 (u, 0)) = g u := by
    change E_base (scaleV4D ρ (euc2ProdToEuc4 (u, 0))) = g u
    have h0 : scaleV4D ρ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [h0, hEbase_core u hu]
  have hRange_C₀ : range C₀.disc.framing ⊆ range D_big.disc.framing := by
    rintro _ ⟨p, rfl⟩; exact hEρ_in_Dbig ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩
  refine ⟨b_cap, C₀, d_r, R₁, by linarith, hd, hR₁_gt1, ?_, ?_,
    hDbig_ctrl.mono hRange_C₀, D_big.disc.disjoint_K.mono_left hRange_C₀, ?_, ?_, ?_⟩
  · intro u hud huR
    rw [hC₀_core_eq u huR.le, hg_col u hud.le (huR.le.trans hR₁_ltR.le)]; rfl
  · intro u _ huR
    exact hEρ_bij_of u 0 huR.le (by simp)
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
    have hu_ev : discCoreMap4D C₀.disc =ᶠ[𝓝 u] g :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hop.1))
        fun w hw => hC₀_core_eq w ((Metric.ball_subset_closedBall hw |> mem_closedBall_zero_iff.mp).trans hR₁_gt1.le)
    have hv_ev : discCoreMap4D C₀.disc =ᶠ[𝓝 v] g :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hop.2))
        fun w hw => hC₀_core_eq w ((Metric.ball_subset_closedBall hw |> mem_closedBall_zero_iff.mp).trans hR₁_gt1.le)
    have htr_g := hg_tr u hu v hv hne hEq_g
    have hfd_u : fderiv ℝ (chartAt Euc4 (discCoreMap4D C₀.disc u) ∘ discCoreMap4D C₀.disc) u =
        fderiv ℝ (chartAt Euc4 (g u) ∘ g) u := by rw [hu_ev.eq_of_nhds]; exact (hu_ev.fun_comp _).fderiv_eq
    have hfd_v : fderiv ℝ (chartAt Euc4 (discCoreMap4D C₀.disc u) ∘ discCoreMap4D C₀.disc) v =
        fderiv ℝ (chartAt Euc4 (g u) ∘ g) v := by rw [hu_ev.eq_of_nhds]; exact (hv_ev.fun_comp _).fderiv_eq
    intro _; dsimp only; rw [hfd_u, hfd_v]; exact htr_g
  · refine (hg_fin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))).subset ?_
    rintro ⟨u, v⟩ ⟨huv, hEq⟩
    refine ⟨u.2, v.2, fun h => huv (Subtype.ext h), ?_⟩
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core] at hEq
    simp only [discCoreMap4D] at hEq
    rw [hC₀_core_eq u.1 ((mem_closedBall_zero_iff.mp u.2).trans hR₁_gt1.le),
      hC₀_core_eq v.1 ((mem_closedBall_zero_iff.mp v.2).trans hR₁_gt1.le)] at hEq
    exact hEq

end InitialControlledCaps

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_exists_open_hasControlDiameter_of_compact
#print axioms Poincare4DModern.Core.p1bStep2_three_hop_eps1_of_star
#print axioms Poincare4DModern.Core.p1bStep2_baseCarrier_pairwise_disjoint
#print axioms Poincare4DModern.Core.p1bStep2_rerootedSixLevel_local_collar_chart
#print axioms Poincare4DModern.Core.p1bStep2_initial_controlled_fill
#print axioms Poincare4DModern.Core.p1bStep2_initial_relative_smoothCap
