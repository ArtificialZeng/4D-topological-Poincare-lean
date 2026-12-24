/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5F_Stage1BundleAndCoreHelper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5D_SharedStep1BaseBundle4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5G0: Finite `SmoothDiffeo4D` Composition, Cap Pushforward & `K_ck`/`Z_core` Helpers -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BackSwapCapPush

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Left-to-right composition of `n` smooth 4D diffeomorphisms. -/
def swA0B5G_composeFin : (n : ℕ) → (Fin n → SmoothDiffeo4D M) → SmoothDiffeo4D M
  | 0, _ => SmoothDiffeo4D.refl M
  | n + 1, f => (swA0B5G_composeFin n (fun i => f i.castSucc)).trans (f (Fin.last n))

lemma swA0B5G_composeFin_eq_id {n : ℕ} {f : Fin n → SmoothDiffeo4D M} {S : Fin n → Set M}
    (hfix : ∀ i y, y ∉ S i → f i y = y) {y : M} (hy : ∀ i, y ∉ S i) :
    swA0B5G_composeFin n f y = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (Fin.last n) (swA0B5G_composeFin n (fun i => f i.castSucc) y) = y
    rw [ih (fun i z hz => hfix i.castSucc z hz) (fun i => hy i.castSucc)]
    exact hfix (Fin.last n) y (hy (Fin.last n))

lemma swA0B5G_composeFin_eq_single {n : ℕ} {f : Fin n → SmoothDiffeo4D M} {S : Fin n → Set M}
    (hpw : Pairwise (Disjoint on S)) (hfix : ∀ i y, y ∉ S i → f i y = y)
    (hmap : ∀ i, MapsTo (f i) (S i) (S i)) {i₀ : Fin n} {y : M} (hy : y ∈ S i₀) :
    swA0B5G_composeFin n f y = f i₀ y := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    change f (Fin.last n) (swA0B5G_composeFin n (fun i => f i.castSucc) y) = f i₀ y
    refine Fin.lastCases ?_ (fun j => ?_) i₀ hy
    · intro hyL
      have hnot : ∀ i : Fin n, y ∉ S i.castSucc := fun i =>
        Set.disjoint_right.mp (hpw (Fin.castSucc_lt_last i).ne) hyL
      rw [swA0B5G_composeFin_eq_id (S := fun i : Fin n => S i.castSucc)
        (fun i z hz => hfix i.castSucc z hz) hnot]
    · intro hyJ
      have hpw' : Pairwise (Disjoint on fun i : Fin n => S i.castSucc) := fun a b hab =>
        hpw (fun h => hab (Fin.castSucc_injective n h))
      rw [ih hpw' (fun i z hz => hfix i.castSucc z hz) (fun i => hmap i.castSucc) hyJ]
      exact hfix (Fin.last n) _ (Set.disjoint_left.mp (hpw (Fin.castSucc_lt_last j).ne) (hmap j.castSucc hyJ))

private lemma a0b5g_fderiv_smoothDiffeo_bij (φ : SmoothDiffeo4D M) (y : M) :
    let cy := chartAt Euc4 y
    let cφ := chartAt Euc4 (φ y)
    DifferentiableAt ℝ (cφ ∘ φ ∘ cy.symm) (cy y) ∧
    Function.Bijective (fderiv ℝ (cφ ∘ φ ∘ cy.symm) (cy y)) := by
  intro cy cφ
  have hfwd_cd : ContDiffAt ℝ ∞ (cφ ∘ φ ∘ cy.symm) (cy y) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ cy.symm) (cy y) :=
      φ.contMDiff_fwd.contMDiffAt.comp (cy y)
        ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (cy.open_target.mem_nhds (mem_chart_target Euc4 _)))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cφ (φ (cy.symm (cy y))) := by
      rw [cy.left_inv (mem_chart_source Euc4 _)]
      exact (contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (cφ.open_source.mem_nhds (mem_chart_source Euc4 _))
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (cy y) h1)
  have hbwd_cd : ContDiffAt ℝ ∞ (cy ∘ φ.toHomeomorph.symm ∘ cφ.symm) (cφ (φ y)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ.toHomeomorph.symm ∘ cφ.symm) (cφ (φ y)) :=
      φ.contMDiff_bwd.contMDiffAt.comp (cφ (φ y))
        ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (cφ.open_target.mem_nhds (mem_chart_target Euc4 _)))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cy (φ.toHomeomorph.symm (cφ.symm (cφ (φ y)))) := by
      rw [cφ.left_inv (mem_chart_source Euc4 _), φ.toHomeomorph.symm_apply_apply]
      exact (contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (cy.open_source.mem_nhds (mem_chart_source Euc4 _))
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (cφ (φ y)) h1)
  have hfwd_d := hfwd_cd.differentiableAt (by simp)
  have hbwd_d := hbwd_cd.differentiableAt (by simp)
  have hval_fwd : (cφ ∘ φ ∘ cy.symm) (cy y) = cφ (φ y) := by
    change cφ (φ (cy.symm (cy y))) = _; rw [cy.left_inv (mem_chart_source Euc4 _)]
  have hval_bwd : (cy ∘ φ.toHomeomorph.symm ∘ cφ.symm) (cφ (φ y)) = cy y := by
    change cy (φ.toHomeomorph.symm (cφ.symm (cφ (φ y)))) = _
    rw [cφ.left_inv (mem_chart_source Euc4 _), φ.toHomeomorph.symm_apply_apply]
  have hL_ev : (cy ∘ φ.toHomeomorph.symm ∘ cφ.symm) ∘ (cφ ∘ φ ∘ cy.symm) =ᶠ[𝓝 (cy y)] id := by
    have hU : IsOpen (cy.target ∩ cy.symm ⁻¹' (φ ⁻¹' cφ.source)) :=
      cy.continuousOn_symm.isOpen_inter_preimage cy.open_target (cφ.open_source.preimage φ.continuous)
    filter_upwards [hU.mem_nhds ⟨mem_chart_target Euc4 _, by
      change φ (cy.symm (cy y)) ∈ cφ.source; rw [cy.left_inv (mem_chart_source Euc4 _)]; exact mem_chart_source Euc4 _⟩] with v ⟨hv_t, hv_s⟩
    change cy (φ.toHomeomorph.symm (cφ.symm (cφ (φ (cy.symm v))))) = v
    rw [cφ.left_inv hv_s, φ.toHomeomorph.symm_apply_apply, cy.right_inv hv_t]
  have hR_ev : (cφ ∘ φ ∘ cy.symm) ∘ (cy ∘ φ.toHomeomorph.symm ∘ cφ.symm) =ᶠ[𝓝 (cφ (φ y))] id := by
    have hU : IsOpen (cφ.target ∩ cφ.symm ⁻¹' (φ.toHomeomorph.symm ⁻¹' cy.source)) :=
      cφ.continuousOn_symm.isOpen_inter_preimage cφ.open_target (cy.open_source.preimage φ.toHomeomorph.symm.continuous)
    filter_upwards [hU.mem_nhds ⟨mem_chart_target Euc4 _, by
      change φ.toHomeomorph.symm (cφ.symm (cφ (φ y))) ∈ cy.source
      rw [cφ.left_inv (mem_chart_source Euc4 _), φ.toHomeomorph.symm_apply_apply]; exact mem_chart_source Euc4 _⟩] with v ⟨hv_t, hv_s⟩
    change cφ (φ (cy.symm (cy (φ.toHomeomorph.symm (cφ.symm v))))) = v
    rw [cy.left_inv hv_s, φ.toHomeomorph.apply_symm_apply, cφ.right_inv hv_t]
  have hcompL := (hL_ev.fderiv_eq.symm.trans (fderiv_comp (cy y) (hval_fwd ▸ hbwd_d) hfwd_d)).symm.trans fderiv_id
  have hcompR := (hR_ev.fderiv_eq.symm.trans (fderiv_comp (cφ (φ y)) (hval_bwd ▸ hfwd_d) hbwd_d)).symm.trans fderiv_id
  refine ⟨hfwd_d,
    Function.LeftInverse.injective (g := fderiv ℝ (cy ∘ φ.toHomeomorph.symm ∘ cφ.symm) (cφ (φ y))) (fun v => by
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) hcompL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      rwa [show (cφ ∘ φ ∘ cy.symm) (cy y) = cφ (φ y) from hval_fwd] at this),
    Function.RightInverse.surjective (g := fderiv ℝ (cy ∘ φ.toHomeomorph.symm ∘ cφ.symm) (cφ (φ y))) (fun v => by
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) hcompR
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      rwa [show (cy ∘ φ.toHomeomorph.symm ∘ cφ.symm) (cφ (φ y)) = cy y from hval_bwd] at this)⟩

/-- Push forward a `SmoothCap4D b` along a global `SmoothDiffeo4D M` that fixes `b.map` pointwise. -/
def swA0B5G_pushSmoothCap {L : Set M} {b : FramedDiskBoundary M L}
    (φ : SmoothDiffeo4D M) (D : SmoothCap4D b)
    (hK : Disjoint (φ '' Set.range D.disc.framing) L)
    (hBdy : ∀ q, φ (b.map q) = b.map q) : SmoothCap4D b where
  disc := (D.disc.mapDiffeo φ hK).retagBoundary hBdy
  bij_fderiv := fun p => by
    let z := handleToEuc4 p; let y := D.disc.extMap z
    let cy := chartAt Euc4 y; let cφ := chartAt Euc4 (φ y)
    have hD_cd : ContDiffAt ℝ ∞ (cy ∘ D.disc.extMap) z := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (cy.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z D.disc.contMDiff_extMap.contMDiffAt)
    have hD_d := hD_cd.differentiableAt (by simp)
    have ⟨hφ_d, hφ_bij⟩ := a0b5g_fderiv_smoothDiffeo_bij φ y
    have hEq : cφ ∘ (φ ∘ D.disc.extMap) =ᶠ[𝓝 z] (cφ ∘ φ ∘ cy.symm) ∘ (cy ∘ D.disc.extMap) := by
      filter_upwards [(cy.open_source.preimage D.disc.contMDiff_extMap.continuous).mem_nhds (mem_chart_source Euc4 _)] with w hw
      change cφ (φ (D.disc.extMap w)) = cφ (φ (cy.symm (cy (D.disc.extMap w))))
      rw [cy.left_inv hw]
    change Function.Bijective (fderiv ℝ (cφ ∘ (φ ∘ D.disc.extMap)) z)
    rw [hEq.fderiv_eq, fderiv_comp z hφ_d hD_d]
    exact hφ_bij.comp (D.bij_fderiv p)
  open_disj_bdy := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    change b.map q = φ (D.disc.framing p) at hq
    rw [← hBdy q] at hq
    exact Set.disjoint_left.mp D.open_disj_bdy ⟨p, hp, rfl⟩ ⟨q, φ.injective hq⟩

end BackSwapCapPush

section KckAndZcore

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

lemma swA0B5G0_parBdry_sub_thickening (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map ⊆
      (S1.T y.1).stage.toThickened.thickening := by
  rintro _ ⟨q, rfl⟩
  have hBeq := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) y q
  let j_z : Fin (S1.C y.1).g := (s2bParBranchTorusIdx y).2.1
  have hmem : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q ∈
      (S1.t y.1).torusMap j_z '' modelPuncturedTorus4D := by
    cases hR : y.2.1.isRight
    · rw [hBeq.1 hR]; exact ⟨torusBasisAMap q, torusBasisAMap_mem_model q, rfl⟩
    · rw [hBeq.2 hR]; exact ⟨torusBasisBMap q, torusBasisBMap_mem_model q, rfl⟩
  rw [S1.stage1_thickening_eq y.1]
  exact ((Set.subset_iUnion (fun i => (S1.t y.1).torusMap i '' modelPuncturedTorus4D) j_z).trans subset_union_right) hmem

/-- Compact inner core + `P_keep` union `K_ck x` on `‖u'‖ ≤ G.r_col x.1`. -/
def swA0B5G0Kck {Sel : Extra05EPunctureSelection G}
    (D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
    (x : SwFinalGroupFPosIdx Sel) : Set M :=
  let u := swFinalGroupA3_germCenter Sel k_exp
  let δ := swFinalGroupA3_germRadius Sel k_exp
  let ε_p := swFinalGroupA3_eps Sel
  (D_cap x).disc.core '' {u' : ClosedD2 | (∀ j, δ x j ≤ ‖u'.1 - u x j‖) ∧ ‖u'.1‖ ≤ G.r_col x.1} ∪
  (⋃ j : Fin (swFinalGroupF_g Sel x), (D_cap x).disc.framing '' {p_h : StandardHandle |
    p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ∧
    (∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) ∧ ‖p_h.1.1‖ ≤ G.r_col x.1})

/-- Closedness, `UbaseExact`, local finiteness, classification, pairwise disjointness & `Z_core` properties for `K_ck`. -/
theorem swA0B5G0_kck_zcore_props
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {Z_out_env : Set M} {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M} {Z_flank : Set M}
    {D_1 D_cap : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1)
    (hD_core_out : ∀ x (u' : ClosedD2), (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
      (D_cap x).disc.core u' = (D_1 x).disc.core u')
    (hPkeep : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (swFinalGroupA3_germCenter Sel k_exp x j)
        ((1 + swFinalGroupA3_eps Sel x j) * swFinalGroupA3_germRadius Sel k_exp x j) →
      swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖p_h.1.1 - swFinalGroupA3_germCenter Sel k_exp x j‖ →
      let sl := swFinalGroupF_slot Sel x j
      ∃ w ∈ swFinalGroupA4Usub, (D_cap x).disc.framing p_h = Φ_sub sl.2 w ∧
        3 / 8 < |w 1| ∧ |w 1| < 5 / 8 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)
    (hCore_in_ch : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      (∀ j, swFinalGroupA3_germRadius Sel k_exp x j ≤ ‖u'.1 - swFinalGroupA3_germCenter Sel k_exp x j‖) →
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ) →
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      ∃ w ∈ swFinalGroupA4Usub, (D_cap x).disc.core u' = Φ_ch p w ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
        Φ_ch p w ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) :
    let K_ck := swA0B5G0Kck D_cap k_exp
    let Z_core : Set M := (⋃ x, K_ck x) ∪ stage3WhitneyObstacle P Qv.Q.S.F'
    (∀ x, IsClosed (K_ck x)) ∧
    (∀ x, K_ck x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x) ∧
    LocallyFinite K_ck ∧
    (∀ x y, y ∈ K_ck x →
      (∃ i : Fin (swFinalGroupF_n Sel x), ∃ w ∈ swFinalGroupA4Usub, y = Φ_ch ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ w ∧
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
        Φ_ch ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ w ∉ Set.range (G.C (Sel.partner x.1 (swFinalGroupF_puncEquiv Sel x i)).1).disc.core) ∨
      y ∈ (D_1 x).disc.core '' {u' : ClosedD2 | (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x.1}) ∧
    Pairwise (Disjoint on K_ck) ∧
    (∀ x₁ x₂ : SwFinalGroupFPosIdx Sel, x₁ ≠ x₂ →
      Disjoint (K_ck x₁) ((G.C x₂.1).disc.core '' {v : ClosedD2 | v ∉ Sel.P x₂.1} ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x₂.1).map)) ∧
    IsClosed Z_core ∧
    (∀ l : Qv.Q.S.κ, Disjoint Z_core (S1.T l).stage.toThickened.thickening) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let u := swFinalGroupA3_germCenter Sel k_exp
  let δ := swFinalGroupA3_germRadius Sel k_exp
  let ε_p := swFinalGroupA3_eps Sel
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let K_ck := swA0B5G0Kck D_cap k_exp
  have hΦch_pw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_ch p '' swFinalGroupA4Usub) := by
    intro p q hpq; change Disjoint (Φ_ch p '' swFinalGroupA4Usub) (Φ_ch q '' swFinalGroupA4Usub)
    rw [B1.hΦch_img p, B1.hΦch_img q]; exact B1.hpw hpq
  have hown_eq (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) :
      swFinalGroupF_owner Sel (true, pOf x i) = x := Subtype.ext rfl
  have hKck_cl (x : SwFinalGroupFPosIdx Sel) : IsClosed (K_ck x) := by
    have hp1 : Continuous (fun p_h : StandardHandle => (p_h.1 : Euc 2)) := continuous_subtype_val.comp continuous_fst
    have hE1 : IsClosed {u' : ClosedD2 | ∀ j, δ x j ≤ ‖u'.1 - u x j‖} := by
      rw [show {u' : ClosedD2 | ∀ j, δ x j ≤ ‖u'.1 - u x j‖} = ⋂ j, {u' : ClosedD2 | δ x j ≤ ‖u'.1 - u x j‖} by ext; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
    have h1 : IsCompact ((D_cap x).disc.core '' {u' : ClosedD2 | (∀ j, δ x j ≤ ‖u'.1 - u x j‖) ∧ ‖u'.1‖ ≤ G.r_col x.1}) :=
      (hE1.inter (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact.image (D_cap x).disc.core.continuous
    have h2 : IsCompact (⋃ j : Fin (swFinalGroupF_g Sel x), (D_cap x).disc.framing '' {p_h : StandardHandle |
        p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) ∧ (∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) ∧ ‖p_h.1.1‖ ≤ G.r_col x.1}) :=
      isCompact_iUnion fun j => by
        have hE2 : IsClosed {p_h : StandardHandle | ∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖} := by
          rw [show {p_h : StandardHandle | ∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖} = ⋂ l, {p_h : StandardHandle | δ x l ≤ ‖p_h.1.1 - u x l‖} by ext; simp]
          exact isClosed_iInter fun l => isClosed_le continuous_const (hp1.sub continuous_const).norm
        exact ((Metric.isClosed_closedBall.preimage hp1).inter (hE2.inter (isClosed_le hp1.norm continuous_const))).isCompact.image
          (D_cap x).disc.framing.continuous
    exact (h1.union h2).isClosed
  have hKck_in_Ubase (x : SwFinalGroupFPosIdx Sel) :
      K_ck x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x := by
    rintro y (⟨u', ⟨hE, hrc⟩, rfl⟩ | hKeep)
    · by_cases hnear : ∃ i, ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ)
      · obtain ⟨i, hi⟩ := hnear; obtain ⟨w, hwU, hwE, hw17, hnotC⟩ := hCore_in_ch x i u' hE hi
        rw [hwE]; simpa only [hown_eq x i] using (B1.hΦch_ext (pOf x i) w hwU (by linarith)).2 hnotC
      · push Not at hnear; rw [hD_core_out x u' hnear]; exact B1.hD1_out_in_Ubase x u' hnear hrc
    · rcases Set.mem_iUnion.mp hKeep with ⟨j, p_h, ⟨hp, hE, _⟩, rfl⟩
      obtain ⟨w, hwU, hwE, h38, h58, hw17⟩ := hPkeep x j p_h hp (hE j)
      have hown : swFinalGroupF_owner Sel (true, (swFinalGroupF_slot Sel x j).2) = x := Subtype.ext rfl
      rw [hwE]
      simpa only [hown] using (B1.hExt (swFinalGroupF_slot Sel x j).2 w hwU (by linarith)).2
        ((B1.hFlankC (swFinalGroupF_slot Sel x j).2 w hwU h38.le h58.le (by linarith)).1 _)
  have hKck_lf : LocallyFinite K_ck :=
    (swFinalRoom01_N_br_lf Sel R).subset fun x _ h => (hKck_in_Ubase x h).1.1.1.1.1
  have hKck_classify (x : SwFinalGroupFPosIdx Sel) (y : M) (hy : y ∈ K_ck x) :
      (∃ i : Fin (swFinalGroupF_n Sel x), ∃ w ∈ swFinalGroupA4Usub, y = Φ_ch (pOf x i) w ∧
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧ Φ_ch (pOf x i) w ∉ Set.range (G.C (Sel.partner x.1 (swFinalGroupF_puncEquiv Sel x i)).1).disc.core) ∨
      y ∈ (D_1 x).disc.core '' {u' : ClosedD2 | (∀ i, k_exp x i * (3 / 80 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) ∧ ‖u'.1‖ ≤ G.r_col x.1} := by
    rcases hy with ⟨u', ⟨hE, hrc⟩, rfl⟩ | hKeep
    · by_cases hnear : ∃ i, ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < k_exp x i * (3 / 80 : ℝ)
      · obtain ⟨i, hi⟩ := hnear; obtain ⟨w, hwU, hwE, hw17, hnotC⟩ := hCore_in_ch x i u' hE hi
        exact Or.inl ⟨i, w, hwU, hwE, hw17, hnotC⟩
      · push Not at hnear; rw [hD_core_out x u' hnear]; exact Or.inr ⟨u', ⟨hnear, hrc⟩, rfl⟩
    · rcases Set.mem_iUnion.mp hKeep with ⟨j, p_h, ⟨hp, hE, _⟩, rfl⟩
      obtain ⟨w, hwU, hwE, h38, h58, hw17⟩ := hPkeep x j p_h hp (hE j)
      have hEqc : Φ_ch (pOf x (swFinalGroupF_parent Sel x j)) w = Φ_sub (swFinalGroupF_slot Sel x j).2 w :=
        B1.hΦch_eq _ w hwU (Or.inr (Or.inl h38.le))
      exact Or.inl ⟨swFinalGroupF_parent Sel x j, w, hwU, hwE.trans hEqc.symm, hw17,
        by rw [hEqc]; exact (B1.hFlankC _ w hwU h38.le h58.le (by linarith)).1 _⟩
  have hKck_pw : Pairwise (Disjoint on K_ck) := by
    intro x₁ x₂ hne; change Disjoint (K_ck x₁) (K_ck x₂); rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hKck_classify x₁ y hy₁ with ⟨i₁, w₁, hw₁, hy₁_eq, _⟩ | h1 <;>
      rcases hKck_classify x₂ y hy₂ with ⟨i₂, w₂, hw₂, hy₂_eq, _⟩ | h2
    · exact Set.disjoint_left.mp (hΦch_pw (fun h => hne (Subtype.ext (congrArg Sigma.fst h)))) ⟨w₁, hw₁, hy₁_eq.symm⟩ ⟨w₂, hw₂, hy₂_eq.symm⟩
    · exact Set.disjoint_left.mp (B1.hD1_out_disj_otherDock x₂ x₁ hne.symm i₁) h2 ⟨w₁, hw₁, hy₁_eq.symm⟩
    · exact Set.disjoint_left.mp (B1.hD1_out_disj_otherDock x₁ x₂ hne i₂) h1 ⟨w₂, hw₂, hy₂_eq.symm⟩
    · exact Set.disjoint_left.mp (B1.hD1_out_pw hne) h1 h2
  have hKck_disj_otherCoreBdry (x₁ x₂ : SwFinalGroupFPosIdx Sel) (hne : x₁ ≠ x₂) :
      Disjoint (K_ck x₁) ((G.C x₂.1).disc.core '' {v : ClosedD2 | v ∉ Sel.P x₂.1} ∪ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x₂.1).map) := by
    rw [Set.disjoint_left]; intro y hy₁ hCB
    rcases hKck_classify x₁ y hy₁ with ⟨i₁, w₁, hw₁, rfl, hw17, hnotOwn⟩ | h1
    · rcases hCB with hCore | hBdy
      · have hCoreR : Φ_ch (pOf x₁ i₁) w₁ ∈ Set.range (G.C x₂.1).disc.core := Set.image_subset_range _ _ hCore
        by_cases heq : x₂.1 = (Sel.partner x₁.1 (swFinalGroupF_puncEquiv Sel x₁ i₁)).1
        · rw [heq] at hCoreR; exact hnotOwn hCoreR
        · have hBR : Φ_ch (pOf x₁ i₁) w₁ ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env (pOf x₁ i₁) :=
            B1.hW_base _ (B1.hΦW _ (B1.hΦch_img _ ▸ ⟨w₁, hw₁, rfl⟩))
          exact hBR.2 (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨x₂.1, heq⟩, hCoreR⟩)))))
      · exact (B1.hΦch_ext (pOf x₁ i₁) w₁ hw₁ (by linarith)).1 x₂.1.1 (swA0B5G0_parBdry_sub_thickening (oc := oc) (sep := sep) x₂.1 hBdy)
    · exact Set.disjoint_left.mp (B1.hD1_out_disj_otherCore x₁ x₂ hne) h1 hCB
  refine ⟨hKck_cl, hKck_in_Ubase, hKck_lf, hKck_classify, hKck_pw, hKck_disj_otherCoreBdry,
    (hKck_lf.isClosed_iUnion hKck_cl).union Qv.Q.S.isClosed_obstacleW, fun l => ?_⟩
  rw [Set.disjoint_left]; rintro y (hyK | hyW) hTl
  · rcases Set.mem_iUnion.mp hyK with ⟨x, hx⟩
    rcases hKck_classify x y hx with ⟨i, w, hwU, rfl, hw17, _⟩ | ⟨u', ⟨hnear, hrc⟩, rfl⟩
    · exact (B1.hΦch_ext (pOf x i) w hwU (by linarith)).1 l hTl
    · by_cases hlk : l = x.1.1
      · subst hlk; exact B1.hD1_out_S1 x u' hnear hrc hTl
      · exact (B1.hD1_out_in_Ubase x u' hnear hrc).1.1.1.1.2
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hTl⟩))))))
  · exact Set.disjoint_right.mp (S1.T l).stage.toThickened.disjoint_K hyW hTl

end KckAndZcore

#print axioms Poincare4DModern.Core.swA0B5G_composeFin_eq_single
#print axioms Poincare4DModern.Core.swA0B5G_pushSmoothCap
#print axioms Poincare4DModern.Core.swA0B5G0_kck_zcore_props

end Poincare4DModern.Core
