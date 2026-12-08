import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B2_OuterBandSetup4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03B3: Pre-Stage-1 Envelope Structure & Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B3_EnvelopeDef4D`)

Defines the generic `ControlRadius`-parameterized `Sub24NeckEnvelope` structure together with
compactness, openness, uniform thinning-radius, and uniform tube-injectivity lemmas.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section EnvelopeDefs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Lifted closed polar box at label `l`. -/
def sub24NeckPolarBoxAt
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (ρ θ : ℝ) : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckPolarBox ρ θ

/-- Lifted open polar box at label `l`. -/
def sub24NeckPolarBoxOpenAt
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (ρ θ : ℝ) : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckPolarBoxOpen ρ θ

/-- Thinned Whitney tube map `W_l.extMap ∘ preparedThinMap r_W a_band`. -/
def sub24NeckTubeMap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (r_W a_band : ℝ) : Euc4 → M :=
  (Qv.Q.S.whitney l).extMap ∘ preparedThinMap r_W a_band

/-- Open 4D product box `Ψ '' (euc2ProdToEuc4 '' (ball 0 R ×ˢ ball 0 R))`. -/
def sub24NeckProdBoxOpen (Ψ : Euc4 → M) (R : ℝ) : Set M :=
  Ψ '' (euc2ProdToEuc4 '' (Metric.ball (0 : Euc 2) R ×ˢ Metric.ball (0 : Euc 2) R))

/-- Compact outer base domain `A_out l ⊆ ClosedD2` removing `(7/8) * r_p`-balls around double points
and the `(3/4) * δ_box l` inner disc around the Clifford quarter. -/
def sub24NeckAOut
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (δ_box : Qv.Q.S.κ → ℝ) (l : Qv.Q.S.κ) : Set (Euc 2) :=
  ClosedD2 \
    ((⋃ p : Sub24NeckDpSet Qv,
        (if dp.k₁ p = l then Metric.ball (dp.x₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅) ∪
        (if dp.l₁ p = l then Metric.ball (dp.y₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅)) ∪
      (D_ext l).φ '' Metric.ball (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l))

/-- Compact thinned outer tube `F_tube l '' (euc2ProdToEuc4 '' (A_out l ×ˢ ClosedD2))`. -/
def sub24NeckTout
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (r_W a_band : ℝ) (A : Set (Euc 2)) : Set M :=
  sub24NeckTubeMap Qv l r_W a_band '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))

lemma sub24Neck_isOpen_disc_ball (D : EmbeddedDisc2D) {ρ : ℝ} (hρ : ρ ≤ 2) :
    IsOpen (D.φ '' Metric.ball (0 : Euc 2) ρ) := by
  have hEq : D.φ '' Metric.ball (0 : Euc 2) ρ = D.openImg ∩ D.φ_inv ⁻¹' Metric.ball (0 : Euc 2) ρ := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.ball_subset_ball hρ hu
      exact ⟨D.maps_to ▸ ⟨u, hu2, rfl⟩, by rw [Set.mem_preimage, D.left_inv u hu2]; exact hu⟩
    · rintro ⟨hy, hinv⟩
      exact ⟨D.φ_inv y, hinv, D.right_inv y hy⟩
  rw [hEq]
  exact D.cd_inv.continuousOn.isOpen_inter_preimage D.isOpen_img Metric.isOpen_ball

lemma sub24Neck_isCompact_AOut
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    {δ_box : Qv.Q.S.κ → ℝ} (hr0 : ∀ l, 0 < r_ext l) (hδ : ∀ l, cliffR0 ^ 2 + 2 * δ_box l ≤ r_ext l ^ 2)
    (hδ0 : ∀ l, 0 < δ_box l) (l : Qv.Q.S.κ) :
    IsCompact (sub24NeckAOut Qv dp δ_box l) := by
  have hρ_le2 : Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l ≤ 2 := by
    have hsq : Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) ≤ r_ext l := by
      rw [← Real.sqrt_sq (hr0 l).le]
      exact Real.sqrt_le_sqrt (by linarith [hδ l, hδ0 l])
    exact ((div_le_one (hr0 l)).mpr hsq).trans (by norm_num)
  have hOpen : IsOpen ((⋃ p : Sub24NeckDpSet Qv,
      (if dp.k₁ p = l then Metric.ball (dp.x₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅) ∪
      (if dp.l₁ p = l then Metric.ball (dp.y₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅)) ∪
    (D_ext l).φ '' Metric.ball (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l)) := by
    refine (isOpen_iUnion fun p => ?_).union (sub24Neck_isOpen_disc_ball (D_ext l) hρ_le2)
    refine IsOpen.union ?_ ?_ <;> (split_ifs <;> simp [Metric.isOpen_ball])
  exact (isCompact_closedBall (0 : Euc 2) 1).diff hOpen

omit [SecondCountableTopology M] in
/-- Uniform thinning radius on any compact `K_u ⊆ ClosedD2` whose core image lies in open `U`. -/
lemma sub24Neck_exists_thin_radius_on_compact
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (W : CInfFramedDisc b)
    {K_u : Set (Euc 2)} (hKu_cpt : IsCompact K_u)
    {U : Set M} (hU_open : IsOpen U)
    (hCore_in : ∀ u ∈ K_u, discCoreMap4D W u ∈ U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ u ∈ K_u, ∀ v ∈ ClosedD2,
        W.extMap (euc2ProdToEuc4 (u, ρ • v)) ∈ U := by
  let K0 : Set Euc4 := euc2ProdToEuc4 '' (K_u ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))
  have hK0_cpt : IsCompact K0 := (hKu_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hK0_sub : K0 ⊆ W.extMap ⁻¹' U := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩; exact hCore_in u hu
  obtain ⟨r_t, hrt0, hrt_sub⟩ := hK0_cpt.exists_thickening_subset_open
    (hU_open.preimage W.contMDiff_extMap.continuous) hK0_sub
  refine ⟨min 1 (r_t / 2), lt_min one_pos (half_pos hrt0), min_le_left _ _, fun ρ hρ0 hρle u hu v hv => ?_⟩
  apply hrt_sub
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hdiff : euc2ProdToEuc4 (u, ρ • v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, ρ • v) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
  rw [hdiff]
  have hn : ‖euc2ProdToEuc4 (0, ρ • v)‖ ≤ ρ := by
    have h1 := sub24Neck_euc2Prod_norm_le_add 0 (ρ • v)
    rw [norm_zero, zero_add, norm_smul, Real.norm_of_nonneg hρ0.le] at h1
    nlinarith [mem_closedBall_zero_iff.mp hv]
  have : ρ ≤ r_t / 2 := hρle.trans (min_le_right _ _)
  linarith

/-- Uniform injectivity radius for `W_l.extMap ∘ preparedThinMap ρ a` on `A ×ˢ ClosedD2` via
`r2b_injOn_open_nhds_of_compact`. -/
lemma sub24Neck_exists_thin_inj
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {A : Set (Euc 2)} (hA_cpt : IsCompact A) (hA_sub : A ⊆ ClosedD2)
    (hCore_inj : Set.InjOn (discCoreMap4D (Qv.Q.S.whitney l)) A)
    {a : ℝ} (ha_bs : Qv.Q.bandStart l < a) (ha_lt : a < 1 / 2) :
    ∃ ρ_inj : ℝ, 0 < ρ_inj ∧ ρ_inj ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_inj →
        Set.InjOn (sub24NeckTubeMap Qv l ρ a) (euc2ProdToEuc4 '' (A ×ˢ ClosedD2)) := by
  let W := Qv.Q.S.whitney l
  obtain ⟨U_W, hUW_open, hUW_sub, hUW_bij⟩ := sub24Neck_disc_open_bij_fderiv W (Qv.Q.S.whitney_bij_fderiv l)
  let S_dom : Set (Euc 2 × Euc 2) := {p | p.1 ∈ A ∧ p.2 ∈ ClosedD2 ∧ (p.2 = 0 ∨ a ≤ ‖p.1‖)}
  have hSdom_cpt : IsCompact S_dom := by
    have hcl : IsClosed {p : Euc 2 × Euc 2 | p.2 = 0 ∨ a ≤ ‖p.1‖} :=
      (isClosed_eq continuous_snd continuous_const).union (isClosed_le continuous_const continuous_fst.norm)
    have hEq : S_dom = (A ×ˢ ClosedD2) ∩ {p : Euc 2 × Euc 2 | p.2 = 0 ∨ a ≤ ‖p.1‖} := by
      ext ⟨u, v⟩; simp [S_dom, and_assoc]
    rw [hEq]
    exact (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).inter_right hcl
  let K_dom : Set Euc4 := euc2ProdToEuc4 '' S_dom
  have hKdom_cpt : IsCompact K_dom := hSdom_cpt.image euc2ProdToEuc4CLM.continuous
  have hKdom_sub : K_dom ⊆ U_W := fun _ ⟨p, hp, hEq⟩ =>
    hEq ▸ hUW_sub ⟨p, ⟨hA_sub hp.1, hp.2.1⟩, rfl⟩
  have hKdom_inj : Set.InjOn W.extMap K_dom := by
    rintro _ ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁, h1⟩, rfl⟩ _ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂, h2⟩, rfl⟩ hEq
    let p₁ : StandardHandle := (⟨u₁, hA_sub hu₁⟩, ⟨v₁, hv₁⟩)
    let p₂ : StandardHandle := (⟨u₂, hA_sub hu₂⟩, ⟨v₂, hv₂⟩)
    have hEqF : W.framing p₁ = W.framing p₂ := by
      rw [← W.extMap_eq p₁, ← W.extMap_eq p₂]; exact hEq
    by_cases hv0 : v₁ = 0 ∧ v₂ = 0
    · rcases hv0 with ⟨rfl, rfl⟩
      have hcu : discCoreMap4D W u₁ = discCoreMap4D W u₂ := hEq
      exact congrArg (fun u => euc2ProdToEuc4 (u, (0 : Euc 2))) (hCore_inj hu₁ hu₂ hcu)
    · have hnz : (p₁.2 : Euc 2) ≠ 0 ∨ (p₂.2 : Euc 2) ≠ 0 := by tauto
      have hp12 := Qv.Q.band_regular_injective l p₁ p₂
        (h1.imp id fun h => ha_bs.le.trans h) (h2.imp id fun h => ha_bs.le.trans h) hnz hEqF
      have huEq : u₁ = u₂ := congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hp12
      have hvEq : v₁ = v₂ := congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hp12
      rw [huEq, hvEq]
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hUW_open hKdom_cpt hKdom_sub W.contMDiff_extMap.contMDiffOn hUW_bij hKdom_inj
  refine ⟨min 1 (r_inj / 2), lt_min one_pos (half_pos hrinj0), min_le_left _ _, fun ρ hρ0 hρle => ?_⟩
  have hρ1 : ρ ≤ 1 := hρle.trans (min_le_left _ _)
  have hρ_lt : ρ < r_inj := (hρle.trans (min_le_right _ _)).trans_lt (half_lt_self hrinj0)
  have hPrep_inj : Function.Injective (preparedThinMap ρ a) := by
    have h0 : Function.Injective (affDisc4D (0 : Euc 2) 2) :=
      (show Function.LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) from affDisc4D_leftInv _ (by norm_num)).injective
    have h1 : Function.Injective (thinNormalMap4D ρ (2 * a)) :=
      (show Function.LeftInverse (thinNormalInv4D ρ (2 * a)) (thinNormalMap4D ρ (2 * a)) from
        thinNormalMap4D_leftInv hρ0 hρ1).injective
    have h2 : Function.Injective (affDisc4DInv (0 : Euc 2) 2) :=
      (show Function.LeftInverse (affDisc4D 0 2) (affDisc4DInv 0 2) from affDisc4D_rightInv _ (by norm_num)).injective
    exact h2.comp (h1.comp h0)
  intro z₁ hz₁ z₂ hz₂ hEq
  have hInTh : ∀ z ∈ euc2ProdToEuc4 '' (A ×ˢ ClosedD2), preparedThinMap ρ a z ∈ Metric.thickening r_inj K_dom := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [preparedThinMap_product_eq_v3]
    by_cases hua : a ≤ ‖u‖
    · refine Metric.self_subset_thickening hrinj0 K_dom ⟨(u, thinNormalScale ρ (2 * a) (2 * ‖u‖) • v), ⟨hu, ?_, Or.inr hua⟩, rfl⟩
      have hbd := thinNormalScale_bounds (r₀ := 2 * a) hρ1 (2 * ‖u‖)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hbd.1)]
      nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]
    · push Not at hua
      rw [thinNormalScale_eq_rho (by linarith) (by linarith)]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, mem_closedBall_self zero_le_one, Or.inl rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : euc2ProdToEuc4 (u, ρ • v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, ρ • v) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
      rw [hdiff]
      have hn := sub24Neck_euc2Prod_norm_le_add 0 (ρ • v)
      rw [norm_zero, zero_add, norm_smul, Real.norm_of_nonneg hρ0.le] at hn
      nlinarith [mem_closedBall_zero_iff.mp hv]
  exact hPrep_inj (hrinj (hInTh z₁ hz₁) (hInTh z₂ hz₂) hEq)

/-- **Complete Pre-Stage-1 Geometric Envelope (`Sub24NeckEnvelope`)**:
Packages transverse DP boxes `dp`, polar boxes `P_box ⊂ P_mid ⊂ P_big`, thinned outer tubes `T_out`,
and the open trapping neighborhood `U_inner` covering `⋃ l, W_l.core '' {u | ‖u‖ < 1/2}`! -/
structure Sub24NeckEnvelope
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (Z_base : Set M) : Type where
  r_ext : Qv.Q.S.κ → ℝ
  D_ext : Qv.Q.S.κ → EmbeddedDisc2D
  hrgt : ∀ l, cliffR0 < r_ext l
  hrle : ∀ l, r_ext l ≤ 9 / 64
  hD_sub : ∀ l, (D_ext l).disc ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  hParam : ∀ l, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
    discCoreMap4D (Qv.Q.S.whitney l) ((D_ext l).φ u) =
      (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt (r_ext l) u)
  hOwn : ∀ l, ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext l ^ 2 →
    (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z → x.1 ∈ (D_ext l).disc
  hFor : ∀ l m : Qv.Q.S.κ, m ≠ l → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
    cliffRhoSq z ≤ r_ext l ^ 2 →
    (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z
  dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base
  δ_box : Qv.Q.S.κ → ℝ
  θ_box : Qv.Q.S.κ → ℝ
  hδ0 : ∀ l, 0 < δ_box l
  hθ0 : ∀ l, 0 < θ_box l
  h2δ_le : ∀ l, cliffR0 ^ 2 + 2 * δ_box l ≤ r_ext l ^ 2
  h2θ_lt : ∀ l, 2 * θ_box l < Real.pi / 4
  hPbig_img : ∀ l, sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l) ⊆
    (Qv.Q.cornerChart l).chart.imgBall
  hPbig_disj_Z : ∀ l, Disjoint (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l)) Z_base
  hPbig_disj_dp : ∀ l p, Disjoint (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l))
    (dp.dpBox p (3 * dp.r_p p))
  hPbig_disj_col : ∀ l k, Disjoint (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l))
    (Set.range (Qv.Q.S.outerCollar k).collarMap)
  hPbig_disj_forW : ∀ l k, k ≠ l → Disjoint (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l))
    (Set.range (Qv.Q.S.whitney k).core)
  hPbig_disj_forNS : ∀ l k, k ≠ l → Disjoint (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l))
    (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hPbig_baseObs : ∀ l, s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∩
      sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l) ⊆
    (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell
  a_band : Qv.Q.S.κ → ℝ
  r_W : Qv.Q.S.κ → ℝ
  ρ_trap : Qv.Q.S.κ → ℝ
  ha_bounds : ∀ l, 7 / 16 < a_band l ∧ Qv.Q.bandStart l < a_band l ∧ a_band l < 1 / 2
  ha_punc : ∀ l (j : Fin (SwarmV5.swarmS1Choice Qv l).g),
    ‖(SwarmV5.swarmS1Choice Qv l).u j‖ + (SwarmV5.swarmS1Choice Qv l).radiusMax j < a_band l
  ha_dpBall : ∀ p, Metric.closedBall (dp.x₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) (a_band (dp.k₁ p)) ∧
    Metric.closedBall (dp.y₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) (a_band (dp.l₁ p))
  hrW_pos : ∀ l, 0 < r_W l
  hrW_le1 : ∀ l, r_W l ≤ 1
  hρtrap_pos : ∀ l, 0 < ρ_trap l
  hρtrap_le : ∀ l, ρ_trap l ≤ r_W l
  hTube_inj : ∀ l, Set.InjOn (sub24NeckTubeMap Qv l (r_W l) (a_band l))
    (euc2ProdToEuc4 '' (sub24NeckAOut Qv dp δ_box l ×ˢ ClosedD2))
  hTout_pw : Pairwise fun l k => Disjoint
    (sub24NeckTout Qv l (r_W l) (a_band l) (sub24NeckAOut Qv dp δ_box l))
    (sub24NeckTout Qv k (r_W k) (a_band k) (sub24NeckAOut Qv dp δ_box k))
  hTout_disj_Z : ∀ l, Disjoint (sub24NeckTout Qv l (r_W l) (a_band l) (sub24NeckAOut Qv dp δ_box l)) Z_base
  hTout_disj_forW : ∀ l k, k ≠ l → Disjoint
    (sub24NeckTout Qv l (r_W l) (a_band l) (sub24NeckAOut Qv dp δ_box l)) (Set.range (Qv.Q.S.whitney k).core)
  hTout_disj_forPbig : ∀ l k, k ≠ l → Disjoint
    (sub24NeckTout Qv l (r_W l) (a_band l) (sub24NeckAOut Qv dp δ_box l))
    (sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k))
  hTout_disj_forNS : ∀ l k, k ≠ l → Disjoint
    (sub24NeckTout Qv l (r_W l) (a_band l) (sub24NeckAOut Qv dp δ_box l))
    (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hTout_disj_forDp : ∀ l p, dp.k₁ p ≠ l → dp.l₁ p ≠ l → Disjoint
    (sub24NeckTout Qv l (r_W l) (a_band l) (sub24NeckAOut Qv dp δ_box l)) (dp.dpBox p (3 * dp.r_p p))
  hTout_disj_baseObs_lt1 : ∀ l (u : Euc 2), u ∈ sub24NeckAOut Qv dp δ_box l → ‖u‖ < 1 →
    ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l (r_W l) (a_band l) (euc2ProdToEuc4 (u, v)) ∉
      s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)
  hPolar_buf_in : ∀ l (u : Euc 2), u ∈ sub24NeckAOut Qv dp δ_box l →
    u ∈ (D_ext l).φ '' Metric.closedBall (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l) →
    ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l (r_W l) (a_band l) (euc2ProdToEuc4 (u, v)) ∈
      sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + (3 / 2 : ℝ) * δ_box l) ((3 / 2 : ℝ) * θ_box l)
  hPolar_buf_out : ∀ l (u : Euc 2), u ∈ sub24NeckAOut Qv dp δ_box l →
    u ∉ (D_ext l).φ '' Metric.ball (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l) →
    ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l (r_W l) (a_band l) (euc2ProdToEuc4 (u, v)) ∉
      sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l) ∪
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell
  hDp_buf_in : ∀ l p (R : ℝ), (R = 2 * dp.r_p p ∨ R = (3 / 2 : ℝ) * dp.r_p p) →
    ∀ u ∈ sub24NeckAOut Qv dp δ_box l,
    ((dp.k₁ p = l ∧ ‖u - (dp.x₁ p).1‖ ≤ R - dp.r_p p / 4) ∨
     (dp.l₁ p = l ∧ ‖u - (dp.y₁ p).1‖ ≤ R - dp.r_p p / 4)) →
    ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l (r_W l) (a_band l) (euc2ProdToEuc4 (u, v)) ∈
      sub24NeckProdBoxOpen (dp.Ψ p) R
  hDp_buf_out : ∀ l p (R : ℝ), (R = 2 * dp.r_p p ∨ R = (3 / 2 : ℝ) * dp.r_p p) →
    ∀ u ∈ sub24NeckAOut Qv dp δ_box l,
    (dp.k₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.x₁ p).1‖) →
    (dp.l₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.y₁ p).1‖) →
    ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l (r_W l) (a_band l) (euc2ProdToEuc4 (u, v)) ∉
      dp.dpBox p (R - dp.r_p p / 2)
  hTrap_inner : ∀ l (u : ClosedD2), u.1 ∉ sub24NeckAOut Qv dp δ_box l →
    ∀ v ∈ ClosedD2, (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u.1, ρ_trap l • v)) ∈
      (⋃ p, sub24NeckProdBoxOpen (dp.Ψ p) (dp.r_p p)) ∪
      sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l)
  U_inner : Set M
  hUinner_open : IsOpen U_inner
  hUinner_covers : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 → (Qv.Q.S.whitney l).core x ∈ U_inner
  hUinner_sub : U_inner ⊆ (⋃ p, dp.dpBox p (dp.r_p p)) ∪
    (⋃ l, sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l)) ∪
    (⋃ l, sub24NeckTout Qv l (r_W l) (a_band l) (sub24NeckAOut Qv dp δ_box l))

lemma sub24Neck_isOpen_prodBoxOpen
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (p : Sub24NeckDpSet Qv) {R : ℝ} (hRle : R ≤ 3 * dp.r_p p) :
    IsOpen (sub24NeckProdBoxOpen (dp.Ψ p) R) := by
  let W : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball (0 : Euc 2) R ×ˢ Metric.ball (0 : Euc 2) R)
  have hW_eq : W = euc4ToEuc2Prod ⁻¹' (Metric.ball (0 : Euc 2) R ×ˢ Metric.ball (0 : Euc 2) R) := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using huv
    · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (euc4FstCLM.continuous.prodMk euc4SndCLM.continuous)
  have hW_sub : W ⊆ Metric.ball (0 : Euc4) (dp.R_dom p) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [mem_ball_zero_iff]
    linarith [sub24Neck_euc2Prod_norm_le_add u v, mem_ball_zero_iff.mp hu, mem_ball_zero_iff.mp hv, dp.h6rp_lt p]
  exact s24c_isOpen_image_of_bij_fderiv Metric.isOpen_ball (dp.hΨ_cd p) (dp.hΨ_bij p) hW_open hW_sub

lemma sub24Neck_isOpen_polarBoxOpenAt
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) {ρ θ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ14 : ρ ≤ (1 / 4 : ℝ) ^ 2) :
    IsOpen (sub24NeckPolarBoxOpenAt Qv l ρ θ) :=
  isOpen_scaledEmbed_image (Qv.Q.cornerChart l).scale_four (isOpen_sub24NeckPolarBoxOpen ρ θ)
    fun _ hz => Metric.ball_subset_ball (by norm_num) (sub24NeckPolarBox_sub_ball2 hρ0 hρ14 ⟨hz.1, hz.2.1.le, hz.2.2.le⟩)

lemma sub24Neck_isOpen_tubeInt
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) {ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1 / 2)
    {V : Set (Euc 2)} (hV_open : IsOpen V) (hV_sub : V ⊆ ClosedD2) :
    IsOpen (sub24NeckTubeMap Qv l ρ a '' (euc2ProdToEuc4 '' (V ×ˢ OpenD2))) := by
  let W := Qv.Q.S.whitney l
  obtain ⟨U_W, hUW_open, hUW_sub, hUW_bij⟩ := sub24Neck_disc_open_bij_fderiv W (Qv.Q.S.whitney_bij_fderiv l)
  let Q : Set Euc4 := euc2ProdToEuc4 '' (V ×ˢ OpenD2)
  have hQ_open : IsOpen Q := by
    have hEq : Q = euc4ToEuc2Prod ⁻¹' (V ×ˢ OpenD2) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using huv
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]; exact (hV_open.prod Metric.isOpen_ball).preimage (euc4FstCLM.continuous.prodMk euc4SndCLM.continuous)
  let invP : Euc4 → Euc4 := affDisc4DInv 0 2 ∘ thinNormalInv4D ρ (2 * a) ∘ affDisc4D 0 2
  have hinv_cont : Continuous invP :=
    ((contDiff_affDisc4DInv 0 2).continuous).comp
      (((contDiff_thinNormalInv4D hρ0 hρ1 (by linarith) (by linarith)).continuous).comp
        (contDiff_affDisc4D 0 2).continuous)
  have hL : ∀ z, invP (preparedThinMap ρ a z) = z := fun z => by
    simp only [invP, preparedThinMap, Function.comp_apply, affDisc4D_leftInv _ (by norm_num : (2 : ℝ) ≠ 0),
      affDisc4D_rightInv _ (by norm_num : (2 : ℝ) ≠ 0), thinNormalMap4D_leftInv hρ0 hρ1]
  have hR : ∀ z, preparedThinMap ρ a (invP z) = z := fun z => by
    simp only [invP, preparedThinMap, Function.comp_apply, affDisc4D_leftInv _ (by norm_num : (2 : ℝ) ≠ 0),
      affDisc4D_rightInv _ (by norm_num : (2 : ℝ) ≠ 0), thinNormalMap4D_rightInv hρ0 hρ1]
  have hPQ_open : IsOpen (preparedThinMap ρ a '' Q) := by
    have hEq : preparedThinMap ρ a '' Q = invP ⁻¹' Q := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; rw [Set.mem_preimage, hL]; exact hw
      · intro hz; exact ⟨invP z, hz, hR z⟩
    rw [hEq]; exact hQ_open.preimage hinv_cont
  have hPQ_sub : preparedThinMap ρ a '' Q ⊆ U_W := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    rw [preparedThinMap_product_eq_v3]
    apply hUW_sub
    refine ⟨(u, thinNormalScale ρ (2 * a) (2 * ‖u‖) • v), ⟨hV_sub hu, ?_⟩, rfl⟩
    have hbd := thinNormalScale_bounds (r₀ := 2 * a) hρ1 (2 * ‖u‖)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hbd.1)]
    nlinarith [mem_ball_zero_iff.mp hv, norm_nonneg v]
  rw [sub24NeckTubeMap, Set.image_comp]
  exact s24c_isOpen_image_of_bij_fderiv hUW_open W.contMDiff_extMap.contMDiffOn hUW_bij hPQ_open hPQ_sub

end EnvelopeDefs

#print axioms sub24Neck_isOpen_disc_ball
#print axioms sub24Neck_isCompact_AOut
#print axioms sub24Neck_exists_thin_radius_on_compact
#print axioms sub24Neck_exists_thin_inj
#print axioms sub24Neck_isOpen_prodBoxOpen
#print axioms sub24Neck_isOpen_polarBoxOpenAt
#print axioms sub24Neck_isOpen_tubeInt

end Poincare4DModern.Core
