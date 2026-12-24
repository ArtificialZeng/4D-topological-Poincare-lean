import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_03B_SegmentDodging2D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Frontier #2 Final M3 Part 04A: Clause-6 Filling-Disc Upgrade for Arbitrary Punctured-Sphere Curves (`SwarmV5FinalM3_04A_FillUpgrade4D`)

Upgrades any `swarmW12FineFillRadius η_fill` (`= chainControlRadius η_fill 3 _`) filling disc `D₀`
whose boundary uses arbitrary continuous curves `γ : C(I, SphereS2)` avoiding `symHitPole` (and/or
`closedD2SegPath` on a disc `U`) to a literal `η_fill`-controlled `whitneySegLoop` filling disc
avoiding closed `Obs` for piped inner-cap pushoffs (`swarmW12SphereFlipHomeo u_g flip_b ∘
swarmW10StereoAtInv u_g`) and segment-dodged discs `U ∘ ψ`!

Exports:
- `swarmV5FinalM3_puncturedSphere_homotopy_to_stereo`
- `swarmV5FinalM3_upgrade_sym_sym_fill`
- `swarmV5FinalM3_upgrade_sym_disc_fill`
- `swarmV5FinalM3_swap_whitneySegLoop_disc`

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PuncturedSphereFillUpgrade

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

private lemma swarmV5FinalM3_symHitPole_ne_northPole : symHitPole.1 ≠ northPoleS2.1 := by
  intro h
  have h0 := congrArg (fun v : Euc 3 => v 0) h
  simp [symHitPole, northPoleS2] at h0

private lemma swarmV5FinalM3_continuousAt_sphereReflectTo_pair
    {u₀ : SphereS2} (hu₀ : u₀.1 ≠ northPoleS2.1) (v₀ : Euc 3) :
    ContinuousAt (fun p : SphereS2 × Euc 3 => sphereReflectTo p.1 p.2) (u₀, v₀) := by
  let U : Set (SphereS2 × Euc 3) := {p | p.1.1 ≠ northPoleS2.1}
  have hUo : IsOpen U := isClosed_singleton.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_fst)
  have hmem : (u₀, v₀) ∈ U := hu₀
  let g : SphereS2 × Euc 3 → Euc 3 := fun p =>
    let w : Euc 3 := p.1.1 - northPoleS2.1
    p.2 - (2 * inner ℝ p.2 w / ‖w‖ ^ 2) • w
  have hg_cont : ContinuousAt g (u₀, v₀) := by
    have hw_cont : Continuous (fun p : SphereS2 × Euc 3 => p.1.1 - northPoleS2.1) :=
      (continuous_subtype_val.comp continuous_fst).sub continuous_const
    have hden_ne : ‖u₀.1 - northPoleS2.1‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu₀))
    have hnum : ContinuousAt (fun p : SphereS2 × Euc 3 =>
        2 * inner ℝ p.2 (p.1.1 - northPoleS2.1)) (u₀, v₀) :=
      (continuous_const.mul (continuous_snd.inner hw_cont)).continuousAt
    have hden : ContinuousAt (fun p : SphereS2 × Euc 3 =>
        ‖p.1.1 - northPoleS2.1‖ ^ 2) (u₀, v₀) :=
      (hw_cont.norm.pow 2).continuousAt
    exact continuous_snd.continuousAt.sub ((hnum.div hden hden_ne).smul hw_cont.continuousAt)
  refine hg_cont.congr ?_
  filter_upwards [hUo.mem_nhds hmem] with p hp
  have hne : p.1.1 ≠ northPoleS2.1 := hp
  simp only [g, sphereReflectTo, hne, ↓reduceIte]

private lemma swarmV5FinalM3_continuousAt_stereoAt_pair
    {u₀ y₀ : SphereS2} (hu₀ : u₀.1 ≠ northPoleS2.1) (hne : y₀ ≠ u₀) :
    ContinuousAt (fun p : SphereS2 × SphereS2 => swarmW10StereoAt p.1 p.2) (u₀, y₀) := by
  have href : ContinuousAt (fun p : SphereS2 × SphereS2 => sphereReflectTo p.1 p.2.1) (u₀, y₀) :=
    (swarmV5FinalM3_continuousAt_sphereReflectTo_pair hu₀ y₀.1).tendsto.comp
      ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt (x := (u₀, y₀))).tendsto
  have hne_np : sphereReflectTo u₀ y₀.1 ≠ northPoleS2.1 :=
    fun h => hne ((swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ y₀).mp h)
  have h1m_ne : (1 : ℝ) - sphereReflectTo u₀ y₀.1 2 ≠ 0 := by
    intro h0
    have h2 : sphereReflectTo u₀ y₀.1 2 = 1 := by linarith
    have hn : ‖sphereReflectTo u₀ y₀.1‖ = 1 := by
      rw [sphereReflectTo_norm]; exact mem_sphere_zero_iff_norm.mp y₀.2
    have hsq : sphereReflectTo u₀ y₀.1 0 ^ 2 + sphereReflectTo u₀ y₀.1 1 ^ 2 +
        sphereReflectTo u₀ y₀.1 2 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (sphereReflectTo u₀ y₀.1)
      rw [hn, one_pow, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hx0 : sphereReflectTo u₀ y₀.1 0 = 0 := by nlinarith [sq_nonneg (sphereReflectTo u₀ y₀.1 1)]
    have hx1 : sphereReflectTo u₀ y₀.1 1 = 0 := by nlinarith [sq_nonneg (sphereReflectTo u₀ y₀.1 0)]
    exact hne_np (by ext i; fin_cases i <;> simp [northPoleS2, hx0, hx1, h2])
  have hsm_cont : ContinuousAt swarmW10StereoMinusInv (sphereReflectTo u₀ y₀.1) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
      (continuousAt_pi.mpr fun i => ?_)
    have hc (j : Fin 3) : ContinuousAt (fun v : Euc 3 => v j) (sphereReflectTo u₀ y₀.1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt
    fin_cases i
    · exact (hc 0).div (continuousAt_const.sub (hc 2)) h1m_ne
    · exact (hc 1).div (continuousAt_const.sub (hc 2)) h1m_ne
  exact hsm_cont.tendsto.comp href.tendsto

private lemma swarmV5FinalM3_continuousAt_stereoAtInv_pair
    {u₀ : SphereS2} (hu₀ : u₀.1 ≠ northPoleS2.1) (w₀ : Euc 2) :
    ContinuousAt (fun p : SphereS2 × Euc 2 => swarmW10StereoAtInv p.1 p.2) (u₀, w₀) :=
  tendsto_subtype_rng.mpr
    ((swarmV5FinalM3_continuousAt_sphereReflectTo_pair hu₀ (sphereS2HemisphereMinus w₀)).tendsto.comp
      ((continuous_fst.prodMk (contDiff_sphereS2HemisphereMinus.continuous.comp continuous_snd)).continuousAt (x := (u₀, w₀))).tendsto)

omit [SecondCountableTopology M] in
private lemma swarmV5FinalM3_endpoint_stereo_close
    {u₀ p₀ : SphereS2} (hu₀ : u₀.1 ≠ northPoleS2.1) (hp₀ : p₀ ≠ u₀)
    (G : CInfFramedSphere M K) {δ_m : ℝ} (hδ_m : 0 < δ_m) :
    ∃ (δ_pt δ_v : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧
      ∀ (u_g q : SphereS2) (v : ClosedD2),
        dist u_g u₀ < δ_pt → dist q p₀ < δ_pt → ‖v.1‖ < δ_v →
        u_g.1 ≠ northPoleS2.1 ∧ p₀ ≠ u_g ∧ q ≠ u_g ∧
        ∀ s : Set.Icc (0 : ℝ) 1,
          dist (G.framing (swarmW10StereoAtInv u_g
            ((1 - s.1) • swarmW10StereoAt u_g p₀ + s.1 • swarmW10StereoAt u_g q),
            ⟨s.1 • v.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
              nlinarith [norm_le_one_of_closedD2 v, s.2.2, norm_nonneg v.1]⟩)) (G.core p₀) < δ_m := by
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨δ_G, hδG_pos, hδG⟩ :=
    Metric.continuousAt_iff.mp (G.framing.continuous.continuousAt (x := (p₀, z0))) δ_m hδ_m
  let w₀ : Euc 2 := swarmW10StereoAt u₀ p₀
  have hinv_at : swarmW10StereoAtInv u₀ w₀ = p₀ := swarmW10_stereoAt_right_inv u₀ hp₀
  obtain ⟨δ_inv, hδinv_pos, hδinv⟩ :=
    Metric.continuousAt_iff.mp (swarmV5FinalM3_continuousAt_stereoAtInv_pair hu₀ w₀) δ_G hδG_pos
  obtain ⟨δ_st, hδst_pos, hδst⟩ :=
    Metric.continuousAt_iff.mp (swarmV5FinalM3_continuousAt_stereoAt_pair hu₀ hp₀) δ_inv hδinv_pos
  have hdp : 0 < dist p₀ u₀ := dist_pos.mpr hp₀
  have hdn : 0 < dist u₀.1 northPoleS2.1 := dist_pos.mpr hu₀
  let δ_pt : ℝ := min (min δ_inv δ_st) (min (dist p₀ u₀ / 3) (dist u₀.1 northPoleS2.1 / 2))
  have hδpt_pos : 0 < δ_pt :=
    lt_min (lt_min hδinv_pos hδst_pos) (lt_min (by positivity) (by positivity))
  refine ⟨δ_pt, δ_G, hδpt_pos, hδG_pos, fun u_g q v hu hq hv => ?_⟩
  have h1 : u_g.1 ≠ northPoleS2.1 := fun h => by
    have hlt : dist u_g.1 u₀.1 < dist u₀.1 northPoleS2.1 / 2 :=
      (Subtype.dist_eq u_g u₀ ▸ hu).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [h, dist_comm] at hlt; linarith
  have h2 : p₀ ≠ u_g := fun h => by
    have hlt : dist u_g u₀ < dist p₀ u₀ / 3 :=
      hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [← h] at hlt; linarith
  have h3 : q ≠ u_g := fun h => by
    have htri := dist_triangle p₀ q u₀
    rw [h, dist_comm p₀ u_g] at htri
    have hlt1 : dist u_g p₀ < dist p₀ u₀ / 3 := by
      rw [← h]; exact hq.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hlt2 : dist u_g u₀ < dist p₀ u₀ / 3 :=
      hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  refine ⟨h1, h2, h3, fun s => ?_⟩
  have hu_inv : dist u_g u₀ < δ_inv := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu_st : dist u_g u₀ < δ_st := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hq_st : dist q p₀ < δ_st := hq.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hw1 : dist (swarmW10StereoAt u_g p₀) w₀ < δ_inv :=
    @hδst (u_g, p₀) (by rw [Prod.dist_eq, dist_self]; exact max_lt hu_st hδst_pos)
  have hw2 : dist (swarmW10StereoAt u_g q) w₀ < δ_inv :=
    @hδst (u_g, q) (by rw [Prod.dist_eq]; exact max_lt hu_st hq_st)
  have hw_mix : dist ((1 - s.1) • swarmW10StereoAt u_g p₀ + s.1 • swarmW10StereoAt u_g q) w₀ < δ_inv := by
    rw [dist_eq_norm] at hw1 hw2 ⊢
    have hrew : (1 - s.1) • swarmW10StereoAt u_g p₀ + s.1 • swarmW10StereoAt u_g q - w₀ =
        (1 - s.1) • (swarmW10StereoAt u_g p₀ - w₀) + s.1 • (swarmW10StereoAt u_g q - w₀) := by module
    rw [hrew]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2), Real.norm_of_nonneg s.2.1]
    by_cases hs0 : s.1 = 0
    · rw [hs0]; simp [hw1]
    · have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      nlinarith [hw1, hw2, sub_nonneg.mpr s.2.2]
  let wmix : Euc 2 := (1 - s.1) • swarmW10StereoAt u_g p₀ + s.1 • swarmW10StereoAt u_g q
  have hy : dist (swarmW10StereoAtInv u_g wmix) p₀ < δ_G := by
    rw [← hinv_at]; exact @hδinv (u_g, wmix) (by rw [Prod.dist_eq]; exact max_lt hu_inv hw_mix)
  let vs : ClosedD2 := ⟨s.1 • v.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
    nlinarith [norm_le_one_of_closedD2 v, s.2.2, norm_nonneg v.1]⟩
  have hvs : dist vs z0 < δ_G := by
    change dist (s.1 • v.1) (0 : Euc 2) < δ_G
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg s.2.1]
    nlinarith [hv, s.2.2, norm_nonneg v.1]
  exact @hδG (swarmW10StereoAtInv u_g wmix, vs) (by rw [Prod.dist_eq]; exact max_lt hy hvs)

omit [SecondCountableTopology M] in
/-- Straight-line stereographic homotopy in `Set.range G.framing` from `γ` avoiding `symHitPole` to pushed stereographic segment. -/
theorem swarmV5FinalM3_puncturedSphere_homotopy_to_stereo
    (G : CInfFramedSphere M K) (p₁ p₂ : SphereS2)
    (γ : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p₁)
    (hγ1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p₂)
    (hγ_ne : ∀ t, γ t ≠ symHitPole)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ (δ_pt δ_v : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧
      ∀ (v : ClosedD2) (u_g : SphereS2) (flip_b : Bool) (w₁ w₂ : Euc 2),
        ‖v.1‖ < δ_v → dist u_g symHitPole < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) p₁ < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) p₂ < δ_pt →
        ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
          (∀ t, H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = G.core (γ t)) ∧
          (∀ t, H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
            G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
              (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) ∧
          (∀ s, dist (H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) (G.core p₁) < δ₁) ∧
          (∀ s, dist (H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) (G.core p₂) < δ₂) ∧
          Set.range H ⊆ Set.range G.framing := by
  have hu0 : symHitPole.1 ≠ northPoleS2.1 := swarmV5FinalM3_symHitPole_ne_northPole
  have hp1_ne : p₁ ≠ symHitPole := hγ0 ▸ hγ_ne _
  have hp2_ne : p₂ ≠ symHitPole := hγ1 ▸ hγ_ne _
  obtain ⟨t_min, _, ht_min⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMinOn
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
    (γ.continuous.dist continuous_const).continuousOn
  have hr_pole : 0 < dist (γ t_min) symHitPole := dist_pos.mpr (hγ_ne t_min)
  obtain ⟨δp1, δv1, hδp1, hδv1, hsp1⟩ := swarmV5FinalM3_endpoint_stereo_close hu0 hp1_ne G hδ₁
  obtain ⟨δp2, δv2, hδp2, hδv2, hsp2⟩ := swarmV5FinalM3_endpoint_stereo_close hu0 hp2_ne G hδ₂
  refine ⟨min (dist (γ t_min) symHitPole / 2) (min δp1 δp2), min δv1 δv2,
    lt_min (half_pos hr_pole) (lt_min hδp1 hδp2), lt_min hδv1 hδv2,
    fun v u_g flip_b w₁ w₂ hv hug hq1 hq2 => ?_⟩
  have hug_1 := hug.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hug_2 := hug.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hq1' := hq1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hq2' := hq2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hv1 := hv.trans_le (min_le_left _ _)
  have hv2 := hv.trans_le (min_le_right _ _)
  obtain ⟨hug_np, hp1_ug, hq1_ug, hend1⟩ :=
    hsp1 u_g (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) v hug_1 hq1' hv1
  obtain ⟨_, hp2_ug, hq2_ug, hend2⟩ :=
    hsp2 u_g (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) v hug_2 hq2' hv2
  have hγ_ne_ug : ∀ t, γ t ≠ u_g := fun t he => by
    have h1 : dist (γ t_min) symHitPole ≤ dist (γ t) symHitPole := ht_min (mem_univ t)
    rw [he] at h1
    have h2 : dist u_g symHitPole < dist (γ t_min) symHitPole / 2 := hug.trans_le (min_le_left _ _)
    linarith
  let a : Set.Icc (0 : ℝ) 1 → Euc 2 := fun t => swarmW10StereoAt u_g (γ t)
  have ha_cont : Continuous a := continuous_iff_continuousAt.mpr fun t => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ :=
      Metric.continuousAt_iff.mp (swarmV5FinalM3_continuousAt_stereoAt_pair hug_np (hγ_ne_ug t)) ε hε
    obtain ⟨η, hη, hη_spec⟩ :=
      Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := t)) δ hδ
    exact ⟨η, hη, fun {s} hs =>
      @hδ_spec (u_g, γ s) (by rw [Prod.dist_eq, dist_self]; exact max_lt hδ (hη_spec hs))⟩
  let b : Set.Icc (0 : ℝ) 1 → Euc 2 := fun t => flipEuc2 flip_b ((1 - t.1) • w₁ + t.1 • w₂)
  have hb_cont : Continuous b :=
    (flipEuc2CLE flip_b).continuous.comp
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))
  let vfun : Set.Icc (0 : ℝ) 1 → ClosedD2 := fun s =>
    ⟨s.1 • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
      nlinarith [norm_le_one_of_closedD2 v, s.2.2, norm_nonneg v.1]⟩
  have hvfun_cont : Continuous vfun :=
    (continuous_subtype_val.smul continuous_const).subtype_mk _
  let Hfun : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → M := fun p =>
    G.framing (swarmW10StereoAtInv u_g ((1 - p.1.1) • a p.2 + p.1.1 • b p.2), vfun p.1)
  have hH_cont : Continuous Hfun := by
    have hmix : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
        (1 - p.1.1) • a p.2 + p.1.1 • b p.2) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (ha_cont.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hb_cont.comp continuous_snd))
    have hst : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
        swarmW10StereoAtInv u_g ((1 - p.1.1) • a p.2 + p.1.1 • b p.2)) :=
      ((continuous_sphereReflectTo u_g).comp (contDiff_sphereS2HemisphereMinus.continuous.comp hmix)).subtype_mk _
    exact G.framing.continuous.comp (hst.prodMk (hvfun_cont.comp continuous_fst))
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_, ?_, ?_, by
    rintro _ ⟨p, rfl⟩
    exact ⟨(swarmW10StereoAtInv u_g ((1 - p.1.1) • a p.2 + p.1.1 • b p.2), vfun p.1), rfl⟩⟩
  · intro t; change G.framing _ = G.framing (γ t, ⟨0, mem_closedBall_self zero_le_one⟩)
    congr 1; apply Prod.ext
    · simp only [sub_zero, one_smul, zero_smul, add_zero, a]
      exact swarmW10_stereoAt_right_inv u_g (hγ_ne_ug t)
    · apply Subtype.ext; simp [vfun]
  · intro t; change G.framing _ = G.framing _
    congr 1; apply Prod.ext
    · simp only [sub_self, zero_smul, one_smul, zero_add, b]
      exact (swarmW12_sphereFlipHomeo_stereoAtInv u_g flip_b _).symm
    · apply Subtype.ext; simp [vfun]
  · intro s
    have ha0 : a ⟨0, left_mem_Icc.mpr zero_le_one⟩ = swarmW10StereoAt u_g p₁ := by
      dsimp only [a]; rw [hγ0]
    have hb0 : b ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
        swarmW10StereoAt u_g (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) := by
      rw [swarmW12_sphereFlipHomeo_stereoAtInv, swarmW10_stereoAt_left_inv]; simp [b]
    change dist (G.framing (swarmW10StereoAtInv u_g
      ((1 - s.1) • a ⟨0, left_mem_Icc.mpr zero_le_one⟩ +
        s.1 • b ⟨0, left_mem_Icc.mpr zero_le_one⟩), vfun s)) (G.core p₁) < δ₁
    rw [ha0, hb0]; exact hend1 s
  · intro s
    have ha1 : a ⟨1, right_mem_Icc.mpr zero_le_one⟩ = swarmW10StereoAt u_g p₂ := by
      dsimp only [a]; rw [hγ1]
    have hb1 : b ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
        swarmW10StereoAt u_g (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) := by
      rw [swarmW12_sphereFlipHomeo_stereoAtInv, swarmW10_stereoAt_left_inv]; simp [b]
    change dist (G.framing (swarmW10StereoAtInv u_g
      ((1 - s.1) • a ⟨1, right_mem_Icc.mpr zero_le_one⟩ +
        s.1 • b ⟨1, right_mem_Icc.mpr zero_le_one⟩), vfun s)) (G.core p₂) < δ₂
    rw [ha1, hb1]; exact hend2 s

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swarmV5FinalM3_small_chart_ball_fine
    (η_fill : ControlRadius) (hr : Continuous r) {Obs : Set M} (hObs : IsClosed Obs)
    {m : M} (hm : m ∉ Obs) :
    ∃ (ρ δ_m : ℝ), 0 < ρ ∧ 0 < δ_m ∧
      Metric.ball (chartAt Euc4 m m) ρ ⊆ (chartAt Euc4 m).target ∧
      Disjoint ((chartAt Euc4 m).symm '' Metric.ball (chartAt Euc4 m m) ρ) Obs ∧
      HasControlDiameter r (swarmW12FineFillRadius η_fill)
        ((chartAt Euc4 m).symm '' Metric.ball (chartAt Euc4 m m) ρ) ∧
      ∀ q : M, dist q m < δ_m →
        q ∈ (chartAt Euc4 m).source ∧ chartAt Euc4 m q ∈ Metric.ball (chartAt Euc4 m m) ρ := by
  let e := chartAt Euc4 m
  have hms : m ∈ e.source := mem_chart_source Euc4 m
  have hmt : e m ∈ e.target := e.map_source hms
  obtain ⟨δ_c, hδc_pos, hδc_sm⟩ := swarmW10_hasControlDiameter_thickening_of_compact hr
    isCompact_singleton (η := swarmW12FineFillRadius η_fill) (fun x hx y hy => by
      rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, dist_self]
      exact (swarmW12FineFillRadius η_fill).pos _)
  have hUo : IsOpen (e.target ∩ e.symm ⁻¹' (Obsᶜ ∩ Metric.ball m δ_c)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (hObs.isOpen_compl.inter Metric.isOpen_ball)
  have hmU : e m ∈ e.target ∩ e.symm ⁻¹' (Obsᶜ ∩ Metric.ball m δ_c) :=
    ⟨hmt, by change e.symm (e m) ∈ Obsᶜ ∩ Metric.ball m δ_c; rw [e.left_inv hms]; exact ⟨hm, Metric.mem_ball_self hδc_pos⟩⟩
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hUo (e m) hmU
  have hVo : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e m) ρ) :=
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  obtain ⟨δ_m, hδm, hδm_sub⟩ := Metric.isOpen_iff.mp hVo m ⟨hms, Metric.mem_ball_self hρ⟩
  refine ⟨ρ, δ_m, hρ, hδm, fun z hz => (hρ_sub hz).1,
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hρ_sub hz).2.1),
    hδc_sm.mono (by rintro _ ⟨z, hz, rfl⟩; rw [Metric.thickening_singleton]; exact (hρ_sub hz).2.2),
    fun q hq => hδm_sub hq⟩

omit [SecondCountableTopology M] in
/-- **Two-Sphere Filling Upgrade (`swarmV5FinalM3_upgrade_sym_sym_fill`)** for arbitrary curves
`γ₁, γ₂` avoiding `symHitPole` and core filling disc `D₀` at `swarmW12FineFillRadius η_fill`. -/
theorem swarmV5FinalM3_upgrade_sym_sym_fill
    (η_fill : ControlRadius) (hr : Continuous r) {Obs : Set M} (hObs : IsClosed Obs)
    (G₁ G₂ : CInfFramedSphere M K)
    (hG₁_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range G₁.framing))
    (hG₂_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range G₂.framing))
    (hG₁_av : Disjoint (Set.range G₁.framing) Obs)
    (hG₂_av : Disjoint (Set.range G₂.framing) Obs)
    (p₁ p₂ q₁ q₂ : SphereS2) (h₁ : G₁.core p₁ = G₂.core q₁) (h₂ : G₁.core p₂ = G₂.core q₂)
    (γ₁ γ₂ : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hγ₁0 : γ₁ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p₁)
    (hγ₁1 : γ₁ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p₂)
    (hγ₂0 : γ₂ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = q₁)
    (hγ₂1 : γ₂ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = q₂)
    (hγ₁_ne : ∀ t, γ₁ t ≠ symHitPole) (hγ₂_ne : ∀ t, γ₂ t ≠ symHitPole)
    (D₀ : C(ClosedD2, M))
    (hD₀_bdy : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) =
      if 0 ≤ z.1 1 then G₁.core (γ₁ (swarmV5FinalBdyParam z))
      else G₂.core (γ₂ (swarmV5FinalBdyParam z)))
    (hD₀_av : Disjoint (Set.range D₀) Obs)
    (hD₀_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D₀)) :
    ∃ (δ_pt δ_v : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧
      ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
        (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
        (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
        ‖v₁.1‖ < δ_v → ‖v₂.1‖ < δ_v →
        dist u_g1 symHitPole < δ_pt → dist u_g2 symHitPole < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₁)) p₁ < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₂)) p₂ < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₁)) q₁ < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₂)) q₂ < δ_pt →
        (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          G₁.parallelPushoff v₁ (swarmW12SphereFlipHomeo u_g1 flip₁
            (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
        (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
          G₂.parallelPushoff v₂ (swarmW12SphereFlipHomeo u_g2 flip₂
            (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) Obs ∧ HasControlDiameter r η_fill (Set.range D₁) := by
  obtain ⟨ρ₁, δm1, hρ₁, hδm1, htgt₁, hav₁, hsm₁, hsrc₁⟩ :=
    swarmV5FinalM3_small_chart_ball_fine η_fill hr hObs
      (Set.disjoint_left.mp hG₁_av (G₁.range_core_subset ⟨p₁, rfl⟩))
  obtain ⟨ρ₂, δm2, hρ₂, hδm2, htgt₂, hav₂, hsm₂, hsrc₂⟩ :=
    swarmV5FinalM3_small_chart_ball_fine η_fill hr hObs
      (Set.disjoint_left.mp hG₁_av (G₁.range_core_subset ⟨p₂, rfl⟩))
  obtain ⟨δp1, δv1, hδp1, hδv1, hK1⟩ :=
    swarmV5FinalM3_puncturedSphere_homotopy_to_stereo G₁ p₁ p₂ γ₁ hγ₁0 hγ₁1 hγ₁_ne hδm1 hδm2
  obtain ⟨δp2, δv2, hδp2, hδv2, hK2⟩ :=
    swarmV5FinalM3_puncturedSphere_homotopy_to_stereo G₂ q₁ q₂ γ₂ hγ₂0 hγ₂1 hγ₂_ne hδm1 hδm2
  refine ⟨min δp1 δp2, min δv1 δv2, lt_min hδp1 hδp2, lt_min hδv1 hδv2,
    fun v₁ v₂ u_g1 u_g2 flip₁ flip₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
        hv1 hv2 hu1 hu2 hp1 hp2 hq1 hq2 hf_eq hg_eq => ?_⟩
  obtain ⟨K_up, hKu0, hKu1, hKu_l, hKu_r, hKu_rng⟩ :=
    hK1 v₁ u_g1 flip₁ w₁ w₂ (hv1.trans_le (min_le_left _ _)) (hu1.trans_le (min_le_left _ _))
      (hp1.trans_le (min_le_left _ _)) (hp2.trans_le (min_le_left _ _))
  obtain ⟨K_dn, hKd0, hKd1, hKd_l, hKd_r, hKd_rng⟩ :=
    hK2 v₂ u_g2 flip₂ z₁ z₂ (hv2.trans_le (min_le_right _ _)) (hu2.trans_le (min_le_right _ _))
      (hq1.trans_le (min_le_right _ _)) (hq2.trans_le (min_le_right _ _))
  let c₁ : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun s => K_up (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩),
     K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let c₂ : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun s => K_up (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩),
     K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hKu00 : K_up (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = G₁.core p₁ := by
    rw [hKu0, hγ₁0]
  have hKd00 : K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = G₁.core p₁ := by
    rw [hKd0, hγ₂0, ← h₁]
  have hKu01 : K_up (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = G₁.core p₂ := by
    rw [hKu0, hγ₁1]
  have hKd01 : K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = G₁.core p₂ := by
    rw [hKd0, hγ₂1, ← h₂]
  have hKu10 : K_up (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x₁ := by
    rw [hKu1, ← hf_eq ⟨0, left_mem_Icc.mpr zero_le_one⟩]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKd10 : K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x₁ := by
    rw [hKd1, ← hg_eq ⟨0, left_mem_Icc.mpr zero_le_one⟩, hf₁]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKu11 : K_up (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f x₂ := by
    rw [hKu1, ← hf_eq ⟨1, right_mem_Icc.mpr zero_le_one⟩]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKd11 : K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f x₂ := by
    rw [hKd1, ← hg_eq ⟨1, right_mem_Icc.mpr zero_le_one⟩, hf₂]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  obtain ⟨H_up, hHu0, hHu1, hHu_l, hHu_r, hHu_rng⟩ := swarmW09C_exists_sideHomotopy_movingEndpoints
    K_up c₁ c₂ rfl rfl rfl rfl (chartAt Euc4 (G₁.core p₁)) (chartAt Euc4 (G₁.core p₂))
    _ _ htgt₁ htgt₂ (fun s => hsrc₁ _ (hKu_l s)) (fun s => hsrc₁ _ (hKu_l s))
    (fun s => hsrc₂ _ (hKu_r s)) (fun s => hsrc₂ _ (hKu_r s))
  obtain ⟨H_dn, hHd0, hHd1, hHd_l, hHd_r, hHd_rng⟩ := swarmW09C_exists_sideHomotopy_movingEndpoints
    K_dn c₁ c₂ (hKu00.trans hKd00.symm) (hKu10.trans hKd10.symm)
    (hKu01.trans hKd01.symm) (hKu11.trans hKd11.symm)
    (chartAt Euc4 (G₁.core p₁)) (chartAt Euc4 (G₁.core p₂))
    _ _ htgt₁ htgt₂
    (fun s => hsrc₁ _ (by rw [h₁]; exact hKd_l s)) (fun s => hsrc₁ _ (hKu_l s))
    (fun s => hsrc₂ _ (by rw [h₂]; exact hKd_r s)) (fun s => hsrc₂ _ (hKu_r s))
  let A_hom := swarmW09C_loopHomotopy_of_upper_lower H_up H_dn
    (fun s => (hHu_l s).trans (hHd_l s).symm) (fun s => (hHu_r s).trans (hHd_r s).symm)
  have hSeam : ∀ z : BoundaryS1, A_hom (⟨0, left_mem_Icc.mpr zero_le_one⟩, z) = D₀ (boundaryS1ToD2 z) := by
    intro z; rw [hD₀_bdy z]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) = _
    split_ifs
    · rw [hHu0, hKu0]; rfl
    · rw [hHd0, hKd0]; rfl
  obtain ⟨D₁, hD₁_bdy, hD₁_rng⟩ := swarmW10_paste_freeHomotopy_on_disc D₀ A_hom hSeam
  refine ⟨D₁, ?_, ?_, ?_⟩
  · intro z; rw [hD₁_bdy z]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) = _
    unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
    split_ifs
    · rw [hHu1, hKu1, ← hf_eq]
    · rw [hHd1, hKd1, ← hg_eq]
  · refine (hD₀_av.union_left ?_).mono_left hD₁_rng
    rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) ∉ Obs
    split_ifs
    · rcases hHu_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Set.disjoint_left.mp hG₁_av (hKu_rng h)
      · exact Set.disjoint_left.mp hav₁ h
      · exact Set.disjoint_left.mp hav₂ h
    · rcases hHd_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Set.disjoint_left.mp hG₂_av (hKd_rng h)
      · exact Set.disjoint_left.mp hav₁ h
      · exact Set.disjoint_left.mp hav₂ h
  · let petals : Fin 4 → Set M := ![
      Set.range G₁.framing, Set.range G₂.framing,
      (chartAt Euc4 (G₁.core p₁)).symm '' Metric.ball (chartAt Euc4 (G₁.core p₁) (G₁.core p₁)) ρ₁,
      (chartAt Euc4 (G₁.core p₂)).symm '' Metric.ball (chartAt Euc4 (G₁.core p₂) (G₁.core p₂)) ρ₂]
    let zP : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    let zM : BoundaryS1 := ⟨WithLp.toLp 2 ![-1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    have hm1_D : G₁.core p₁ ∈ Set.range D₀ := ⟨boundaryS1ToD2 zP, by
      rw [hD₀_bdy zP]; change (if (0 : ℝ) ≤ (0 : ℝ) then _ else _) = _
      have : swarmV5FinalBdyParam zP = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by simp [swarmV5FinalBdyParam, zP])
      simp only [le_refl, ↓reduceIte]; rw [this, hγ₁0]⟩
    have hm2_D : G₁.core p₂ ∈ Set.range D₀ := ⟨boundaryS1ToD2 zM, by
      rw [hD₀_bdy zM]; change (if (0 : ℝ) ≤ (0 : ℝ) then _ else _) = _
      have : swarmV5FinalBdyParam zM = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by simp [swarmV5FinalBdyParam, zM])
      simp only [le_refl, ↓reduceIte]; rw [this, hγ₁1]⟩
    have hstar : HasControlDiameter r η_fill (Set.range D₀ ∪ ⋃ j : Fin 4, petals j) :=
      hasControlDiameter_star_union hD₀_sm (fun j => by fin_cases j <;> assumption) (fun j => by
        fin_cases j
        · exact ⟨G₁.core p₁, hm1_D, G₁.range_core_subset ⟨p₁, rfl⟩⟩
        · exact ⟨G₁.core p₁, hm1_D, G₂.range_core_subset ⟨q₁, h₁.symm⟩⟩
        · exact ⟨G₁.core p₁, hm1_D, _, Metric.mem_ball_self hρ₁,
            (chartAt Euc4 (G₁.core p₁)).left_inv (mem_chart_source _ _)⟩
        · exact ⟨G₁.core p₂, hm2_D, _, Metric.mem_ball_self hρ₂,
            (chartAt Euc4 (G₁.core p₂)).left_inv (mem_chart_source _ _)⟩)
    refine hstar.mono (hD₁_rng.trans (Set.union_subset_union_right _ ?_))
    rintro _ ⟨⟨s, z⟩, rfl⟩
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) ∈ _
    split_ifs
    · rcases hHu_rng ⟨_, rfl⟩ with (h | h) | h
      · exact mem_iUnion.mpr ⟨0, hKu_rng h⟩
      · exact mem_iUnion.mpr ⟨2, h⟩
      · exact mem_iUnion.mpr ⟨3, h⟩
    · rcases hHd_rng ⟨_, rfl⟩ with (h | h) | h
      · exact mem_iUnion.mpr ⟨1, hKd_rng h⟩
      · exact mem_iUnion.mpr ⟨2, h⟩
      · exact mem_iUnion.mpr ⟨3, h⟩

omit [SecondCountableTopology M] in
/-- **Sphere–Disc Filling Upgrade (`swarmV5FinalM3_upgrade_sym_disc_fill`)** supporting both
arbitrary punctured-sphere curves `γS` avoiding `symHitPole` AND convex-ball segment-dodging
maps `ψ : ClosedD2 → ClosedD2` whose non-fixed locus lies inside an `Obs`-avoiding set `W_dodge`! -/
theorem swarmV5FinalM3_upgrade_sym_disc_fill
    (η_fill : ControlRadius) (hr : Continuous r) {Obs : Set M} (hObs : IsClosed Obs)
    (G : CInfFramedSphere M K) {b_U : FramedDiskBoundary M K} (U : CInfFramedDisc b_U)
    (hG_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range G.framing))
    (hU_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range U.framing))
    (hG_av : Disjoint (Set.range G.framing) Obs)
    (W_dodge : Set ClosedD2) (hWd_av : Disjoint (U.core '' W_dodge) Obs)
    (p₁ p₂ : SphereS2) (y₁ y₂ : ClosedD2) (h₁ : G.core p₁ = U.core y₁) (h₂ : G.core p₂ = U.core y₂)
    (γS : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hγ0 : γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p₁)
    (hγ1 : γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p₂)
    (hγ_ne : ∀ t, γS t ≠ symHitPole)
    (D₀ : C(ClosedD2, M))
    (hD₀_bdy : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) =
      if 0 ≤ z.1 1 then G.core (γS (swarmV5FinalBdyParam z))
      else U.core (closedD2SegPath y₁ y₂ (swarmV5FinalBdyParam z)))
    (hD₀_av : Disjoint (Set.range D₀) Obs)
    (hD₀_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D₀)) :
    ∃ (δ_pt δ_v : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧
      ∀ (v : ClosedD2) (u_g : SphereS2) (flip_b : Bool)
        (f g : C(ClosedD2, M)) (x₁ x₂ y₁' y₂' : ClosedD2) (w₁ w₂ : Euc 2)
        (ψ : C(ClosedD2, ClosedD2))
        (hf₁ : f x₁ = g y₁') (hf₂ : f x₂ = g y₂'),
        ‖v.1‖ < δ_v → dist u_g symHitPole < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) p₁ < δ_pt →
        dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) p₂ < δ_pt →
        dist y₁' y₁ < δ_pt → dist y₂' y₂ < δ_pt →
        ψ y₁' = y₁' → ψ y₂' = y₂' →
        (∀ z : ClosedD2, ψ z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψ z) s ∈ W_dodge) →
        (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
        (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2) =
          U.core (ψ (closedD2SegPath y₁' y₂' t))) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁' y₂' hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) Obs ∧ HasControlDiameter r η_fill (Set.range D₁) := by
  obtain ⟨ρ₁, δm1, hρ₁, hδm1, htgt₁, hav₁, hsm₁, hsrc₁⟩ :=
    swarmV5FinalM3_small_chart_ball_fine η_fill hr hObs
      (Set.disjoint_left.mp hG_av (G.range_core_subset ⟨p₁, rfl⟩))
  obtain ⟨ρ₂, δm2, hρ₂, hδm2, htgt₂, hav₂, hsm₂, hsrc₂⟩ :=
    swarmV5FinalM3_small_chart_ball_fine η_fill hr hObs
      (Set.disjoint_left.mp hG_av (G.range_core_subset ⟨p₂, rfl⟩))
  obtain ⟨δp_s, δv_s, hδps, hδvs, hKs⟩ :=
    swarmV5FinalM3_puncturedSphere_homotopy_to_stereo G p₁ p₂ γS hγ0 hγ1 hγ_ne hδm1 hδm2
  -- Continuity of `U.core` near `y₁`, `y₂`, and on the compact segment `seg(y₁, y₂)` avoiding `Obs`
  have hseg_av : ∀ t : Set.Icc (0 : ℝ) 1, U.core (closedD2SegPath y₁ y₂ t) ∉ Obs := fun t => by
    let x0 : ℝ := 1 - 2 * t.1
    have hx0_le : x0 ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    let y0 : ℝ := -Real.sqrt (1 - x0 ^ 2)
    let z : BoundaryS1 := ⟨WithLp.toLp 2 ![x0, y0], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![x0, y0] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [y0, Real.norm_eq_abs, Real.sq_sqrt (sub_nonneg.mpr hx0_le)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x0, y0] : Euc 2)]⟩
    have hz_b : swarmV5FinalBdyParam z = t := Subtype.ext (by simp [swarmV5FinalBdyParam, z, x0])
    have hmemD : U.core (closedD2SegPath y₁ y₂ t) ∈ Set.range D₀ := by
      refine ⟨boundaryS1ToD2 z, ?_⟩; rw [hD₀_bdy z, hz_b]
      by_cases h0 : (0 : ℝ) ≤ z.1 1
      · have hsq0 : Real.sqrt (1 - x0 ^ 2) = 0 := by
          have : y0 ≥ 0 := h0; linarith [Real.sqrt_nonneg (1 - x0 ^ 2)]
        have hx1 : x0 = 1 ∨ x0 = -1 := by
          have := (Real.sqrt_eq_zero (sub_nonneg.mpr hx0_le)).mp hsq0
          exact sq_eq_one_iff.mp (by linarith)
        simp only [h0, ↓reduceIte]
        rcases hx1 with h | h
        · have ht0 : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by linarith)
          rw [ht0, hγ0, h₁, closedD2SegPath_zero]
        · have ht1 : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by linarith)
          rw [ht1, hγ1, h₂, closedD2SegPath_one]
      · simp only [h0, ↓reduceIte]
    exact Set.disjoint_left.mp hD₀_av hmemD
  have hseg_open : IsOpen (U.core ⁻¹' Obsᶜ) := hObs.isOpen_compl.preimage U.core.continuous
  obtain ⟨δ_seg, hδseg_pos, hδseg_sub⟩ :=
    (isCompact_range (closedD2SegPath y₁ y₂).continuous).exists_thickening_subset_open hseg_open
      (by rintro _ ⟨t, rfl⟩; exact hseg_av t)
  obtain ⟨δ_y1, hδy1_pos, hδy1_sub⟩ :=
    Metric.continuousAt_iff.mp (U.core.continuous.continuousAt (x := y₁)) δm1 hδm1
  obtain ⟨δ_y2, hδy2_pos, hδy2_sub⟩ :=
    Metric.continuousAt_iff.mp (U.core.continuous.continuousAt (x := y₂)) δm2 hδm2
  refine ⟨min (min δp_s δ_seg) (min δ_y1 δ_y2), δv_s,
    lt_min (lt_min hδps hδseg_pos) (lt_min hδy1_pos hδy2_pos), hδvs,
    fun v u_g flip_b f g x₁ x₂ y₁' y₂' w₁ w₂ ψ hf₁ hf₂
        hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 hψ_case hf_eq hg_eq => ?_⟩
  obtain ⟨K_up, hKu0, hKu1, hKu_l, hKu_r, hKu_rng⟩ :=
    hKs v u_g flip_b w₁ w₂ hv
      (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hp1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hp2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hy1_seg : dist y₁' y₁ < δ_seg := hy1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy2_seg : dist y₂' y₂ < δ_seg := hy2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy1_m : dist y₁' y₁ < δ_y1 := hy1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy2_m : dist y₂' y₂ < δ_y2 := hy2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- Build piecewise 2-stage homotopy `K_dn` in `ClosedD2`: first `seg(y₁,y₂) → seg(y₁',y₂')`, then `id → ψ`
  let s1 : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun s => swarmClampIcc (2 * s.1)
  let s2 : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun s => swarmClampIcc (2 * s.1 - 1)
  have hs1_c : Continuous s1 := continuous_swarmClampIcc.comp (continuous_const.mul continuous_subtype_val)
  have hs2_c : Continuous s2 := continuous_swarmClampIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  let path1 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ClosedD2 := fun p =>
    closedD2SegPath (closedD2SegPath y₁ y₂ p.2) (closedD2SegPath y₁' y₂' p.2) (s1 p.1)
  let path2 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ClosedD2 := fun p =>
    closedD2SegPath (closedD2SegPath y₁' y₂' p.2) (ψ (closedD2SegPath y₁' y₂' p.2)) (s2 p.1)
  have hp1_c : Continuous path1 :=
    (((continuous_const.sub (continuous_subtype_val.comp (hs1_c.comp continuous_fst))).smul
        (continuous_subtype_val.comp ((closedD2SegPath y₁ y₂).continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp (hs1_c.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((closedD2SegPath y₁' y₂').continuous.comp continuous_snd)))).subtype_mk _
  have hp2_c : Continuous path2 :=
    (((continuous_const.sub (continuous_subtype_val.comp (hs2_c.comp continuous_fst))).smul
        (continuous_subtype_val.comp ((closedD2SegPath y₁' y₂').continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp (hs2_c.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((ψ.continuous.comp (closedD2SegPath y₁' y₂').continuous).comp continuous_snd)))).subtype_mk _
  let K_d2 : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ClosedD2) :=
    ⟨fun p => if p.1.1 ≤ 1 / 2 then path1 p else path2 p,
     Continuous.if_le hp1_c hp2_c (continuous_subtype_val.comp continuous_fst) continuous_const
       fun p hp => by
         have hs1_1 : s1 p.1 = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
           change max 0 (min 1 (2 * p.1.1)) = 1; rw [hp]; norm_num)
         have hs2_0 : s2 p.1 = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
           change max 0 (min 1 (2 * p.1.1 - 1)) = 0; rw [hp]; norm_num)
         simp only [path1, path2, hs1_1, hs2_0, closedD2SegPath_one, closedD2SegPath_zero]⟩
  let K_dn : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) := U.core.comp K_d2
  have hseg_close : ∀ (s t : Set.Icc (0 : ℝ) 1),
      dist (closedD2SegPath (closedD2SegPath y₁ y₂ t) (closedD2SegPath y₁' y₂' t) s)
        (closedD2SegPath y₁ y₂ t) < δ_seg := fun s t => by
    change ‖((1 - s.1) • ((1 - t.1) • y₁.1 + t.1 • y₂.1) + s.1 • ((1 - t.1) • y₁'.1 + t.1 • y₂'.1)) -
        ((1 - t.1) • y₁.1 + t.1 • y₂.1)‖ < δ_seg
    have heq : ((1 - s.1) • ((1 - t.1) • y₁.1 + t.1 • y₂.1) + s.1 • ((1 - t.1) • y₁'.1 + t.1 • y₂'.1)) -
        ((1 - t.1) • y₁.1 + t.1 • y₂.1) =
        s.1 • ((1 - t.1) • (y₁'.1 - y₁.1) + t.1 • (y₂'.1 - y₂.1)) := by module
    rw [heq, norm_smul, Real.norm_of_nonneg s.2.1]
    have htri := norm_add_le ((1 - t.1) • (y₁'.1 - y₁.1)) (t.1 • (y₂'.1 - y₂.1))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at htri
    have hlt1 : ‖y₁'.1 - y₁.1‖ < δ_seg := by simpa [Subtype.dist_eq, dist_eq_norm] using hy1_seg
    have hlt2 : ‖y₂'.1 - y₂.1‖ < δ_seg := by simpa [Subtype.dist_eq, dist_eq_norm] using hy2_seg
    have hcomb : (1 - t.1) * ‖y₁'.1 - y₁.1‖ + t.1 * ‖y₂'.1 - y₂.1‖ < δ_seg := by
      by_cases ht0 : t.1 = 0
      · rw [ht0]; linarith
      · have : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        nlinarith [sub_nonneg.mpr t.2.2]
    nlinarith [s.2.1, s.2.2, norm_nonneg ((1 - t.1) • (y₁'.1 - y₁.1) + t.1 • (y₂'.1 - y₂.1))]
  have hKd_av : Disjoint (Set.range K_dn) Obs := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨s, t⟩, rfl⟩
    change U.core (if s.1 ≤ 1 / 2 then path1 (s, t) else path2 (s, t)) ∉ Obs
    split_ifs
    · exact hδseg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨t, rfl⟩, hseg_close (s1 s) t⟩)
    · rcases hψ_case (closedD2SegPath y₁' y₂' t) with hfix | hwd
      · have hpeq : path2 (s, t) = closedD2SegPath y₁' y₂' t := by
          dsimp only [path2]; rw [hfix]; apply Subtype.ext
          change (1 - (s2 s).1) • _ + (s2 s).1 • _ = _; rw [← add_smul, sub_add_cancel, one_smul]
        rw [hpeq]
        have h1 := hseg_close ⟨1, right_mem_Icc.mpr zero_le_one⟩ t
        rw [closedD2SegPath_one] at h1
        exact hδseg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨t, rfl⟩, h1⟩)
      · exact Set.disjoint_left.mp hWd_av ⟨path2 (s, t), hwd (s2 s), rfl⟩
  have hKd0 : ∀ t, K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = U.core (closedD2SegPath y₁ y₂ t) := fun t => by
    change U.core (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
    have hs0 : s1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
      Subtype.ext (by change max 0 (min 1 (2 * 0)) = 0; norm_num)
    simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    dsimp only [path1]; rw [hs0, closedD2SegPath_zero]
  have hKd1 : ∀ t, K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = U.core (ψ (closedD2SegPath y₁' y₂' t)) := fun t => by
    change U.core (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
    have hs1' : s2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
      Subtype.ext (by change max 0 (min 1 (2 * 1 - 1)) = 1; norm_num)
    simp only [show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    dsimp only [path2]; rw [hs1', closedD2SegPath_one]
  have hKd_l : ∀ s, dist (K_dn (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) (G.core p₁) < δm1 := fun s => by
    rw [h₁]; apply hδy1_sub
    change dist (if s.1 ≤ 1 / 2 then path1 (s, _) else path2 (s, _)) y₁ < δ_y1
    split_ifs
    · dsimp only [path1]; rw [closedD2SegPath_zero, closedD2SegPath_zero]
      change ‖(1 - (s1 s).1) • y₁.1 + (s1 s).1 • y₁'.1 - y₁.1‖ < δ_y1
      have : (1 - (s1 s).1) • y₁.1 + (s1 s).1 • y₁'.1 - y₁.1 = (s1 s).1 • (y₁'.1 - y₁.1) := by module
      rw [this, norm_smul, Real.norm_of_nonneg (s1 s).2.1]
      have hlt : ‖y₁'.1 - y₁.1‖ < δ_y1 := by simpa [Subtype.dist_eq, dist_eq_norm] using hy1_m
      nlinarith [(s1 s).2.2, norm_nonneg (y₁'.1 - y₁.1)]
    · dsimp only [path2]; rw [closedD2SegPath_zero, hψ1]
      have : closedD2SegPath y₁' y₁' (s2 s) = y₁' := Subtype.ext (by
        change (1 - (s2 s).1) • y₁'.1 + (s2 s).1 • y₁'.1 = y₁'.1; rw [← add_smul, sub_add_cancel, one_smul])
      rw [this]; exact hy1_m
  have hKd_r : ∀ s, dist (K_dn (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) (G.core p₂) < δm2 := fun s => by
    rw [h₂]; apply hδy2_sub
    change dist (if s.1 ≤ 1 / 2 then path1 (s, _) else path2 (s, _)) y₂ < δ_y2
    split_ifs
    · dsimp only [path1]; rw [closedD2SegPath_one, closedD2SegPath_one]
      change ‖(1 - (s1 s).1) • y₂.1 + (s1 s).1 • y₂'.1 - y₂.1‖ < δ_y2
      have : (1 - (s1 s).1) • y₂.1 + (s1 s).1 • y₂'.1 - y₂.1 = (s1 s).1 • (y₂'.1 - y₂.1) := by module
      rw [this, norm_smul, Real.norm_of_nonneg (s1 s).2.1]
      have hlt : ‖y₂'.1 - y₂.1‖ < δ_y2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hy2_m
      nlinarith [(s1 s).2.2, norm_nonneg (y₂'.1 - y₂.1)]
    · dsimp only [path2]; rw [closedD2SegPath_one, hψ2]
      have : closedD2SegPath y₂' y₂' (s2 s) = y₂' := Subtype.ext (by
        change (1 - (s2 s).1) • y₂'.1 + (s2 s).1 • y₂'.1 = y₂'.1; rw [← add_smul, sub_add_cancel, one_smul])
      rw [this]; exact hy2_m
  let c₁ : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun s => K_up (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩),
     K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let c₂ : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun s => K_up (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩),
     K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hKu00 : K_up (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = G.core p₁ := by
    rw [hKu0, hγ0]
  have hKd00 : K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = G.core p₁ := by
    rw [hKd0, closedD2SegPath_zero, ← h₁]
  have hKu01 : K_up (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = G.core p₂ := by
    rw [hKu0, hγ1]
  have hKd01 : K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = G.core p₂ := by
    rw [hKd0, closedD2SegPath_one, ← h₂]
  have hKu10 : K_up (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x₁ := by
    rw [hKu1, ← hf_eq ⟨0, left_mem_Icc.mpr zero_le_one⟩]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKd10 : K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x₁ := by
    rw [hKd1, ← hg_eq ⟨0, left_mem_Icc.mpr zero_le_one⟩, hf₁]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKu11 : K_up (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f x₂ := by
    rw [hKu1, ← hf_eq ⟨1, right_mem_Icc.mpr zero_le_one⟩]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKd11 : K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f x₂ := by
    rw [hKd1, ← hg_eq ⟨1, right_mem_Icc.mpr zero_le_one⟩, hf₂]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  obtain ⟨H_up, hHu0, hHu1, hHu_l, hHu_r, hHu_rng⟩ := swarmW09C_exists_sideHomotopy_movingEndpoints
    K_up c₁ c₂ rfl rfl rfl rfl (chartAt Euc4 (G.core p₁)) (chartAt Euc4 (G.core p₂))
    _ _ htgt₁ htgt₂ (fun s => hsrc₁ _ (hKu_l s)) (fun s => hsrc₁ _ (hKu_l s))
    (fun s => hsrc₂ _ (hKu_r s)) (fun s => hsrc₂ _ (hKu_r s))
  obtain ⟨H_dn, hHd0, hHd1, hHd_l, hHd_r, hHd_rng⟩ := swarmW09C_exists_sideHomotopy_movingEndpoints
    K_dn c₁ c₂ (hKu00.trans hKd00.symm) (hKu10.trans hKd10.symm)
    (hKu01.trans hKd01.symm) (hKu11.trans hKd11.symm)
    (chartAt Euc4 (G.core p₁)) (chartAt Euc4 (G.core p₂))
    _ _ htgt₁ htgt₂ (fun s => hsrc₁ _ (hKd_l s)) (fun s => hsrc₁ _ (hKu_l s))
    (fun s => hsrc₂ _ (hKd_r s)) (fun s => hsrc₂ _ (hKu_r s))
  let A_hom := swarmW09C_loopHomotopy_of_upper_lower H_up H_dn
    (fun s => (hHu_l s).trans (hHd_l s).symm) (fun s => (hHu_r s).trans (hHd_r s).symm)
  have hSeam : ∀ z : BoundaryS1, A_hom (⟨0, left_mem_Icc.mpr zero_le_one⟩, z) = D₀ (boundaryS1ToD2 z) := by
    intro z; rw [hD₀_bdy z]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) = _
    split_ifs
    · rw [hHu0, hKu0]; rfl
    · rw [hHd0, hKd0]; rfl
  obtain ⟨D₁, hD₁_bdy, hD₁_rng⟩ := swarmW10_paste_freeHomotopy_on_disc D₀ A_hom hSeam
  refine ⟨D₁, ?_, ?_, ?_⟩
  · intro z; rw [hD₁_bdy z]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) = _
    unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
    split_ifs
    · rw [hHu1, hKu1, ← hf_eq]
    · rw [hHd1, hKd1, ← hg_eq]
  · refine (hD₀_av.union_left ?_).mono_left hD₁_rng
    rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) ∉ Obs
    split_ifs
    · rcases hHu_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Set.disjoint_left.mp hG_av (hKu_rng h)
      · exact Set.disjoint_left.mp hav₁ h
      · exact Set.disjoint_left.mp hav₂ h
    · rcases hHd_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Set.disjoint_left.mp hKd_av h
      · exact Set.disjoint_left.mp hav₁ h
      · exact Set.disjoint_left.mp hav₂ h
  · let petals : Fin 4 → Set M := ![
      Set.range G.framing, Set.range U.framing,
      (chartAt Euc4 (G.core p₁)).symm '' Metric.ball (chartAt Euc4 (G.core p₁) (G.core p₁)) ρ₁,
      (chartAt Euc4 (G.core p₂)).symm '' Metric.ball (chartAt Euc4 (G.core p₂) (G.core p₂)) ρ₂]
    let zP : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    let zM : BoundaryS1 := ⟨WithLp.toLp 2 ![-1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    have hm1_D : G.core p₁ ∈ Set.range D₀ := ⟨boundaryS1ToD2 zP, by
      rw [hD₀_bdy zP]; change (if (0 : ℝ) ≤ (0 : ℝ) then _ else _) = _
      have : swarmV5FinalBdyParam zP = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by simp [swarmV5FinalBdyParam, zP])
      simp only [le_refl, ↓reduceIte]; rw [this, hγ0]⟩
    have hm2_D : G.core p₂ ∈ Set.range D₀ := ⟨boundaryS1ToD2 zM, by
      rw [hD₀_bdy zM]; change (if (0 : ℝ) ≤ (0 : ℝ) then _ else _) = _
      have : swarmV5FinalBdyParam zM = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by simp [swarmV5FinalBdyParam, zM])
      simp only [le_refl, ↓reduceIte]; rw [this, hγ1]⟩
    have hstar : HasControlDiameter r η_fill (Set.range D₀ ∪ ⋃ j : Fin 4, petals j) :=
      hasControlDiameter_star_union hD₀_sm (fun j => by fin_cases j <;> assumption) (fun j => by
        fin_cases j
        · exact ⟨G.core p₁, hm1_D, G.range_core_subset ⟨p₁, rfl⟩⟩
        · exact ⟨G.core p₁, hm1_D, U.range_core_subset ⟨y₁, h₁.symm⟩⟩
        · exact ⟨G.core p₁, hm1_D, _, Metric.mem_ball_self hρ₁,
            (chartAt Euc4 (G.core p₁)).left_inv (mem_chart_source _ _)⟩
        · exact ⟨G.core p₂, hm2_D, _, Metric.mem_ball_self hρ₂,
            (chartAt Euc4 (G.core p₂)).left_inv (mem_chart_source _ _)⟩)
    refine hstar.mono (hD₁_rng.trans (Set.union_subset_union_right _ ?_))
    rintro _ ⟨⟨s, z⟩, rfl⟩
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) ∈ _
    split_ifs
    · rcases hHu_rng ⟨_, rfl⟩ with (h | h) | h
      · exact mem_iUnion.mpr ⟨0, hKu_rng h⟩
      · exact mem_iUnion.mpr ⟨2, h⟩
      · exact mem_iUnion.mpr ⟨3, h⟩
    · rcases hHd_rng ⟨_, rfl⟩ with (h | h) | h
      · rcases h with ⟨q, hq⟩; rw [← hq]; exact mem_iUnion.mpr ⟨1, U.range_core_subset ⟨K_d2 q, rfl⟩⟩
      · exact mem_iUnion.mpr ⟨2, h⟩
      · exact mem_iUnion.mpr ⟨3, h⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Vertical reflection of a `whitneySegLoop f g` filling disc into a `whitneySegLoop g f` filling
disc, preserving `Set.range` verbatim! -/
lemma swarmV5FinalM3_swap_whitneySegLoop_disc
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
    {h₁ : f x₁ = g y₁} {h₂ : f x₂ = g y₂}
    (D : C(ClosedD2, M))
    (hD : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
        whitneySegLoop g f y₁ y₂ x₁ x₂ h₁.symm h₂.symm z) ∧
      Set.range D' ⊆ Set.range D := by
  let reflFun : ClosedD2 → Euc 2 := fun x => WithLp.toLp 2 ![x.1 0, -x.1 1]
  have hrefl_cont : Continuous reflFun :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).neg)
  have hrefl_norm : ∀ v : Euc 2, ‖(WithLp.toLp 2 ![v 0, -v 1] : Euc 2)‖ = ‖v‖ := fun v => by
    have hsq : ‖(WithLp.toLp 2 ![v 0, -v 1] : Euc 2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0, -v 1] : Euc 2), norm_nonneg v]
  have hrefl_mem : ∀ x : ClosedD2, reflFun x ∈ ClosedD2 := fun x => by
    rw [mem_closedBall_zero_iff, hrefl_norm]; exact norm_le_one_of_closedD2 x
  let reflD2 : C(ClosedD2, ClosedD2) :=
    ⟨fun x => ⟨reflFun x, hrefl_mem x⟩, hrefl_cont.subtype_mk hrefl_mem⟩
  refine ⟨D.comp reflD2, fun z => ?_, by rintro _ ⟨x, rfl⟩; exact ⟨reflD2 x, rfl⟩⟩
  let z' : BoundaryS1 := ⟨WithLp.toLp 2 ![z.1 0, -z.1 1], by
    rw [mem_sphere_zero_iff_norm, hrefl_norm]; exact mem_sphere_zero_iff_norm.mp z.2⟩
  have hrb : reflD2 (boundaryS1ToD2 z) = boundaryS1ToD2 z' := Subtype.ext rfl
  change D (reflD2 (boundaryS1ToD2 z)) = _
  rw [hrb, hD z']
  unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
  have hz1 : z'.1 1 = -z.1 1 := rfl
  rw [hz1]
  by_cases hpos : (0 : ℝ) < z.1 1
  · simp only [show ¬ (0 : ℝ) ≤ -z.1 1 by linarith, hpos.le, ↓reduceIte]; rfl
  · by_cases hneg : z.1 1 < 0
    · simp only [show (0 : ℝ) ≤ -z.1 1 by linarith, show ¬ (0 : ℝ) ≤ z.1 1 by linarith, ↓reduceIte]; rfl
    · have hz10 : z.1 1 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hsq : z.1 0 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq z.1
        rw [mem_sphere_zero_iff_norm.mp z.2, one_pow, Fin.sum_univ_two, hz10] at h
        simpa [Real.norm_eq_abs] using h.symm
      simp only [hz10, neg_zero, le_refl, ↓reduceIte]
      rcases sq_eq_one_iff.mp hsq with h | h
      · have hl : ∀ a b, closedD2Seg x₁ x₂ ((1 - z'.1 0) / 2) a b = x₁ := fun _ _ =>
          Subtype.ext (by simp [closedD2Seg, show (1 - z'.1 0) / 2 = 0 by change (1 - z.1 0) / 2 = 0; linarith])
        have hr : ∀ a b, closedD2Seg y₁ y₂ ((1 - z.1 0) / 2) a b = y₁ := fun _ _ =>
          Subtype.ext (by simp [closedD2Seg, show (1 - z.1 0) / 2 = 0 by linarith])
        rw [hl, hr, h₁]
      · have hl : ∀ a b, closedD2Seg x₁ x₂ ((1 - z'.1 0) / 2) a b = x₂ := fun _ _ =>
          Subtype.ext (by simp [closedD2Seg, show (1 - z'.1 0) / 2 = 1 by change (1 - z.1 0) / 2 = 1; linarith])
        have hr : ∀ a b, closedD2Seg y₁ y₂ ((1 - z.1 0) / 2) a b = y₂ := fun _ _ =>
          Subtype.ext (by simp [closedD2Seg, show (1 - z.1 0) / 2 = 1 by linarith])
        rw [hl, hr, h₂]

end PuncturedSphereFillUpgrade

end Poincare4DModern.Core
