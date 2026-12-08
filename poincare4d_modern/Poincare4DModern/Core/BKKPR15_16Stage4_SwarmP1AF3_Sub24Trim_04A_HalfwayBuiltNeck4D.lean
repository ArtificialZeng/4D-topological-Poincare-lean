import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02A_HalfwayGluedNeck4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_53_BoundedTubeRadius4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 04A: Halfway-Split Two-Shell Glued Neck
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04A_HalfwayBuiltNeck4D`)

Upgrades `Cdx24P2BoundedBuiltNeck` to `Sub24TrimHalfwayBuiltNeck` using ALREADY-COMPILED
`Sub24Prot_02A.sub24Prot_exists_glued_neck_torus_chart_4d_halfway`, guaranteeing simultaneously:
1. First half (`1/4 ≤ ‖q‖ ≤ 9/32`): `G.torusMap ρ' z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)`,
2. Second half (`9/32 ≤ ‖q‖ < 5/16`): `G.torusMap ρ' z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core
namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private s1nParPuncSet s1n_box_in_open_around_seg s1n_isClosed_torusCarriers_sub s1n_isClosed_whitneyCores_sub s1n_isCompact_parPuncSet s1n_parTorus_coreChord_inter_whitney s1n_parTorus_punctured_disj_whitney s1n_transverse_comp_diffeo
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D

section HalfwayBuiltNeck

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compactness shrinking of a 4D guide box around any subsegment `[a, b] ⊆ [0, 1]` into an open
set `O ⊆ M`. -/
private lemma sub24Trim_box_in_open_around_subseg
    {Ψ : Euc4 → M} {U_i : Set Euc4}
    {R_cap ε_cap a b : ℝ} (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap) (hab : a ≤ b)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hUi_open : IsOpen U_i) (hΨ_cont : ContinuousOn Ψ U_i)
    (hbox_sub : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (1 + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ U_i)
    {O : Set M} (hO_open : IsOpen O)
    (hseg : ∀ t ∈ Set.Icc a b, Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∈ O) :
    ∃ (R' ε' : ℝ), 0 < R' ∧ R' ≤ R_cap ∧ 0 < ε' ∧ ε' ≤ ε_cap ∧
      ∀ p : Euc4, ‖(euc4ToEuc2Prod p).1‖ ≤ R' →
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (a - ε') (b + ε') →
        |(euc4ToEuc2Prod p).2 1| ≤ ε' → Ψ p ∈ O := by
  let seg : ℝ → Euc4 := fun t => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])
  have hseg_c : Continuous seg := by
    have h2 : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const)
    exact euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk h2)
  let Kseg : Set Euc4 := seg '' Set.Icc a b
  have hKseg_cpt : IsCompact Kseg := isCompact_Icc.image hseg_c
  let W : Set Euc4 := U_i ∩ Ψ ⁻¹' O
  have hW_open : IsOpen W := hΨ_cont.isOpen_inter_preimage hUi_open hO_open
  have hKseg_W : Kseg ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hbox_sub ⟨?_, ?_, ?_⟩, hseg t ht⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · simp; linarith
    · simp; constructor <;> linarith [ht.1, ht.2]
    · simp; linarith
  obtain ⟨δ, hδ0, hδ_sub⟩ := hKseg_cpt.exists_thickening_subset_open hW_open hKseg_W
  let R' : ℝ := min R_cap (δ / 4)
  let ε' : ℝ := min ε_cap (δ / 4)
  refine ⟨R', ε', lt_min hRcap (by positivity), min_le_left _ _,
    lt_min hεcap (by positivity), min_le_left _ _, fun p hR hs0 hs1 => ?_⟩
  let t0 : ℝ := max a (min b ((euc4ToEuc2Prod p).2 0))
  have ht0_mem : t0 ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hdt0 : |(euc4ToEuc2Prod p).2 0 - t0| ≤ ε' := by
    dsimp only [t0]; rw [abs_le]; constructor
    · by_cases h1 : (euc4ToEuc2Prod p).2 0 ≤ b
      · rw [min_eq_right h1]
        by_cases h2 : a ≤ (euc4ToEuc2Prod p).2 0
        · rw [max_eq_right h2]; linarith [lt_min hεcap (by positivity : (0 : ℝ) < δ / 4)]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith [hs0.1]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hab]; linarith [h1, lt_min hεcap (by positivity : (0 : ℝ) < δ / 4)]
    · by_cases h1 : (euc4ToEuc2Prod p).2 0 ≤ b
      · rw [min_eq_right h1]
        by_cases h2 : a ≤ (euc4ToEuc2Prod p).2 0
        · rw [max_eq_right h2]; linarith [lt_min hεcap (by positivity : (0 : ℝ) < δ / 4)]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith [h2, lt_min hεcap (by positivity : (0 : ℝ) < δ / 4)]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hab]; linarith [hs0.2]
  have hdist : dist p (seg t0) < δ := by
    rw [dist_eq_norm]
    have hsq : ‖p - seg t0‖ ^ 2 = ‖(euc4ToEuc2Prod p).1‖ ^ 2 +
        ((euc4ToEuc2Prod p).2 0 - t0) ^ 2 + ((euc4ToEuc2Prod p).2 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [seg, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
    have hR'δ : R' ≤ δ / 4 := min_le_right _ _
    have hε'δ : ε' ≤ δ / 4 := min_le_right _ _
    have hR'pos : 0 < R' := lt_min hRcap (by positivity)
    have hε'pos : 0 < ε' := lt_min hεcap (by positivity)
    have hR1 : ‖(euc4ToEuc2Prod p).1‖ ^ 2 ≤ R' ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hR 2
    have ha1 : ((euc4ToEuc2Prod p).2 0 - t0) ^ 2 ≤ ε' ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdt0 2
    have ha2 : ((euc4ToEuc2Prod p).2 1) ^ 2 ≤ ε' ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
    nlinarith [norm_nonneg (p - seg t0), hR1, ha1, ha2, hR'δ, hε'δ, hR'pos, hε'pos, hδ0]
  exact (hδ_sub (Metric.mem_thickening_iff.mpr ⟨seg t0, ⟨t0, ht0_mem, rfl⟩, hdist⟩)).2

/-- Halfway-split two-shell glued neck extending `Cdx24P2BoundedBuiltNeck`. -/
structure Sub24TrimHalfwayBuiltNeck
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {k l : Qv.Q.S.κ} (j : Fin (swarmS1Choice Qv k).g)
    {α ρ_par : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (Φ : Euc 2 ≃ₜ Euc 2) (V_arc : Set M)
    (otherT : List (Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
      SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
      SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ')) (δ_cap : ℝ) extends
    Cdx24P2BoundedBuiltNeck Qv hLift j hα hρ0 hρ Φ V_arc otherT δ_cap where
  hFirstHalf_not_Kin : ∀ {ρ'}, 0 < ρ' → ρ' ≤ toCdx24P2BoundedBuiltNeck.G.ρ_max →
    ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ≤ 9 / 32 →
      toCdx24P2BoundedBuiltNeck.G.torusMap ρ' z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)
  hSecondHalf_in_Kout : ∀ {ρ'}, 0 < ρ' → ρ' ≤ toCdx24P2BoundedBuiltNeck.G.ρ_max →
    ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
      9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
      toCdx24P2BoundedBuiltNeck.G.torusMap ρ' z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256)

set_option maxHeartbeats 1800000 in
/-- **Single Halfway-Split Two-Shell Glued Neck Builder (`sub24Trim_build_single_halfway_neck`)**:
Builds `Sub24TrimHalfwayBuiltNeck` from any two-shell guide strip `Φ` (`Sub24Prot_02B2`) via
`Sub24Prot_02A.sub24Prot_exists_glued_neck_torus_chart_4d_halfway`. -/
theorem sub24Trim_build_single_halfway_neck
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall)
    {k l : Qv.Q.S.κ} (j : Fin (swarmS1Choice Qv k).g) (j_p : Fin (swarmS1Choice Qv l).g)
    (δ_cap : ℝ) (hδcap : 0 < δ_cap)
    (hne_p : (⟨k, j⟩ : SwarmS1PIdx Qv) ≠ ⟨l, j_p⟩)
    (hhit_p : (Qv.Q.S.whitney k).core (swarmS1PuncPt Qv ⟨k, j⟩) =
      (Qv.Q.S.whitney l).core (swarmS1PuncPt Qv ⟨l, j_p⟩))
    {α ρ_par : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    {z_end : ClosedD2}
    (hhit_end : (Qv.Q.S.whitney l).core z_end =
      (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap (torusChordMap 0))
    (htr_end : IsManifoldTransverseAt 4
      (fun q : Euc 2 => (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap
        (torusChordMap (euc2ProdToEuc4 (q, 0))))
      (discCoreMap4D (Qv.Q.S.whitney l)) 0 z_end.1)
    {Φ : Euc 2 ≃ₜ Euc 2} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bij : ∀ s : Euc 2, Function.Bijective (fderiv ℝ Φ s))
    {ε_strip : ℝ} (hεs : 0 < ε_strip)
    (hΦ0 : Φ 0 = (swarmS1Choice Qv l).u j_p)
    (hΦ1 : Φ (WithLp.toLp 2 ![(1 : ℝ), 0]) = z_end.1)
    (hStrip_in : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (1 + ε_strip) → |s 1| ≤ ε_strip →
      Φ s ∈ OpenD2)
    (hStrip_no_other_u : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (1 + ε_strip) → |s 1| ≤ ε_strip →
      ∀ j' : Fin (swarmS1Choice Qv l).g, j' ≠ j_p → Φ s ≠ (swarmS1Choice Qv l).u j')
    (hFirst_not_Kin : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (3 / 5) → |s 1| ≤ ε_strip →
      discCoreMap4D (Qv.Q.S.whitney l) (Φ s) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512))
    (hSecond_in_Kout : ∀ s : Euc 2, s 0 ∈ Set.Icc (2 / 5) (1 + ε_strip) → |s 1| ≤ ε_strip →
      discCoreMap4D (Qv.Q.S.whitney l) (Φ s) ∈ interior (sub24NarrowClosedShellUnionC Qv (1 / 256)))
    {V_arc : Set M}
    (hγ_in_V : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) ∈ interior V_arc)
    (otherT : List (Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
      SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
      SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ'))
    (hγ_no_other_center : ∀ e ∈ otherT, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) ≠
        e.2.2.2.2.2.1.torusMap (torusChordMap 0)) :
    Nonempty (Sub24TrimHalfwayBuiltNeck Qv hLift j hα hρ0 hρ Φ V_arc otherT δ_cap) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Wl := Qv.Q.S.whitney l
  let Wk := Qv.Q.S.whitney k
  let Ck := swarmS1Choice Qv k
  let Cl := swarmS1Choice Qv l
  let Ψ : Euc4 → M := fun p => Wl.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod p).2, (euc4ToEuc2Prod p).1))
  let F_start : Euc4 → M := fun w => Wk.extMap (euc2ProdToEuc4 (Ck.u j, 0) + w)
  let T_end (s : Bool) : SwarmLiftedParallelTorus Qv l s α ρ_par hα hρ0 hρ :=
    swarmLiftParTorus Qv hLift l s hα hρ0 hρ
  have hseg_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x : ClosedD2, x.1 = Φ (WithLp.toLp 2 ![t, 0]) ∧
      Wl.extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) = Wl.core x := by
    intro t ht
    have hm := hStrip_in (WithLp.toLp 2 ![t, 0]) (by simp; constructor <;> linarith [ht.1, ht.2]) (by simp; linarith)
    exact ⟨⟨Φ (WithLp.toLp 2 ![t, 0]), Metric.ball_subset_closedBall hm⟩, rfl,
      Wl.extMap_eq (⟨_, Metric.ball_subset_closedBall hm⟩, ⟨0, mem_closedBall_self zero_le_one⟩)⟩
  have hCore_inj : Set.InjOn (fun t : ℝ => Wl.extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)))
      (Set.Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq; by_contra hne
    obtain ⟨x₁, hx₁, he₁⟩ := hseg_pt t₁ ht₁
    obtain ⟨x₂, hx₂, he₂⟩ := hseg_pt t₂ ht₂
    have hxn : x₁ ≠ x₂ := fun h => hne (by
      have := Φ.injective (hx₁.symm.trans ((congrArg Subtype.val h).trans hx₂))
      simpa using congrArg (fun u : Euc 2 => u 0) this)
    obtain ⟨j₁, hj₁⟩ := Cl.hits x₁ ⟨l, x₂, fun h => hxn (congrArg Prod.snd h), he₁.symm.trans (hEq.trans he₂)⟩
    obtain ⟨j₂, hj₂⟩ := Cl.hits x₂ ⟨l, x₁, fun h => hxn (congrArg Prod.snd h).symm, he₂.symm.trans (hEq.symm.trans he₁)⟩
    have h1eq : j₁ = j_p := by
      by_contra hjne; exact hStrip_no_other_u _ (by simp; constructor <;> linarith [ht₁.1, ht₁.2])
        (by simp; linarith) j₁ hjne (hx₁.symm.trans hj₁.symm)
    have h2eq : j₂ = j_p := by
      by_contra hjne; exact hStrip_no_other_u _ (by simp; constructor <;> linarith [ht₂.1, ht₂.2])
        (by simp; linarith) j₂ hjne (hx₂.symm.trans hj₂.symm)
    exact hxn (Subtype.ext (hj₁.symm.trans ((congrArg Cl.u (h1eq.trans h2eq.symm)).trans hj₂)))
  obtain ⟨R_i, ε_i, hRi, _, hεi, _, hUi_open, hΨ_cd, hΨ_bij, hΨ_inj⟩ :=
    swarmS1_guide_strip_chart Wl (Qv.Q.S.whitney_bij_fderiv l) Φ hΦ_cd hΦ_bij hεs hStrip_in hCore_inj
  let U_i : Set Euc4 := {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ < 2 * R_i ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Ioo (-(2 * ε_i)) (1 + 2 * ε_i) ∧ |(euc4ToEuc2Prod p).2 1| < 2 * ε_i}
  have h0_Ui : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ U_i := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_zero]; linarith
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · simp; linarith
  have h1_Ui : euc2ProdToEuc4 ((0 : Euc 2), WithLp.toLp 2 ![(1 : ℝ), 0]) ∈ U_i := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_zero]; linarith
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · simp; linarith
  have hFs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_start 0) ∘ F_start) 0) := by
    let p0 : StandardHandle := (swarmS1PuncPt Qv ⟨k, j⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have htr_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (Ck.u j, 0) + w) 0 := contDiffAt_const.add contDiffAt_id
    have htr_fd : fderiv ℝ (fun w : Euc4 => euc2ProdToEuc4 (Ck.u j, 0) + w) 0 = ContinuousLinearMap.id ℝ Euc4 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc4)).const_add (euc2ProdToEuc4 (Ck.u j, 0))).fderiv
    have hF0 : F_start 0 = Wk.extMap (handleToEuc4 p0) := by dsimp only [F_start]; rw [add_zero]; rfl
    have hW_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (Wk.extMap (handleToEuc4 p0)) ∘ Wk.extMap) (handleToEuc4 p0) :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Wk.extMap (handleToEuc4 p0))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ Wk.contMDiff_extMap.contMDiffAt)
    have h0tr : (fun w : Euc4 => euc2ProdToEuc4 (Ck.u j, 0) + w) 0 = handleToEuc4 p0 := by dsimp only; rw [add_zero]; rfl
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_start 0) ∘ Wk.extMap) ∘
      fun w => euc2ProdToEuc4 (Ck.u j, 0) + w) 0)
    have hp0_eq : euc2ProdToEuc4 (Ck.u j, 0) = handleToEuc4 p0 := rfl
    rw [hF0, fderiv_comp (0 : Euc4) (h0tr.symm ▸ hW_cd.differentiableAt (by simp))
      (htr_cd.differentiableAt (by simp)), add_zero, htr_fd, hp0_eq, ContinuousLinearMap.comp_id]
    exact Qv.Q.S.whitney_bij_fderiv k p0
  have hFs_eq0 : F_start 0 = Ψ (euc2ProdToEuc4 (0, 0)) := by
    dsimp only [F_start, Ψ]; rw [add_zero, euc4ToEuc2Prod_euc2ProdToEuc4, hΦ0]
    exact (Wk.extMap_eq (swarmS1PuncPt Qv ⟨k, j⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
      (hhit_p.trans (Wl.extMap_eq (swarmS1PuncPt Qv ⟨l, j_p⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
  have hFs_tr : IsManifoldTransverseAt 4
      (fun u : Euc 2 => F_start (euc2ProdToEuc4 (u, 0)))
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) 0 0 := by
    have hf_eq : (fun u : Euc 2 => F_start (euc2ProdToEuc4 (u, 0))) = discCoreMap4D Wk ∘ (fun u => Ck.u j + u) := by
      funext u; dsimp only [F_start, discCoreMap4D, Function.comp_apply]; congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    have hg_eq : (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) = discCoreMap4D Wl ∘ Φ := by
      funext s; dsimp only [Ψ, discCoreMap4D, Function.comp_apply]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf_eq, hg_eq]
    have hne_pt : (k, swarmS1PuncPt Qv ⟨k, j⟩) ≠ (l, swarmS1PuncPt Qv ⟨l, j_p⟩) := by
      intro h; have hk : k = l := congrArg Prod.fst h; subst hk
      have hju : (swarmS1Choice Qv k).u j = (swarmS1Choice Qv k).u j_p :=
        congrArg Subtype.val (congrArg Prod.snd h)
      exact hne_p (by rw [swarmS1_u_injective Qv k hju])
    have hw_cd : ∀ {b0 : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (W : CInfFramedDisc b0) (x : Euc 2),
        ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) x := fun W x =>
      (W.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
    refine s1n_transverse_comp_diffeo (by rw [add_zero, hΦ0]; exact Qv.crossGeneric_v4.1 k l _ _ hne_pt)
      (hw_cd Wk _) (hw_cd Wl _) (contDiffAt_const.add contDiffAt_id) hΦ_cd.contDiffAt ?_ (hΦ_bij 0).2
    have hfd_add : fderiv ℝ (fun u : Euc 2 => Ck.u j + u) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add (Ck.u j)).fderiv
    rw [hfd_add]; exact Function.surjective_id
  obtain ⟨r_Hs, H_start, hrHs_pos, _, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_axis, hHs_lift0⟩ :=
    exists_local_pullback_germ_transverse hUi_open h0_Ui hΨ_cd (hΨ_bij _ h0_Ui) isOpen_univ (Set.mem_univ 0)
      (Wk.contMDiff_extMap.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn hFs_bij hFs_eq0 hFs_tr
  let U_tc : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 2} ∩ torusChordMap ⁻¹' (T_end false).torusOpenDom
  have h0_pair : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
    apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
  have htc0_eq : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap; rw [h0_pair]; simp [chordS1, torusBaseE0]
  have h0_Utc : (0 : Euc4) ∈ U_tc := ⟨by change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2; rw [h0_pair, norm_zero]; norm_num,
    by change torusChordMap 0 ∈ (T_end false).torusOpenDom; rw [htc0_eq]
       exact (T_end false).htor_dom_full ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩⟩
  have hUtc_open : IsOpen U_tc :=
    contDiffOn_torusChordMap.continuousOn.isOpen_inter_preimage (isOpen_lt euc4FstCLM.continuous.norm continuous_const) (T_end false).htor_open
  have hTe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((T_end false).torusMap ∘ torusChordMap) U_tc :=
    (T_end false).htor_cd.comp (contDiffOn_torusChordMap.mono Set.inter_subset_left).contMDiffOn fun _ hw => hw.2
  have hTe_bij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T_end false).torusMap (torusChordMap 0)) ∘ ((T_end false).torusMap ∘ torusChordMap)) 0) := by
    let y0 := torusChordMap 0
    have hTcd0 : ContDiffAt ℝ ∞ (chartAt Euc4 ((T_end false).torusMap y0) ∘ (T_end false).torusMap) y0 :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := (T_end false).torusMap y0)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp y0
        ((T_end false).htor_cd.contMDiffAt ((T_end false).htor_open.mem_nhds h0_Utc.2)))
    have htc_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 :=
      contDiffOn_torusChordMap.contDiffAt ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds h0_Utc.1)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((T_end false).torusMap y0) ∘ (T_end false).torusMap) ∘ torusChordMap) 0)
    rw [fderiv_comp (0 : Euc4) (hTcd0.differentiableAt (by simp)) (htc_cd0.differentiableAt (by simp))]
    exact ((T_end false).htor_bij y0 h0_Utc.2).comp
      (swarmNeckGlue_torusChordMap_bijective_fderiv (w := 0) (by rw [h0_pair, norm_zero]; norm_num) (by rw [h0_pair, norm_zero]; norm_num))
  have hTe_eq0 : (T_end false).torusMap (torusChordMap 0) = Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![(1 : ℝ), 0])) := by
    dsimp only [Ψ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦ1]
    exact hhit_end.symm.trans (Wl.extMap_eq (z_end, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hTe_tr : IsManifoldTransverseAt 4
      (fun q : Euc 2 => (T_end false).torusMap (torusChordMap (euc2ProdToEuc4 (q, 0))))
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) 0 (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
    have hg_eq : (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) = discCoreMap4D Wl ∘ Φ := by
      funext s; dsimp only [Ψ, discCoreMap4D, Function.comp_apply]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hg_eq]
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hf_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun q : Euc 2 => (T_end false).torusMap (torusChordMap (euc2ProdToEuc4 (q, 0)))) 0 :=
      (hTe_cd.contMDiffAt (hUtc_open.mem_nhds (h00.symm ▸ h0_Utc))).comp (0 : Euc 2)
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    exact s1n_transverse_comp_diffeo (φ₁ := id) (φ₂ := Φ) (by rwa [id_eq, hΦ1]) hf_cd
      ((Wl.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt)
      contDiffAt_id hΦ_cd.contDiffAt (by rw [fderiv_id]; exact Function.surjective_id) (hΦ_bij _).2
  obtain ⟨r_He, H_end, hrHe_pos, _, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_axis, hHe_lift0⟩ :=
    exists_local_pullback_germ_transverse hUi_open h1_Ui hΨ_cd (hΨ_bij _ h1_Ui) hUtc_open h0_Utc hTe_cd hTe_bij hTe_eq0 hTe_tr
  let r_H : ℝ := min (min r_Hs r_He) (min (3 / 4) (Ck.radiusMax j))
  have hrH_pos : 0 < r_H := lt_min (lt_min hrHs_pos hrHe_pos) (lt_min (by norm_num) (Ck.radiusMax_pos j))
  have hrH_le_s : r_H ≤ r_Hs := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_le_e : r_H ≤ r_He := (min_le_left _ _).trans (min_le_right _ _)
  have hrH_le_34 : r_H ≤ 3 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrH_le_rad : r_H ≤ Ck.radiusMax j := (min_le_right _ _).trans (min_le_right _ _)
  let segM (t : ℝ) : M := Wl.extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0))
  let O_near : Set M := ⋃ (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1),
    {x : M | dist (r x) (r (segM t)) < stage4PieceRadius_A3 η (r x) ∧ dist (r (segM t)) (r x) < stage4PieceRadius_A3 η (r (segM t))}
  have hOnear_open : IsOpen O_near := isOpen_biUnion fun t _ =>
    (isOpen_lt (P.continuous_r.dist continuous_const) ((stage4PieceRadius_A3 η).continuous_toFun.comp P.continuous_r)).inter
      (isOpen_lt (continuous_const.dist P.continuous_r) continuous_const)
  let Z_ftor : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ l), Qv.swarmClosedTorusCarrier m
  have hZftor_cl : IsClosed Z_ftor := s1n_isClosed_torusCarriers_sub Qv hLift (fun m => m ≠ l)
  let Z_ownT : Set M := (T_end false).torusMap '' s1nParPuncSet (r_H / 2) ∪ (T_end true).torusMap '' s1nParPuncSet (r_H / 2)
  have hZownT_cl : IsClosed Z_ownT :=
    ((s1n_isCompact_parPuncSet _).image_of_continuousOn ((T_end false).htor_cd.continuousOn.mono
      (Set.inter_subset_left.trans (T_end false).htor_dom_full))).isClosed.union
    ((s1n_isCompact_parPuncSet _).image_of_continuousOn ((T_end true).htor_cd.continuousOn.mono
      (Set.inter_subset_left.trans (T_end true).htor_dom_full))).isClosed
  let Z_coreChordDom : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ (euc4ToEuc2Prod w).2 = 0}
  have hZcc_img_cpt : IsCompact (torusChordMap '' Z_coreChordDom) := by
    have hZcc_cpt : IsCompact Z_coreChordDom :=
      (isCompact_closedBall (0 : Euc4) 1).of_isClosed_subset
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter (isClosed_eq euc4SndCLM.continuous continuous_const))
        fun w ⟨hq, hv⟩ => by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
            simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
              euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          rw [hv, norm_zero] at hsq; nlinarith [norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).1]
    exact hZcc_cpt.image_of_continuousOn (contDiffOn_torusChordMap.continuousOn.mono fun w ⟨hq, _⟩ => by change ‖(euc4ToEuc2Prod w).1‖ < 2; linarith)
  have hZcc_sub_full : torusChordMap '' Z_coreChordDom ⊆ swarmFullThickTorus4D := by
    rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
    exact ⟨chordS1 ((euc4ToEuc2Prod w).1 0), chordS1 ((euc4ToEuc2Prod w).1 1), (euc4ToEuc2Prod w).2,
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 0).trans hq).trans (by norm_num)),
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 1).trans hq).trans (by norm_num)),
      by rw [hv, norm_zero]; exact zero_le_one, rfl⟩
  let Z_otherT : Set M := ⋃ e ∈ otherT,
    (e.2.2.2.2.2.1.torusMap '' s1nParPuncSet (3 / 8) ∪ e.2.2.2.2.2.2.torusMap '' s1nParPuncSet (3 / 8) ∪
      e.2.2.2.2.2.1.torusMap '' (torusChordMap '' Z_coreChordDom))
  have hZotherT_cl : IsClosed Z_otherT := (Set.Finite.isClosed_biUnion (List.finite_toSet otherT)) fun e _ =>
    (((s1n_isCompact_parPuncSet _).image_of_continuousOn (e.2.2.2.2.2.1.htor_cd.continuousOn.mono
        (Set.inter_subset_left.trans e.2.2.2.2.2.1.htor_dom_full))).isClosed.union
      ((s1n_isCompact_parPuncSet _).image_of_continuousOn (e.2.2.2.2.2.2.htor_cd.continuousOn.mono
        (Set.inter_subset_left.trans e.2.2.2.2.2.2.htor_dom_full))).isClosed).union
      (hZcc_img_cpt.image_of_continuousOn (e.2.2.2.2.2.1.htor_cd.continuousOn.mono
        (hZcc_sub_full.trans e.2.2.2.2.2.1.htor_dom_full))).isClosed
  let Z_Wother : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ k ∧ m ≠ l), Set.range (Qv.Q.S.whitney m).core
  have hZWother_cl : IsClosed Z_Wother := s1n_isClosed_whitneyCores_sub Qv (fun m => m ≠ k ∧ m ≠ l)
  let openStrip : Set (Euc 2) := {s : Euc 2 | s 0 ∈ Set.Ioo (-(2 * ε_i)) (1 + 2 * ε_i) ∧ |s 1| < 2 * ε_i}
  have hΦOS_open : IsOpen (Φ '' openStrip) := Φ.isOpenMap _
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
  let Z_Wl_out : Set M := Wl.core '' {x : ClosedD2 | x.1 ∉ Φ '' openStrip ∧ (k = l → r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖)}
  have hZWl_cl : IsClosed Z_Wl_out := by
    have hcl : IsClosed {x : ClosedD2 | x.1 ∉ Φ '' openStrip ∧ (k = l → r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖)} :=
      (hΦOS_open.isClosed_compl.preimage continuous_subtype_val).inter (by
        by_cases hkl : k = l
        · simp only [hkl, forall_const]; exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
        · simp only [hkl, false_implies]; exact isClosed_univ)
    exact (hcl.isCompact.image Wl.core.continuous).isClosed
  let Z_Wk_far : Set M := if k = l then ∅ else Wk.core '' {x : ClosedD2 | r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖}
  have hZWk_cl : IsClosed Z_Wk_far := by
    dsimp only [Z_Wk_far]; split_ifs
    · exact isClosed_empty
    · exact ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image Wk.core.continuous).isClosed
  let Z_all : Set M := Z_ftor ∪ Z_ownT ∪ Z_otherT ∪ Z_Wother ∪ Z_Wl_out ∪ Z_Wk_far
  have hZall_cl : IsClosed Z_all :=
    ((((hZftor_cl.union hZownT_cl).union hZotherT_cl).union hZWother_cl).union hZWl_cl).union hZWk_cl
  have hγ_dp : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {m : Qv.Q.S.κ} {y : ClosedD2},
      (m, y) ≠ (l, ⟨Φ (WithLp.toLp 2 ![t, 0]), Metric.ball_subset_closedBall
        (hStrip_in _ (by simp; constructor <;> linarith [ht.1, ht.2]) (by simp; linarith))⟩) →
      (Qv.Q.S.whitney m).core y = segM t → (m, y) = (k, swarmS1PuncPt Qv ⟨k, j⟩) := by
    intro t ht m y hne hy
    obtain ⟨xt, hxt, he⟩ := hseg_pt t ht
    have hxt_eq : xt = ⟨Φ (WithLp.toLp 2 ![t, 0]), Metric.ball_subset_closedBall
        (hStrip_in _ (by simp; constructor <;> linarith [ht.1, ht.2]) (by simp; linarith))⟩ := Subtype.ext hxt
    rw [← hxt_eq] at hne
    have hEq_core : Wl.core xt = (Qv.Q.S.whitney m).core y := he.symm.trans hy.symm
    obtain ⟨j', hj'⟩ := Cl.hits xt ⟨m, y, Ne.symm hne, hEq_core⟩
    have hj'_eq : j' = j_p := by
      by_contra hjn; exact hStrip_no_other_u _ (by simp; constructor <;> linarith [ht.1, ht.2])
        (by simp; linarith) j' hjn (hxt.symm.trans hj'.symm)
    have hxt_jp : xt = swarmS1PuncPt Qv ⟨l, j_p⟩ := Subtype.ext (hj'.symm.trans (by rw [hj'_eq]; rfl))
    rw [hxt_jp] at hEq_core hne; by_contra hmk
    have hne_kl : (l, swarmS1PuncPt Qv ⟨l, j_p⟩) ≠ (k, swarmS1PuncPt Qv ⟨k, j⟩) := by
      intro h; have hk : l = k := congrArg Prod.fst h; subst hk
      have hj_eq : j = j_p :=
        swarmS1_u_injective Qv l (congrArg Subtype.val (congrArg Prod.snd h)).symm
      exact hne_p (by rw [hj_eq])
    exact Qv.crossGeneric_v4.2 l k m _ _ _ hne_kl (Ne.symm hne) (Ne.symm hmk) hhit_p.symm hEq_core
  let O_all : Set M := interior V_arc ∩ O_near ∩ Z_allᶜ
  have hOall_open : IsOpen O_all := (isOpen_interior.inter hOnear_open).inter hZall_cl.isOpen_compl
  have hseg_O : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∈ O_all := by
    intro t ht
    have hpt : Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) = segM t := by dsimp only [Ψ, segM]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hpt]; obtain ⟨xt, _, he⟩ := hseg_pt t ht
    refine ⟨⟨hγ_in_V t ht, Set.mem_iUnion₂.mpr ⟨t, ht, by simp [(stage4PieceRadius_A3 η).pos]⟩⟩, ?_⟩
    rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
    · rcases Set.mem_iUnion₂.mp h1 with ⟨m, hml, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml) hm ⟨xt, he.symm⟩
    · rcases h2 with h2 | h2
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv (T_end false) (half_pos hrH_pos) l) h2 ⟨xt, he.symm⟩
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv (T_end true) (half_pos hrH_pos) l) h2 ⟨xt, he.symm⟩
    · rcases Set.mem_iUnion₂.mp h3 with ⟨e, heL, (he1 | he2) | he3⟩
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv e.2.2.2.2.2.1 (by norm_num) l) he1 ⟨xt, he.symm⟩
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv e.2.2.2.2.2.2 (by norm_num) l) he2 ⟨xt, he.symm⟩
      · exact hγ_no_other_center e heL t ht (s1n_parTorus_coreChord_inter_whitney Qv e.2.2.2.2.2.1 he3 ⟨xt, he.symm⟩)
    · rcases Set.mem_iUnion₂.mp h4 with ⟨m, ⟨hmk, hml⟩, y, hy⟩
      exact hmk (congrArg Prod.fst (hγ_dp ht (m := m) (y := y) (fun h => hml (congrArg Prod.fst h)) hy))
    · rcases h5 with ⟨y, ⟨hy_out, hy_far⟩, hy⟩
      have hne_y : y.1 ≠ Φ (WithLp.toLp 2 ![t, 0]) := fun h => hy_out
        ⟨WithLp.toLp 2 ![t, 0], ⟨by simp; constructor <;> linarith [ht.1, ht.2], by simp; linarith⟩, h.symm⟩
      have hdp := hγ_dp ht (m := l) (y := y) (fun h => hne_y (congrArg Subtype.val (congrArg Prod.snd h))) hy
      have hkl : k = l := (congrArg Prod.fst hdp).symm; subst hkl
      have hyu : y.1 = Ck.u j := congrArg Subtype.val (congrArg Prod.snd hdp)
      have := hy_far rfl; rw [hyu, sub_self, norm_zero] at this; linarith
    · dsimp only [Z_Wk_far] at h6; split_ifs at h6 with hkl
      · exact h6
      · rcases h6 with ⟨y, hy_far, hy⟩
        have hdp := hγ_dp ht (m := k) (y := y) (fun h => hkl (congrArg Prod.fst h)) hy
        have hyu : y.1 = Ck.u j := congrArg Subtype.val (congrArg Prod.snd hdp)
        change r_H / 2 ≤ ‖y.1 - Ck.u j‖ at hy_far
        rw [hyu, sub_self, norm_zero] at hy_far; linarith
  obtain ⟨R_cap0, ε_cap0, hRcap0, _, hεcap0, _, hbox_sub0, hbox_O0⟩ :=
    s1n_box_in_open_around_seg hRi hεi (fun _ hp => hp) hUi_open hΨ_cd.continuousOn hOall_open hseg_O
  -- Shrink `(R_cap0, ε_cap0)` to `(R_cap, ε_cap)` enforcing first-half `∉ K_in` and second-half `∈ K_out`!
  have hΨ_seg_eq (t : ℝ) : Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) = discCoreMap4D Wl (Φ (WithLp.toLp 2 ![t, 0])) := by
    dsimp only [Ψ, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨R₁, ε₁, hR1, hR1_le, hε1, hε1_le, hBox1⟩ :=
    sub24Trim_box_in_open_around_subseg (Ψ := Ψ) hRcap0 hεcap0 (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl (by norm_num)
      hUi_open hΨ_cd.continuousOn hbox_sub0
      (O := (sub24NarrowClosedShellUnionC Qv (1 / 512))ᶜ)
      (sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hCorner_lf).isOpen_compl
      fun t ht => by
        rw [hΨ_seg_eq t]
        exact hFirst_not_Kin (WithLp.toLp 2 ![t, 0]) (by simp; constructor <;> linarith [ht.1, ht.2]) (by simp; linarith)
  obtain ⟨R₂, ε₂, hR2, hR2_le, hε2, hε2_le, hBox2⟩ :=
    sub24Trim_box_in_open_around_subseg (Ψ := Ψ) hRcap0 hεcap0 (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num) le_rfl
      hUi_open hΨ_cd.continuousOn hbox_sub0
      (O := interior (sub24NarrowClosedShellUnionC Qv (1 / 256))) isOpen_interior
      fun t ht => by
        rw [hΨ_seg_eq t]
        exact hSecond_in_Kout (WithLp.toLp 2 ![t, 0]) (by simp; constructor <;> linarith [ht.1, ht.2]) (by simp; linarith)
  let R_cap : ℝ := min R₁ R₂
  let ε_cap : ℝ := min ε₁ ε₂
  have hRcap : 0 < R_cap := lt_min hR1 hR2
  have hεcap : 0 < ε_cap := lt_min hε1 hε2
  have hRcap_le0 : R_cap ≤ R_cap0 := (min_le_left _ _).trans hR1_le
  have hεcap_le0 : ε_cap ≤ ε_cap0 := (min_le_left _ _).trans hε1_le
  have hbox_mono : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (1 + ε_cap) ∧ |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆
      {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap0 ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap0) (1 + ε_cap0) ∧ |(euc4ToEuc2Prod p).2 1| ≤ ε_cap0} :=
    fun _ hp => ⟨hp.1.trans hRcap_le0, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hp.2.2.trans hεcap_le0⟩
  have hbox_sub := hbox_mono.trans hbox_sub0
  have hbox_O := (Set.image_mono hbox_mono).trans hbox_O0
  have hHs_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H, H_start w ∈ U_i ∧ Ψ (H_start w) = F_start w := fun w hw => by
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have h := hHs_lift0 w (Metric.ball_subset_ball hrH_le_s hw); rwa [h00, zero_add] at h
  obtain ⟨Gext, hGr_le, _⟩ := sub24Prot_exists_glued_neck_torus_chart_4d_halfway (L := 1)
    zero_lt_one hRcap hεcap hrH_pos hrH_le_34 (lt_min (half_pos (Ck.radiusMax_pos j)) hδcap) zero_lt_one
    hUi_open hΨ_cd hΨ_bij hΨ_inj hbox_sub
    (hHs_cd.mono (Metric.ball_subset_ball hrH_le_s)) hHs0 hHs_bij hAs_bij
    (fun u hu1 hu2 => hHs_axis u hu1 (hu2.trans_le hrH_le_s)) hHs_lift
    (fun s => (T_end s).htor_open) (fun s => (T_end s).htor_dom_full)
    (fun s => (T_end s).htor_cd) (fun s => (T_end s).htor_bij) (fun s => (T_end s).htor_inj_full)
    (fun s _ _ _ hθ hφ hw => swarmLiftParTorus_flip_eq Qv hLift l s hα hρ0 hρ hθ hφ hw)
    (hHe_cd.mono (Metric.ball_subset_ball hrH_le_e)) hHe0 hHe_bij hAe_bij
    (fun u hu1 hu2 => hHe_axis u hu1 (hu2.trans_le hrH_le_e))
    (fun w hw => hHe_lift0 w (Metric.ball_subset_ball hrH_le_e hw))
    (fun s => Set.disjoint_left.mpr fun y hy hT => by
      have hnot := (hbox_O hy).2; apply hnot; left; left; left; left; right
      cases s
      · exact Or.inl hT
      · exact Or.inr hT)
  let G := Gext.toBase
  have hK_O : G.K_neck ⊆ O_all := G.hK_sub_box.trans ((Set.image_mono fun _ hp => hp.2).trans hbox_O)
  have hK_disj_Wl_strip : ∀ x : ClosedD2, x.1 ∈ Φ '' openStrip → Wl.core x ∉ G.K_neck := by
    rintro x ⟨s, hs, hsx⟩ hmem
    rcases G.hK_sub_box hmem with ⟨p, ⟨hyp, hpR, hps0, hps1⟩, hpEq⟩
    have h0s_Ui : euc2ProdToEuc4 ((0 : Euc 2), s) ∈ U_i := by
      refine ⟨?_, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [norm_zero]; linarith
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hs.1
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hs.2
    have h0s_eq : Ψ (euc2ProdToEuc4 (0, s)) = Wl.core x := by
      dsimp only [Ψ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsx]; exact Wl.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpeq := hΨ_inj (hbox_sub ⟨hpR, hps0, hps1⟩) h0s_Ui (hpEq.trans h0s_eq.symm)
    have hp1 : (euc4ToEuc2Prod p).1 = 0 := by rw [hpeq, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hp1, norm_zero] at hyp; linarith [G.hy_pos]
  exact ⟨{
    r_H := r_H, R_cap := R_cap, ε_cap := ε_cap, hrH_pos := hrH_pos, hrH_le_rad := hrH_le_rad, G := G
    htor_ext_open_and_eq := Gext.htor_ext_open_and_eq, himg_split_516 := Gext.himg_split_516
    hr_le_cap := hGr_le.trans (min_le_right _ _), hr_le_half_rad := hGr_le.trans (min_le_left _ _)
    hK_sub_V := fun _ hx => (hK_O hx).1.1
    hK_near_γ := fun x hx => by rcases Set.mem_iUnion₂.mp (hK_O hx).1.2 with ⟨t, ht, h1, h2⟩; exact ⟨t, ht, h1, h2⟩
    hK_disj_foreign_tor := fun m hml => Set.disjoint_left.mpr fun y hy hm =>
      (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨m, hml, hm⟩))))))
    hK_disj_other_far := fun e he =>
      ⟨Set.disjoint_left.mpr fun y hy hm => (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inl (Or.inl hm)⟩))))),
       Set.disjoint_left.mpr fun y hy hm => (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inl (Or.inr hm)⟩)))))⟩
    hK_disj_other_coreChord := fun e he => Set.disjoint_left.mpr fun y hy hm =>
      (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inr hm⟩)))))
    hK_disj_other_W := fun m hmk => by
      by_cases hml : m = l
      · subst hml; refine Set.disjoint_left.mpr ?_; rintro y hy ⟨x, rfl⟩
        by_cases hs : x.1 ∈ Φ '' openStrip; · exact hK_disj_Wl_strip x hs hy
        · exact (hK_O hy).2 (Or.inl (Or.inr ⟨x, ⟨hs, fun h => (hmk h.symm).elim⟩, rfl⟩))
      · exact Set.disjoint_left.mpr fun y hy hm => (hK_O hy).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, ⟨hmk, hml⟩, hm⟩))))
    hK_disj_own_W_far := by
      refine Set.disjoint_left.mpr ?_; rintro y hy ⟨x, hxfar, rfl⟩
      by_cases hkl : k = l
      · subst hkl; by_cases hs : x.1 ∈ Φ '' openStrip; · exact hK_disj_Wl_strip x hs hy
        · exact (hK_O hy).2 (Or.inl (Or.inr ⟨x, ⟨hs, fun _ => hxfar⟩, rfl⟩))
      · exact (hK_O hy).2 (Or.inr (by dsimp only [Z_Wk_far]; rw [ite_eq_right hkl]; exact ⟨x, hxfar, rfl⟩))
    hFirstHalf_not_Kin := fun {ρ'} hρ'0 hρ'm z hz hch hq => by
      rcases Gext.hNeck_firstHalf_sub hρ'0 hρ'm z hz hch hq with ⟨p, ⟨hpR, hps0, hps1⟩, hpEq⟩
      rw [← hpEq]
      exact hBox1 p (hpR.trans (min_le_left _ _))
        ⟨by linarith [hps0.1, min_le_left ε₁ ε₂], by linarith [hps0.2, min_le_left ε₁ ε₂]⟩
        (hps1.trans (min_le_left _ _))
    hSecondHalf_in_Kout := fun {ρ'} hρ'0 hρ'm z hz hch hq_lo hq_hi => by
      rcases Gext.hNeck_secondHalf_sub hρ'0 hρ'm z hz hch hq_lo hq_hi with ⟨p, ⟨hpR, hps0, hps1⟩, hpEq⟩
      rw [← hpEq]
      exact interior_subset (hBox2 p (hpR.trans (min_le_right _ _))
        ⟨by linarith [hps0.1, min_le_right ε₁ ε₂], by linarith [hps0.2, min_le_right ε₁ ε₂]⟩
        (hps1.trans (min_le_right _ _)))
  }⟩

end HalfwayBuiltNeck

#print axioms sub24Trim_build_single_halfway_neck

end SwarmV5
end Poincare4DModern.Core
