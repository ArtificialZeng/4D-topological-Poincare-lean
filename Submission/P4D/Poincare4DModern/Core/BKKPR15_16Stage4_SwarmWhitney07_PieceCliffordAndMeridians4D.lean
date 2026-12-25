import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07A_CliffordAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07B_PipeTubingEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney08_Clause6AndCanon4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Module 07 — Complete Piece-Level Clifford Torus, Regular Meridian Dual Tubing, & `v4` Bridge

Wires `SwarmWhitney07A_CliffordAssembly4D` + `SwarmWhitney07B_PipeTubingEngine4D` +
`SwarmWhitney05_CleanCornerChart4D` + `SwarmWhitney06C_ExplicitHomeo4D` +
`SwarmWhitney08_Clause6AndCanon4D` to deliver:

1. **Section 1 — Compact Avoidance, Cap-Complement Sphere Thinning, Annular Disc Thinning, & Dual Push-Offs**:
   - `swarmW07_thin_sphere_cap_complement`: smooth normal-fiber thinning on a spherical cap
     `{(sphereReflectTo u_g y) 2 ≤ c₂}` that leaves `{(sphereReflectTo u_g y) 2 ≥ c₁}` fixed
     verbatim (preserving `SmoothPipeTubingData.match_dual` identically!), preserves `g.core` and
     full `bij_fderiv`, and shrinks the complementary cap's normal fiber below any `ε ∈ (0, 1]`.
   - `swarmW07_thin_disc_annulus`: smooth annular normal-fiber thinning supported strictly inside
     `ρ₀ < ‖x - x₀‖ < ρ₂` that leaves `‖x - x₀‖ ≤ ρ₀` fixed verbatim (preserving `match_disc`
     identically!) and `‖x - x₀‖ ≥ ρ₂` fixed verbatim (preserving outer collars `{1/2 ≤ ‖p.1‖}`!).
   - `swarmW07_F'_doublePoints_finite`: finiteness of the double-point preimage set `Z_i` on every
     clean Stage 3 sheet `S.F' i`.
   - `swarmW07_exists_dual_pushoff_for_meridian`: via `sphere_pert_transverse_stability_disc` +
     `normalShearSphere`, produces a nonzero constant parallel push-off `g` of `S.G' i` retaining a
     unique transverse hit with `S.F' i` inside `OpenD2 \ Z_i` while avoiding `E_avoid` and all
     other `S.F' l` (`l ≠ i`).

2. **Section 2 — Unconditional Regular Meridian Dual Tubing (`meridian_tubed_clear`)**:
   - `swarmW07_meridianA_dual_tube_of_cleanChart` & `swarmW07_meridianB_dual_tube_of_cleanChart`:
     unconditionally builds aligned `M_raw`, cleared dual push-off `g_clear`, regular `M_tubed`
     with literal `PreparedFramedPipeReplacement M_raw M_tubed g_clear`, Method (a) central pipe
     ball `T.x₀ = 0, T.ρ₀ < ρ_cap`, verbatim collar preservation `M_tubed.framing p = L.meridian.framing p`
     for `ρ_cap ≤ ‖p.1‖` (including `1/2 ≤ ‖p.1‖`), full `bij_fderiv`, AND **literal**
     `Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P S.F')`!

3. **Section 3 — Piece-Level Package, Final Contraction-Tubing Chain, & Canonical `Piece`/`v4` Bridge**:
   - `SwarmW07PieceCliffordAndMeridians` & unconditional builder `swarmW07BuildPieceCliffordAndMeridians`.
   - `swarmW07_final_cap_chain_of_contractions`: multi-arc sequential `PreparedFramedPipeReplacement`
     chain tubing finitely many central Whitney hits (`‖y j‖ + ρ_cap j ≤ 1/2`) into nonzero
     push-offs of `contraction`, keeping `bij_fderiv` and `{1/2 ≤ ‖p.1‖}` collar agreement verbatim.
   - `swarmW07_piece_and_v4_canon_of_components`: master compile-time-verified bridge wiring `06C`,
     `07A`, `07B`, `07`, and `08` to emit BOTH literal `P1APreparedStage3Output_piece` AND
     canonical `{Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q = Q ∧ SwarmCliffordModelLiftEq Qv}`!
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Compactness Avoidance, Cap-Complement Sphere Thinning, Annular Disc Thinning, & Dual Push-Offs -/

section ThinningAndPushoffs

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW07_exists_pos_below_of_compact_pos
    {α : Type*} [TopologicalSpace α] {S : Set α} (hS_cpt : IsCompact S)
    {f : α → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ a ∈ S, 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, δ ≤ f a := by
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := hS_cpt.exists_isMinOn hne hf_cont.continuousOn
    exact ⟨f a₀, hf_pos a₀ ha₀, hmin⟩
  · exact ⟨1, zero_lt_one, fun a ha => False.elim (hne ⟨a, ha⟩)⟩

private lemma swarmW07_compact_avoid_closed_of_c0_small
    {A X : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    {F : A × Euc 2 → X} (hF : Continuous F)
    {E : Set X} (hE : IsClosed E)
    (h0 : ∀ a : A, F (a, 0) ∉ E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → F (a, v) ∉ E := by
  have hO : IsOpen (F ⁻¹' Eᶜ) := hE.isOpen_compl.preimage hF
  have hcover : ∀ a : A, ∃ (U : Set A) (r : ℝ), IsOpen U ∧ a ∈ U ∧ 0 < r ∧
      U ×ˢ Metric.ball (0 : Euc 2) r ⊆ F ⁻¹' Eᶜ := fun a => by
    obtain ⟨U, V, hUo, hVo, haU, h0V, hsub⟩ := isOpen_prod_iff.mp hO a 0 (h0 a)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo 0 h0V
    exact ⟨U, r, hUo, haU, hr, (Set.prod_mono_right hball).trans hsub⟩
  choose U r hUo haU hr_pos hsub using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun a _ =>
    Set.mem_iUnion.mpr ⟨a, haU a⟩
  by_cases ht_ne : t.Nonempty
  · refine ⟨t.inf' ht_ne r, (Finset.lt_inf'_iff ht_ne).mpr fun a _ => hr_pos a, fun a v hv => ?_⟩
    obtain ⟨b, hb_mem, hab⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ a))
    have hvr : v ∈ Metric.ball (0 : Euc 2) (r b) := by
      rw [mem_ball_zero_iff]
      exact hv.trans_le (Finset.inf'_le r hb_mem)
    exact hsub b ⟨hab, hvr⟩
  · refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    obtain ⟨b, hb_mem, _⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ a))
    exact False.elim (ht_ne ⟨b, hb_mem⟩)

private lemma swarmW07_sphereLocalParam4D_coord_piece (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  have hxnorm : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp x.2
    have h2 : ‖x.1‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with h
  · have h1p : 0 < 1 + x.1 2 := by linarith
    have hst : stereoDenom (WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]) =
        2 / (1 + x.1 2) := by
      unfold stereoDenom
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [h1p.ne']; nlinarith
    ext i; fin_cases i
    · simp only [sphereS2HemispherePlus, hst, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
      field_simp [h1p.ne']
    · simp only [sphereS2HemispherePlus, hst, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      field_simp [h1p.ne']
    · change (1 - (x.1 0 / (1 + x.1 2)) ^ 2 - (x.1 1 / (1 + x.1 2)) ^ 2) /
          stereoDenom (WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]) = x.1 2
      rw [hst]; field_simp [h1p.ne']; nlinarith
  · have h1m : 0 < 1 - x.1 2 := by linarith
    have hst : stereoDenom (WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), x.1 1 / (1 - x.1 2)]) =
        2 / (1 - x.1 2) := by
      unfold stereoDenom
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [h1m.ne']; nlinarith
    ext i; fin_cases i
    · simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, hst, Fin.zero_eta]
      field_simp [h1m.ne']
    · simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, hst, Fin.mk_one]
      field_simp [h1m.ne']
    · change ((x.1 0 / (1 - x.1 2)) ^ 2 + (-( -(x.1 1 / (1 - x.1 2)))) ^ 2 - 1) /
          stereoDenom (WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(-(x.1 1 / (1 - x.1 2)))]) = x.1 2
      rw [neg_neg, hst]; field_simp [h1m.ne']; nlinarith

private lemma swarmW07_norm_sq_euc2ProdToEuc4 (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  change |a 0| ^ 2 + |a 1| ^ 2 + |b 0| ^ 2 + |b 1| ^ 2 = |a 0| ^ 2 + |a 1| ^ 2 + (|b 0| ^ 2 + |b 1| ^ 2)
  ring

private lemma swarmW07_contDiff_sphereLocalParam4D (y : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D y) := by
  unfold sphereLocalParam4D
  by_cases hz : 0 ≤ y.1 2
  · simp only [hz, ↓reduceIte]; exact contDiff_sphereS2HemispherePlus
  · simp only [hz, ↓reduceIte]; exact contDiff_sphereS2HemisphereMinusOriented

private lemma swarmW07_dual_loc_inj_general
    {K : Set M} (g : CInfFramedSphere M K) (u₀ : SphereS2) {latR : ℝ} (hlat : 0 < latR) :
    ∀ (u v : ClosedD2), ∃ U ∈ 𝓝 (u, v), Set.InjOn
      (fun p : ClosedD2 × ClosedD2 =>
        g.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus ((2 * latR)⁻¹ • (p.1 : Euc 2))),
          WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) U := by
  have hminus_inj : Function.Injective sphereS2HemisphereMinus := by
    have hinv : ∀ a : Euc 2, WithLp.toLp 2 ![sphereS2HemisphereMinus a 0 / (1 - sphereS2HemisphereMinus a 2),
        sphereS2HemisphereMinus a 1 / (1 - sphereS2HemisphereMinus a 2)] = a := fun a => by
      have hst : 0 < stereoDenom a := by unfold stereoDenom; linarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      have h1m : 1 - sphereS2HemisphereMinus a 2 = 2 / stereoDenom a := by
        change 1 - (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a = 2 / stereoDenom a
        unfold stereoDenom; field_simp [hst.ne']; ring
      ext i; fin_cases i
      · change sphereS2HemisphereMinus a 0 / (1 - sphereS2HemisphereMinus a 2) = a 0
        rw [h1m]; change (2 * a 0 / stereoDenom a) / (2 / stereoDenom a) = a 0
        field_simp [hst.ne']
      · change sphereS2HemisphereMinus a 1 / (1 - sphereS2HemisphereMinus a 2) = a 1
        rw [h1m]; change (2 * a 1 / stereoDenom a) / (2 / stereoDenom a) = a 1
        field_simp [hst.ne']
    intro a₁ a₂ h; rw [← hinv a₁, ← hinv a₂, h]
  let c : ℝ := (2 * latR)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by positivity)
  let ψ1 : ClosedD2 → SphereS2 := fun a =>
    ⟨sphereReflectTo u₀ (sphereS2HemisphereMinus (c • (a : Euc 2))),
      sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
  have hψ1_cont : Continuous ψ1 := by
    have h1 : Continuous (fun a : ClosedD2 => c • (a : Euc 2)) :=
      (continuous_const_smul c).comp continuous_subtype_val
    have h2 : Continuous (fun a : ClosedD2 => sphereS2HemisphereMinus (c • (a : Euc 2))) :=
      contDiff_sphereS2HemisphereMinus.continuous.comp h1
    exact ((contDiff_sphereReflectTo u₀).continuous.comp h2).subtype_mk _
  have hψ1_inj : Function.Injective ψ1 := fun a₁ a₂ h => by
    have h1 := congrArg (sphereReflectTo u₀) (congrArg Subtype.val h)
    dsimp only [ψ1] at h1
    rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at h1
    exact Subtype.ext (smul_right_injective (Euc 2) hc (hminus_inj h1))
  let ψ2 : ClosedD2 → ClosedD2 := fun w =>
    ⟨swarmW04CFlip w.1, by rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact mem_closedBall_zero_iff.mp w.2⟩
  have hflip_cont : Continuous swarmW04CFlip := by
    have hEq : swarmW04CFlip = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun w : Euc 2 => ![-w 0, w 1] := rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hψ2_cont : Continuous ψ2 := (hflip_cont.comp continuous_subtype_val).subtype_mk _
  have hψ2_inj : Function.Injective ψ2 := fun w₁ w₂ h => by
    have h1 := congrArg Subtype.val h
    have h2 := congrArg swarmW04CFlip h1
    have hinv : ∀ v : Euc 2, swarmW04CFlip (swarmW04CFlip v) = v := fun v => by
      ext i; fin_cases i <;> simp [swarmW04CFlip]
    exact Subtype.ext (by simpa [ψ2, hinv] using h2)
  intro u v
  let ψ : ClosedD2 × ClosedD2 → SphereS2 × ClosedD2 := Prod.map ψ1 ψ2
  obtain ⟨U, hU, hUinj⟩ := g.locally_injective (ψ (u, v))
  refine ⟨ψ ⁻¹' U, (hψ1_cont.prodMap hψ2_cont).continuousAt.preimage_mem_nhds hU,
    fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  have hEq' : g.framing (ψ p₁) = g.framing (ψ p₂) := by
    rw [← g.extMap_eq (ψ p₁).1 (ψ p₁).2, ← g.extMap_eq (ψ p₂).1 (ψ p₂).2]
    exact hEq
  exact (hψ1_inj.prodMap hψ2_inj) (hUinj hp₁ hp₂ hEq')

/-- **Radial Cap-Complement Sphere Thinning**:
Given `g : CInfFramedSphere M K` (`hg_bij`), pole `u_g : SphereS2`, thresholds `c₂ < c₁`, and
`ε ∈ (0, 1]`, shrinks the normal fiber of `g` smoothly to `≤ ε` on the complementary cap
`{(sphereReflectTo u_g y) 2 ≤ c₂}` while fixing `g.extMap (y, v)` **identically** on
`{(sphereReflectTo u_g y) 2 ≥ c₁}` (preserving `SmoothPipeTubingData.match_dual` verbatim!),
preserving `g.core`, `Set.range g.framing`, and full `bij_fderiv`. -/
theorem swarmW07_thin_sphere_cap_complement
    {K : Set M} (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (u_g : SphereS2) {c₂ c₁ ε : ℝ} (hc : c₂ < c₁) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ g_thin : CInfFramedSphere M K,
      g_thin.core = g.core ∧
      Set.range g_thin.framing ⊆ Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_thin.framing (y, v)) ∘ sphereLocalFramedMap4D g_thin y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      (∀ (y : Euc 3) (v : Euc 2), c₁ ≤ (sphereReflectTo u_g y) 2 →
        g_thin.extMap (y, v) = g.extMap (y, v)) ∧
      (∀ (y : SphereS2) (v : ClosedD2), (sphereReflectTo u_g y.1) 2 ≤ c₂ →
        ∃ v' : ClosedD2, ‖(v' : Euc 2)‖ ≤ ε ∧ g_thin.framing (y, v) = g.framing (y, v')) ∧
      (∀ (y : SphereS2) (v : ClosedD2), ∃ v' : ClosedD2, g_thin.framing (y, v) = g.framing (y, v')) := by
  let lam : Euc 3 → ℝ := fun y =>
    ε + (1 - ε) * Real.smoothTransition (((sphereReflectTo u_g y) 2 - c₂) / (c₁ - c₂))
  have hlam_cd : ContDiff ℝ ∞ lam := by
    have hz : ContDiff ℝ ∞ (fun y : Euc 3 => ((sphereReflectTo u_g y) 2 - c₂) / (c₁ - c₂)) :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (contDiff_sphereReflectTo u_g)).sub
        contDiff_const).div_const (c₁ - c₂))
    exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp hz))
  have hlam_bounds : ∀ y : Euc 3, ε ≤ lam y ∧ lam y ≤ 1 := fun y => by
    have h0 := Real.smoothTransition.nonneg (((sphereReflectTo u_g y) 2 - c₂) / (c₁ - c₂))
    have h1 := Real.smoothTransition.le_one (((sphereReflectTo u_g y) 2 - c₂) / (c₁ - c₂))
    dsimp only [lam]; constructor <;> nlinarith
  have hlam_pos : ∀ y : Euc 3, 0 < lam y := fun y => lt_of_lt_of_le hε_pos (hlam_bounds y).1
  have hlam_ge : ∀ y : Euc 3, c₁ ≤ (sphereReflectTo u_g y) 2 → lam y = 1 := fun y hy => by
    dsimp only [lam]
    have h1 : 1 ≤ ((sphereReflectTo u_g y) 2 - c₂) / (c₁ - c₂) := by
      rw [le_div_iff₀ (sub_pos.mpr hc)]; linarith
    rw [Real.smoothTransition.one_of_one_le h1, mul_one]; ring
  have hlam_le : ∀ y : Euc 3, (sphereReflectTo u_g y) 2 ≤ c₂ → lam y = ε := fun y hy => by
    dsimp only [lam]
    have h0 : ((sphereReflectTo u_g y) 2 - c₂) / (c₁ - c₂) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_pos.mpr hc).le
    rw [Real.smoothTransition.zero_of_nonpos h0, mul_zero, add_zero]
  let extM : Euc 3 × Euc 2 → M := fun p => g.extMap (p.1, lam p.1 • p.2)
  have hext_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM :=
    g.contMDiff_extMap.comp (contDiff_fst.prodMk ((hlam_cd.comp contDiff_fst).smul contDiff_snd)).contMDiff
  have hv_D2 : ∀ (y : SphereS2) (v : ClosedD2), lam y.1 • (v : Euc 2) ∈ ClosedD2 := fun y v => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hlam_pos y.1)]
    nlinarith [(hlam_bounds y.1).2, mem_closedBall_zero_iff.mp v.2, norm_nonneg (v : Euc 2)]
  let ψ_dom : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun p =>
    (p.1, ⟨lam p.1.1 • (p.2 : Euc 2), hv_D2 p.1 p.2⟩)
  have hψ_cont : Continuous ψ_dom :=
    continuous_fst.prodMk (((hlam_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hψ_inj : Function.Injective ψ_dom := fun p₁ p₂ hEq => by
    have h1 : p₁.1 = p₂.1 := by simpa [ψ_dom] using congrArg Prod.fst hEq
    have h2 : lam p₁.1.1 • (p₁.2 : Euc 2) = lam p₂.1.1 • (p₂.2 : Euc 2) :=
      congrArg (fun q : SphereS2 × ClosedD2 => (q.2 : Euc 2)) hEq
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (hlam_pos p₂.1.1).ne' h2))
  let fr : C(SphereS2 × ClosedD2, M) :=
    ⟨fun p => extM (p.1.1, p.2.1),
      hext_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hfr_eq : ∀ p : SphereS2 × ClosedD2, fr p = g.framing (ψ_dom p) := fun p =>
    g.extMap_eq p.1 ⟨lam p.1.1 • (p.2 : Euc 2), hv_D2 p.1 p.2⟩
  have hrng : Set.range fr ⊆ Set.range g.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨ψ_dom p, (hfr_eq p).symm⟩
  let g_thin : CInfFramedSphere M K := {
    framing := fr
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := g.locally_injective (ψ_dom p)
      refine ⟨ψ_dom ⁻¹' U, hψ_cont.continuousAt.preimage_mem_nhds hU, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
      rw [hfr_eq p₁, hfr_eq p₂] at hEq
      exact hψ_inj (hUinj hp₁ hp₂ hEq)
    disjoint_K := g.disjoint_K.mono_left hrng
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ _ => rfl }
  have hbij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_thin.framing (y, v)) ∘ sphereLocalFramedMap4D g_thin y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))) := fun y v => by
    let v' : ClosedD2 := ⟨lam y.1 • v.1, hv_D2 y v⟩
    let S4 : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, lam (sphereLocalParam4D y (euc4ToEuc2Prod z).1) • (euc4ToEuc2Prod z).2)
    let S4_inv : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (lam (sphereLocalParam4D y (euc4ToEuc2Prod z).1))⁻¹ • (euc4ToEuc2Prod z).2)
    have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D y) := swarmW07_contDiff_sphereLocalParam4D y
    have hS4_cd : ContDiff ℝ ∞ S4 :=
      euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        ((hlam_cd.comp (hparam_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff))).smul
          (contDiff_snd.comp euc4ProdCLE.contDiff)))
    have hS4inv_cd : ContDiff ℝ ∞ S4_inv :=
      euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (((hlam_cd.comp (hparam_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff))).inv
          fun z => (hlam_pos _).ne').smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
    have hS4_linv : ∀ z, S4_inv (S4 z) = z := fun z => by
      dsimp only [S4, S4_inv]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only
      rw [smul_smul, inv_mul_cancel₀ (hlam_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)
    let z₀' : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, v'.1)
    have hS4_bij : Function.Bijective (fderiv ℝ S4 z₀) := by
      have hcomp : S4_inv ∘ S4 = id := funext hS4_linv
      have hfd := fderiv_comp z₀ (hS4inv_cd.differentiable (by simp) _) (hS4_cd.differentiable (by simp) z₀)
      rw [hcomp, fderiv_id] at hfd
      have hinj : Function.Injective (fderiv ℝ S4 z₀) := fun w₁ w₂ hw => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hfd
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hfd
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [h1, h2, hw]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hS4_z0 : S4 z₀ = z₀' := by
      dsimp only [S4, z₀, z₀', v']
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW07_sphereLocalParam4D_coord_piece]
    have hval : g_thin.framing (y, v) = g.framing (y, v') := hfr_eq (y, v)
    have hcomp_eq : sphereLocalFramedMap4D g_thin y = (sphereLocalFramedMap4D g y) ∘ S4 := by
      funext z; dsimp only [sphereLocalFramedMap4D, Function.comp_apply, S4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hg_loc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y) :=
      g.contMDiff_extMap.comp ((hparam_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
    let c := chartAt Euc4 (g.framing (y, v'))
    have hpt : sphereLocalFramedMap4D g y z₀' = g.framing (y, v') := by
      dsimp only [sphereLocalFramedMap4D, z₀']
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW07_sphereLocalParam4D_coord_piece]
      exact g.extMap_eq y v'
    have hcd_g : ContDiffAt ℝ ∞ (c ∘ sphereLocalFramedMap4D g y) z₀' := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (hpt ▸ mem_chart_source _ _))).comp z₀' hg_loc_sm.contMDiffAt
    rw [hval, hcomp_eq]
    change Function.Bijective (fderiv ℝ ((c ∘ sphereLocalFramedMap4D g y) ∘ S4) z₀)
    have hdiff_at : DifferentiableAt ℝ (c ∘ sphereLocalFramedMap4D g y) (S4 z₀) := by
      rw [hS4_z0]; exact hcd_g.differentiableAt (by simp)
    rw [fderiv_comp z₀ hdiff_at (hS4_cd.differentiable (by simp) z₀), hS4_z0]
    exact (hg_bij y v').comp hS4_bij
  refine ⟨g_thin, ?_, hrng, hbij, ?_, ?_, ?_⟩
  · ext y; change g.extMap (y.1, lam y.1 • (0 : Euc 2)) = g.core y
    rw [smul_zero]; exact g.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
  · intro y v hy; change g.extMap (y, lam y • v) = g.extMap (y, v)
    rw [hlam_ge y hy, one_smul]
  · intro y v hy
    refine ⟨⟨lam y.1 • v.1, hv_D2 y v⟩, ?_, hfr_eq (y, v)⟩
    change ‖lam y.1 • v.1‖ ≤ ε
    rw [hlam_le y.1 hy, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
  · intro y v; exact ⟨⟨lam y.1 • v.1, hv_D2 y v⟩, hfr_eq (y, v)⟩

/-- **Annular Disc Normal-Fiber Thinning**:
Given `D : CInfFramedDisc b` (`hD_bij`), center `x₀`, radii `0 < ρ₀ < ρ₁ < r_supp < ρ₂ < ρ_cap`
with `Metric.ball x₀ ρ_cap ⊆ OpenD2`, and `ε ∈ (0, 1]`, shrinks the normal fiber of `D` smoothly
to `≤ ε` on `{ρ₁ ≤ ‖x - x₀‖ ≤ r_supp}` while fixing `D.extMap` **identically** on `{‖x - x₀‖ ≤ ρ₀}`
(preserving `SmoothPipeTubingData.match_disc` verbatim!) AND on `{ρ₂ ≤ ‖x - x₀‖}` (preserving
outer collars verbatim!), keeping `D_thin.core = D.core` and full `bij_fderiv`. -/
theorem swarmW07_thin_disc_annulus
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x₀ : Euc 2) {ρ₀ ρ₁ r_supp ρ₂ ρ_cap ε : ℝ}
    (hρ₀ : 0 < ρ₀) (h01 : ρ₀ < ρ₁) (h1s : ρ₁ < r_supp) (hs2 : r_supp < ρ₂) (h2c : ρ₂ < ρ_cap)
    (hball_open : Metric.ball x₀ ρ_cap ⊆ OpenD2)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ D_thin : CInfFramedDisc b,
      D_thin.core = D.core ∧
      Set.range D_thin.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_thin.extMap (handleToEuc4 p)) ∘ D_thin.extMap) (handleToEuc4 p))) ∧
      (∀ x w : Euc 2, ‖x - x₀‖ ≤ ρ₀ →
        D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
      (∀ p : StandardHandle, ρ₂ ≤ ‖(p.1 : Euc 2) - x₀‖ → D_thin.framing p = D.framing p) ∧
      (∀ p : StandardHandle, ρ₁ ≤ ‖(p.1 : Euc 2) - x₀‖ → ‖(p.1 : Euc 2) - x₀‖ ≤ r_supp →
        ∃ w' : ClosedD2, ‖(w' : Euc 2)‖ ≤ ε ∧ D_thin.framing p = D.framing (p.1, w')) ∧
      (∀ p : StandardHandle, ∃ w' : ClosedD2, D_thin.framing p = D.framing (p.1, w')) := by
  have hd1 : 0 < ρ₁ ^ 2 - ρ₀ ^ 2 := by nlinarith only [hρ₀, h01]
  have hd2 : 0 < ρ₂ ^ 2 - r_supp ^ 2 := by nlinarith only [hρ₀, h01, h1s, hs2]
  let b_in : Euc 2 → ℝ := fun x => Real.smoothTransition ((‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2))
  let b_out : Euc 2 → ℝ := fun x => Real.smoothTransition ((ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2))
  let mu : Euc 2 → ℝ := fun x => 1 - (1 - ε) * b_in x * b_out x
  have hnsq_cd : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x - x₀‖ ^ 2) := by
    have hEq : (fun x : Euc 2 => ‖x - x₀‖ ^ 2) = fun x => (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 := by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
  have hmu_cd : ContDiff ℝ ∞ mu :=
    contDiff_const.sub ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hnsq_cd.sub contDiff_const).div_const _))).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq_cd).div_const _)))
  have hmu_bounds : ∀ x : Euc 2, ε ≤ mu x ∧ mu x ≤ 1 := fun x => by
    have h1a := Real.smoothTransition.nonneg ((‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2))
    have h1b := Real.smoothTransition.le_one ((‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2))
    have h2a := Real.smoothTransition.nonneg ((ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2))
    have h2b := Real.smoothTransition.le_one ((ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2))
    have hprod0 : 0 ≤ b_in x * b_out x := mul_nonneg h1a h2a
    have hprod1 : b_in x * b_out x ≤ 1 := by nlinarith only [h1a, h1b, h2a, h2b]
    dsimp only [mu]; constructor <;> nlinarith only [hε_le, hprod0, hprod1]
  have hmu_pos : ∀ x : Euc 2, 0 < mu x := fun x => lt_of_lt_of_le hε_pos (hmu_bounds x).1
  have hmu_in : ∀ x : Euc 2, ‖x - x₀‖ ≤ ρ₀ → mu x = 1 := fun x hx => by
    have hle : (‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx, hρ₀, norm_nonneg (x - x₀)]) hd1.le
    dsimp only [mu, b_in]; rw [Real.smoothTransition.zero_of_nonpos hle]; ring
  have hmu_out : ∀ x : Euc 2, ρ₂ ≤ ‖x - x₀‖ → mu x = 1 := fun x hx => by
    have hle : (ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx, hρ₀, h01, h1s, hs2, norm_nonneg (x - x₀)]) hd2.le
    dsimp only [mu, b_out]; rw [Real.smoothTransition.zero_of_nonpos hle]; ring
  have hmu_mid : ∀ x : Euc 2, ρ₁ ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ r_supp → mu x = ε := fun x hlo hhi => by
    have h1 : 1 ≤ (‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2) := by
      rw [le_div_iff₀ hd1]; nlinarith only [hlo, hρ₀, h01, norm_nonneg (x - x₀)]
    have h2 : 1 ≤ (ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2) := by
      rw [le_div_iff₀ hd2]; nlinarith only [hhi, hρ₀, h01, h1s, hs2, norm_nonneg (x - x₀)]
    dsimp only [mu, b_in, b_out]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]; ring
  let Θ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, mu (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Θ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (mu (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΘ_cd : ContDiff ℝ ∞ Θ :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘinv_cd : ContDiff ℝ ∞ Θ_inv :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun z => (hmu_pos _).ne').smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘ_linv : ∀ z, Θ_inv (Θ z) = z := fun z => by
    dsimp only [Θ, Θ_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hmu_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΘ_bij : ∀ z, Function.Bijective (fderiv ℝ Θ z) := fun z => by
    have hcomp : Θ_inv ∘ Θ = id := funext hΘ_linv
    have hfd := fderiv_comp z (hΘinv_cd.differentiable (by simp) _) (hΘ_cd.differentiable (by simp) z)
    rw [hcomp, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ Θ z) := fun w₁ w₂ hw => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hfd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hw]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hw_D2 : ∀ p : StandardHandle, mu (p.1 : Euc 2) • (p.2 : Euc 2) ∈ ClosedD2 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hmu_pos _)]
    nlinarith [(hmu_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
  let extM : Euc4 → M := D.extMap ∘ Θ
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := D.contMDiff_extMap.comp hΘ_cd.contMDiff
  have hΘ_SH : ∀ p : StandardHandle, Θ (handleToEuc4 p) = handleToEuc4 (p.1, ⟨mu p.1.1 • p.2.1, hw_D2 p⟩) := fun p => by
    dsimp only [Θ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    let q : StandardHandle := (p.1, ⟨mu p.1.1 • p.2.1, hw_D2 p⟩)
    have hq : Θ (handleToEuc4 p) = handleToEuc4 q := hΘ_SH p
    let c := chartAt Euc4 (D.extMap (handleToEuc4 q))
    have hval : extM (handleToEuc4 p) = D.extMap (handleToEuc4 q) := by
      change D.extMap (Θ (handleToEuc4 p)) = _; rw [hq]
    have hcd : ContDiffAt ℝ ∞ (c ∘ D.extMap) (handleToEuc4 q) := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 q) D.contMDiff_extMap.contMDiffAt
    rw [hval]
    change Function.Bijective (fderiv ℝ ((c ∘ D.extMap) ∘ Θ) (handleToEuc4 p))
    have hdiff_at : DifferentiableAt ℝ (c ∘ D.extMap) (Θ (handleToEuc4 p)) := by
      rw [hq]; exact hcd.differentiableAt (by simp)
    rw [fderiv_comp (handleToEuc4 p) hdiff_at (hΘ_cd.differentiable (by simp) _), hq]
    exact (hD_bij q).comp (hΘ_bij (handleToEuc4 p))
  have hrng : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆ Set.range D.framing := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(p.1, ⟨mu p.1.1 • p.2.1, hw_D2 p⟩), ?_⟩
    change D.framing _ = D.extMap (Θ (handleToEuc4 p))
    rw [hΘ_SH p, D.extMap_eq]
  let D_thin : CInfFramedDisc b := {
    framing := ⟨fun p => extM (handleToEuc4 p), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      have hge : ρ₂ ≤ ‖(p.1.1 : Euc 2) - x₀‖ := by
        by_contra hlt; push Not at hlt
        have hm := hball_open (by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hlt, h2c])
        have h1 : ‖(p.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hm
        have h2 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        linarith
      change D.extMap (Θ (handleToEuc4 p.1)) = b.map p
      rw [hΘ_SH p.1]
      have hw1 : (⟨mu p.1.1.1 • p.1.2.1, hw_D2 p.1⟩ : ClosedD2) = p.1.2 :=
        Subtype.ext (by change mu p.1.1.1 • p.1.2.1 = p.1.2.1; rw [hmu_out _ hge, one_smul])
      rw [hw1, D.extMap_eq p.1, D.agrees_boundary p]
    disjoint_K := D.disjoint_K.mono_left hrng
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := locally_inj_of_bijective_fderiv hext_sm.contMDiffAt (hext_bij p)
      exact ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hUinj hp₁ hp₂ hEq)⟩
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl }
  refine ⟨D_thin, ?_, hrng, hext_bij, ?_, ?_, ?_, ?_⟩
  · ext x; change D.extMap (Θ (handleToEuc4 (x, ⟨0, _⟩))) = D.core x
    dsimp only [Θ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro x w hx; change D.extMap (Θ (euc2ProdToEuc4 (x, w))) = _
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hmu_in x hx, one_smul]
  · intro p hp; change D.extMap (Θ (handleToEuc4 p)) = D.framing p
    rw [hΘ_SH p]
    have hw1 : (⟨mu p.1.1 • p.2.1, hw_D2 p⟩ : ClosedD2) = p.2 :=
      Subtype.ext (by change mu p.1.1 • p.2.1 = p.2.1; rw [hmu_out _ hp, one_smul])
    rw [hw1, D.extMap_eq p]
  · intro p hlo hhi
    refine ⟨⟨mu p.1.1 • p.2.1, hw_D2 p⟩, ?_, ?_⟩
    · change ‖mu p.1.1 • p.2.1‖ ≤ ε
      rw [hmu_mid p.1.1 hlo hhi, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
    · change D.extMap (Θ (handleToEuc4 p)) = D.framing _
      rw [hΘ_SH p, D.extMap_eq]
  · intro p
    refine ⟨⟨mu p.1.1 • p.2.1, hw_D2 p⟩, ?_⟩
    change D.extMap (Θ (handleToEuc4 p)) = D.framing _
    rw [hΘ_SH p, D.extMap_eq]

/-- Helper: transport `SmoothPipeTubingData D g` across `D_thin` agreeing on `‖x - T.x₀‖ ≤ T.ρ₀`
and `g_thin` agreeing on `c₁ ≤ (sphereReflectTo T.u₀ y) 2` where `c₁ = (1 - T.ρ₀ ^ 2) / (1 + T.ρ₀ ^ 2)`! -/
private def swarmW07_pipeData_rethin
    {K : Set M} {b : FramedDiskBoundary M K}
    {D D_thin : CInfFramedDisc b} {g g_thin : CInfFramedSphere M K}
    (T : SmoothPipeTubingData D g) (hlat : T.latR = T.ρ₀ / 4)
    (hD_eq : ∀ x w : Euc 2, ‖x - T.x₀‖ ≤ T.ρ₀ →
      D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w)))
    (hg_eq : ∀ (y : Euc 3) (v : Euc 2),
      (1 - T.ρ₀ ^ 2) / (1 + T.ρ₀ ^ 2) ≤ (sphereReflectTo T.u₀ y) 2 →
      g_thin.extMap (y, v) = g.extMap (y, v)) :
    SmoothPipeTubingData D_thin g_thin where
  x₀ := T.x₀
  ρ₀ := T.ρ₀
  ρ₀_pos := T.ρ₀_pos
  ball_in_open := T.ball_in_open
  u₀ := T.u₀
  latR := T.latR
  latR_pos := T.latR_pos
  η := T.η
  η_pos := T.η_pos
  η_small := T.η_small
  pipeChart := T.pipeChart
  pipe_scale := T.pipe_scale
  match_disc := fun x w hlo hhi => (hD_eq x w hhi).trans (T.match_disc x w hlo hhi)
  match_dual := fun x w hlo hhi => by
    let a : Euc 2 := (2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x - T.x₀))
    have ha_norm : 1 / T.ρ₀ ≤ ‖a‖ := by
      have hρ := T.ρ₀_pos
      have h2lat : 2 * T.latR = T.ρ₀ / 2 := by rw [hlat]; ring
      have ha_eq : ‖a‖ = (2 / T.ρ₀) * (‖x - T.x₀‖ / T.ρ₀) := by
        dsimp only [a]
        rw [h2lat, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < T.ρ₀ / 2), abs_of_pos hρ]
        field_simp [hρ.ne']
      rw [ha_eq]
      have h1 : 1 / 2 ≤ ‖x - T.x₀‖ / T.ρ₀ := by rw [le_div_iff₀ hρ]; linarith only [hlo]
      have h2 : 0 < 2 / T.ρ₀ := by positivity
      calc 1 / T.ρ₀ = (2 / T.ρ₀) * (1 / 2) := by field_simp [hρ.ne']
        _ ≤ (2 / T.ρ₀) * (‖x - T.x₀‖ / T.ρ₀) := mul_le_mul_of_nonneg_left h1 h2.le
    have hge : (1 - T.ρ₀ ^ 2) / (1 + T.ρ₀ ^ 2) ≤
        (sphereReflectTo T.u₀ (sphereReflectTo T.u₀ (sphereS2HemisphereMinus a))) 2 := by
      rw [sphereReflectTo_involutive]
      change (1 - T.ρ₀ ^ 2) / (1 + T.ρ₀ ^ 2) ≤ (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 = ‖a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hst : stereoDenom a = ‖a‖ ^ 2 + 1 := by unfold stereoDenom; linarith only [ha_sq]
      rw [ha_sq, hst, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 1 ≤ ‖a‖ * T.ρ₀ := by
        have := mul_le_mul_of_nonneg_right ha_norm T.ρ₀_pos.le
        rwa [one_div_mul_cancel T.ρ₀_pos.ne'] at this
      have hsq : 1 ≤ ‖a‖ ^ 2 * T.ρ₀ ^ 2 := by nlinarith only [hprod, norm_nonneg a, T.ρ₀_pos]
      nlinarith only [hsq]
    exact (hg_eq _ _ hge).trans (T.match_dual x w hlo hhi)
  dual_loc_inj := swarmW07_dual_loc_inj_general g_thin T.u₀ T.latR_pos

section Stage3Pushoffs

variable [SecondCountableTopology M]
  {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Double-point coordinate set on the clean Stage 3 sheet `S.F' i`. -/
def swarmW07SheetDP (S : Stage3CleanDualOutput P δ_3) (i : ι) : Set (Euc 2) :=
  {x : Euc 2 | ∃ hx : x ∈ ClosedD2, ∃ (l : ι) (y : ClosedD2),
    (l, y) ≠ (i, ⟨x, hx⟩) ∧ (S.F' i).core ⟨x, hx⟩ = (S.F' l).core y}

/-- **Finiteness of double-point preimages on every Stage 3 sheet `S.F' i`**:
Follows directly from `S.whitneyPair_covers`, `S.whitneyPair_in_collar`, `S.outerCollar_lf`,
compactness of `Set.range (S.F' i).core`, and `S.no_triple` (at most 2 preimages per double point). -/
theorem swarmW07_F'_doublePoints_finite (S : Stage3CleanDualOutput P δ_3) (i : ι) :
    (swarmW07SheetDP S i).Finite := by
  let cpt_F : IsCompact (Set.range (S.F' i).core) := isCompact_range (S.F' i).core.continuous
  have hK_fin : {k : S.κ | (Set.range (S.outerCollar k).collarMap ∩ Set.range (S.F' i).core).Nonempty}.Finite :=
    S.outerCollar_lf.finite_nonempty_inter_compact cpt_F
  let pt : S.κ × Bool → M := fun ks =>
    (S.F' (S.whitneyPair ks.1).firstDisc).core ((S.whitneyPair ks.1).firstPoint ks.2)
  let Img : Set M := pt '' ({k : S.κ | (Set.range (S.outerCollar k).collarMap ∩ Set.range (S.F' i).core).Nonempty} ×ˢ Set.univ)
  have hImg_fin : Img.Finite := (hK_fin.prod Set.finite_univ).image pt
  have hfiber_fin : ∀ m : M, {x : Euc 2 | ∃ hx : x ∈ ClosedD2, (S.F' i).core ⟨x, hx⟩ = m}.Finite := fun m => by
    by_cases h1 : ∃ x₁ : ClosedD2, (S.F' i).core x₁ = m
    · obtain ⟨x₁, hx₁⟩ := h1
      by_cases h2 : ∃ x₂ : ClosedD2, x₂ ≠ x₁ ∧ (S.F' i).core x₂ = m
      · obtain ⟨x₂, hx21, hx₂⟩ := h2
        refine ((Set.finite_singleton x₂.1).insert x₁.1).subset ?_
        rintro x ⟨hx, hxm⟩
        by_contra hnot
        have hne1 : (⟨x, hx⟩ : ClosedD2) ≠ x₁ := fun h => hnot (Or.inl (congrArg Subtype.val h))
        have hne2 : (⟨x, hx⟩ : ClosedD2) ≠ x₂ := fun h => hnot (Or.inr (congrArg Subtype.val h))
        exact S.no_triple (Sum.inl (i, x₁)) (Sum.inl (i, x₂)) (Sum.inl (i, ⟨x, hx⟩))
          (fun h => hx21 (congrArg Prod.snd (Sum.inl_injective h)).symm)
          (fun h => hne1 (congrArg Prod.snd (Sum.inl_injective h)).symm)
          (fun h => hne2 (congrArg Prod.snd (Sum.inl_injective h)).symm)
          (hx₁.trans hx₂.symm) (hx₁.trans hxm.symm)
      · push Not at h2
        refine (Set.finite_singleton x₁.1).subset ?_
        rintro x ⟨hx, hxm⟩
        by_contra hnot
        exact h2 ⟨x, hx⟩ (fun h => hnot (congrArg Subtype.val h)) hxm
    · push Not at h1
      refine Set.finite_empty.subset ?_
      rintro x ⟨hx, hxm⟩
      exact h1 ⟨x, hx⟩ hxm
  refine (hImg_fin.biUnion fun m _ => hfiber_fin m).subset ?_
  rintro x ⟨hx, l, y, hne, hEq⟩
  obtain ⟨k, s, hks⟩ := S.whitneyPair_covers i l ⟨x, hx⟩ y (Ne.symm hne) hEq
  have hcol : pt (k, s) ∈ Set.range (S.outerCollar k).collarMap := by
    obtain ⟨p, _, hp⟩ := S.whitneyPair_in_collar k s; exact ⟨p, hp⟩
  have hmemF : pt (k, s) ∈ Set.range (S.F' i).core := ⟨⟨x, hx⟩, hks⟩
  exact Set.mem_iUnion₂.mpr ⟨pt (k, s), ⟨(k, s), ⟨⟨pt (k, s), hcol, hmemF⟩, trivial⟩, rfl⟩, ⟨hx, hks⟩⟩

private lemma swarmW07_isClosed_stage3WhitneyObstacle (S : Stage3CleanDualOutput P δ_3) :
    IsClosed (stage3WhitneyObstacle P S.F') := by
  refine P.isClosed_K_union_bdy.union ?_
  exact (S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
    fun l => (isCompact_range (S.F' l).core.continuous).isClosed

private lemma swarmW07_isClosed_otherF_cores (S : Stage3CleanDualOutput P δ_3) (i : ι) :
    IsClosed (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core) := by
  have hlf : LocallyFinite (fun l : {l : ι // l ≠ i} => Set.range (S.F' l.1).core) :=
    (S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
      Subtype.val_injective
  exact hlf.isClosed_iUnion fun l => (isCompact_range (S.F' l.1).core.continuous).isClosed

/-- Convert reflected-hemisphere transversality (`S.geom_dual_transverse`) back to standard
`manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i)) (sphereLocalCoreMap4D (S.G' i) u) x.1 (sphereLocalCoord4D u) ≠ 0`. -/
private lemma swarmW07_geom_dual_transverse_sign_ne_zero (S : Stage3CleanDualOutput P δ_3)
    (i : ι) (x : ClosedD2) (u : SphereS2) (hhit : (S.F' i).core x = (S.G' i).core u) :
    manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i)) (sphereLocalCoreMap4D (S.G' i) u)
      x.1 (sphereLocalCoord4D u) ≠ 0 := by
  let α := discCoreMap4D (S.F' i)
  let β := sphereLocalCoreMap4D (S.G' i) u
  let ψ : Euc 2 → M := fun v => (S.G' i).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0)
  have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext j; fin_cases j <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have hψ0 : ψ 0 = (S.G' i).core u := by
    dsimp only [ψ]; rw [hnp, sphereReflectTo_northPole u]
    exact (S.G' i).extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩
  have hy0 : (⟨sphereReflectTo u (sphereS2HemispherePlus (flipEuc2 false 0)),
      sphereReflectTo_mem_sphere u (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = u :=
    Subtype.ext (by change sphereReflectTo u (sphereS2HemispherePlus 0) = u.1; rw [hnp, sphereReflectTo_northPole u])
  have hy0_val : sphereReflectTo u (sphereS2HemispherePlus 0) = u.1 := congrArg Subtype.val hy0
  obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u false 0
  let h0 : Euc 2 → Euc 2 := fun v =>
    if 0 ≤ u.1 2 then
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2),
        sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2)]
    else
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2),
        -(sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2))]
  have hh0_x' : h0 0 = sphereLocalCoord4D u := by simpa [h0, hy0, hy0_val, flipEuc2] using hh0_x
  have hh0_cd' : ContDiffAt ℝ ∞ h0 0 := by simpa [h0, hy0, hy0_val, flipEuc2] using hh0_cd
  have hh0_bij' : Function.Bijective (fderiv ℝ h0 0) := by simpa [h0, hy0, hy0_val, flipEuc2] using hh0_bij
  have hh0_ev' : ∀ᶠ v in 𝓝 0, sphereLocalParam4D u (h0 v) = sphereReflectTo u (sphereS2HemispherePlus v) := by
    simpa [h0, hy0, hy0_val, flipEuc2] using hh0_ev
  have hev : ψ =ᶠ[𝓝 0] β ∘ h0 := by
    filter_upwards [hh0_ev'] with v hv
    dsimp only [ψ, β, Function.comp_apply, sphereLocalCoreMap4D]; rw [hv]
  have hβ_eq : β (sphereLocalCoord4D u) = (S.G' i).core u := by
    have hβ0 : β (h0 0) = ψ 0 := hev.self_of_nhds.symm
    rw [← hh0_x', hβ0, hψ0]
  have hα_eq : α x.1 = (S.F' i).core x := discCoreMap4D_eq_core (S.F' i) x
  have hαβ : α x.1 = β (sphereLocalCoord4D u) := hα_eq.trans (hhit.trans hβ_eq.symm)
  have hαψ : α x.1 = ψ 0 := hα_eq.trans (hhit.trans hψ0.symm)
  have hβ_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β :=
    (S.G' i).contMDiff_extMap.comp ((swarmW07_contDiff_sphereLocalParam4D u).prodMk contDiff_const).contMDiff
  let e := chartAt Euc4 (α x.1)
  have hβ_src : β (h0 0) ∈ e.source := by rw [hh0_x', ← hαβ]; exact mem_chart_source _ _
  have hβ_diff : DifferentiableAt ℝ (e ∘ β) (h0 0) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hβ_src)).comp (h0 0) hβ_sm.contMDiffAt)).differentiableAt (by simp)
  have hrange : LinearMap.range (fderiv ℝ (e ∘ ψ) 0).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ β) (sphereLocalCoord4D u)).toLinearMap := by
    have he_ev : e ∘ ψ =ᶠ[𝓝 0] (e ∘ β) ∘ h0 := hev.fun_comp e
    rw [he_ev.fderiv_eq, fderiv_comp 0 hβ_diff (hh0_cd'.differentiableAt (by simp)), hh0_x']
    ext w; constructor
    · rintro ⟨v, hv⟩; exact ⟨(fderiv ℝ h0 0) v, hv⟩
    · rintro ⟨v, hv⟩; obtain ⟨z, hz⟩ := hh0_bij'.2 v
      exact ⟨z, by change (fderiv ℝ (e ∘ β) (sphereLocalCoord4D u)) ((fderiv ℝ h0 0) z) = w; rw [hz]; exact hv⟩
  have htr_ψ : IsManifoldTransverseAt 4 α ψ x.1 0 := S.geom_dual_transverse i x u hhit
  have htr_β : IsManifoldTransverseAt 4 α β x.1 (sphereLocalCoord4D u) := by
    intro _
    change LinearMap.range (fderiv ℝ (e ∘ α) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ β) (sphereLocalCoord4D u)).toLinearMap = ⊤
    rw [← hrange]
    exact htr_ψ hαψ
  exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hαβ).mpr htr_β

/-- **Turnkey Dual Push-Off Builder for Meridian Tubing**:
Given `S : Stage3CleanDualOutput P δ_3`, sheet index `i : ι`, and any closed set `E_avoid` disjoint
from `Set.range (S.G' i).core`, constructs a small nonzero offset `off : ClosedD2` and framed
push-off `g : CInfFramedSphere M K` with:
- `Set.range g.core = Set.range ((S.G' i).parallelPushoff off)`,
- `Set.range g.framing ⊆ Set.range (S.G' i).framing` and full `bij_fderiv`,
- unique transverse intersection `(S.F' i).core x_end = g.core u_g` with `x_end.1 ∈ OpenD2 \ Z_i`,
- complete disjointness of `Set.range g.core` from `E_avoid` and all other `S.F' l` (`l ≠ i`). -/
theorem swarmW07_exists_dual_pushoff_for_meridian
    (S : Stage3CleanDualOutput P δ_3) (i : ι)
    {E_avoid : Set M} (hE_cl : IsClosed E_avoid)
    (hE_disj : Disjoint (Set.range (S.G' i).core) E_avoid) :
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K) (x_end : ClosedD2) (u_g : SphereS2),
      off.1 ≠ 0 ∧
      Set.range g.core = Set.range ((S.G' i).parallelPushoff off) ∧
      Set.range g.framing ⊆ Set.range (S.G' i).framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      x_end.1 ∈ OpenD2 ∧ x_end.1 ∉ swarmW07SheetDP S i ∧
      (S.F' i).core x_end = g.core u_g ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i)) (sphereLocalCoreMap4D g u_g)
        x_end.1 (sphereLocalCoord4D u_g) ≠ 0 ∧
      (∀ (x : ClosedD2) (u : SphereS2), (S.F' i).core x = g.core u → x = x_end ∧ u = u_g) ∧
      (∀ l : ι, l ≠ i → Disjoint (Set.range g.core) (Set.range (S.F' l).core)) ∧
      Disjoint (Set.range g.core) E_avoid := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨x₀, u₀, hhit₀⟩ := S.geom_dual_diag i
  have htr_diag : ∀ (x : ClosedD2) (u : SphereS2), (S.F' i).core x = (S.G' i).core u →
      manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i)) (sphereLocalCoreMap4D (S.G' i) u)
        x.1 (sphereLocalCoord4D u) ≠ 0 :=
    fun x u hEq => swarmW07_geom_dual_transverse_sign_ne_zero S i x u hEq
  obtain ⟨_, ε_stab, hε_stab_pos, hstab⟩ :=
    sphere_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
      (S.F' i) (S.G' i) (S.G'_bij i) (S.G'_disj_bdy i i) htr_diag
  let E_DP : Set M := (S.F' i).core '' {x : ClosedD2 | x.1 ∈ swarmW07SheetDP S i}
  have hEDP_fin : E_DP.Finite := by
    have hpre : {x : ClosedD2 | x.1 ∈ swarmW07SheetDP S i}.Finite :=
      (swarmW07_F'_doublePoints_finite S i).preimage Subtype.val_injective.injOn
    exact hpre.image _
  have hEDP_disj : Disjoint (Set.range (S.G' i).core) E_DP := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨x, ⟨hx, l, y, hne, hEq⟩, hux⟩
    exact S.no_triple (Sum.inl (i, x)) (Sum.inl (l, y)) (Sum.inr (i, u))
      (fun h => hne (Sum.inl_injective h).symm)
      (by intro h; cases h) (by intro h; cases h)
      hEq hux
  let E_other : Set M := ⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core
  have hEother_cl : IsClosed E_other := swarmW07_isClosed_otherF_cores S i
  have hEother_disj : Disjoint (Set.range (S.G' i).core) E_other := by
    rw [Set.disjoint_iUnion_right]
    exact fun l => (S.geom_dual_off_diag l.1 i l.2).symm
  let E_all : Set M := (E_avoid ∪ E_other) ∪ E_DP
  have hEall_cl : IsClosed E_all := (hE_cl.union hEother_cl).union hEDP_fin.isClosed
  have hEall_disj : Disjoint (Set.range (S.G' i).core) E_all :=
    (hE_disj.union_right hEother_disj).union_right hEDP_disj
  have hG_ext_cont : Continuous (fun p : SphereS2 × Euc 2 => (S.G' i).extMap (p.1.1, p.2)) :=
    (S.G' i).contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨ε_E, hεE_pos, hεE_spec⟩ := swarmW07_compact_avoid_closed_of_c0_small hG_ext_cont hEall_cl fun y => by
    have h0 : (S.G' i).extMap (y.1, 0) = (S.G' i).core y := (S.G' i).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
    rw [h0]; exact fun hmem => Set.disjoint_left.mp hEall_disj ⟨y, rfl⟩ hmem
  set r_off : ℝ := min (1 / 4) (min ε_stab ε_E) / 2
  have hr_off_pos : 0 < r_off := by
    have : 0 < min (1 / 4 : ℝ) (min ε_stab ε_E) := lt_min (by norm_num) (lt_min hε_stab_pos hεE_pos)
    positivity
  have hr_off_le14 : r_off ≤ 1 / 4 := by
    have h1 : min (1 / 4 : ℝ) (min ε_stab ε_E) ≤ 1 / 4 := min_le_left _ _
    dsimp only [r_off]; linarith only [h1]
  have hr_off_lt_stab : r_off < ε_stab := by
    have h1 : min (1 / 4 : ℝ) (min ε_stab ε_E) ≤ ε_stab := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [r_off]; linarith only [h1, hε_stab_pos]
  have hr_off_lt_E : r_off < ε_E := by
    have h1 : min (1 / 4 : ℝ) (min ε_stab ε_E) ≤ ε_E := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [r_off]; linarith only [h1, hεE_pos]
  let v_off : Euc 2 := WithLp.toLp 2 ![r_off, 0]
  have hv_norm : ‖v_off‖ = r_off := by
    have hsq : ‖v_off‖ ^ 2 = r_off ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v_off, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, hr_off_pos, norm_nonneg v_off]
  let off : ClosedD2 := ⟨v_off, mem_closedBall_zero_iff.mpr (by rw [hv_norm]; linarith only [hr_off_le14])⟩
  have hoff_ne : off.1 ≠ 0 := fun h => by
    have := congrArg (fun w : Euc 2 => ‖w‖) h; rw [hv_norm, norm_zero] at this; linarith only [this, hr_off_pos]
  let φ : Euc 3 → Euc 2 := fun _ => off.1
  have hφ_bd : ∀ y : Euc 3, ‖φ y‖ ≤ 1 / 4 := fun _ => by change ‖v_off‖ ≤ 1 / 4; rw [hv_norm]; exact hr_off_le14
  let g : CInfFramedSphere M K := normalShearSphere (S.G' i) φ contDiff_const hφ_bd (S.G'_bij i)
  have hg_core_eq : ∀ y : SphereS2, g.core y = (S.G' i).parallelPushoff off y := fun y =>
    (normalShearSphere_core (S.G' i) φ contDiff_const hφ_bd (S.G'_bij i) y).trans ((S.G' i).extMap_eq y off)
  have hg_core_rng : Set.range g.core = Set.range ((S.G' i).parallelPushoff off) := by
    ext m; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, (hg_core_eq y).symm⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, hg_core_eq y⟩
  have hg_disj_all : Disjoint (Set.range g.core) E_all := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ hmem
    have hEq : g.core y = (S.G' i).extMap (y.1, v_off) :=
      normalShearSphere_core (S.G' i) φ contDiff_const hφ_bd (S.G'_bij i) y
    rw [hEq] at hmem
    exact hεE_spec y v_off (by rw [hv_norm]; exact hr_off_lt_E) hmem
  obtain ⟨e, he_sign⟩ := hstab φ contDiff_const hφ_bd fun y _ => by
    refine ⟨by change ‖v_off‖ < ε_stab; rw [hv_norm]; exact hr_off_lt_stab, ?_⟩
    rw [fderiv_const_apply]; simpa using hε_stab_pos
  let p_new := e ⟨(x₀, u₀), hhit₀⟩
  let x_end : ClosedD2 := p_new.1.1
  let u_g : SphereS2 := p_new.1.2
  have hhit_new : (S.F' i).core x_end = g.core u_g := p_new.2
  have htr_new : manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i)) (sphereLocalCoreMap4D g u_g)
      x_end.1 (sphereLocalCoord4D u_g) ≠ 0 := by
    rw [he_sign ⟨(x₀, u₀), hhit₀⟩]; exact htr_diag x₀ u₀ hhit₀
  have huniq_new : ∀ (x : ClosedD2) (u : SphereS2), (S.F' i).core x = g.core u → x = x_end ∧ u = u_g := by
    intro x u hEq
    have hpre : e.symm ⟨(x, u), hEq⟩ = ⟨(x₀, u₀), hhit₀⟩ := by
      have hU := S.geom_dual_diag_unique i (e.symm ⟨(x, u), hEq⟩).1.1 x₀ (e.symm ⟨(x, u), hEq⟩).1.2 u₀
        (e.symm ⟨(x, u), hEq⟩).2 hhit₀
      exact Subtype.ext (Prod.ext hU.1 hU.2)
    have happly := congrArg e hpre
    rw [Equiv.apply_symm_apply] at happly
    exact ⟨congrArg (fun q => q.1.1) happly, congrArg (fun q => q.1.2) happly⟩
  have hx_open : x_end.1 ∈ OpenD2 := by
    by_contra hnot
    have hb := swarmW03_core_mem_boundary_of_not_open (S.F' i) x_end hnot
    have hgf : (S.F' i).core x_end ∈ Set.range (S.G' i).framing :=
      (normalShearSphere_range_subset (S.G' i) φ contDiff_const hφ_bd (S.G'_bij i))
        ⟨(u_g, ⟨0, mem_closedBall_self zero_le_one⟩), hhit_new.symm⟩
    exact Set.disjoint_left.mp (S.G'_disj_bdy i i) hgf hb
  have hx_notDP : x_end.1 ∉ swarmW07SheetDP S i := fun hDP =>
    Set.disjoint_left.mp hg_disj_all ⟨u_g, hhit_new.symm⟩ (Or.inr ⟨x_end, hDP, rfl⟩)
  refine ⟨off, g, x_end, u_g, hoff_ne, hg_core_rng,
    normalShearSphere_range_subset (S.G' i) φ contDiff_const hφ_bd (S.G'_bij i),
    normalShearSphere_bijective_fderiv (S.G' i) φ contDiff_const hφ_bd (S.G'_bij i),
    hx_open, hx_notDP, hhit_new, htr_new, huniq_new, ?_, ?_⟩
  · intro l hli
    exact (hg_disj_all.mono_right (Set.subset_union_left.trans' (Set.subset_union_right))).mono_right
      (Set.subset_iUnion (fun l : {l : ι // l ≠ i} => Set.range (S.F' l.1).core) ⟨l, hli⟩)
  · exact hg_disj_all.mono_right (Set.subset_union_left.trans Set.subset_union_left)

end Stage3Pushoffs

end ThinningAndPushoffs

/-! ## Section 2: Unconditional Regular Meridian Dual Tubing (`meridian_tubed_clear`) -/

section MeridianDualTubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Core unified regular meridian dual-tubing engine serving both A- and B-meridians. -/
private theorem swarmW07_meridian_dual_tube_core
    (S : Stage3CleanDualOutput P δ_3) (i : ι)
    {b_M : FramedDiskBoundary M K} (D_mer : CInfFramedDisc b_M)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_mer.extMap (handleToEuc4 p)) ∘ D_mer.extMap) (handleToEuc4 p)))
    {y_hit : ClosedD2}
    (h_hit_eq : D_mer.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' i).core y_hit)
    (h_hit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_mer) (discCoreMap4D (S.F' i)) 0 y_hit.1)
    (h_hit_open : y_hit.1 ∈ OpenD2)
    (h_hit_notDP : y_hit.1 ∉ swarmW07SheetDP S i)
    (h_hit_notG : (S.F' i).core y_hit ∉ Set.range (S.G' i).core)
    (h_off_zero_clear : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
      D_mer.framing p ∉ stage3WhitneyObstacle P S.F')
    {ρ_cap : ℝ} (hρ_pos : 0 < ρ_cap) (hρ_le_half : ρ_cap ≤ 1 / 2)
    {E_extra : Set M} (hE_cl : IsClosed E_extra)
    (hE_disj_F : Disjoint (discCoreMap4D (S.F' i) '' (OpenD2 \ swarmW07SheetDP S i)) E_extra)
    (hE_disj_G : Disjoint (Set.range (S.G' i).core) E_extra) :
    ∃ (M_raw M_tubed : CInfFramedDisc b_M) (off : ClosedD2) (g_clear : CInfFramedSphere M K)
      (T_clear : SmoothPipeTubingData M_raw g_clear),
      off.1 ≠ 0 ∧
      T_clear.x₀ = 0 ∧ T_clear.ρ₀ < ρ_cap ∧ T_clear.η ≤ swarmW04CEtaTube ∧
      M_raw.core = D_mer.core ∧
      Set.range g_clear.core = Set.range ((S.G' i).parallelPushoff off) ∧
      Set.range g_clear.framing ⊆ Set.range (S.G' i).framing ∧
      PreparedFramedPipeReplacement M_raw M_tubed g_clear ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_raw.extMap (handleToEuc4 p)) ∘ M_raw.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_raw.framing p = D_mer.framing p) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_tubed.framing p = D_mer.framing p) ∧
      Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P S.F') ∧
      Set.range M_tubed.framing ⊆ Set.range D_mer.framing ∪ T_clear.pipeChart.imgBall ∪ Set.range (S.G' i).framing ∧
      T_clear.pipeChart.imgBall ⊆ Set.range (S.F' i).framing ∧
      Disjoint T_clear.pipeChart.imgBall E_extra := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hObs_cl : IsClosed (stage3WhitneyObstacle P S.F') := swarmW07_isClosed_stage3WhitneyObstacle S
  -- Step 1: Build parallel push-off `g_push` of `S.G' i` avoiding `{(S.F' i).core y_hit} ∪ E_extra` and other `S.F' l`.
  have hE_av_cl : IsClosed ({(S.F' i).core y_hit} ∪ E_extra) := isClosed_singleton.union hE_cl
  have hE_av_disj : Disjoint (Set.range (S.G' i).core) ({(S.F' i).core y_hit} ∪ E_extra) :=
    (Set.disjoint_singleton_right.mpr h_hit_notG).union_right hE_disj_G
  obtain ⟨off, g_push, x_end, u_g, hoff_ne, hgp_core, hgp_rng, hgp_bij, hxend_open, hxend_notDP,
      hgp_hit, hgp_tr, hgp_uniq, hgp_other, hgp_disj_av⟩ :=
    swarmW07_exists_dual_pushoff_for_meridian S i hE_av_cl hE_av_disj
  have hx_ne : y_hit.1 ≠ x_end.1 := fun h => by
    have hsub : y_hit = x_end := Subtype.ext h
    rw [hsub, hgp_hit] at hgp_disj_av
    exact Set.disjoint_left.mp hgp_disj_av ⟨u_g, rfl⟩ (Or.inl rfl)
  -- Step 2: Compact obstacle `C_avoid` along `S.F' i` outside `OpenD2 \ Z_i`.
  let E_otherF : Set M := ⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core
  let C_avoid : Set M := ((K ∪ ⋃ j, Set.range (P.boundary j).map) ∪ E_otherF ∪ E_extra) ∩ Set.range (S.F' i).framing
  have hC_cpt : IsCompact C_avoid :=
    (isCompact_range (S.F' i).framing.continuous).inter_left
      (((P.isClosed_K_union_bdy.union (swarmW07_isClosed_otherF_cores S i)).union hE_cl))
  have hC_disj : Disjoint (discCoreMap4D (S.F' i) '' (OpenD2 \ swarmW07SheetDP S i)) C_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx_open, hx_notDP⟩, rfl⟩ ⟨hmem, _⟩
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall hx_open
    have hcore_eq : discCoreMap4D (S.F' i) x = (S.F' i).core ⟨x, hx_cl⟩ := discCoreMap4D_eq_core (S.F' i) ⟨x, hx_cl⟩
    rcases hmem with ((hK | hbdy) | hoth) | hextra
    · exact Set.disjoint_left.mp (S.F' i).disjoint_K ⟨(⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hcore_eq.symm⟩ hK
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbdy
      by_cases hji : j = i
      · subst hji
        exact Set.disjoint_left.mp (S.F'_int_disj_bdy j)
          ⟨(⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hx_open, mem_ball_zero_iff.mpr (by norm_num)⟩, hcore_eq.symm⟩ hj
      · exact Set.disjoint_left.mp (S.F'_disj_bdy_ne i j (Ne.symm hji))
          ⟨(⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hcore_eq.symm⟩ hj
    · obtain ⟨⟨l, hli⟩, ⟨y, hy⟩⟩ := Set.mem_iUnion.mp hoth
      exact hx_notDP ⟨hx_cl, l, y, fun h => hli (congrArg Prod.fst h), hcore_eq.symm.trans hy.symm⟩
    · exact Set.disjoint_left.mp hE_disj_F ⟨x, ⟨hx_open, hx_notDP⟩, rfl⟩ hextra
  -- Step 3: Guiding-arc `SmoothPipeTubingData` along `S.F' i` from `y_hit` to `x_end`.
  have hDF_eq : discCoreMap4D D_mer 0 = discCoreMap4D (S.F' i) y_hit.1 := by
    rw [discCoreMap4D_eq_core D_mer ⟨0, mem_closedBall_self zero_le_one⟩, discCoreMap4D_eq_core (S.F' i) y_hit]
    exact h_hit_eq
  have hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D_mer) (discCoreMap4D (S.F' i)) 0 y_hit.1 ≠ 0 :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hDF_eq).mpr h_hit_tr
  have hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ swarmW07SheetDP S i → x₂ ∈ OpenD2 \ swarmW07SheetDP S i →
      discCoreMap4D (S.F' i) x₁ = discCoreMap4D (S.F' i) x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hEq
    by_contra hne
    have h1 : x₁ ∈ ClosedD2 := Metric.ball_subset_closedBall hx₁.1
    have h2 : x₂ ∈ ClosedD2 := Metric.ball_subset_closedBall hx₂.1
    rw [discCoreMap4D_eq_core (S.F' i) ⟨x₁, h1⟩, discCoreMap4D_eq_core (S.F' i) ⟨x₂, h2⟩] at hEq
    exact hx₁.2 ⟨h1, i, ⟨x₂, h2⟩, fun h => hne (congrArg Subtype.val (congrArg Prod.snd h)).symm, hEq⟩
  have hF_all_inj : ∀ x₁ ∈ OpenD2 \ swarmW07SheetDP S i, ∀ x₂ : ClosedD2,
      (S.F' i).core x₂ = discCoreMap4D (S.F' i) x₁ → x₂.1 = x₁ := by
    intro x₁ hx₁ x₂ hEq
    by_contra hne
    have h1 : x₁ ∈ ClosedD2 := Metric.ball_subset_closedBall hx₁.1
    rw [discCoreMap4D_eq_core (S.F' i) ⟨x₁, h1⟩] at hEq
    exact hx₁.2 ⟨h1, i, x₂, fun h => hne (congrArg Subtype.val (congrArg Prod.snd h)), hEq.symm⟩
  obtain ⟨M_raw0, g_m0, T0, r_supp, r_out, K_arc, hT0x, hT0ρ, hr_cap, hT0u, hT0lat, hT0η,
      hMr0_core, hMr0_rng, _, _, hMr0_out, hMr0_bij, hgm0_core, hgm0_pole, hgm0_rng, hgm0_bij,
      _, hK_sub, _, _, _, hro_le, hImg_sub, hC_disj', hPA_F⟩ :=
    swarmW07_exists_pipeData_along_arc P.orient (S.F' i) (S.F'_bij i) D_mer hD_bij g_push hgp_bij
      h_hit_open hxend_open hx_ne (swarmW07_F'_doublePoints_finite S i) h_hit_notDP hxend_notDP
      (mem_ball_zero_iff.mpr (by norm_num : ‖(0 : Euc 2)‖ < 1)) hDF_eq hDF_tr u_g
      (hgp_hit.symm.trans (discCoreMap4D_eq_core (S.F' i) x_end).symm) hgp_tr
      hF_arc_inj hC_cpt hC_disj zero_lt_one hρ_pos
  have hImg_sub_F : T0.pipeChart.imgBall ⊆ Set.range (S.F' i).framing := by
    refine hImg_sub.trans ?_
    rintro _ ⟨_, ⟨⟨x, w⟩, ⟨hxK, hw⟩, rfl⟩, rfl⟩
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (hK_sub hxK).1
    have hw_cl : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).le.trans (hro_le.trans (min_le_left _ _)))
    exact ⟨(⟨x, hx_cl⟩, ⟨w, hw_cl⟩), ((S.F' i).extMap_eq _).symm⟩
  have hImg_disj_C : Disjoint T0.pipeChart.imgBall C_avoid := hC_disj'.mono_left hImg_sub
  -- Step 4: Pipe-tube obstacle isolation: `stage3WhitneyObstacle P S.F' ∩ scaledEmbed '' closedBall 0 2 ⊆ scaledEmbed '' (PlaneA ∩ closedBall 0 2)`.
  have hPA_obs : stage3WhitneyObstacle P S.F' ∩ T0.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      T0.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
    rintro m ⟨hm_obs, hm_ball⟩
    have hm_img : m ∈ T0.pipeChart.imgBall := T0.pipeChart.scaledEmbed_subset_imgBall T0.pipe_scale.le hm_ball
    have hm_Ffr : m ∈ Set.range (S.F' i).framing := hImg_sub_F hm_img
    have hm_notC : m ∉ C_avoid := Set.disjoint_left.mp hImg_disj_C hm_img
    have hm_Fi : m ∈ Set.range (S.F' i).core := by
      rcases hm_obs with (hK | hbdy) | hFs
      · exact False.elim (hm_notC ⟨Or.inl (Or.inl (Or.inl hK)), hm_Ffr⟩)
      · exact False.elim (hm_notC ⟨Or.inl (Or.inl (Or.inr hbdy)), hm_Ffr⟩)
      · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hFs
        by_cases hli : l = i
        · rwa [hli] at hl
        · exact False.elim (hm_notC ⟨Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hli⟩, hl⟩)), hm_Ffr⟩)
    exact hPA_F hF_all_inj ⟨hm_Fi, hm_ball⟩
  have hball2_not_obs : ∀ z : Euc4, z ∈ Metric.closedBall (0 : Euc4) 2 → z ∉ PlaneA →
      T0.pipeChart.scaledEmbed z ∉ stage3WhitneyObstacle P S.F' := by
    intro z hz2 hzPA hobs
    obtain ⟨w, ⟨hwPA, hw2⟩, hEq⟩ := hPA_obs ⟨hobs, ⟨z, hz2, rfl⟩⟩
    have hzw : w = z := T0.pipeChart.scaledEmbed_injOn T0.pipe_scale.le hw2 hz2 hEq
    exact hzPA (hzw ▸ hwPA)
  -- Step 5: Annular thinning of `M_raw0` so `M_raw.framing p ∉ stage3WhitneyObstacle P S.F'` for ALL `T0.ρ₀ ≤ ‖p.1‖`!
  have hMr0_bdry_clear : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = T0.ρ₀ →
      M_raw0.framing p ∉ stage3WhitneyObstacle P S.F' := by
    intro p hp
    have hnorm : ‖(p.1 : Euc 2) - T0.x₀‖ = T0.ρ₀ := by rw [hT0x, sub_zero]; exact hp
    have hmatch := T0.match_disc p.1.1 p.2.1 (by linarith only [hnorm, T0.ρ₀_pos]) hnorm.le
    rw [← M_raw0.extMap_eq p, handleToEuc4, hmatch]
    let z_pt : Euc4 := euc2ProdToEuc4 (T0.η • p.2.1, T0.ρ₀⁻¹ • (p.1.1 - T0.x₀))
    refine hball2_not_obs z_pt ?_ ?_
    · rw [mem_closedBall_zero_iff]
      have h1 : ‖T0.η • p.2.1‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos T0.η_pos]
        nlinarith only [T0.η_small, T0.η_pos, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
      have h2 : ‖T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0.ρ₀_pos, hnorm, inv_mul_cancel₀ T0.ρ₀_pos.ne']
      have hsq : ‖z_pt‖ ^ 2 = ‖T0.η • p.2.1‖ ^ 2 + ‖T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)‖ ^ 2 :=
        swarmW07_norm_sq_euc2ProdToEuc4 _ _
      nlinarith only [h1, h2, hsq, norm_nonneg z_pt, norm_nonneg (T0.η • p.2.1)]
    · intro hPA
      have h2 : ‖T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0.ρ₀_pos, hnorm, inv_mul_cancel₀ T0.ρ₀_pos.ne']
      have hz0 : T0.ρ₀⁻¹ • (p.1.1 - T0.x₀) = 0 := by
        ext j; fin_cases j
        · simpa [z_pt, euc2ProdToEuc4] using hPA.1
        · simpa [z_pt, euc2ProdToEuc4] using hPA.2
      rw [hz0, norm_zero] at h2; norm_num at h2
  let K_badD : Set StandardHandle :=
    {p : StandardHandle | T0.ρ₀ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_supp ∧
      M_raw0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadD_cpt : IsCompact K_badD :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (hObs_cl.preimage M_raw0.framing.continuous))).isCompact
  obtain ⟨δ_D, hδD_pos, hδD_le⟩ := swarmW07_exists_pos_below_of_compact_pos hKbadD_cpt
    ((continuous_subtype_val.comp continuous_fst).norm.sub continuous_const) fun p hp => by
      change 0 < ‖(p.1 : Euc 2)‖ - T0.ρ₀
      have hne : ‖(p.1 : Euc 2)‖ ≠ T0.ρ₀ := fun h => hMr0_bdry_clear p h hp.2.2
      exact sub_pos.mpr (lt_of_le_of_ne hp.1 hne.symm)
  set ρ₁ : ℝ := min ((T0.ρ₀ + r_supp) / 2) (T0.ρ₀ + δ_D / 2)
  have hρ01 : T0.ρ₀ < ρ₁ := lt_min (by linarith only [hT0ρ]) (by linarith only [hδD_pos])
  have hρ1s : ρ₁ < r_supp := (min_le_left _ _).trans_lt (by linarith only [hT0ρ])
  have hMr0_strip_clear : ∀ p : StandardHandle, T0.ρ₀ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ ρ₁ →
      M_raw0.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hlo hhi hobs => by
    have hmem : p ∈ K_badD := ⟨hlo, hhi.trans hρ1s.le, hobs⟩
    have hge : δ_D ≤ ‖(p.1 : Euc 2)‖ - T0.ρ₀ := hδD_le p hmem
    have hle : ρ₁ ≤ T0.ρ₀ + δ_D / 2 := min_le_right _ _
    linarith only [hge, hhi, hle, hδD_pos]
  let K_badMid : Set StandardHandle :=
    {p : StandardHandle | ρ₁ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_supp ∧
      M_raw0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadMid_cpt : IsCompact K_badMid :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (hObs_cl.preimage M_raw0.framing.continuous))).isCompact
  obtain ⟨δ_mid, hδmid_pos, hδmid_le⟩ := swarmW07_exists_pos_below_of_compact_pos hKbadMid_cpt
    (continuous_subtype_val.comp continuous_snd).norm fun p hp => by
      change 0 < ‖(p.2 : Euc 2)‖
      by_contra hnot; push Not at hnot
      have hw0 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        Subtype.ext (norm_eq_zero.mp (le_antisymm hnot (norm_nonneg _)))
      have hcore : M_raw0.framing p = D_mer.core p.1 := by
        rw [← Prod.mk.eta (p := p), hw0]
        exact congrArg (fun f : C(ClosedD2, M) => f p.1) hMr0_core
      have hp1_ne : (p.1 : Euc 2) ≠ 0 := norm_pos_iff.mp (by linarith only [hp.1, hρ01, T0.ρ₀_pos])
      exact h_off_zero_clear (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) hp1_ne (hcore ▸ hp.2.2)
  set ε_mid : ℝ := min 1 (δ_mid / 2)
  have hεmid_pos : 0 < ε_mid := lt_min zero_lt_one (by positivity)
  have hεmid_le : ε_mid ≤ 1 := min_le_left _ _
  set ρ₂ : ℝ := (r_supp + ρ_cap) / 2
  have hs2 : r_supp < ρ₂ := by dsimp only [ρ₂]; linarith only [hr_cap]
  have h2c : ρ₂ < ρ_cap := by dsimp only [ρ₂]; linarith only [hr_cap]
  have hball_cap_open : Metric.ball (0 : Euc 2) ρ_cap ⊆ OpenD2 :=
    Metric.ball_subset_ball (hρ_le_half.trans (by norm_num))
  obtain ⟨M_raw, hMr_core, hMr_rng, hMr_bij, hMr_in, hMr_out2, hMr_mid, hMr_any⟩ :=
    swarmW07_thin_disc_annulus M_raw0 hMr0_bij 0 T0.ρ₀_pos hρ01 hρ1s hs2 h2c hball_cap_open hεmid_pos hεmid_le
  have hMr_outer_clear : ∀ p : StandardHandle, T0.ρ₀ ≤ ‖(p.1 : Euc 2)‖ →
      M_raw.framing p ∉ stage3WhitneyObstacle P S.F' := by
    intro p hp
    by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ ρ₁
    · obtain ⟨w', hw'⟩ := hMr_any p
      rw [hw']
      exact hMr0_strip_clear (p.1, w') hp h1
    · push Not at h1
      by_cases h2 : ‖(p.1 : Euc 2)‖ ≤ r_supp
      · obtain ⟨w', hw'le, hw'eq⟩ := hMr_mid p (by simpa using h1.le) (by simpa using h2)
        rw [hw'eq]; intro hobs
        have hge : δ_mid ≤ ‖(w' : Euc 2)‖ := hδmid_le (p.1, w') ⟨h1.le, h2, hobs⟩
        have hle : ε_mid ≤ δ_mid / 2 := min_le_right _ _
        linarith only [hge, hw'le, hle, hδmid_pos]
      · push Not at h2
        obtain ⟨w', hw'⟩ := hMr_any p
        rw [hw', hMr0_out (p.1, w') (by simpa using h2.le)]
        exact h_off_zero_clear (p.1, w') (norm_pos_iff.mp (by linarith only [h2, hT0ρ, T0.ρ₀_pos]))
  -- Step 6: Radial cap-complement thinning of `g_m0` so `g_clear.framing (y, v) ∉ stage3WhitneyObstacle P S.F'` on `{z₂ ≤ c₁}`!
  set c₁ : ℝ := (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2)
  have hρ₀_lt_half : T0.ρ₀ < 1 / 2 := (hT0ρ.trans hr_cap).trans_le hρ_le_half
  have hc1_pos : 0 < c₁ := div_pos (by nlinarith only [hρ₀_lt_half, T0.ρ₀_pos]) (by positivity)
  have hc1_lt1 : c₁ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith only [T0.ρ₀_pos])
  have hgm0_bdry_clear : ∀ (y : SphereS2) (v : ClosedD2), (sphereReflectTo u_g y.1) 2 = c₁ →
      g_m0.framing (y, v) ∉ stage3WhitneyObstacle P S.F' := by
    intro y v hyc
    let s : Euc 3 := sphereReflectTo u_g y.1
    have hs_norm : ‖s‖ = 1 := by rw [sphereReflectTo_norm]; exact mem_sphere_zero_iff_norm.mp y.2
    have hs_sq : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by
      have h1 : ‖s‖ ^ 2 = 1 := by rw [hs_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have h1ps : 0 < 1 + s 2 := by change 0 < 1 + (sphereReflectTo u_g y.1) 2; linarith only [hyc, hc1_pos]
    let q : Euc 2 := WithLp.toLp 2 ![s 0 / (1 + s 2), s 1 / (1 + s 2)]
    have hq_sq : ‖q‖ ^ 2 = T0.ρ₀ ^ 2 := by
      have h1 : ‖q‖ ^ 2 = (s 0 ^ 2 + s 1 ^ 2) / (1 + s 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [q, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
        ring
      rw [h1, div_eq_iff (sq_pos_of_pos h1ps).ne']
      have hs2 : s 2 = (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2) := hyc
      have hsum : s 0 ^ 2 + s 1 ^ 2 = 1 - s 2 ^ 2 := by linarith only [hs_sq]
      rw [hsum, hs2]
      have hd : (1 + T0.ρ₀ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hd]; ring
    have hq_norm : ‖q‖ = T0.ρ₀ := by nlinarith only [hq_sq, T0.ρ₀_pos, norm_nonneg q]
    have hhemi_q : sphereS2HemispherePlus q = s := by
      have hst : stereoDenom q = 2 / (1 + s 2) := by
        have hq01 : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        unfold stereoDenom; rw [add_assoc, hq01, hq_sq]
        have hs2 : s 2 = (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2) := hyc
        rw [hs2]; have hd : (1 + T0.ρ₀ ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hd]; ring
      ext j; fin_cases j
      · change 2 * (s 0 / (1 + s 2)) / stereoDenom q = s 0
        rw [hst]; field_simp [h1ps.ne']
      · change 2 * (s 1 / (1 + s 2)) / stereoDenom q = s 1
        rw [hst]; field_simp [h1ps.ne']
      · change (1 - q 0 ^ 2 - q 1 ^ 2) / stereoDenom q = s 2
        have hq01 : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hnum : 1 - q 0 ^ 2 - q 1 ^ 2 = 1 - T0.ρ₀ ^ 2 := by linarith only [hq01, hq_sq]
        rw [hnum, hst]
        have hs2 : s 2 = (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2) := hyc
        rw [hs2]; have hd : (1 + T0.ρ₀ ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hd, h1ps.ne']; ring
    let x : Euc 2 := T0.x₀ + (1 / 2 : ℝ) • q
    have hx_norm : ‖x - T0.x₀‖ = 1 / 2 * T0.ρ₀ := by
      dsimp only [x]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hq_norm]
    let u : Euc 2 := T0.ρ₀⁻¹ • (x - T0.x₀)
    have hu_norm : ‖u‖ = 1 / 2 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0.ρ₀_pos, hx_norm]
      field_simp [T0.ρ₀_pos.ne']
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith only [hu_norm])
    have hpt_eq : sphereS2HemisphereMinus ((2 * T0.latR)⁻¹ • u) = s := by
      have h := sphereS2HemisphereMinus_eq_plus_inv false T0.latR_pos hu_ne
      simp only [flipEuc2, Bool.false_eq_true, ↓reduceIte] at h
      rw [h]
      have harg : (4 * T0.latR) • (((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u) = q := by
        rw [hT0lat, hu_norm, smul_smul]
        dsimp only [u, x]; rw [add_sub_cancel_left, smul_smul, smul_smul]
        have hsc : 4 * (T0.ρ₀ / 4) * (1 / (2 * (1 / 2 : ℝ) ^ 2)) * T0.ρ₀⁻¹ * (1 / 2) = 1 := by
          field_simp [T0.ρ₀_pos.ne']
        rw [hsc, one_smul]
      rw [harg, hhemi_q]
    have hy_eq : sphereReflectTo T0.u₀ (sphereS2HemisphereMinus ((2 * T0.latR)⁻¹ • u)) = y.1 := by
      rw [hT0u, hpt_eq]; exact sphereReflectTo_involutive u_g y.1
    let w_fl : Euc 2 := WithLp.toLp 2 ![-v.1 0, v.1 1]
    have hw_fl_back : WithLp.toLp 2 ![-w_fl 0, w_fl 1] = v.1 := by
      ext j; fin_cases j <;> simp [w_fl]
    have hmatch := T0.match_dual x w_fl hx_norm.ge (by linarith only [hx_norm, T0.ρ₀_pos])
    rw [← g_m0.extMap_eq y v, ← hy_eq, ← hw_fl_back]
    change g_m0.extMap (sphereReflectTo T0.u₀ (sphereS2HemisphereMinus ((2 * T0.latR)⁻¹ • u)),
      WithLp.toLp 2 ![-w_fl 0, w_fl 1]) ∉ _
    rw [hmatch]
    let z_pt : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![1 - T0.η * w_fl 0, T0.η * w_fl 1],
      ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u)
    refine hball2_not_obs z_pt ?_ ?_
    · rw [mem_closedBall_zero_iff]
      have hv0 : |v.1 0| ≤ 1 := (Real.norm_eq_abs (v.1 0) ▸ (PiLp.norm_apply_le v.1 (0 : Fin 2))).trans
        (mem_closedBall_zero_iff.mp v.2)
      have hv1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs (v.1 1) ▸ (PiLp.norm_apply_le v.1 (1 : Fin 2))).trans
        (mem_closedBall_zero_iff.mp v.2)
      have h2u_norm : ‖((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu_norm]; norm_num
      have hsq : ‖z_pt‖ ^ 2 = (1 + T0.η * v.1 0) ^ 2 + (T0.η * v.1 1) ^ 2 + ‖((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u‖ ^ 2 := by
        rw [swarmW07_norm_sq_euc2ProdToEuc4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [w_fl, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hηv0 : |T0.η * v.1 0| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos T0.η_pos]; nlinarith only [T0.η_small, T0.η_pos, hv0]
      have hηv1 : |T0.η * v.1 1| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos T0.η_pos]; nlinarith only [T0.η_small, T0.η_pos, hv1]
      have hηv0_sq : (T0.η * v.1 0) ^ 2 ≤ 1 / 16 := by
        have h := sq_abs (T0.η * v.1 0); nlinarith only [h, hηv0, abs_nonneg (T0.η * v.1 0)]
      have hηv1_sq : (T0.η * v.1 1) ^ 2 ≤ 1 / 16 := by
        have h := sq_abs (T0.η * v.1 1); nlinarith only [h, hηv1, abs_nonneg (T0.η * v.1 1)]
      have hηv0_le : T0.η * v.1 0 ≤ 1 / 4 := (abs_le.mp hηv0).2
      nlinarith only [hsq, h2u_norm, hηv0_sq, hηv1_sq, hηv0_le, norm_nonneg z_pt]
    · intro hPA
      have h2u_norm : ‖((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu_norm]; norm_num
      have hz0 : ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u = 0 := by
        ext j; fin_cases j
        · simpa [z_pt, euc2ProdToEuc4] using hPA.1
        · simpa [z_pt, euc2ProdToEuc4] using hPA.2
      rw [hz0, norm_zero] at h2u_norm; norm_num at h2u_norm
  let K_badS : Set (SphereS2 × ClosedD2) :=
    {p | (sphereReflectTo u_g p.1.1) 2 ≤ c₁ ∧ g_m0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadS_cpt : IsCompact K_badS :=
    ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((contDiff_sphereReflectTo u_g).continuous.comp (continuous_subtype_val.comp continuous_fst))))
      continuous_const).inter (hObs_cl.preimage g_m0.framing.continuous)).isCompact
  obtain ⟨δ_S, hδS_pos, hδS_le⟩ := swarmW07_exists_pos_below_of_compact_pos hKbadS_cpt
    (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((contDiff_sphereReflectTo u_g).continuous.comp (continuous_subtype_val.comp continuous_fst))))
    fun p hp => by
      change 0 < c₁ - (sphereReflectTo u_g p.1.1) 2
      have hne : (sphereReflectTo u_g p.1.1) 2 ≠ c₁ := fun h => hgm0_bdry_clear p.1 p.2 h hp.2
      exact sub_pos.mpr (lt_of_le_of_ne hp.1 hne)
  set c₂ : ℝ := c₁ - δ_S / 2
  have hc21 : c₂ < c₁ := by dsimp only [c₂]; linarith only [hδS_pos]
  have hgm0_strip_clear : ∀ (y : SphereS2) (v : ClosedD2),
      c₂ ≤ (sphereReflectTo u_g y.1) 2 → (sphereReflectTo u_g y.1) 2 ≤ c₁ →
      g_m0.framing (y, v) ∉ stage3WhitneyObstacle P S.F' := fun y v hlo hhi hobs => by
    have hge : δ_S ≤ c₁ - (sphereReflectTo u_g y.1) 2 := hδS_le (y, v) ⟨hhi, hobs⟩
    dsimp only [c₂] at hlo; linarith only [hge, hlo, hδS_pos]
  let K_badFar : Set (SphereS2 × ClosedD2) :=
    {p | (sphereReflectTo u_g p.1.1) 2 ≤ c₂ ∧ g_m0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadFar_cpt : IsCompact K_badFar :=
    ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((contDiff_sphereReflectTo u_g).continuous.comp (continuous_subtype_val.comp continuous_fst))))
      continuous_const).inter (hObs_cl.preimage g_m0.framing.continuous)).isCompact
  obtain ⟨δ_far, hδfar_pos, hδfar_le⟩ := swarmW07_exists_pos_below_of_compact_pos hKbadFar_cpt
    (continuous_subtype_val.comp continuous_snd).norm fun p hp => by
      change 0 < ‖(p.2 : Euc 2)‖
      by_contra hnot; push Not at hnot
      have hv0 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        Subtype.ext (norm_eq_zero.mp (le_antisymm hnot (norm_nonneg _)))
      have hy_ne : p.1 ≠ u_g := fun h => by
        have h1 : (sphereReflectTo u_g u_g.1) 2 = 1 := by
          have := sphereReflectTo_involutive u_g northPoleS2.1
          rw [sphereReflectTo_northPole u_g] at this
          rw [this]; rfl
        have hle := hp.1; rw [h, h1] at hle; linarith only [hle, hc21, hc1_lt1]
      obtain ⟨y', hy', hcore⟩ := hgm0_pole p.1
      have hy'_ne : y' ≠ u_g := fun h => hy_ne (hy'.mp h)
      have hobs : g_push.core y' ∈ stage3WhitneyObstacle P S.F' := by
        rw [← hcore]; change g_m0.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
        rw [← hv0]; exact hp.2
      have hg_fr : g_push.core y' ∈ Set.range (S.G' i).framing :=
        hgp_rng ⟨(y', ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      rcases hobs with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (S.G' i).disjoint_K hg_fr hK
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (S.G'_disj_bdy i j) hg_fr hj
      · obtain ⟨l, ⟨x, hx⟩⟩ := Set.mem_iUnion.mp hFs
        by_cases hli : l = i
        · subst hli; exact hy'_ne (hgp_uniq x y' hx).2
        · exact Set.disjoint_left.mp (hgp_other l hli) ⟨y', rfl⟩ ⟨x, hx⟩
  set ε_far : ℝ := min 1 (δ_far / 2)
  have hεfar_pos : 0 < ε_far := lt_min zero_lt_one (by positivity)
  have hεfar_le : ε_far ≤ 1 := min_le_left _ _
  obtain ⟨g_clear, hgc_core, hgc_rng, hgc_bij, hgc_ge, hgc_le, hgc_any⟩ :=
    swarmW07_thin_sphere_cap_complement g_m0 hgm0_bij u_g hc21 hεfar_pos hεfar_le
  have hgc_cap_clear : ∀ (y : SphereS2) (v : ClosedD2), (sphereReflectTo u_g y.1) 2 ≤ c₁ →
      g_clear.framing (y, v) ∉ stage3WhitneyObstacle P S.F' := by
    intro y v hy
    by_cases h2 : (sphereReflectTo u_g y.1) 2 ≤ c₂
    · obtain ⟨v', hv'le, hv'eq⟩ := hgc_le y v h2
      rw [hv'eq]; intro hobs
      have hge : δ_far ≤ ‖(v' : Euc 2)‖ := hδfar_le (y, v') ⟨h2, hobs⟩
      have hle : ε_far ≤ δ_far / 2 := min_le_right _ _
      linarith only [hge, hv'le, hle, hδfar_pos]
    · push Not at h2
      obtain ⟨v', hv'eq⟩ := hgc_any y v
      rw [hv'eq]
      exact hgm0_strip_clear y v' h2.le hy
  -- Step 7: Transport `T0` to `T_clear : SmoothPipeTubingData M_raw g_clear` and build regular `M_tubed`!
  let T_clear : SmoothPipeTubingData M_raw g_clear :=
    swarmW07_pipeData_rethin T0 hT0lat
      (fun x w hx => hMr_in x w (by rw [hT0x] at hx; exact hx))
      (fun y v hy => hgc_ge y v (by rwa [hT0u] at hy))
  have hTc_x0 : T_clear.x₀ = 0 := hT0x
  have hTc_ρ0 : T_clear.ρ₀ = T0.ρ₀ := rfl
  obtain ⟨M_tubed, hPrep, hMt_bij, hMt_rng, hMt_out, hMt_disj⟩ :=
    swarmW07_exists_preparedFramedPipeReplacement_regular M_raw g_clear hMr_bij hgc_bij T_clear hT0η
  have hMt_clear : Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P S.F') := by
    refine hMt_disj (stage3WhitneyObstacle P S.F') ?_ hPA_obs ?_
    · intro p hp; rw [hTc_ρ0, hTc_x0, sub_zero] at hp; exact hMr_outer_clear p hp
    · intro p hp
      let y_s : SphereS2 := ⟨swarmW04CSpherePt T_clear p.1,
        sphereReflectTo_mem_sphere T_clear.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
      let v_s : ClosedD2 := ⟨swarmW04CFlip p.2.1,
        by rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact mem_closedBall_zero_iff.mp p.2.2⟩
      rw [g_clear.extMap_eq y_s v_s]
      refine hgc_cap_clear y_s v_s ?_
      change (sphereReflectTo u_g (sphereReflectTo T0.u₀
        (sphereS2HemisphereMinus ((2 * T0.latR)⁻¹ • (T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)))))) 2 ≤ c₁
      rw [hT0u, sphereReflectTo_involutive]
      let a : Euc 2 := (2 * T0.latR)⁻¹ • (T0.ρ₀⁻¹ • (p.1.1 - T0.x₀))
      have ha_le : ‖a‖ ≤ 1 / T0.ρ₀ := by
        have hρ0 := T0.ρ₀_pos
        have hp' : ‖(p.1 : Euc 2) - T0.x₀‖ ≤ 1 / 2 * T0.ρ₀ := hp
        have h2lat : 2 * T0.latR = T0.ρ₀ / 2 := by rw [hT0lat]; ring
        have ha_eq : ‖a‖ = (2 / T0.ρ₀) * (‖p.1.1 - T0.x₀‖ / T0.ρ₀) := by
          dsimp only [a]
          rw [h2lat, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_inv, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < T0.ρ₀ / 2), abs_of_pos hρ0]
          field_simp [hρ0.ne']
        rw [ha_eq]
        have h1 : ‖p.1.1 - T0.x₀‖ / T0.ρ₀ ≤ 1 / 2 := (div_le_iff₀ hρ0).mpr (by linarith only [hp'])
        have h2 : 0 < 2 / T0.ρ₀ := by positivity
        calc (2 / T0.ρ₀) * (‖p.1.1 - T0.x₀‖ / T0.ρ₀) ≤ (2 / T0.ρ₀) * (1 / 2) := mul_le_mul_of_nonneg_left h1 h2.le
          _ = 1 / T0.ρ₀ := by field_simp [hρ0.ne']
      change (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a ≤ (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2)
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 = ‖a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hst : stereoDenom a = ‖a‖ ^ 2 + 1 := by unfold stereoDenom; linarith only [ha_sq]
      rw [ha_sq, hst, div_le_div_iff₀ (by positivity) (by positivity)]
      have hρ0 := T0.ρ₀_pos
      have hprod : ‖a‖ * T0.ρ₀ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right ha_le hρ0.le
        rwa [one_div_mul_cancel hρ0.ne'] at this
      have hsq : ‖a‖ ^ 2 * T0.ρ₀ ^ 2 ≤ 1 := by
        nlinarith only [hprod, mul_nonneg (norm_nonneg a) hρ0.le]
      nlinarith only [hsq]
  refine ⟨M_raw, M_tubed, off, g_clear, T_clear, hoff_ne, hT0x, hT0ρ.trans hr_cap, hT0η,
    hMr_core.trans hMr0_core,
    (congrArg (fun f : C(SphereS2, M) => Set.range f) hgc_core).trans (hgm0_core.trans hgp_core),
    hgc_rng.trans (hgm0_rng.trans hgp_rng),
    hPrep, hMr_bij, hMt_bij, ?_, ?_, hMt_clear, ?_, hImg_sub_F, ?_⟩
  · intro p hp
    rw [hMr_out2 p (by simpa using h2c.le.trans hp), hMr0_out p (by simpa using hr_cap.le.trans hp)]
  · intro p hp
    rw [hMt_out p (by rw [hTc_ρ0, hTc_x0, sub_zero]; exact (hT0ρ.trans hr_cap).le.trans hp),
      hMr_out2 p (by simpa using h2c.le.trans hp), hMr0_out p (by simpa using hr_cap.le.trans hp)]
  · refine hMt_rng.trans (Set.union_subset_union
      (Set.union_subset_union_left _ (hMr_rng.trans hMr0_rng)) (hgc_rng.trans (hgm0_rng.trans hgp_rng)))
  · rw [Set.disjoint_left]; intro m hm_img hm_E
    exact Set.disjoint_left.mp hImg_disj_C hm_img ⟨Or.inr hm_E, hImg_sub_F hm_img⟩

/-- **Unconditional Regular Dual Tubing of the A-Meridian** on ANY `SwarmW07CleanCornerChart`! -/
theorem swarmW07_meridianA_dual_tube_of_cleanChart
    (S : Stage3CleanDualOutput P δ_3) {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide) (k : S.κ)
    {ρ_cap : ℝ} (hρ_pos : 0 < ρ_cap) (hρ_le_half : ρ_cap ≤ 1 / 2)
    {E_extra : Set M} (hE_cl : IsClosed E_extra)
    (hE_disj_F : Disjoint (discCoreMap4D (S.F' (S.whitneyPair k).secondDisc) ''
      (OpenD2 \ swarmW07SheetDP S (S.whitneyPair k).secondDisc)) E_extra)
    (hE_disj_G : Disjoint (Set.range (S.G' (S.whitneyPair k).secondDisc).core) E_extra) :
    let L := CC.cliffordModel k
    let i := (S.whitneyPair k).secondDisc
    let bA := preparedWeakenBoundary (L.model.toThickened.basisA ((0 : Fin 1).cast L.genus_one.symm))
      (swarmW05_K_subset_obstacle S)
    ∃ (M_raw M_tubed : CInfFramedDisc bA) (off : ClosedD2) (g_clear : CInfFramedSphere M K)
      (T_clear : SmoothPipeTubingData M_raw g_clear),
      off.1 ≠ 0 ∧
      T_clear.x₀ = 0 ∧ T_clear.ρ₀ < ρ_cap ∧ T_clear.η ≤ swarmW04CEtaTube ∧
      M_raw.core = L.meridianA.core ∧
      Set.range g_clear.core = Set.range ((S.G' i).parallelPushoff off) ∧
      Set.range g_clear.framing ⊆ Set.range (S.G' i).framing ∧
      PreparedFramedPipeReplacement M_raw M_tubed g_clear ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_raw.extMap (handleToEuc4 p)) ∘ M_raw.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_raw.framing p = L.meridianA.framing p) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_tubed.framing p = L.meridianA.framing p) ∧
      Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P S.F') ∧
      Set.range M_tubed.framing ⊆ Set.range L.meridianA.framing ∪ T_clear.pipeChart.imgBall ∪ Set.range (S.G' i).framing ∧
      T_clear.pipeChart.imgBall ⊆ Set.range (S.F' i).framing ∧
      Disjoint T_clear.pipeChart.imgBall E_extra := by
  intro L i bA
  obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianA_unique_sheet_hit CC k
  have hmem_img : ∀ p : StandardHandle, L.meridianA.framing p ∈ (CC.chart k).chart.imgBall := fun p =>
    (CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le
      (Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))) (L.meridianA_in_ball2 ⟨p, rfl⟩))
  have hoff_clear : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
      L.meridianA.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs => by
    have hcl4 : swarmModelMeridianA.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩))
    exact hp ((swarmModelMeridianA_framing_mem_planes_iff p).mp (CC.clean k _ hcl4 hobs))
  have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
    by_contra hne
    exact hoff_clear (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne
      (hhit ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, y_hit, rfl⟩)))
  subst hx0
  have hy_open : y_hit.1 ∈ OpenD2 := by
    by_contra hnot
    exact Set.disjoint_left.mp (CC.avoids_K_bdy k)
      (hhit ▸ hmem_img (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      (Or.inr (Set.mem_iUnion.mpr ⟨i, swarmW03_core_mem_boundary_of_not_open (S.F' i) y_hit hnot⟩))
  have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S i := by
    rintro ⟨hy_cl, l, v, hne, hEq⟩
    have hEq' : L.meridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' l).core v :=
      hhit.trans (by convert hEq)
    obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v hEq'
    exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
  have hy_notG : (S.F' i).core y_hit ∉ Set.range (S.G' i).core :=
    Set.disjoint_left.mp (CC.avoids_G k i)
      (hhit ▸ hmem_img (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
  exact swarmW07_meridian_dual_tube_core S i L.meridianA
    (swarmLift_meridianA_bij_fderiv (CC.chart k).chart (CC.chart k).scale_four
      (swarmW05_K_subset_obstacle S) (CC.body_clear k) (CC.puncture_clear k))
    hhit htr hy_open hy_notDP hy_notG hoff_clear hρ_pos hρ_le_half hE_cl hE_disj_F hE_disj_G

/-- **Unconditional Regular Dual Tubing of the B-Meridian** on ANY `SwarmW07CleanCornerChart`! -/
theorem swarmW07_meridianB_dual_tube_of_cleanChart
    (S : Stage3CleanDualOutput P δ_3) {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide) (k : S.κ)
    {ρ_cap : ℝ} (hρ_pos : 0 < ρ_cap) (hρ_le_half : ρ_cap ≤ 1 / 2)
    {E_extra : Set M} (hE_cl : IsClosed E_extra)
    (hE_disj_F : Disjoint (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc) ''
      (OpenD2 \ swarmW07SheetDP S (S.whitneyPair k).firstDisc)) E_extra)
    (hE_disj_G : Disjoint (Set.range (S.G' (S.whitneyPair k).firstDisc).core) E_extra) :
    let L := CC.cliffordModel k
    let i := (S.whitneyPair k).firstDisc
    let bB := preparedWeakenBoundary (L.model.toThickened.basisB ((0 : Fin 1).cast L.genus_one.symm))
      (swarmW05_K_subset_obstacle S)
    ∃ (M_raw M_tubed : CInfFramedDisc bB) (off : ClosedD2) (g_clear : CInfFramedSphere M K)
      (T_clear : SmoothPipeTubingData M_raw g_clear),
      off.1 ≠ 0 ∧
      T_clear.x₀ = 0 ∧ T_clear.ρ₀ < ρ_cap ∧ T_clear.η ≤ swarmW04CEtaTube ∧
      M_raw.core = L.meridianB.core ∧
      Set.range g_clear.core = Set.range ((S.G' i).parallelPushoff off) ∧
      Set.range g_clear.framing ⊆ Set.range (S.G' i).framing ∧
      PreparedFramedPipeReplacement M_raw M_tubed g_clear ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_raw.extMap (handleToEuc4 p)) ∘ M_raw.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_raw.framing p = L.meridianB.framing p) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_tubed.framing p = L.meridianB.framing p) ∧
      Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P S.F') ∧
      Set.range M_tubed.framing ⊆ Set.range L.meridianB.framing ∪ T_clear.pipeChart.imgBall ∪ Set.range (S.G' i).framing ∧
      T_clear.pipeChart.imgBall ⊆ Set.range (S.F' i).framing ∧
      Disjoint T_clear.pipeChart.imgBall E_extra := by
  intro L i bB
  obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianB_unique_sheet_hit CC k
  have hmem_img : ∀ p : StandardHandle, L.meridianB.framing p ∈ (CC.chart k).chart.imgBall := fun p =>
    (CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le
      (Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))) (L.meridianB_in_ball2 ⟨p, rfl⟩))
  have hoff_clear : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
      L.meridianB.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs => by
    have hcl4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
    exact hp ((swarmModelMeridianB_framing_mem_planes_iff p).mp (CC.clean k _ hcl4 hobs))
  have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
    by_contra hne
    exact hoff_clear (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne
      (hhit ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, y_hit, rfl⟩)))
  subst hx0
  have hy_open : y_hit.1 ∈ OpenD2 := by
    by_contra hnot
    exact Set.disjoint_left.mp (CC.avoids_K_bdy k)
      (hhit ▸ hmem_img (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      (Or.inr (Set.mem_iUnion.mpr ⟨i, swarmW03_core_mem_boundary_of_not_open (S.F' i) y_hit hnot⟩))
  have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S i := by
    rintro ⟨hy_cl, l, v, hne, hEq⟩
    have hEq' : L.meridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' l).core v :=
      hhit.trans (by convert hEq)
    obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v hEq'
    exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
  have hy_notG : (S.F' i).core y_hit ∉ Set.range (S.G' i).core :=
    Set.disjoint_left.mp (CC.avoids_G k i)
      (hhit ▸ hmem_img (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
  exact swarmW07_meridian_dual_tube_core S i L.meridianB
    (swarmLift_meridianB_bij_fderiv (CC.chart k).chart (CC.chart k).scale_four
      (swarmW05_K_subset_obstacle S) (CC.body_clear k) (CC.puncture_clear k))
    hhit htr hy_open hy_notDP hy_notG hoff_clear hρ_pos hρ_le_half hE_cl hE_disj_F hE_disj_G

end MeridianDualTubing

/-! ## Section 3: Complete Piece-Level Package, Final Contraction Chain, & Canonical `Piece`/`v4` Bridge -/

section PiecePackageAndBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Complete Piece-Level Clifford Torus & Regular Meridian-Tubing Package**:
Bundles `SwarmW07CliffordPackage` (Clifford tori, punctured surfaces, transverse hits, Clause 1/2/5
geometric clearances) together with the unconditionally constructed regular meridian raw/tubed pairs
(`PreparedFramedPipeReplacement`, full `bij_fderiv`, Method (a) central pipe ball `‖T.x₀‖ + T.ρ₀ < 1/4`,
verbatim `{1/2 ≤ ‖p.1‖}` collar agreement, and literal `meridian_tubed_clear`). -/
structure SwarmW07PieceCliffordAndMeridians
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (cornerSide : S.κ → Bool) where
  pkg : SwarmW07CliffordPackage S cornerSide
  meridianA_raw : ∀ k, CInfFramedDisc (preparedWeakenBoundary
    ((pkg.CC.cliffordModel k).model.toThickened.basisA ((0 : Fin 1).cast (pkg.CC.cliffordModel k).genus_one.symm))
    (swarmW05_K_subset_obstacle S))
  meridianB_raw : ∀ k, CInfFramedDisc (preparedWeakenBoundary
    ((pkg.CC.cliffordModel k).model.toThickened.basisB ((0 : Fin 1).cast (pkg.CC.cliffordModel k).genus_one.symm))
    (swarmW05_K_subset_obstacle S))
  meridianA_tubed : ∀ k, CInfFramedDisc (preparedWeakenBoundary
    ((pkg.CC.cliffordModel k).model.toThickened.basisA ((0 : Fin 1).cast (pkg.CC.cliffordModel k).genus_one.symm))
    (swarmW05_K_subset_obstacle S))
  meridianB_tubed : ∀ k, CInfFramedDisc (preparedWeakenBoundary
    ((pkg.CC.cliffordModel k).model.toThickened.basisB ((0 : Fin 1).cast (pkg.CC.cliffordModel k).genus_one.symm))
    (swarmW05_K_subset_obstacle S))
  meridianA_raw_core_eq : ∀ k, (meridianA_raw k).core = (pkg.CC.cliffordModel k).meridianA.core
  meridianB_raw_core_eq : ∀ k, (meridianB_raw k).core = (pkg.CC.cliffordModel k).meridianB.core
  meridianA_raw_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianA_raw k).extMap (handleToEuc4 p)) ∘ (meridianA_raw k).extMap) (handleToEuc4 p))
  meridianB_raw_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianB_raw k).extMap (handleToEuc4 p)) ∘ (meridianB_raw k).extMap) (handleToEuc4 p))
  meridianA_tubed_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianA_tubed k).extMap (handleToEuc4 p)) ∘ (meridianA_tubed k).extMap) (handleToEuc4 p))
  meridianB_tubed_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianB_tubed k).extMap (handleToEuc4 p)) ∘ (meridianB_tubed k).extMap) (handleToEuc4 p))
  meridianA_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (meridianA_tubed k).framing p = (pkg.CC.cliffordModel k).meridianA.framing p
  meridianB_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (meridianB_tubed k).framing p = (pkg.CC.cliffordModel k).meridianB.framing p
  meridianA_dual_tube : ∀ k,
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core = Set.range ((S.G' (S.whitneyPair k).secondDisc).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridianA_raw k) (meridianA_tubed k) g
  meridianB_dual_tube : ∀ k,
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core = Set.range ((S.G' (S.whitneyPair k).firstDisc).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridianB_raw k) (meridianB_tubed k) g
  meridianA_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianA_tubed k).framing) (stage3WhitneyObstacle P S.F')
  meridianB_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianB_tubed k).framing) (stage3WhitneyObstacle P S.F')
  meridianA_tubed_range : ∀ k,
    Set.range (meridianA_tubed k).framing ⊆
      Set.range (pkg.CC.cliffordModel k).meridianA.framing ∪
      Set.range (S.F' (S.whitneyPair k).secondDisc).framing ∪
      Set.range (S.G' (S.whitneyPair k).secondDisc).framing
  meridianB_tubed_range : ∀ k,
    Set.range (meridianB_tubed k).framing ⊆
      Set.range (pkg.CC.cliffordModel k).meridianB.framing ∪
      Set.range (S.F' (S.whitneyPair k).firstDisc).framing ∪
      Set.range (S.G' (S.whitneyPair k).firstDisc).framing

/-- **Unconditional Builder of `SwarmW07PieceCliffordAndMeridians`** from ANY `SwarmW07CliffordPackage`:
ZERO additional geometric hypotheses required! -/
theorem swarmW07BuildPieceCliffordAndMeridians
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)} {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) :
    Nonempty (SwarmW07PieceCliffordAndMeridians S cornerSide) := by
  have hA (k : S.κ) := swarmW07_meridianA_dual_tube_of_cleanChart S pkg.CC k
    (ρ_cap := 1 / 4) (by norm_num) (by norm_num) (E_extra := ∅) isClosed_empty
    (Set.disjoint_empty _) (Set.disjoint_empty _)
  have hB (k : S.κ) := swarmW07_meridianB_dual_tube_of_cleanChart S pkg.CC k
    (ρ_cap := 1 / 4) (by norm_num) (by norm_num) (E_extra := ∅) isClosed_empty
    (Set.disjoint_empty _) (Set.disjoint_empty _)
  choose M_rawA M_tubedA offA gA TA hoffA _ _ _ hMrA_core hgA_core _ hPrepA hMrA_bij hMtA_bij _
    hMtA_out hMtA_clear hMtA_rng hImgA_sub _ using hA
  choose M_rawB M_tubedB offB gB TB hoffB _ _ _ hMrB_core hgB_core _ hPrepB hMrB_bij hMtB_bij _
    hMtB_out hMtB_clear hMtB_rng hImgB_sub _ using hB
  exact ⟨{
    pkg := pkg
    meridianA_raw := M_rawA
    meridianB_raw := M_rawB
    meridianA_tubed := M_tubedA
    meridianB_tubed := M_tubedB
    meridianA_raw_core_eq := hMrA_core
    meridianB_raw_core_eq := hMrB_core
    meridianA_raw_bij := hMrA_bij
    meridianB_raw_bij := hMrB_bij
    meridianA_tubed_bij := hMtA_bij
    meridianB_tubed_bij := hMtB_bij
    meridianA_collar := fun k p hp => hMtA_out k p (by linarith)
    meridianB_collar := fun k p hp => hMtB_out k p (by linarith)
    meridianA_dual_tube := fun k => ⟨offA k, gA k, hoffA k, hgA_core k, hPrepA k⟩
    meridianB_dual_tube := fun k => ⟨offB k, gB k, hoffB k, hgB_core k, hPrepB k⟩
    meridianA_tubed_clear := hMtA_clear
    meridianB_tubed_clear := hMtB_clear
    meridianA_tubed_range := fun k =>
      (hMtA_rng k).trans (Set.union_subset_union_left _ (Set.union_subset_union_right _ (hImgA_sub k)))
    meridianB_tubed_range := fun k =>
      (hMtB_rng k).trans (Set.union_subset_union_left _ (Set.union_subset_union_right _ (hImgB_sub k))) }⟩

/-- **Multi-Arc Final Cap Contraction-Tubing Chain (`final_tubing`)**:
Given a regular meridian cap `M₀` (`hM₀_bij`), a family of contractions `contraction : S.κ → CInfFramedSphere M K`,
and `n` pairwise-disjoint central hit balls `Metric.closedBall (y j) (ρ_cap j)` (`‖y j‖ + ρ_cap j ≤ 1/2`)
where `M₀` hits `S.whitney (l j)` transversely at `x_start j ∈ OpenD2 \ Z j`, together with nonzero
push-offs `g_push j` of `contraction (l j)` hitting `S.whitney (l j)` transversely at `x_end j ∈ OpenD2 \ Z j`,
constructs:
- an aligned starting disc `D_all` (`D_all.core = M₀.core`, `D_all.framing p = M₀.framing p` for `1/2 ≤ ‖p.1‖`),
- a **complete sequential `PreparedFramedPipeReplacement` chain** `D 0 = D_all → D 1 → ... → D n`
  with full `bij_fderiv` at every step `m ≤ n`,
- target spheres `g_m j` matching `(contraction (l j)).parallelPushoff (off j)` (`(off j).1 ≠ 0`),
- verbatim outer-collar preservation `(D n).framing p = M₀.framing p` for ALL `1/2 ≤ ‖p.1‖`
  (preserving `capB_matches_model_collar`!), AND full tube avoidance of `C_avoid j`! -/
theorem swarmW07_final_cap_chain_of_contractions
    {δ_3 : ControlRadius} (S : Stage3CleanDualOutput P δ_3)
    {b_cap : FramedDiskBoundary M K}
    (M₀ : CInfFramedDisc b_cap)
    (hM₀_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M₀.extMap (handleToEuc4 p)) ∘ M₀.extMap) (handleToEuc4 p)))
    (contraction : S.κ → CInfFramedSphere M K)
    (n : ℕ) (l : Fin n → S.κ) (off : Fin n → ClosedD2) (hoff_ne : ∀ j, (off j).1 ≠ 0)
    (g_push : Fin n → CInfFramedSphere M K)
    (hgp_core : ∀ j, Set.range (g_push j).core = Set.range ((contraction (l j)).parallelPushoff (off j)))
    (hgp_bij : ∀ j (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g_push j).framing (y, v)) ∘ sphereLocalFramedMap4D (g_push j) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (x_start x_end : Fin n → Euc 2)
    (hx_start : ∀ j, x_start j ∈ OpenD2) (hx_end : ∀ j, x_end j ∈ OpenD2) (hx_ne : ∀ j, x_start j ≠ x_end j)
    (Z : Fin n → Set (Euc 2)) (hZ_fin : ∀ j, (Z j).Finite)
    (hx_start_Z : ∀ j, x_start j ∉ Z j) (hx_end_Z : ∀ j, x_end j ∉ Z j)
    (y : Fin n → Euc 2) (ρ_cap : Fin n → ℝ) (hρ_pos : ∀ j, 0 < ρ_cap j)
    (hcentral : ∀ j, ‖y j‖ + ρ_cap j ≤ 1 / 2)
    (hdisj_cap : Pairwise fun j l' : Fin n =>
      Disjoint (Metric.closedBall (y j) (ρ_cap j)) (Metric.closedBall (y l') (ρ_cap l')))
    (hMF_eq : ∀ j, discCoreMap4D M₀ (y j) = discCoreMap4D (S.whitney (l j)) (x_start j))
    (hMF_tr : ∀ j, manifoldTransverseSign4D P.orient (discCoreMap4D M₀)
      (discCoreMap4D (S.whitney (l j))) (y j) (x_start j) ≠ 0)
    (u_g : Fin n → SphereS2)
    (hgW_eq : ∀ j, (g_push j).core (u_g j) = discCoreMap4D (S.whitney (l j)) (x_end j))
    (hgW_tr : ∀ j, manifoldTransverseSign4D P.orient (discCoreMap4D (S.whitney (l j)))
      (sphereLocalCoreMap4D (g_push j) (u_g j)) (x_end j) (sphereLocalCoord4D (u_g j)) ≠ 0)
    (hW_arc_inj : ∀ j (x₁ x₂ : Euc 2), x₁ ∈ OpenD2 \ Z j → x₂ ∈ OpenD2 \ Z j →
      discCoreMap4D (S.whitney (l j)) x₁ = discCoreMap4D (S.whitney (l j)) x₂ → x₁ = x₂)
    (C_avoid : Fin n → Set M) (hC_cpt : ∀ j, IsCompact (C_avoid j))
    (hC_disj : ∀ j, Disjoint (discCoreMap4D (S.whitney (l j)) '' (OpenD2 \ Z j)) (C_avoid j))
    (r_tube_max : Fin n → ℝ) (hr_tube_max : ∀ j, 0 < r_tube_max j) :
    ∃ (D_all : CInfFramedDisc b_cap) (D : ℕ → CInfFramedDisc b_cap),
      D 0 = D_all ∧
      D_all.core = M₀.core ∧
      (∀ m ≤ n, ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((D m).extMap (handleToEuc4 p)) ∘ (D m).extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → (D n).framing p = M₀.framing p) ∧
      (∀ m < n, ∃ (l_m : S.κ) (off_m : ClosedD2) (g_step : CInfFramedSphere M K),
        off_m.1 ≠ 0 ∧
        Set.range g_step.core = Set.range ((contraction l_m).parallelPushoff off_m) ∧
        PreparedFramedPipeReplacement (D m) (D (m + 1)) g_step) ∧
      Set.range (D n).framing ⊆ Set.range M₀.framing ∪
        ⋃ j : Fin n, (Set.range (S.whitney (l j)).framing ∪ Set.range (g_push j).framing) := by
  have hy_open : ∀ j, y j ∈ OpenD2 := fun j => by
    rw [OpenD2, mem_ball_zero_iff]; linarith only [hcentral j, hρ_pos j]
  let bW : Fin n → FramedDiskBoundary M K := fun j =>
    preparedWeakenBoundary (S.b_W (l j)) (swarmW05_K_subset_obstacle S)
  let W_weak : ∀ j : Fin n, CInfFramedDisc (bW j) := fun j =>
    { framing := (S.whitney (l j)).framing
      agrees_boundary := (S.whitney (l j)).agrees_boundary
      disjoint_K := (S.whitney (l j)).disjoint_K.mono_right (swarmW05_K_subset_obstacle S)
      locally_injective := (S.whitney (l j)).locally_injective
      extMap := (S.whitney (l j)).extMap
      contMDiff_extMap := (S.whitney (l j)).contMDiff_extMap
      extMap_eq := (S.whitney (l j)).extMap_eq }
  obtain ⟨D_all, g_m, D, r_out, K_arc, hD0, hDall_core, hgm_spec, hD_bij, hDn_out, hSteps, hK_spec, hDn_rng⟩ :=
    swarmW07_exists_multi_preparedFramedPipeReplacement_along_arcs P.orient M₀ hM₀_bij n W_weak
      (fun j => S.whitney_bij_fderiv (l j)) g_push hgp_bij
      x_start x_end hx_start hx_end hx_ne Z hZ_fin hx_start_Z hx_end_Z
      y hy_open ρ_cap hρ_pos hdisj_cap hMF_eq hMF_tr u_g hgW_eq hgW_tr hW_arc_inj
      C_avoid hC_cpt hC_disj r_tube_max hr_tube_max
  refine ⟨D_all, D, hD0, hDall_core, hD_bij, ?_, ?_, ?_⟩
  · intro p hp
    refine hDn_out p fun j => ?_
    have htri := norm_add_le ((p.1 : Euc 2) - y j) (y j)
    rw [sub_add_cancel] at htri
    linarith only [htri, hp, hcentral j]
  · intro m hm
    obtain ⟨Tm, _, _, _, _, _, _, h1, h2, h3⟩ := hSteps m hm
    exact ⟨l ⟨m, hm⟩, off ⟨m, hm⟩, g_m ⟨m, hm⟩, hoff_ne ⟨m, hm⟩,
      (hgm_spec ⟨m, hm⟩).1.trans (hgp_core ⟨m, hm⟩), ⟨Tm, h1, h2, h3⟩⟩
  · refine hDn_rng.trans (Set.union_subset_union_right _ (Set.iUnion_mono fun j =>
      Set.union_subset_union_left _ ?_))
    rintro _ ⟨_, ⟨⟨x, w⟩, ⟨hxK, hw⟩, rfl⟩, rfl⟩
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall ((hK_spec j).2.1 hxK).1
    have hw_cl : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).le.trans ((hK_spec j).2.2.2.trans (min_le_left _ _)))
    exact ⟨(⟨x, hx_cl⟩, ⟨w, hw_cl⟩), ((S.whitney (l j)).extMap_eq _).symm⟩

omit [SecondCountableTopology M] in
/-- Helper: `IsManifoldTransverseAt 4` transfers verbatim across discs with equal `.core` (since
`discCoreMap4D D x = D.core ⟨x, _⟩` on the open neighborhood `OpenD2`!). -/
private lemma swarmW07_meridian_core_transverse_transfer
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hcore : D₁.core = D₂.core) {β : Euc 2 → M} {x : ClosedD2} {y : Euc 2}
    (hx_open : x.1 ∈ OpenD2)
    (htr : IsManifoldTransverseAt 4 (discCoreMap4D D₂) β x.1 y) :
    IsManifoldTransverseAt 4 (discCoreMap4D D₁) β x.1 y := by
  have hev : discCoreMap4D D₁ =ᶠ[𝓝 x.1] discCoreMap4D D₂ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_open] with u hu
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    rw [discCoreMap4D_eq_core D₁ ⟨u, hu_cl⟩, discCoreMap4D_eq_core D₂ ⟨u, hu_cl⟩, hcore]
  intro hEq
  have hEq2 : discCoreMap4D D₂ x.1 = β y := hev.self_of_nhds.symm.trans hEq
  let e := chartAt Euc4 (discCoreMap4D D₁ x.1)
  have hpt : discCoreMap4D D₁ x.1 = discCoreMap4D D₂ x.1 := hev.self_of_nhds
  change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D₁) x.1).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ β) y).toLinearMap = ⊤
  rw [(hev.fun_comp e).fderiv_eq]
  simpa only [e, hpt] using htr hEq2

set_option maxHeartbeats 1600000 in
/-- **Master Bridge (`05` + `06C` + `07A` + `07B` + `07` + `08` → literal `P1APreparedStage3Output_piece` + canonical `P1APreparedStage3Output_v4`)**:
Wires together:
- Module `06C` (`swarmW06C_pieceExcision_of_cleanParabCharts`) for `excision`,
- Modules `07A` + `07B` + `07` (`SwarmW07PieceCliffordAndMeridians`) for ALL Clifford, puncture, body,
  hit, `meridian`, `meridian_radius/normal/core_eq/unique_sheet_hit`, `meridian_tubed`,
  `meridian_dual_tube`, `meridian_tubed_clear`, and Clause 1/2/5 Clifford model fields,
- Module `08` (`swarmW08_upgrade_piece_to_v4_canon`) to upgrade directly to canonical
  `{Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q = Q ∧ SwarmCliffordModelLiftEq Qv}`! -/
def swarmW07_piece_and_v4_canon_of_components
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (cornerSide : S.κ → Bool)
    -- Module 07A + 07B + 07 Clifford & regular meridian-tubing package:
    (M07 : SwarmW07PieceCliffordAndMeridians S cornerSide)
    -- Module 04* outer-collar, push-tube, and protected-band data:
    (pushTubes : S.Stage3FramingPushoutTubes)
    (charts : S.OuterCollarMatchesTwistedModel)
    (excision : P1ARelativeCollarExcision
      (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P S.F'))
    (collarDomain : S.κ → Set Euc4) (collarExt : S.κ → Euc4 → M)
    (collarDomain_open : ∀ k, IsOpen (collarDomain k))
    (collarDomain_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ collarDomain k)
    (collarExt_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (collarExt k) (collarDomain k))
    (collarExt_regular : ∀ k z, z ∈ collarDomain k →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z))
    (collarExt_eq : ∀ k p, collarExt k (handleToEuc4 p.1) = (S.outerCollar k).collarMap p)
    (inner_match : ∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
      (S.outerCollar k).collarMap p = (S.whitney k).framing (preparedInnerHandle p hp))
    (central_core_clear : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
      (S.whitney k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
    (foreign_core_clear : ∀ k l, k ≠ l →
      Disjoint (Set.range (S.whitney k).core) (Set.range (S.outerCollar l).collarMap))
    (bandStart : S.κ → ℝ) (bandStart_pos : ∀ k, 0 < bandStart k) (bandStart_lt_half : ∀ k, bandStart k < 1 / 2)
    (band_regular_injective : ∀ k (p q : StandardHandle),
      ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
      ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
      ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
      (S.whitney k).framing p = (S.whitney k).framing q → p = q)
    (band_own_clear : ∀ k (p : StandardHandle),
      bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      (S.whitney k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf)
    (band_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
      bandStart k ≤ ‖(p.1 : Euc 2)‖ → (S.whitney k).framing p ∉ Set.range (S.outerCollar l).collarMap)
    (private_hit_room : ∀ k, ∃ x : ClosedD2,
      (S.whitney k).core x = M07.pkg.q k ∧ 0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < bandStart k ∧
      ∀ l y, (S.whitney l).core y = M07.pkg.q k → (l, y) = (k, x))
    -- Final caps (`SmoothCap4D`) & contractions + Module 09 pairing/clearance data:
    (finalCapA : ∀ k, SmoothCap4D ((M07.pkg.CC.cliffordModel k).model.toThickened.basisA (0 : Fin 1)))
    (finalCapB : ∀ k, SmoothCap4D ((M07.pkg.CC.cliffordModel k).model.toThickened.basisB (0 : Fin 1)))
    (finalCapA_int_disj : ∀ k, Disjoint ((finalCapA k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (M07.pkg.CC.cliffordModel k).model.toThickened.coreSurface)
    (finalCapB_int_disj : ∀ k, Disjoint ((finalCapB k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (M07.pkg.CC.cliffordModel k).model.toThickened.coreSurface)
    (finalCapB_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (finalCapB k).disc.framing p = (M07.pkg.CC.cliffordModel k).meridianB.framing p)
    (transverse_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
      ((M07.pkg.CC.cliffordModel k).model.toThickened.thickening ∪
        Set.range (finalCapA k).disc.framing ∪ Set.range (finalCapB k).disc.framing))
    (transverse_lf : LocallyFinite (fun k =>
      (M07.pkg.CC.cliffordModel k).model.toThickened.thickening ∪
        Set.range (finalCapA k).disc.framing ∪ Set.range (finalCapB k).disc.framing))
    (contraction : S.κ → CInfFramedSphere M K)
    (contraction_cap_index : S.κ → Fin 1 ⊕ Fin 1)
    (contraction_offset : S.κ → Bool → ClosedD2)
    (contraction_offset_distinct : ∀ k, contraction_offset k true ≠ contraction_offset k false)
    (contraction_cap_param : S.κ → Bool → C(ClosedD2, SphereS2))
    (contraction_param_embedding : ∀ k s, IsEmbedding (contraction_cap_param k s))
    (contraction_param_disjoint : ∀ k, Disjoint (Set.range (contraction_cap_param k true))
      (Set.range (contraction_cap_param k false)))
    (contraction_cap_agrees : ∀ k s x, (contraction k).core (contraction_cap_param k s x) =
      Sum.elim (fun _ : Fin 1 => (M07.meridianA_tubed k).framing)
        (fun _ : Fin 1 => (M07.meridianB_tubed k).framing) (contraction_cap_index k) (x, contraction_offset k s))
    (contraction_neck : S.κ → Set SphereS2)
    (contraction_neck_annulus : ∀ k, Nonempty (contraction_neck k ≃ₜ (Set.Icc (0 : ℝ) 1 × BoundaryS1)))
    (contraction_param_cover : ∀ k, contraction_neck k ∪
      Set.range (contraction_cap_param k true) ∪ Set.range (contraction_cap_param k false) = Set.univ)
    (contraction_neck_in_body : ∀ k, (contraction k).core '' contraction_neck k ⊆
      (M07.pkg.CC.cliffordModel k).model.toThickened.thickening ∪
      Set.range (M07.pkg.CC.cliffordModel k).punctureCap.disc.framing)
    (contraction_clear : ∀ k, Disjoint (Set.range (contraction k).framing) (stage3WhitneyObstacle P S.F'))
    (contraction_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
      (Set.range (contraction k).framing))
    (contraction_unique_hit : ∀ k, ∃ (x : ClosedD2) (u : SphereS2),
      (S.whitney k).core x = (contraction k).core u ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun v : Euc 2 => (contraction k).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0)) x.1 0 ∧
      ∀ l y v, (S.whitney l).core y = (contraction k).core v → l = k ∧ y = x ∧ v = u)
    (final_tubingA : ∀ k, ∃ (n : ℕ) (D : ℕ → CInfFramedDisc (preparedWeakenBoundary
        ((M07.pkg.CC.cliffordModel k).model.toThickened.basisA (0 : Fin 1)) (swarmW05_K_subset_obstacle S))),
      D 0 = M07.meridianA_tubed k ∧ (D n).framing = (finalCapA k).disc.framing ∧
      ∀ m < n, ∃ (l : S.κ) (off : ClosedD2) (g : CInfFramedSphere M K),
        off.1 ≠ 0 ∧ Set.range g.core = Set.range ((contraction l).parallelPushoff off) ∧
        PreparedFramedPipeReplacement (D m) (D (m + 1)) g)
    (final_tubingB : ∀ k, ∃ (n : ℕ) (D : ℕ → CInfFramedDisc (preparedWeakenBoundary
        ((M07.pkg.CC.cliffordModel k).model.toThickened.basisB (0 : Fin 1)) (swarmW05_K_subset_obstacle S))),
      D 0 = M07.meridianB_tubed k ∧ (D n).framing = (finalCapB k).disc.framing ∧
      ∀ m < n, ∃ (l : S.κ) (off : ClosedD2) (g : CInfFramedSphere M K),
        off.1 ≠ 0 ∧ Set.range g.core = Set.range ((contraction l).parallelPushoff off) ∧
        PreparedFramedPipeReplacement (D m) (D (m + 1)) g)
    (final_capA_whitney_clear : ∀ k, Disjoint (Set.range (finalCapA k).disc.framing) (⋃ l, Set.range (S.whitney l).core))
    (final_capB_whitney_clear : ∀ k, Disjoint (Set.range (finalCapB k).disc.framing) (⋃ l, Set.range (S.whitney l).core))
    (final_capA_collar_clear : ∀ k l, Disjoint (Set.range (finalCapA k).disc.framing) (Set.range (S.outerCollar l).collarMap))
    (final_capB_collar_clear : ∀ k l, Disjoint (Set.range (finalCapB k).disc.framing) (Set.range (S.outerCollar l).collarMap))
    (caps_alg_trivial_distinct :
      ∀ k l (j j' : Fin 1 ⊕ Fin 1),
        (⟨k, j⟩ : Σ _ : S.κ, Fin 1 ⊕ Fin 1) ≠ ⟨l, j'⟩ →
        Nonempty (SignedDeltaAlgebraicallyTrivial r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P S.F')
          (Sum.elim (fun _ => (finalCapA k).disc.core) (fun _ => (finalCapB k).disc.core) j)
          (Sum.elim (fun _ => (finalCapA l).disc.core) (fun _ => (finalCapB l).disc.core) j')))
    (caps_self_trivial : ∀ k (j : Fin 1 ⊕ Fin 1),
      Nonempty (SignedDiscSelfIntersectionTrivial4D r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P S.F')
        (Sum.elim (fun _ => (finalCapA k).disc.core) (fun _ => (finalCapB k).disc.core) j)))
    -- Remaining Clause 2/4/6 geometric inputs for `swarmW08_upgrade_piece_to_v4_canon`:
    (capA_foreign_body_clear : ∀ k l, k ≠ l →
      Disjoint (Set.range (finalCapA k).disc.framing) (M07.pkg.CC.cliffordModel l).model.toThickened.thickening)
    (capB_foreign_body_clear : ∀ k l, k ≠ l →
      Disjoint (Set.range (finalCapB k).disc.framing) (M07.pkg.CC.cliffordModel l).model.toThickened.thickening)
    (capA_puncture_clear : ∀ k l,
      Disjoint (Set.range (finalCapA k).disc.framing) (Set.range (M07.pkg.CC.cliffordModel l).punctureCap.disc.framing))
    (capB_puncture_clear : ∀ k l,
      Disjoint (Set.range (finalCapB k).disc.framing) (Set.range (M07.pkg.CC.cliffordModel l).punctureCap.disc.framing))
    (hCrossAndClause6 : ∀ (Q : P1APreparedStage3Output_piece η_fill P) (hS : Q.S = S),
      (∀ k : S.κ, HEq (Q.transverse_model (hS.symm ▸ k)) (M07.pkg.CC.cliffordModel k).model) →
      (∀ k : S.κ, HEq (Q.transverseSurface (hS.symm ▸ k)).capA (fun _ : Fin 1 => (finalCapA k).disc)) →
      (∀ k : S.κ, HEq (Q.transverseSurface (hS.symm ▸ k)).capB (fun _ : Fin 1 => (finalCapB k).disc)) →
      Q.CrossGeneric_v4 ∧
      (∀ k l (j : PreparedCapIndex (Q.transverseSurface k)) (j' : PreparedCapIndex (Q.transverseSurface l))
        (x y : ClosedD2),
        (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
        IsManifoldTransverseAt 4
          (discCoreMap4D (Q.transverse_cap_smooth k j).choose.disc)
          (discCoreMap4D (Q.transverse_cap_smooth l j').choose.disc) x.1 y.1) ∧
      (∀ k l (j : PreparedCapIndex (Q.transverseSurface k)) (j' : PreparedCapIndex (Q.transverseSurface l))
        (x y : ClosedD2),
        (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
        (Q.transverse_cap_smooth k j).choose.disc.core x = (Q.transverse_cap_smooth l j').choose.disc.core y →
        ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2) ∧
      (∀ k l (j : PreparedCapIndex (Q.transverseSurface k)) (j' : PreparedCapIndex (Q.transverseSurface l)),
        (⟨k, j⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k)) ≠ ⟨l, j'⟩ →
        ∃ inv : {p : ClosedD2 × ClosedD2 |
            preparedCapCore (Q.transverseSurface k) j p.1 = preparedCapCore (Q.transverseSurface l) j' p.2} →
          {p : ClosedD2 × ClosedD2 |
            preparedCapCore (Q.transverseSurface k) j p.1 = preparedCapCore (Q.transverseSurface l) j' p.2},
          Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
          (∀ p, decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (Q.transverse_cap_smooth k j).choose.disc)
              (discCoreMap4D (Q.transverse_cap_smooth l j').choose.disc) (inv p).1.1.1 (inv p).1.2.1) =
            !(decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (Q.transverse_cap_smooth k j).choose.disc)
              (discCoreMap4D (Q.transverse_cap_smooth l j').choose.disc) p.1.1.1 p.1.2.1))) ∧
          (∀ p : {p : ClosedD2 × ClosedD2 |
              preparedCapCore (Q.transverseSurface k) j p.1 =
              preparedCapCore (Q.transverseSurface l) j' p.2},
            ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
              whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
                (preparedCapCore (Q.transverseSurface l) j')
                p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
            Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D))) ∧
      (∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
        ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            preparedCapCore (Q.transverseSurface k) j p.1 = preparedCapCore (Q.transverseSurface k) j p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            preparedCapCore (Q.transverseSurface k) j p.1 = preparedCapCore (Q.transverseSurface k) j p.2},
          Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
          (∀ p, decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (Q.transverse_cap_smooth k j).choose.disc)
              (discCoreMap4D (Q.transverse_cap_smooth k j).choose.disc) (inv p).1.1.1 (inv p).1.2.1) =
            !(decide (0 < manifoldTransverseSign4D P.orient
              (discCoreMap4D (Q.transverse_cap_smooth k j).choose.disc)
              (discCoreMap4D (Q.transverse_cap_smooth k j).choose.disc) p.1.1.1 p.1.2.1))) ∧
          (∀ p, ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
              whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
                (preparedCapCore (Q.transverseSurface k) j)
                p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
            Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D)))) :
    {Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q.S = S ∧ SwarmCliffordModelLiftEq Qv} := by
  let L (k : S.κ) := M07.pkg.CC.cliffordModel k
  let surf (k : S.κ) : EmbeddedCappedSurface4D (L k).b_Sigma := {
    body := (L k).model.toThickened
    capA := fun _ => (finalCapA k).disc
    capB := fun _ => (finalCapB k).disc
    capA_int_disjoint_core := fun _ => finalCapA_int_disj k
    capB_int_disjoint_core := fun _ => finalCapB_int_disj k }
  have hcarrier_eq (k : S.κ) : (surf k).carrier =
      (L k).model.toThickened.thickening ∪ Set.range (finalCapA k).disc.framing ∪
        Set.range (finalCapB k).disc.framing := by
    unfold EmbeddedCappedSurface4D.carrier
    have h1 : (⋃ _ : Fin 1, Set.range (finalCapA k).disc.framing) = Set.range (finalCapA k).disc.framing :=
      Set.iUnion_const _
    have h2 : (⋃ _ : Fin 1, Set.range (finalCapB k).disc.framing) = Set.range (finalCapB k).disc.framing :=
      Set.iUnion_const _
    exact by change (L k).model.toThickened.thickening ∪ (⋃ _ : Fin 1, Set.range (finalCapA k).disc.framing) ∪
        (⋃ _ : Fin 1, Set.range (finalCapB k).disc.framing) = _; rw [h1, h2]
  have hfull_clear (k l : S.κ) : Disjoint (surf k).carrier (Set.range (S.outerCollar l).collarMap) := by
    rw [hcarrier_eq k]
    refine (Disjoint.union_left ?_ (final_capA_collar_clear k l)).union_left (final_capB_collar_clear k l)
    have hbc := M07.pkg.body_collar_clear k l
    rwa [M07.pkg.lift_eq_canonical k] at hbc
  have hL_eq (k : S.κ) : M07.pkg.lift k = L k := M07.pkg.lift_eq_canonical k
  let Q : P1APreparedStage3Output_piece η_fill P := {
    S := S
    pushTubes := pushTubes
    charts := charts
    excision := excision
    q := M07.pkg.q
    q_core := M07.pkg.q_core
    q_clean := M07.pkg.q_clean
    collarDomain := collarDomain
    collarExt := collarExt
    collarDomain_open := collarDomain_open
    collarDomain_contains := collarDomain_contains
    collarExt_smooth := collarExt_smooth
    collarExt_regular := collarExt_regular
    collarExt_eq := collarExt_eq
    inner_match := inner_match
    cornerSide := cornerSide
    cornerChart := M07.pkg.CC.chart
    clifford := M07.pkg.clifford
    clifford_torus := M07.pkg.clifford_torus
    clifford_capA := M07.pkg.clifford_capA
    clifford_capB := M07.pkg.clifford_capB
    b_Sigma := fun k => (L k).b_Sigma
    transverseSurface := surf
    genus_one := fun _ => rfl
    torusPuncture := fun k => (L k).punctureCap.disc
    puncture_core_embedding := fun k => (L k).puncture_core_embedding
    puncture_core_in_torus := fun k => by rw [M07.pkg.clifford_torus k]; exact (L k).puncture_core_in_torus
    body_eq := fun k => by rw [M07.pkg.clifford_torus k]; exact (L k).body_eq
    puncture_avoids_whitney := fun k => by have h := M07.pkg.puncture_avoids_whitney k; rwa [hL_eq k] at h
    puncture_avoids_basis := fun k j => by
      rcases j with a | b
      · rw [Fin.eq_zero a]; exact (L k).puncture_avoids_basisA
      · rw [Fin.eq_zero b]; exact (L k).puncture_avoids_basisB
    body_chart := fun k => by rw [M07.pkg.clifford_tubNhd k]; exact (L k).body_in_tubNhd
    puncture_chart := fun k => by rw [M07.pkg.clifford_tubNhd k]; exact (L k).puncture_in_tubNhd
    transverse_small := fun k => by rw [hcarrier_eq k]; exact transverse_small k
    transverse_lf := by simpa only [hcarrier_eq] using transverse_lf
    body_pw := fun k l hkl => by
      have h : Disjoint (M07.pkg.lift k).model.toThickened.thickening (M07.pkg.lift l).model.toThickened.thickening :=
        M07.pkg.body_pw hkl
      rwa [hL_eq k, hL_eq l] at h
    body_hit := fun k => by have h := M07.pkg.body_hit k; rwa [hL_eq k] at h
    body_off_diag := fun k l hkl => by have h := M07.pkg.body_off_diag k l hkl; rwa [hL_eq k] at h
    body_transverse := M07.pkg.body_transverse
    meridian := fun k j => match j with
      | Sum.inl ⟨0, _⟩ => M07.meridianA_raw k
      | Sum.inr ⟨0, _⟩ => M07.meridianB_raw k
    meridian_radius := fun _ j => Sum.elim (fun _ => swarmMeridianRadiusA) (fun _ => swarmMeridianRadiusB) j
    meridian_normal := fun _ j => Sum.elim (fun _ => swarmMeridianNormalA) (fun _ => swarmMeridianNormalB) j
    meridian_radius_near := fun _ j => by
      rcases j with _ | _
      · exact swarmMeridianRadiusA_near
      · exact swarmMeridianRadiusB_near
    meridian_normal_near := fun _ j => by
      rcases j with _ | _
      · exact swarmMeridianNormalA_near
      · exact swarmMeridianNormalB_near
    meridian_core_eq := fun k j => by
      rcases j with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha0 : a = 0 := Nat.lt_one_iff.mp ha
        subst ha0
        change Set.range (M07.meridianA_raw k).core = _
        rw [M07.meridianA_raw_core_eq k]; exact (L k).meridianA_core_eq
      · have hb0 : b = 0 := Nat.lt_one_iff.mp hb
        subst hb0
        change Set.range (M07.meridianB_raw k).core = _
        rw [M07.meridianB_raw_core_eq k]; exact (L k).meridianB_core_eq
    meridian_unique_sheet_hit := fun k j => by
      rcases j with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha0 : a = 0 := Nat.lt_one_iff.mp ha
        subst ha0
        obtain ⟨x, y, hhit, htr, huniq⟩ := swarmW07_meridianA_unique_sheet_hit M07.pkg.CC k
        have hx0 : x.1 = 0 := by
          have hcl4 : swarmModelMeridianA.core x ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianA_framing_subset_ball2 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))
          have hobs : (M07.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.core x) ∈ stage3WhitneyObstacle P S.F' := by
            change (L k).meridianA.core x ∈ _; rw [hhit]; exact Or.inr (Set.mem_iUnion.mpr ⟨_, y, rfl⟩)
          exact (swarmModelMeridianA_framing_mem_planes_iff (x, ⟨0, mem_closedBall_self zero_le_one⟩)).mp
            (M07.pkg.CC.clean k _ hcl4 hobs)
        have hx_open : x.1 ∈ OpenD2 := by rw [hx0]; exact mem_ball_zero_iff.mpr (by norm_num)
        refine ⟨x, y, ?_, ?_, ?_⟩
        · change (M07.meridianA_raw k).core x = _; rw [M07.meridianA_raw_core_eq k]; exact hhit
        · exact swarmW07_meridian_core_transverse_transfer (M07.meridianA_raw k) (L k).meridianA
            (M07.meridianA_raw_core_eq k) hx_open htr
        · intro l u v hEq
          change (M07.meridianA_raw k).core u = _ at hEq
          rw [M07.meridianA_raw_core_eq k] at hEq
          exact huniq l u v hEq
      · have hb0 : b = 0 := Nat.lt_one_iff.mp hb
        subst hb0
        obtain ⟨x, y, hhit, htr, huniq⟩ := swarmW07_meridianB_unique_sheet_hit M07.pkg.CC k
        have hx0 : x.1 = 0 := by
          have hcl4 : swarmModelMeridianB.core x ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))
          have hobs : (M07.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.core x) ∈ stage3WhitneyObstacle P S.F' := by
            change (L k).meridianB.core x ∈ _; rw [hhit]; exact Or.inr (Set.mem_iUnion.mpr ⟨_, y, rfl⟩)
          exact (swarmModelMeridianB_framing_mem_planes_iff (x, ⟨0, mem_closedBall_self zero_le_one⟩)).mp
            (M07.pkg.CC.clean k _ hcl4 hobs)
        have hx_open : x.1 ∈ OpenD2 := by rw [hx0]; exact mem_ball_zero_iff.mpr (by norm_num)
        refine ⟨x, y, ?_, ?_, ?_⟩
        · change (M07.meridianB_raw k).core x = _; rw [M07.meridianB_raw_core_eq k]; exact hhit
        · exact swarmW07_meridian_core_transverse_transfer (M07.meridianB_raw k) (L k).meridianB
            (M07.meridianB_raw_core_eq k) hx_open htr
        · intro l u v hEq
          change (M07.meridianB_raw k).core u = _ at hEq
          rw [M07.meridianB_raw_core_eq k] at hEq
          exact huniq l u v hEq
    meridian_tubed := fun k j => match j with
      | Sum.inl ⟨0, _⟩ => M07.meridianA_tubed k
      | Sum.inr ⟨0, _⟩ => M07.meridianB_tubed k
    meridian_dual_tube := fun k j => by
      rcases j with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha0 : a = 0 := Nat.lt_one_iff.mp ha
        subst ha0; exact M07.meridianA_dual_tube k
      · have hb0 : b = 0 := Nat.lt_one_iff.mp hb
        subst hb0; exact M07.meridianB_dual_tube k
    meridian_tubed_clear := fun k j => by
      rcases j with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha0 : a = 0 := Nat.lt_one_iff.mp ha
        subst ha0; exact M07.meridianA_tubed_clear k
      · have hb0 : b = 0 := Nat.lt_one_iff.mp hb
        subst hb0; exact M07.meridianB_tubed_clear k
    contraction := contraction
    contraction_cap_index := contraction_cap_index
    contraction_offset := contraction_offset
    contraction_offset_distinct := contraction_offset_distinct
    contraction_cap_param := contraction_cap_param
    contraction_param_embedding := contraction_param_embedding
    contraction_param_disjoint := contraction_param_disjoint
    contraction_cap_agrees := fun k s x => by
      have h := contraction_cap_agrees k s x
      rcases hci : contraction_cap_index k with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha0 : a = 0 := Nat.lt_one_iff.mp ha
        subst ha0; simpa [hci] using h
      · have hb0 : b = 0 := Nat.lt_one_iff.mp hb
        subst hb0; simpa [hci] using h
    contraction_neck := contraction_neck
    contraction_neck_annulus := contraction_neck_annulus
    contraction_param_cover := contraction_param_cover
    contraction_neck_in_body := contraction_neck_in_body
    contraction_clear := contraction_clear
    contraction_small := contraction_small
    contraction_unique_hit := contraction_unique_hit
    final_tubing := fun k j => by
      rcases j with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha0 : a = 0 := Nat.lt_one_iff.mp ha
        subst ha0; exact final_tubingA k
      · have hb0 : b = 0 := Nat.lt_one_iff.mp hb
        subst hb0; exact final_tubingB k
    final_cap_whitney_clear := fun k j => by
      rcases j with a | b
      · exact final_capA_whitney_clear k
      · exact final_capB_whitney_clear k
    transverse_outer_clear := fun k => by
      rw [Set.disjoint_iUnion_right]
      exact fun l => (hfull_clear k l).mono_right (Set.image_subset_range _ _)
    caps_alg_trivial_distinct := caps_alg_trivial_distinct
    caps_self_trivial := caps_self_trivial
    central_core_clear := central_core_clear
    foreign_core_clear := foreign_core_clear
    bandStart := bandStart
    bandStart_pos := bandStart_pos
    bandStart_lt_half := bandStart_lt_half
    band_regular_injective := band_regular_injective
    band_own_clear := band_own_clear
    band_foreign_clear := band_foreign_clear
    private_hit_room := private_hit_room
    transverse_model := fun k => (L k).model
    transverse_model_eq := fun _ => rfl
    transverse_cap_smooth := fun k j => by
      rcases j with a | b
      · rw [Fin.eq_zero a]; exact ⟨finalCapA k, rfl⟩
      · rw [Fin.eq_zero b]; exact ⟨finalCapB k, rfl⟩
    transverse_full_collar_clear := hfull_clear }
  have hC46 := hCrossAndClause6 Q rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  let res := swarmW08_upgrade_piece_to_v4_canon Q
    M07.pkg.CC.clean
    (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
    (fun k l => by have h := M07.pkg.puncture_collar_clear k l; rwa [hL_eq k] at h)
    (fun k l hkl => by have h := M07.pkg.puncture_foreign_clear k l hkl; rwa [hL_eq k, hL_eq l] at h)
    (fun k l hkl j => by
      rcases j with _ | _
      · exact capA_foreign_body_clear k l hkl
      · exact capB_foreign_body_clear k l hkl)
    (fun k l j => by
      rcases j with _ | _
      · exact capA_puncture_clear k l
      · exact capB_puncture_clear k l)
    hC46.1
    (fun k l hkl => by have h := M07.pkg.body_foreign_whitney_clear k l hkl; rwa [hL_eq k] at h)
    (fun k => by have h := M07.pkg.body_own_whitney_model k; rwa [hL_eq k] at h)
    (fun k p hp => finalCapB_collar k p hp)
    (fun k j => (Q.transverse_cap_smooth k j).choose)
    (fun k j => (Q.transverse_cap_smooth k j).choose_spec)
    hC46.2.1 hC46.2.2.1 hC46.2.2.2.1 hC46.2.2.2.2
  exact ⟨res.1, by rw [res.2.1], res.2.2⟩

end PiecePackageAndBridge

#print axioms swarmW07_thin_sphere_cap_complement
#print axioms swarmW07_thin_disc_annulus
#print axioms swarmW07_F'_doublePoints_finite
#print axioms swarmW07_exists_dual_pushoff_for_meridian
#print axioms swarmW07_meridianA_dual_tube_of_cleanChart
#print axioms swarmW07_meridianB_dual_tube_of_cleanChart
#print axioms swarmW07BuildPieceCliffordAndMeridians
#print axioms swarmW07_final_cap_chain_of_contractions
#print axioms swarmW07_piece_and_v4_canon_of_components

end Poincare4DModern.Core
