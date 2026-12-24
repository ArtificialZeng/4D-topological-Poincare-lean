import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_4_BaseAlign4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Prep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (L17.5c): B-Cap Restriction, Alignment & Pinched Grope Extension
(`OAI_SwarmP1BDirect_Step1_L17_5_Helpers4D`)

Three compact geometric helpers for BKKPR Lemma 17.5 (`Step1A_Sub4_L17_5_RaiseBSide`):
1. Basis-region clearance (`step1_l17_5_basis_disj_torInt`, `step1_l17_5_basis_disj_2rho`,
   `step1_l17_5_basis_disj_core`) and opposite-side collar disjointness
   (`step1_l17_5_thinCollar_sides_disj`).
2. `step1_l17_5_align_embedded_B_caps`: restricts embedded, pairwise framing-disjoint B-caps
   `C_B1 β` (whose boundaries `(b_B β).subDisc 0 (η β)` sit ON `S_B h.torusMap l`, with outer open
   collars `{r_in β ≤ ‖p.1‖ < 1}` avoiding all `S_B.thickening`) to `closedBall 0 (r_in β)`,
   calls `step1_caps_align_transverse_to_SB_family` directly (fixing `CollarB` pointwise!), and
   pushes the FULL `C_B1 β` by the exact same global bijection `Φ_all` — preserving global
   injectivity, pairwise framing-disjointness, local finiteness, outer collar, and transversality!
3. `step1_l17_5_extendGropeSubDisc_to_thinNormal`: pinched extension of a tubed height-`(a + 1)`
   grope `G` from `(S_B.basis{A,B} l).subDisc 0 η_in` to `(S_B.thinNormal ρ ...).basis{A,B} l`
   when `(G.bodyCarrier ∩ S_B.thickening) \ range b_in.map` is closed and avoids `S_thin`, the
   `2ρ`-shell, and the collar core, keeping `V_clear` localized to `side`'s own thin collar!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Basis & Opposite-Side Collar Disjointness -/

lemma step1_l17_5_basis_normV_eq_one {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) (side : Bool)
    (p : attachingRegion) :
    ∃ z ∈ modelPuncturedTorus4D,
      (if side then S.toThickened.basisB l else S.toThickened.basisA l).map p = S.torusMap l z ∧
      ‖torusThickInvV z‖ = 1 := by
  have hcos_pos (t : ℝ) (ht : |t| ≤ 1 / 8) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.pi_gt_three],
      by linarith [(abs_le.mp ht).2, Real.pi_gt_three]⟩
  have ht0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have hanti_far : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) 0 =
        -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) - 1 := by
      simp [rotAngle2D, torusAntiE0, torusBaseE0]
    have hge : 1 ≤ |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) 0| := by
      rw [h0, abs_of_neg (by linarith [hcos_pos _ ht0])]; linarith [hcos_pos _ ht0]
    have hle := Real.norm_eq_abs _ ▸
      PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    nlinarith [norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0)]
  cases side
  · let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    refine ⟨torusBasisAMap p, ⟨((θ, φ), v), ⟨?_, trivial⟩, rfl⟩, S.basisA_eq l p, ?_⟩
    · change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖, hanti_far]
    · unfold torusBasisAMap
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      rw [hinv.2.2, norm_rotAngle2D, norm_torusBaseE0]
  · let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    refine ⟨torusBasisBMap p, ⟨((θ, φ), v), ⟨?_, trivial⟩, rfl⟩, S.basisB_eq l p, ?_⟩
    · change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖, hanti_far]
    · unfold torusBasisBMap
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      rw [hinv.2.2, norm_rotAngle2D, norm_torusAntiE0]

lemma step1_l17_5_basis_disj_torInt {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l l' : Fin S.toThickened.genus) (side : Bool) :
    Disjoint (Set.range (if side then S.toThickened.basisB l else S.toThickened.basisA l).map)
      (S.torusMap l' '' modelPuncturedTorus4DInt) := by
  rw [Set.disjoint_left]; intro y hyB hyI
  have hNotInt : y ∉ S.toThickened.intSet := by
    cases side
    · exact (S.basisA_subset_bdry l hyB).2
    · exact (S.basisB_subset_bdry l hyB).2
  apply hNotInt; rw [S.intSet_eq]
  exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l', hyI⟩))

lemma step1_l17_5_basis_disj_shell_lt1 {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l l' : Fin S.toThickened.genus) (side : Bool)
    {r : ℝ} (hr : r < 1) :
    Disjoint (Set.range (if side then S.toThickened.basisB l else S.toThickened.basisA l).map)
      (S.torusMap l' '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ r}) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨w, ⟨hwM, hwR⟩, hEq⟩
  obtain ⟨z, hzM, hzEq, hz1⟩ := step1_l17_5_basis_normV_eq_one S l side p
  rw [hzEq] at hEq
  by_cases hll : l = l'
  · subst hll; have hzw := S.injOn_torus l hwM hzM hEq
    rw [hzw, hz1] at hwR; linarith
  · exact Set.disjoint_left.mp (S.torus_pw_disjoint hll) ⟨z, hzM, rfl⟩ ⟨w, hwM, hEq⟩

lemma step1_l17_5_basis_disj_core {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) (side : Bool) :
    Disjoint (Set.range (if side then S.toThickened.basisB l else S.toThickened.basisA l).map)
      S.toThickened.coreSurface := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyC
  obtain ⟨z, hzM, hzEq, hz1⟩ := step1_l17_5_basis_normV_eq_one S l side p
  rw [S.coreSurface_eq] at hyC
  rcases hyC with ⟨_, ⟨q, ⟨hqB, hq0⟩, rfl⟩, hEq⟩ | hTor
  · have hmem : S.baseMap (handleToEuc4 q) ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap l '' modelPuncturedTorus4D) :=
      ⟨⟨_, ⟨q, hqB, rfl⟩, rfl⟩, ⟨z, hzM, hzEq.symm.trans hEq.symm⟩⟩
    rw [S.base_inter_torus l] at hmem
    rcases hmem with ⟨_, ⟨qs, hqs, rfl⟩, hEq2⟩
    have hqsB : qs ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
      punctureSeam_subset_puncturedDiscBase S.genus_pos l hqs
    have hqEq := isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨qs, hqsB, rfl⟩ ⟨q, hqB, rfl⟩ hEq2)
    have hNotInt : (if side then S.toThickened.basisB l else S.toThickened.basisA l).map p ∉ S.toThickened.intSet := by
      cases side
      · exact (S.basisA_subset_bdry l ⟨p, rfl⟩).2
      · exact (S.basisB_subset_bdry l ⟨p, rfl⟩).2
    apply hNotInt; rw [S.intSet_eq]
    refine Or.inr (mem_iUnion.mpr ⟨l, handleToEuc4 qs, ⟨qs, ⟨hqs, ?_⟩, rfl⟩, hEq2.trans hEq⟩)
    change (qs.2 : Euc2) ∈ OpenD2
    rw [congrArg Prod.snd hqEq, hq0]; exact mem_ball_self zero_lt_one
  · rcases mem_iUnion.mp hTor with ⟨l', _, ⟨⟨θ, φ⟩, htp, rfl⟩, hEq⟩
    have hwM : torusThickMap θ.1 φ.1 0 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨htp, trivial⟩, rfl⟩
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by rw [norm_zero]; norm_num)
    exact Set.disjoint_left.mp (step1_l17_5_basis_disj_shell_lt1 S l l' side (r := 0) zero_lt_one)
      ⟨p, rfl⟩ ⟨_, ⟨hwM, by rw [hinv.2.2, norm_zero]⟩, hEq⟩

lemma step1_l17_5_thinCollar_sides_disj {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Disjoint
      (thinCollarModel4D ρ false '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (thinCollarModel4D ρ true '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  have hi1 := thinCollarModel4D_invCoords hρ1 false (thinCollarDom_of_band hρ0 hρ1 hz₁.1 hz₁.2.1 hz₁.2.2)
  have hi2 := thinCollarModel4D_invCoords hρ1 true (thinCollarDom_of_band hρ0 hρ1 hz₂.1 hz₂.2.1 hz₂.2.2)
  have hvEq : (torusThickInvV (thinCollarModel4D ρ false z₁)) 0 =
      (torusThickInvV (thinCollarModel4D ρ true z₂)) 0 := congrArg (fun v : Euc4 => torusThickInvV v 0) hEq.symm
  rw [hi1.2.2.2.2.2, hi2.2.2.2.2.2] at hvEq
  have hcos_pos (t : ℝ) (ht : |t| ≤ 1 / 8) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.pi_gt_three],
      by linarith [(abs_le.mp ht).2, Real.pi_gt_three]⟩
  have hbd1 : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z₁).2 (1 : Fin 2)).trans hz₁.2.2
    linarith
  have hbd2 : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z₂).2 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z₂).2 (1 : Fin 2)).trans hz₂.2.2
    linarith
  have hpos : 0 < (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z₁).1‖ - 1)) *
      Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1) := mul_pos hi1.1 (hcos_pos _ hbd1)
  have hneg : (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z₂).1‖ - 1)) *
      (-Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₂).2 1)) < 0 :=
    mul_neg_of_pos_of_neg hi2.1 (neg_lt_zero.mpr (hcos_pos _ hbd2))
  simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
    rotAngle2D, torusBaseE0, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, sub_zero, mul_neg] at hvEq
  linarith

/-! ## Section 2 — Radial Restriction & Alignment of Embedded B-Caps -/

/-- Radial restriction of an embedded `SmoothCap4D b` to `closedBall 0 r_in` (`0 < r_in < 1`). -/
def step1_l17_5_restrictCap {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {r_in : ℝ} (hr0 : 0 < r_in) (hr1 : r_in < 1) :
    Σ b_shr : FramedDiskBoundary M K,
      { C_shr : SmoothCap4D b_shr //
        (∀ z : Euc4, C_shr.disc.extMap z = C.disc.extMap (affDisc4D 0 r_in z)) ∧
        (∀ p : StandardHandle, C_shr.disc.framing p = C.disc.framing
          (⟨r_in • p.1.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
            nlinarith [hr0, hr1, norm_nonneg p.1.1, mem_closedBall_zero_iff.mp p.1.2])⟩, p.2)) } := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let mkP (p : StandardHandle) : StandardHandle :=
    (⟨r_in • p.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith [hr0, hr1, norm_nonneg p.1.1, mem_closedBall_zero_iff.mp p.1.2])⟩, p.2)
  have hmkP_eq (p : StandardHandle) : affDisc4D 0 r_in (handleToEuc4 p) = handleToEuc4 (mkP p) := by
    simp [affDisc4D, handleToEuc4, mkP]
  have hmkP_inj : Function.Injective mkP := fun p₁ p₂ hEq => by
    have h1 : r_in • p₁.1.1 = r_in • p₂.1.1 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) hEq
    exact Prod.ext (Subtype.ext (smul_right_injective Euc2 hr0.ne' h1)) (Prod.mk.inj hEq).2
  let f : StandardHandle → M := fun p => C.disc.framing (mkP p)
  have hmkP_cont : Continuous mkP := by
    refine Continuous.prodMk ?_ continuous_snd
    exact Continuous.subtype_mk
      ((continuous_const (y := r_in)).smul (continuous_subtype_val.comp (continuous_fst (X := ClosedD2) (Y := ClosedD2)))) _
  have hf_cont : Continuous f := C.disc.framing.continuous.comp hmkP_cont
  have hf_inj : Function.Injective f := hInj.comp hmkP_inj
  let b_shr : FramedDiskBoundary M K :=
    { map := fun p => f p.1
      isEmbedding := ((hf_cont.comp continuous_subtype_val).isClosedEmbedding
        (hf_inj.comp Subtype.val_injective)).isEmbedding
      disjoint_obstacle := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mkP p.1, rfl⟩) }
  let e_lin : Euc4 ≃ₗ[ℝ] Euc4 :=
    { toFun := affDisc4D 0 r_in
      map_add' := fun x y => by ext i; fin_cases i <;> simp [affDisc4D, euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [affDisc4D, euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
      invFun := affDisc4D 0 r_in⁻¹
      left_inv := fun x => by
        dsimp only [affDisc4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, zero_add, smul_smul,
          inv_mul_cancel₀ hr0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
      right_inv := fun x => by
        dsimp only [affDisc4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, zero_add, smul_smul,
          mul_inv_cancel₀ hr0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod] }
  let e_cle : Euc4 ≃L[ℝ] Euc4 := e_lin.toContinuousLinearEquiv
  let C_shr : SmoothCap4D b_shr :=
    { disc :=
        { framing := ⟨f, hf_cont⟩
          locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h => hf_inj h⟩
          disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mkP p, rfl⟩)
          agrees_boundary := fun _ => rfl
          extMap := fun z => C.disc.extMap (affDisc4D 0 r_in z)
          contMDiff_extMap := C.disc.contMDiff_extMap.comp e_cle.contDiff.contMDiff
          extMap_eq := fun p => by rw [hmkP_eq p, C.disc.extMap_eq]; rfl }
      bij_fderiv := fun p => by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (C.disc.extMap (handleToEuc4 (mkP p))) ∘ C.disc.extMap) (handleToEuc4 (mkP p)) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            C.disc.contMDiff_extMap.contMDiffAt
        have hdiff : DifferentiableAt ℝ
            (chartAt Euc4 (C.disc.extMap (handleToEuc4 (mkP p))) ∘ C.disc.extMap) (e_cle (handleToEuc4 p)) := by
          change DifferentiableAt ℝ _ (affDisc4D 0 r_in (handleToEuc4 p))
          rw [hmkP_eq p]; exact (contMDiffAt_iff_contDiffAt.mp hch).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ
          ((chartAt Euc4 (C.disc.extMap (affDisc4D 0 r_in (handleToEuc4 p))) ∘ C.disc.extMap) ∘ (e_cle : Euc4 → Euc4))
          (handleToEuc4 p))
        have heq_pt : affDisc4D 0 r_in (handleToEuc4 p) = handleToEuc4 (mkP p) := hmkP_eq p
        rw [heq_pt, fderiv_comp (handleToEuc4 p) hdiff e_cle.differentiableAt, e_cle.fderiv]
        have hbij1 := C.bij_fderiv (mkP p)
        rw [show (e_cle (handleToEuc4 p)) = handleToEuc4 (mkP p) from heq_pt]
        exact hbij1.comp e_cle.bijective
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hqEq⟩
        have hpq := hf_inj hqEq
        have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rw [congrArg Prod.fst hpq] at h1; linarith }
  exact ⟨b_shr, ⟨C_shr, fun _ => rfl, fun _ => rfl⟩⟩

/-- Aligns a countable family of **embedded, pairwise framing-disjoint** B-caps `C_B1` transverse
to every `S_B h.coreSurface` (and off `step1_surfaceBasisCoreSet (S_B h)` on `OpenD2`), by running
`step1_caps_align_transverse_to_SB_family` on their `r_in`-restricted subcaps while fixing every
outer collar `{r_in β ≤ ‖p.1‖ ≤ 1}` pointwise! -/
theorem step1_l17_5_align_embedded_B_caps
    {K : Set M} {H : Type}
    {b_SB : H → FramedDiskBoundary M K} (S_B : ∀ h : H, SmoothModelSurfaceStage4D (b_SB h))
    (O_SB : H → Set M) (hOSB_open : ∀ h, IsOpen (O_SB h))
    (hOSB_th : ∀ h, (S_B h).toThickened.thickening ⊆ O_SB h)
    (hOSB_pw : Pairwise fun h₁ h₂ => Disjoint (O_SB h₁) (O_SB h₂))
    (hOSB_K : ∀ h, Disjoint (O_SB h) K)
    (hOSB_lf : LocallyFinite O_SB)
    (Z_base : Set M) (hZb_cl : IsClosed Z_base)
    (hZb_bSB : ∀ h, Set.range (b_SB h).map ⊆ Z_base)
    (hZb_torInt : ∀ h l, Disjoint Z_base ((S_B h).torusMap l '' modelPuncturedTorus4DInt))
    (hZb_torCore : ∀ h l, Disjoint ((S_B h).torusMap l '' modelPuncturedTorusCore) Z_base)
    (η : (Σ h : H, Fin (S_B h).toThickened.genus × Bool) → ℝ)
    (hη0 : ∀ β, 0 < η β) (hη32 : ∀ β, η β ≤ 1 / 32)
    (C_B1 : ∀ β : Σ h : H, Fin (S_B h).toThickened.genus × Bool,
      SmoothCap4D ((if β.2.2 then (S_B β.1).toThickened.basisB β.2.1
        else (S_B β.1).toThickened.basisA β.2.1).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)))
    (r_in : (Σ h : H, Fin (S_B h).toThickened.genus × Bool) → ℝ)
    (hrin0 : ∀ β, 0 < r_in β) (hrin1 : ∀ β, r_in β < 1)
    (hCB1_inj : ∀ β, Function.Injective (C_B1 β).disc.framing)
    (hCB1_pw : Pairwise fun β₁ β₂ => Disjoint (Set.range (C_B1 β₁).disc.framing) (Set.range (C_B1 β₂).disc.framing))
    (hCB1_lf : LocallyFinite fun β => Set.range (C_B1 β).disc.framing)
    (hCB1_col : ∀ β h, Disjoint ((C_B1 β).disc.framing '' {p : StandardHandle |
      r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}) (S_B h).toThickened.thickening)
    (hCB1_disj_Zb : ∀ β, Disjoint (Set.range (C_B1 β).disc.framing) Z_base)
    (hCB1_finB : ∀ h, {β | (Set.range (C_B1 β).disc.framing ∩ O_SB h).Nonempty}.Finite) :
    ∃ (Φ : H → SmoothDiffeo4D M)
      (C_B3 : ∀ β : Σ h : H, Fin (S_B h).toThickened.genus × Bool,
        SmoothCap4D ((if β.2.2 then (S_B β.1).toThickened.basisB β.2.1
          else (S_B β.1).toThickened.basisA β.2.1).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β))),
      (∀ h x, x ∉ O_SB h → Φ h x = x) ∧
      (∀ h x, x ∈ Z_base → Φ h x = x) ∧
      (∀ β, Function.Injective (C_B3 β).disc.framing) ∧
      (Pairwise fun β₁ β₂ => Disjoint (Set.range (C_B3 β₁).disc.framing) (Set.range (C_B3 β₂).disc.framing)) ∧
      (LocallyFinite fun β => Set.range (C_B3 β).disc.framing) ∧
      (∀ β p, r_in β ≤ ‖(p.1 : Euc2)‖ → (C_B3 β).disc.framing p = (C_B1 β).disc.framing p) ∧
      (∀ β, Set.range (C_B3 β).disc.framing ⊆
        Set.range (C_B1 β).disc.framing ∪ ⋃ (h : H) (_ : (Set.range (C_B1 β).disc.framing ∩ O_SB h).Nonempty), O_SB h) ∧
      (∀ β, Disjoint (Set.range (C_B3 β).disc.framing) Z_base) ∧
      (∀ β h, Disjoint ((C_B3 β).disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
        (step1_surfaceBasisCoreSet (S_B h))) ∧
      (∀ β h (x : ClosedD2), (C_B3 β).disc.core x ∈ (S_B h).toThickened.coreSurface →
        ∃ u ∈ strictRootPuncturedBase (S_B h).toThickened.genus,
          (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) = (C_B3 β).disc.core x) ∧
      (∀ β h (x : ClosedD2) (u : Euc2), u ∈ strictRootPuncturedBase (S_B h).toThickened.genus →
        IsManifoldTransverseAt 4 (discCoreMap4D (C_B3 β).disc)
          (fun w : Euc2 => (S_B h).baseMap (euc2ProdToEuc4 (w, 0))) x.1 u) ∧
      (∀ h, {p : (Σ h : H, Fin (S_B h).toThickened.genus × Bool) × ClosedD2 |
        (C_B3 p.1).disc.core p.2 ∈ (S_B h).toThickened.coreSurface}.Finite) := by
  classical
  let B := Σ h : H, Fin (S_B h).toThickened.genus × Bool
  let b_orig (β : B) := if β.2.2 then (S_B β.1).toThickened.basisB β.2.1 else (S_B β.1).toThickened.basisA β.2.1
  let b_sub (β : B) := (b_orig β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let CollarB : Set M := ⋃ β : B, (C_B1 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖}
  have hColB_cl : IsClosed CollarB :=
    (hCB1_lf.subset fun β => image_subset_range _ _).isClosed_iUnion fun β =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (C_B1 β).disc.framing.continuous).isClosed
  have hColB_disj_torInt (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint CollarB ((S_B h).torusMap l '' modelPuncturedTorus4DInt) := by
    refine disjoint_iUnion_left.mpr fun β => Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp_ge, rfl⟩ hyI
    have hI_sub : (S_B h).torusMap l '' modelPuncturedTorus4DInt ⊆ (S_B h).toThickened.thickening := by
      rw [(S_B h).thickening_eq]
      have hsub : modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D := by
        rintro _ ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
        exact ⟨(q, v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, rfl⟩
      exact (image_mono hsub).trans
        ((subset_iUnion (fun l' => (S_B h).torusMap l' '' modelPuncturedTorus4D) l).trans subset_union_right)
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · exact Set.disjoint_left.mp (hCB1_col β h) ⟨p, ⟨hp_ge, hlt⟩, rfl⟩ (hI_sub hyI)
    · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      have hmem_orig : (C_B1 β).disc.framing p ∈ Set.range (b_orig β).map := by
        rw [(C_B1 β).disc.agrees_boundary pa]; exact Set.range_comp_subset_range _ (b_orig β).map ⟨pa, rfl⟩
      by_cases hh : β.1 = h
      · rcases β with ⟨h', l', s'⟩; dsimp only at hh; subst hh
        exact Set.disjoint_left.mp (step1_l17_5_basis_disj_torInt (S_B h') l' l s') hmem_orig hyI
      · have hsub_th : Set.range (b_orig β).map ⊆ (S_B β.1).toThickened.thickening := by
          dsimp only [b_orig]; split_ifs
          · exact (S_B β.1).toThickened.basisB_subset β.2.1
          · exact (S_B β.1).toThickened.basisA_subset β.2.1
        exact Set.disjoint_left.mp (hOSB_pw hh) (hOSB_th _ (hsub_th hmem_orig)) (hOSB_th _ (hI_sub hyI))
  have hColB_disj_core (h : H) : Disjoint CollarB (S_B h).toThickened.coreSurface := by
    refine disjoint_iUnion_left.mpr fun β => Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp_ge, rfl⟩ hyC
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · exact Set.disjoint_left.mp (hCB1_col β h) ⟨p, ⟨hp_ge, hlt⟩, rfl⟩ ((S_B h).toThickened.coreSurface_subset hyC)
    · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      have hmem_orig : (C_B1 β).disc.framing p ∈ Set.range (b_orig β).map := by
        rw [(C_B1 β).disc.agrees_boundary pa]; exact Set.range_comp_subset_range _ (b_orig β).map ⟨pa, rfl⟩
      by_cases hh : β.1 = h
      · rcases β with ⟨h', l', s'⟩; dsimp only at hh; subst hh
        exact Set.disjoint_left.mp (step1_l17_5_basis_disj_core (S_B h') l' s') hmem_orig hyC
      · have hsub_th : Set.range (b_orig β).map ⊆ (S_B β.1).toThickened.thickening := by
          dsimp only [b_orig]; split_ifs
          · exact (S_B β.1).toThickened.basisB_subset β.2.1
          · exact (S_B β.1).toThickened.basisA_subset β.2.1
        exact Set.disjoint_left.mp (hOSB_pw hh) (hOSB_th _ (hsub_th hmem_orig))
          (hOSB_th _ ((S_B h).toThickened.coreSurface_subset hyC))
  let Z_fix (_ : H) : Set M := Z_base ∪ CollarB
  let R (β : B) := step1_l17_5_restrictCap (C_B1 β) (hCB1_inj β) (hrin0 β) (hrin1 β)
  let b_shr (β : B) := (R β).1
  let C_shr (β : B) : SmoothCap4D (b_shr β) := (R β).2.1
  have hCshr_sub (β : B) : Set.range (C_shr β).disc.framing ⊆ Set.range (C_B1 β).disc.framing := by
    rintro _ ⟨p, rfl⟩; rw [(R β).2.2.2 p]; exact ⟨_, rfl⟩
  have hCshr_inj (β : B) : Function.Injective (C_shr β).disc.framing := fun p₁ p₂ hEq => by
    rw [(R β).2.2.2 p₁, (R β).2.2.2 p₂] at hEq
    have hq := hCB1_inj β hEq
    exact Prod.ext (Subtype.ext (smul_right_injective Euc2 (hrin0 β).ne'
      (congrArg (fun q : StandardHandle => (q.1 : Euc2)) hq))) (Prod.mk.inj hq).2
  obtain ⟨Φ, C_shr_out, hΦ_out, hΦ_Z, hCshr_diffeo, hCshr_rng, -, hCshr_basis,
      hCshr_base, hCshr_tr, hCshr_finHits, -⟩ :=
    step1_caps_align_transverse_to_SB_family S_B O_SB Z_fix
      hOSB_open hOSB_th hOSB_pw hOSB_K hOSB_lf
      (fun _ => hZb_cl.union hColB_cl)
      (fun h => (hZb_bSB h).trans subset_union_left)
      (fun h l => (hZb_torInt h l).union_left (hColB_disj_torInt h l))
      (fun h l => Disjoint.union_right (hZb_torCore h l) ((hColB_disj_core h).symm.mono_left (by
        rw [(S_B h).coreSurface_eq]
        exact (subset_iUnion (fun l' => (S_B h).torusMap l' '' modelPuncturedTorusCore) l).trans subset_union_right)))
      C_shr
      (fun h => (hCB1_finB h).subset fun β ⟨y, hy, hyO⟩ => ⟨y, hCshr_sub β hy, hyO⟩)
      (fun β h => by
        rintro _ ⟨pa, rfl⟩
        refine Or.inl (Or.inr (mem_iUnion.mpr ⟨β, ?_⟩))
        rw [← (C_shr β).disc.agrees_boundary pa, (R β).2.2.2 pa.1]
        refine ⟨_, ?_, rfl⟩
        change r_in β ≤ ‖r_in β • pa.1.1.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrin0 β), mem_sphere_zero_iff_norm.mp pa.2, mul_one])
      (fun β h => Set.disjoint_left.mpr fun y ⟨hyC, hyCore⟩ hyZ =>
        hyZ.elim
          (Set.disjoint_left.mp (hCB1_disj_Zb β) (hCshr_sub β ((C_shr β).disc.range_core_subset hyC)))
          (fun hcol => Set.disjoint_left.mp (hColB_disj_core h) hcol hyCore))
      (fun β h l side => Set.disjoint_left.mpr fun y ⟨u, huEq⟩ ⟨p, hp1, hpEq⟩ => by
        let β₀ : B := ⟨h, l, side⟩
        have ht1_mem : y ∈ Set.range (b_sub β₀).map := by
          have hp1' : (p.2 : ℝ) = 1 := hp1
          let q0 : attachingRegion := ⟨(boundaryS1ToD2 p.1, ⟨0, mem_closedBall_self zero_le_one⟩), p.1.2⟩
          refine ⟨q0, ?_⟩
          have hsub0 : subDiscAttachingCoord (α := 0) (by norm_num) (hη0 β₀) (hη32 β₀) q0 = q0 := by
            apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
            ext i; fin_cases i <;> simp [subDiscAttachingCoord, q0, Real.sin_zero]
          have hp_eq : p = (p.1, basisCoreTimeOne) :=
            Prod.ext rfl (Subtype.ext hp1')
          change (b_orig β₀).map (subDiscAttachingCoord _ _ _ q0) = y
          rw [hsub0, ← hpEq, hp_eq]
          cases side
          · simpa [b_orig, β₀, q0] using (basisCoreTransport_A_at_one (S_B h) l p.1).symm
          · simpa [b_orig, β₀, q0] using (basisCoreTransport_B_at_one (S_B h) l p.1).symm
        rcases ht1_mem with ⟨qa, hqa⟩
        rw [← (C_B1 β₀).disc.agrees_boundary qa] at hqa
        by_cases hβ : β = β₀
        · subst hβ
          have hc1 : y = (C_shr β₀).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) := huEq.symm
          rw [(R β₀).2.2.2] at hc1
          have hqEq := hCB1_inj β₀ (hc1.symm.trans hqa.symm)
          have h1 : ‖(qa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp qa.2
          have h2 : ‖r_in β₀ • u.1‖ = 1 := by
            have hf : r_in β₀ • u.1 = qa.1.1 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) hqEq
            rwa [hf]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrin0 β₀)] at h2
          nlinarith [hrin0 β₀, hrin1 β₀, mem_closedBall_zero_iff.mp u.2, norm_nonneg u.1]
        · exact Set.disjoint_left.mp (hCB1_pw hβ)
            (hCshr_sub β ((C_shr β).disc.range_core_subset ⟨u, huEq⟩)) ⟨qa.1, hqa⟩)
      (fun β => Set.finite_empty.subset fun p ⟨hne, hEq⟩ => hne (congrArg Prod.fst (hCshr_inj β hEq)))
      (fun β₁ β₂ hne => Set.finite_empty.subset fun p hEq =>
        Set.disjoint_left.mp (hCB1_pw hne)
          (hCshr_sub β₁ ((C_shr β₁).disc.range_core_subset ⟨p.1, rfl⟩))
          (hEq ▸ hCshr_sub β₂ ((C_shr β₂).disc.range_core_subset ⟨p.2, rfl⟩)))
  -- Global bijection `Φ_all : M → M` agreeing with `Φ h` on `O_SB h` and `id` outside `⋃ h, O_SB h`!
  let Φ_all (x : M) : M := if hex : ∃ h : H, x ∈ O_SB h then Φ (Classical.choose hex) x else x
  have hΦ_maps (h : H) : MapsTo (Φ h) (O_SB h) (O_SB h) := fun x hx => by
    by_contra hnot; exact hnot (((Φ h).injective (hΦ_out h _ hnot)).symm ▸ hx)
  have hΦall_in (h : H) (x : M) (hx : x ∈ O_SB h) : Φ_all x = Φ h x := by
    have hex : ∃ h' : H, x ∈ O_SB h' := ⟨h, hx⟩
    dsimp only [Φ_all]; split_ifs
    have hch : Classical.choose hex = h := by
      by_contra hne; exact Set.disjoint_left.mp (hOSB_pw hne) (Classical.choose_spec hex) hx
    rw [hch]
  have hΦall_out (x : M) (hx : ∀ h : H, x ∉ O_SB h) : Φ_all x = x := by
    dsimp only [Φ_all]; split_ifs with hex
    · exact absurd hex (by push Not; exact hx)
    · rfl
  have hΦall_inj : Function.Injective Φ_all := fun x₁ x₂ hEq => by
    by_cases h1 : ∃ h₁, x₁ ∈ O_SB h₁ <;> by_cases h2 : ∃ h₂, x₂ ∈ O_SB h₂
    · rcases h1 with ⟨h₁, hx1⟩; rcases h2 with ⟨h₂, hx2⟩
      rw [hΦall_in h₁ x₁ hx1, hΦall_in h₂ x₂ hx2] at hEq
      have hh : h₁ = h₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hOSB_pw hne) (hΦ_maps h₁ hx1) (hEq ▸ hΦ_maps h₂ hx2)
      subst hh; exact (Φ h₁).injective hEq
    · rcases h1 with ⟨h₁, hx1⟩; push Not at h2
      rw [hΦall_in h₁ x₁ hx1, hΦall_out x₂ h2] at hEq
      exact absurd (hEq ▸ hΦ_maps h₁ hx1) (h2 h₁)
    · rcases h2 with ⟨h₂, hx2⟩; push Not at h1
      rw [hΦall_out x₁ h1, hΦall_in h₂ x₂ hx2] at hEq
      exact absurd (hEq.symm ▸ hΦ_maps h₂ hx2) (h1 h₂)
    · push Not at h1 h2; rwa [hΦall_out x₁ h1, hΦall_out x₂ h2] at hEq
  have hΨ_fix_col (β : B) (Ψ : SmoothDiffeo4D M)
      (hOut : ∀ x, (∀ h, (Set.range (C_shr β).disc.framing ∩ O_SB h).Nonempty → x ∉ O_SB h) → Ψ x = x)
      (hIn : ∀ h, (Set.range (C_shr β).disc.framing ∩ O_SB h).Nonempty → ∀ x ∈ O_SB h, Ψ x = Φ h x)
      (x : M) (hx : x ∈ CollarB) : Ψ x = x := by
    by_cases hex : ∃ h, (Set.range (C_shr β).disc.framing ∩ O_SB h).Nonempty ∧ x ∈ O_SB h
    · rcases hex with ⟨h, hh, hxO⟩; rw [hIn h hh x hxO, hΦ_Z h x (Or.inr hx)]
    · push Not at hex; exact hOut x hex
  choose Ψ hΨ_out hΨ_in hΨ_ext hΨ_fr hΨ_core using hCshr_diffeo
  have hΨ_K (β : B) : Disjoint (Ψ β '' Set.range (C_B1 β).disc.framing) K := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
    by_cases hex : ∃ h, (Set.range (C_shr β).disc.framing ∩ O_SB h).Nonempty ∧ x ∈ O_SB h
    · rcases hex with ⟨h, hh, hxO⟩; rw [hΨ_in β h hh x hxO] at hK
      exact Set.disjoint_left.mp (hOSB_K h) (hΦ_maps h hxO) hK
    · push Not at hex; rw [hΨ_out β x hex] at hK
      exact Set.disjoint_left.mp (C_B1 β).disc.disjoint_K hx hK
  have hΨ_bdy (β : B) (p : attachingRegion) : Ψ β ((b_sub β).map p) = (b_sub β).map p :=
    hΨ_fix_col β (Ψ β) (hΨ_out β) (hΨ_in β) _ (mem_iUnion.mpr ⟨β, p.1,
      show r_in β ≤ ‖(p.1.1 : Euc2)‖ by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrin1 β).le,
      (C_B1 β).disc.agrees_boundary p⟩)
  let C_B3 (β : B) : SmoothCap4D (b_sub β) := (C_B1 β).mapDiffeoRel (Ψ β) (hΨ_K β) (hΨ_bdy β)
  have hCB3_eq_all (β : B) (p : StandardHandle) : (C_B3 β).disc.framing p = Φ_all ((C_B1 β).disc.framing p) := by
    change Ψ β ((C_B1 β).disc.framing p) = Φ_all ((C_B1 β).disc.framing p)
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_in β
    · let u' : ClosedD2 := ⟨(r_in β)⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrin0 β)]
        exact (inv_mul_le_one₀ (hrin0 β)).mpr hle)⟩
      have hmem_shr : (C_B1 β).disc.framing p ∈ Set.range (C_shr β).disc.framing := by
        refine ⟨(u', p.2), ?_⟩; rw [(R β).2.2.2]; congr 1
        refine Prod.ext (Subtype.ext ?_) rfl
        dsimp [u']; rw [smul_smul, mul_inv_cancel₀ (hrin0 β).ne', one_smul]
      by_cases hex : ∃ h, (C_B1 β).disc.framing p ∈ O_SB h
      · rcases hex with ⟨h, hxO⟩
        rw [hΨ_in β h ⟨_, hmem_shr, hxO⟩ _ hxO, hΦall_in h _ hxO]
      · push Not at hex; rw [hΨ_out β _ (fun h _ => hex h), hΦall_out _ hex]
    · have hcol : (C_B1 β).disc.framing p ∈ CollarB :=
        mem_iUnion.mpr ⟨β, p, (not_le.mp hle).le, rfl⟩
      rw [hΨ_fix_col β (Ψ β) (hΨ_out β) (hΨ_in β) _ hcol]
      by_cases hex : ∃ h, (C_B1 β).disc.framing p ∈ O_SB h
      · rcases hex with ⟨h, hxO⟩; rw [hΦall_in h _ hxO, hΦ_Z h _ (Or.inr hcol)]
      · push Not at hex; rw [hΦall_out _ hex]
  have hCB3_col_fix (β : B) (p : StandardHandle) (hp : r_in β ≤ ‖(p.1 : Euc2)‖) :
      (C_B3 β).disc.framing p = (C_B1 β).disc.framing p :=
    hΨ_fix_col β (Ψ β) (hΨ_out β) (hΨ_in β) _ (mem_iUnion.mpr ⟨β, p, hp, rfl⟩)
  have hCB3_rng (β : B) : Set.range (C_B3 β).disc.framing ⊆
      Set.range (C_B1 β).disc.framing ∪ ⋃ (h : H) (_ : (Set.range (C_B1 β).disc.framing ∩ O_SB h).Nonempty), O_SB h := by
    rintro _ ⟨p, rfl⟩; change Ψ β ((C_B1 β).disc.framing p) ∈ _
    by_cases hex : ∃ h, (Set.range (C_shr β).disc.framing ∩ O_SB h).Nonempty ∧ (C_B1 β).disc.framing p ∈ O_SB h
    · rcases hex with ⟨h, ⟨y, hy, hyO⟩, hxO⟩
      rw [hΨ_in β h ⟨y, hy, hyO⟩ _ hxO]
      exact Or.inr (mem_iUnion₂.mpr ⟨h, ⟨y, hCshr_sub β hy, hyO⟩, hΦ_maps h hxO⟩)
    · push Not at hex; rw [hΨ_out β _ hex]; exact Or.inl ⟨p, rfl⟩
  have hCB3_hit_lt (β : B) (h : H) (x : ClosedD2)
      (hx : (C_B3 β).disc.core x ∈ (S_B h).toThickened.coreSurface) : ‖(x : Euc2)‖ < r_in β := by
    by_contra hge; push Not at hge
    have hfix : (C_B3 β).disc.core x = (C_B1 β).disc.core x :=
      hCB3_col_fix β (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
    rw [hfix] at hx
    exact Set.disjoint_left.mp (hColB_disj_core h)
      (mem_iUnion.mpr ⟨β, (x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩) hx
  have hCB3_core_shr (β : B) (x : ClosedD2) (hx : ‖(x : Euc2)‖ ≤ r_in β) :
      ∃ x' : ClosedD2, x'.1 = (r_in β)⁻¹ • x.1 ∧ (C_B3 β).disc.core x = (C_shr_out β).disc.core x' := by
    let x' : ClosedD2 := ⟨(r_in β)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrin0 β)]
      exact (inv_mul_le_one₀ (hrin0 β)).mpr hx)⟩
    refine ⟨x', rfl, ?_⟩
    rw [hΨ_core β x']
    change Ψ β ((C_B1 β).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      Ψ β ((C_shr β).disc.framing (x', ⟨0, mem_closedBall_self zero_le_one⟩))
    rw [(R β).2.2.2]; congr 2; refine Prod.ext (Subtype.ext ?_) rfl
    dsimp [x']; rw [smul_smul, mul_inv_cancel₀ (hrin0 β).ne', one_smul]
  refine ⟨Φ, C_B3, hΦ_out, fun h x hx => hΦ_Z h x (Or.inl hx), ?_, ?_, ?_, hCB3_col_fix, hCB3_rng, ?_, ?_, ?_, ?_, ?_⟩
  · intro β p₁ p₂ hEq; rw [hCB3_eq_all β p₁, hCB3_eq_all β p₂] at hEq
    exact hCB1_inj β (hΦall_inj hEq)
  · intro β₁ β₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    rw [hCB3_eq_all β₁ p₁, hCB3_eq_all β₂ p₂] at hEq
    exact Set.disjoint_left.mp (hCB1_pw hne) ⟨p₁, rfl⟩ ⟨p₂, hΦall_inj hEq⟩
  · intro x
    obtain ⟨U₁, hU1, hfin1⟩ := hCB1_lf x
    obtain ⟨U₂, hU2, hfin2⟩ := hOSB_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU1 hU2,
      (hfin1.union (hfin2.biUnion fun h _ => hCB1_finB h)).subset ?_⟩
    rintro β ⟨y, hy3, hy1, hy2⟩
    rcases hCB3_rng β hy3 with hyB1 | hyU
    · exact Or.inl ⟨y, hyB1, hy1⟩
    · rcases mem_iUnion₂.mp hyU with ⟨h, hh, hyO⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h, ⟨y, hyO, hy2⟩, hh⟩)
  · intro β; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hz
    change Ψ β ((C_B1 β).disc.framing p) ∈ Z_base at hz
    have hfix : Ψ β ((C_B1 β).disc.framing p) = Ψ β (Ψ β ((C_B1 β).disc.framing p)) := by
      by_cases hex : ∃ h', (Set.range (C_shr β).disc.framing ∩ O_SB h').Nonempty ∧
          Ψ β ((C_B1 β).disc.framing p) ∈ O_SB h'
      · rcases hex with ⟨h', hh', hxO⟩
        rw [hΨ_in β h' hh' _ hxO, hΦ_Z h' _ (Or.inl hz)]
      · push Not at hex; exact (hΨ_out β _ hex).symm
    exact Set.disjoint_left.mp (hCB1_disj_Zb β) ⟨p, rfl⟩ ((Ψ β).injective hfix ▸ hz)
  · intro β h; rw [Set.disjoint_left]; rintro _ ⟨x, hxO, rfl⟩ hBa
    by_cases hle : ‖(x : Euc2)‖ ≤ r_in β
    · obtain ⟨x', -, hxEq⟩ := hCB3_core_shr β x hle
      rw [hxEq] at hBa; exact Set.disjoint_left.mp (hCshr_basis β h) ⟨x', rfl⟩ hBa
    · have hfix : (C_B3 β).disc.core x = (C_B1 β).disc.core x :=
        hCB3_col_fix β (x, ⟨0, mem_closedBall_self zero_le_one⟩) (not_le.mp hle).le
      rw [hfix] at hBa
      have hBsub : step1_surfaceBasisCoreSet (S_B h) ⊆ (S_B h).toThickened.thickening :=
        iUnion_subset fun l => iUnion_subset fun s => basisCoreTransport_range_subset_thickening (S_B h) l s
      exact Set.disjoint_left.mp (hCB1_col β h)
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨(not_le.mp hle).le, mem_ball_zero_iff.mp hxO⟩, rfl⟩
        (hBsub hBa)
  · intro β h x hx
    obtain ⟨x', -, hxEq⟩ := hCB3_core_shr β x (hCB3_hit_lt β h x hx).le
    rw [hxEq] at hx ⊢; exact hCshr_base β h x' hx
  · intro β h x u hu hEq
    have hCoreEq : (C_B3 β).disc.core x = (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) :=
      ((C_B3 β).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hEq
    have hcoreM : (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) ∈ (S_B h).toThickened.coreSurface := by
      rw [(S_B h).coreSurface_eq]
      exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), ⟨fun l => (hu.2 l).le, rfl⟩, rfl⟩, rfl⟩
    have hxlt := hCB3_hit_lt β h x (hCoreEq ▸ hcoreM)
    obtain ⟨x', hx'val, hxEq⟩ := hCB3_core_shr β x hxlt.le
    have hTr := hCshr_tr β h x' u hu (by
      exact ((C_shr_out β).disc.extMap_eq (x', ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hxEq.symm.trans hCoreEq))
    have hfun : discCoreMap4D (C_B3 β).disc =
        fun w : Euc2 => discCoreMap4D (C_shr_out β).disc ((r_in β)⁻¹ • w) := by
      funext w; unfold discCoreMap4D
      rw [hΨ_ext β, (R β).2.2.1]; dsimp only [affDisc4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, smul_smul, mul_inv_cancel₀ (hrin0 β).ne', one_smul]; rfl
    let sc : Euc2 →L[ℝ] Euc2 := (r_in β)⁻¹ • ContinuousLinearMap.id ℝ Euc2
    have hsc_x : sc x.1 = x'.1 := hx'val.symm
    have hpt : discCoreMap4D (C_B3 β).disc x.1 = discCoreMap4D (C_shr_out β).disc x'.1 := by
      rw [hfun, hx'val]
    have hdiff : DifferentiableAt ℝ
        (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘ discCoreMap4D (C_shr_out β).disc) x'.1 := by
      have hcd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘ discCoreMap4D (C_shr_out β).disc) x'.1 :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp x'.1
          ((C_shr_out β).disc.contMDiff_extMap.comp
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hcomp : (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘ discCoreMap4D (C_B3 β).disc) =
        (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘ discCoreMap4D (C_shr_out β).disc) ∘ sc := by
      funext w; exact congrArg _ (congrFun hfun w)
    have hfd_eq : fderiv ℝ (chartAt Euc4 (discCoreMap4D (C_B3 β).disc x.1) ∘ discCoreMap4D (C_B3 β).disc) x.1 =
        (fderiv ℝ (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘ discCoreMap4D (C_shr_out β).disc) x'.1).comp sc := by
      rw [hpt, hcomp, fderiv_comp x.1 (by rwa [hsc_x]) sc.differentiableAt, sc.fderiv, hsc_x]
    have hrng_eq : LinearMap.range
        (((fderiv ℝ (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘
          discCoreMap4D (C_shr_out β).disc) x'.1).comp sc).toLinearMap) =
        LinearMap.range ((fderiv ℝ (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘
          discCoreMap4D (C_shr_out β).disc) x'.1).toLinearMap) := by
      ext v; constructor
      · rintro ⟨w, rfl⟩; exact ⟨sc w, rfl⟩
      · rintro ⟨w, rfl⟩; refine ⟨r_in β • w, ?_⟩
        apply congrArg (fderiv ℝ (chartAt Euc4 (discCoreMap4D (C_shr_out β).disc x'.1) ∘
          discCoreMap4D (C_shr_out β).disc) x'.1)
        change (r_in β)⁻¹ • (r_in β • w) = w
        rw [smul_smul, inv_mul_cancel₀ (hrin0 β).ne', one_smul]
    dsimp only [IsManifoldTransverseAt, IsTransverseAt] at hTr ⊢
    rw [hfd_eq, hpt, hrng_eq]; exact hTr
  · intro h
    refine ((hCshr_finHits h).image (fun p : B × ClosedD2 =>
      (p.1, (⟨r_in p.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrin0 p.1)]
        nlinarith [hrin0 p.1, hrin1 p.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩ : ClosedD2)))).subset ?_
    rintro ⟨β, x⟩ hx
    have hx'm : (C_B3 β).disc.core x ∈ (S_B h).toThickened.coreSurface := hx
    obtain ⟨x', hx'val, hxEq⟩ := hCB3_core_shr β x (hCB3_hit_lt β h x hx'm).le
    refine ⟨(β, x'), show (C_shr_out β).disc.core x' ∈ (S_B h).toThickened.coreSurface by rw [← hxEq]; exact hx'm,
      Prod.ext rfl (Subtype.ext ?_)⟩
    dsimp only; rw [hx'val, smul_smul, mul_inv_cancel₀ (hrin0 β).ne', one_smul]

/-! ## Section 3 — Pinched SubDisc Grope Extension With Closed Interior Intersection -/

private lemma step1_l17_5_exists_pinch_eta_subDisc
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_core : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧
      Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η})) A_cl := by
  let U_dom : Set Euc4 := thinCollarDom ρ ∩ thinCollarModel4D ρ side ⁻¹' S_B.torusOpenDom l
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S_B.torusMap l ∘ thinCollarModel4D ρ side) U_dom :=
    (S_B.contMDiffOn_torusMap l).comp ((thinCollarModel4D_contDiffOn ρ side).mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hUdom_open : IsOpen U_dom :=
    (thinCollarModel4D_contDiffOn ρ side).continuousOn.isOpen_inter_preimage (isOpen_thinCollarDom ρ) (S_B.isOpen_torusOpenDom l)
  let U_ok : Set Euc4 := U_dom ∩ (S_B.torusMap l ∘ thinCollarModel4D ρ side) ⁻¹' A_clᶜ
  have hUok_open : IsOpen U_ok := hF_cd.continuousOn.isOpen_inter_preimage hUdom_open hA_closed.isOpen_compl
  let K_core : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}
  have hKcore_cl : IsClosed K_core :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const))
  have hKcore_cpt : IsCompact K_core :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKcore_cl fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
        have h2 : (euc4ToEuc2Prod z).2 0 = 0 ∧ (euc4ToEuc2Prod z).2 1 = 0 := by rw [hz.2.2]; exact ⟨rfl, rfl⟩
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] at h2 ⊢; rw [h2.1, h2.2]; ring
      nlinarith only [hsq, hz.1, hz.2.1, norm_nonneg z]
  have hKcore_sub : K_core ⊆ U_ok := fun z hz => by
    have hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by rw [hz.2.2, norm_zero]; norm_num
    refine ⟨⟨thinCollarDom_of_band hρ0 hρ_lt1 hz.1 hz.2.1 hw,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hz.1 hz.2.1 hw)⟩,
      Set.disjoint_left.mp hA_disj_core ⟨_, ⟨z, hz, rfl⟩, rfl⟩⟩
  obtain ⟨r_c, hrc_pos, hrc_sub⟩ := hKcore_cpt.exists_thickening_subset_open hUok_open hKcore_sub
  refine ⟨min (1 / 32) (r_c / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z, ⟨h1, h2, hw⟩, rfl⟩, rfl⟩ hA
  let z0 : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
  have hz0_mem : z0 ∈ K_core := ⟨by simpa [z0] using h1, by simpa [z0] using h2, by simp [z0]⟩
  have hdist : dist z z0 < r_c := by
    rw [dist_eq_norm]
    have hsq : ‖z - z0‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp [z0, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ r_c / 2 := hw.trans (min_le_right _ _)
    nlinarith only [hsq, hle, hrc_pos, norm_nonneg (z - z0), norm_nonneg (euc4ToEuc2Prod z).2]
  exact (hrc_sub (Metric.mem_thickening_iff.mpr ⟨z0, hz0_mem, hdist⟩)).2 hA

/-- Enhanced twin of `step1_extendGropeSubDisc_to_thinNormal` (`Depth1Prep4D:329`): handles tubed
height-`(a + 1)` gropes whose interior intersection `K_inner := (G.bodyCarrier ∩ S_B.thickening) \ range b_in.map`
is closed (not necessarily empty!) and avoids `S_thin`, the `2ρ`-torus shell, and the collar core,
keeping `V_clear` localized strictly to `side`'s own thin collar (so `side = false/true` get
pairwise-disjoint `V_clear`!). -/
theorem step1_l17_5_extendGropeSubDisc_to_thinNormal
    {K : Set M} {b_B : FramedDiskBoundary M K} {a : ℕ}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {δ_col ρ η_in : ℝ} (hδ0 : 0 < δ_col) (hδ8 : δ_col ≤ 1 / 8)
    (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hηin0 : 0 < η_in) (hηin32 : η_in ≤ 1 / 32)
    (G : SmoothModelGrope4D ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
      (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32) (a + 1))
    (hKinner_cl : IsClosed ((SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening) \
      Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
        (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32).map))
    (hKinner_thin : Disjoint
      (S_B.thinNormal ρ hρ0 (by linarith)
        (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
        (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
        (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
        (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
        (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)).toThickened.thickening
      ((SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening) \
        Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
          (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32).map))
    (hKinner_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ})
      ((SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening) \
        Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
          (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32).map))
    (hKinner_colCore : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}))
      ((SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening) \
        Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
          (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32).map))
    (hCaps_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ})
      (SmoothModelGrope4D.capsCarrier G))
    (hCaps_colCore : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}))
      (SmoothModelGrope4D.capsCarrier G))
    (A_ext : Set M) (hA_closed : IsClosed A_ext)
    (hA_disj_Gbody : Disjoint (SmoothModelGrope4D.bodyCarrier G) A_ext)
    (hA_disj_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_ext)
    (hA_disj_colCore : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_ext)
    (V_clear : Set M) (hVclear_open : IsOpen V_clear)
    (hVclear_col : S_B.torusMap l '' (thinCollarModel4D ρ side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ V_clear)
    (hVclear_K : Disjoint V_clear K) :
    let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
      (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
    let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
    ∃ G_ext : SmoothModelGrope4D b_thin (a + 1),
      SmoothModelGrope4D.bodyCarrier G_ext ⊆ SmoothModelGrope4D.bodyCarrier G ∪ V_clear ∧
      SmoothModelGrope4D.capsCarrier G_ext ⊆ SmoothModelGrope4D.capsCarrier G ∧
      SmoothModelGrope4D.openCapsCarrier G_ext ⊆ SmoothModelGrope4D.openCapsCarrier G ∧
      SmoothModelGrope4D.bodyCarrier G_ext ∩ S_thin.toThickened.thickening = Set.range b_thin.map ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_ext) A_ext := by
  classical
  have hρ_lt1 : ρ < 1 := by linarith
  let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
    (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
    (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
    (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
  let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
  let b_orig := if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l
  let b_in := b_orig.subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32
  let K_inner : Set M := (SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening) \ Set.range b_in.map
  let A_col : Set M := A_ext ∪ K_inner ∪ SmoothModelGrope4D.capsCarrier G
  have hAcol_cl : IsClosed A_col :=
    (hA_closed.union hKinner_cl).union (step1_isCompact_gropeCaps G).isClosed
  have hAcol_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_col :=
    (hA_disj_2ρ.union_right hKinner_2ρ).union_right hCaps_2ρ
  have hAcol_core : Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_col :=
    (hA_disj_colCore.union_right hKinner_colCore).union_right hCaps_colCore
  obtain ⟨η_col, hηcol0, hηcol32, hηcol_disj⟩ :=
    step1_l17_5_exists_pinch_eta_subDisc S_B l side hρ0 hρ_lt1 A_col hAcol_cl hAcol_core
  let η_ratio : ℝ := min (1 / 32) (η_col / η_in)
  have hηr0 : 0 < η_ratio := lt_min (by norm_num) (div_pos hηcol0 hηin0)
  have hηr32 : η_ratio ≤ 1 / 32 := min_le_left _ _
  let η : ℝ := η_in * η_ratio
  have hη0 : 0 < η := mul_pos hηin0 hηr0
  have hη_le_col : η ≤ η_col := by
    have h2 := (le_div_iff₀ hηin0).mp (min_le_right (1 / 32 : ℝ) (η_col / η_in))
    dsimp only [η]; linarith
  have hη32 : η ≤ 1 / 32 := hη_le_col.trans hηcol32
  have hη1 : η ≤ 1 := by linarith
  have hη_disj : Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η})) A_col :=
    hηcol_disj.mono_left (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, ⟨hz.1, hz.2.1, hz.2.2.trans hη_le_col⟩, rfl⟩, rfl⟩)
  let δ_p : ℝ := min (1 / 16) (ρ / 4)
  have hδp0 : 0 < δ_p := lt_min (by norm_num) (by positivity)
  have hδp4 : δ_p ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  let F_col : Euc4 → M := S_B.torusMap l ∘ pinchThinCollar4D ρ η δ_p side
  let U_pre : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ pinchPre4D η δ_p ⁻¹' thinCollarDom ρ
  have hUpre_open : IsOpen U_pre :=
    (contDiffOn_pinchPre4D η δ_p).continuousOn.isOpen_inter_preimage
      (isOpen_ne.preimage euc4FstCLM.continuous) (isOpen_thinCollarDom ρ)
  let U_col : Set Euc4 := U_pre ∩ pinchThinCollar4D ρ η δ_p side ⁻¹' S_B.torusOpenDom l
  have hPtc_cd : ContDiffOn ℝ ∞ (pinchThinCollar4D ρ η δ_p side) U_pre :=
    (thinCollarModel4D_contDiffOn ρ side).comp ((contDiffOn_pinchPre4D η δ_p).mono inter_subset_left) fun _ hz => hz.2
  have hUcol_open : IsOpen U_col :=
    hPtc_cd.continuousOn.isOpen_inter_preimage hUpre_open (S_B.isOpen_torusOpenDom l)
  have hFcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_col U_col :=
    (S_B.contMDiffOn_torusMap l).comp (hPtc_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFcol_bij : ∀ z ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_col z) ∘ F_col) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l)
        (pinchThinCollar4D ρ η δ_p side z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_col z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp
        (pinchThinCollar4D ρ η δ_p side z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds hz.2))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l)
        (thinCollarModel4D ρ side (pinchPre4D η δ_p z)) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    have hM_diff := ((thinCollarModel4D_contDiffOn ρ side).contDiffAt
      ((isOpen_thinCollarDom ρ).mem_nhds hz.1.2)).differentiableAt (by simp)
    have hP_diff := ((contDiffOn_pinchPre4D η δ_p).contDiffAt
      ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_col z) ∘ S_B.torusMap l) ∘
      (thinCollarModel4D ρ side ∘ pinchPre4D η δ_p)) z)
    rw [fderiv_comp z hT_diff (hM_diff.comp z hP_diff), fderiv_comp z hM_diff hP_diff]
    exact (S_B.bij_fderiv_torusMap l _ hz.2).comp ((thinCollarModel4D_bijective_fderiv hρ_lt1 side hz.1.2).comp
      (pinchPre4D_bijective_fderiv hη0 hη1 hz.1.1))
  let c : Fin 1 → Euc2 := fun _ => 0
  let r : Fin 1 → ℝ := fun _ => 1 / 2
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 1, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hP_pre_bd : ∀ p ∈ P_base,
      1 ≤ ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ≤ 5 / 4 ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hnz : (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith
    rw [pinchPre4D_norm_fst hnz]
    refine ⟨by simp [handleToEuc4]; linarith, by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2], ?_⟩
    unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
    have hbd := step1_collarFixedThinScalar_bounds (δ := δ_p) hη1 (euc4ToEuc2Prod (handleToEuc4 p)).1
    rw [abs_of_pos (by linarith [hbd.1, hη0])]
    have hp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    nlinarith [hbd.2, hp2, norm_nonneg (euc4ToEuc2Prod (handleToEuc4 p)).2]
  have hFcol_dom : handleToEuc4 '' P_base ⊆ U_col := by
    rintro _ ⟨p, hp, rfl⟩
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hb := hP_pre_bd p hp
    refine ⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0
                simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith,
      thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2⟩,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2)⟩
  have hFcol_inj : Set.InjOn F_col (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hb₁ := hP_pre_bd p₁ hp₁; have hb₂ := hP_pre_bd p₂ hp₂
    have h1 := S_B.injOn_torus l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₂.1 hb₂.2.1 hb₂.2.2) hEq
    have h2 := thinCollarModel4D_injOn hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarDom_of_band hρ0 hρ_lt1 hb₂.1 hb₂.2.1 hb₂.2.2) h1
    have h3 := congrArg (pinchPreInv4D η δ_p) h2
    rwa [pinchPre4D_leftInv hη0 hη1 (hFcol_dom ⟨p₁, hp₁, rfl⟩).1.1,
      pinchPre4D_leftInv hη0 hη1 (hFcol_dom ⟨p₂, hp₂, rfl⟩).1.1] at h3
  have hFcol_disj_Acol : Disjoint (F_col '' (handleToEuc4 '' P_base)) A_col := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hA
    have hb := hP_pre_bd p hp
    by_cases hhi : 1 - 2 * δ_p ≤ ‖(p.1 : Euc2)‖
    · have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
      have hinv := thinCollarModel4D_invCoords hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2)
      have hnv : ‖torusThickInvV (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p))‖ ≤ 2 * ρ := by
        unfold pinchThinCollar4D; rw [hinv.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hinv.1]
        have hrot1 : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2 1)
            (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
          cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        rw [hrot1, mul_one, pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
        have hδp_ρ : δ_p ≤ ρ / 4 := min_le_right _ _
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith
      exact Set.disjoint_left.mp hAcol_2ρ ⟨_, ⟨hmem_tor, hnv⟩, rfl⟩ hA
    · push Not at hhi
      have hsc : step1_collarFixedThinScalar δ_p η (p.1 : Euc2) = η :=
        step1_collarFixedThinScalar_eq_rho hδp0 hδp4 hhi.le
      have hwη : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ η := by
        unfold pinchPre4D; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hsc]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact Set.disjoint_left.mp hη_disj ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), ⟨hb.1, hb.2.1, hwη⟩, rfl⟩, rfl⟩ hA
  have hFcol_sub_Vclear : F_col '' (handleToEuc4 '' P_base) ⊆ V_clear := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hVclear_col ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), hP_pre_bd p hp, rfl⟩, rfl⟩
  have hFcol_sub_SB : F_col '' (handleToEuc4 '' P_base) ⊆ S_B.toThickened.thickening := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; have hb := hP_pre_bd p hp
    rw [S_B.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, rfl⟩)
  have hFcol_b : ∀ p : attachingRegion, F_col (handleToEuc4 p.1) = b_thin.map p := fun p => by
    change S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p.1)) = _
    rw [pinchThinCollar4D_at_one hδp0 hδp4 side p]; cases side <;> rfl
  have h0_le : |(0 : ℝ)| ≤ gropeShiftBound (a + 1) := by rw [abs_zero]; unfold gropeShiftBound; positivity
  let G_sub := SmoothModelGrope4D.subGrope G h0_le hηr0 hηr32
  let b_sub := b_in.subDisc ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) hηr0 hηr32
  have hb_sub_eq : b_sub = b_orig.subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32 :=
    step1_subDisc_zero_comp b_orig hηin0 hηin32 hηr0 hηr32
  have hb_sub_match : ∀ (k : Fin 1) (p : attachingRegion),
      b_sub.map p = F_col (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun _ p => by
    rw [hb_sub_eq]
    change b_orig.map _ = S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (affDisc4D 0 (1 / 2) (handleToEuc4 p.1)))
    rw [pinchThinCollar4D_at_half hδp0 hδp4 hη0 hη32 side p]
    cases side <;> simp [b_orig, S_B.basisA_eq, S_B.basisB_eq]
  have hb_sub_in_Fcol (p : attachingRegion) : b_sub.map p ∈ F_col '' (handleToEuc4 '' P_base) := by
    let q : StandardHandle := (⟨(1 / 2 : ℝ) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num)⟩, p.1.2)
    have hq_mem : q ∈ P_base := fun _ => by
      change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2) - 0‖
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have hq_eq : affDisc4D (c 0) (r 0) (handleToEuc4 p.1) = handleToEuc4 q := by simp [affDisc4D, handleToEuc4, c, r, q]
    exact ⟨handleToEuc4 q, ⟨q, hq_mem, rfl⟩, by rw [← hq_eq, ← hb_sub_match 0 p]⟩
  have hGsub_inter_Fcol : SmoothModelGrope4D.bodyCarrier G_sub.1 ∩ (F_col '' (handleToEuc4 '' P_base)) =
      Set.range b_sub.map := by
    apply Subset.antisymm
    · intro y ⟨hyG, hyF⟩
      have hyIn : y ∈ Set.range b_in.map := by
        by_contra hnb
        exact Set.disjoint_left.mp hFcol_disj_Acol hyF (Or.inl (Or.inr ⟨⟨G_sub.2.1 hyG, hFcol_sub_SB hyF⟩, hnb⟩))
      have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier G_sub.1 ∩ Set.range b_in.map := ⟨hyG, hyIn⟩
      rwa [G_sub.2.2.2.2] at hy1
    · rintro _ ⟨p, rfl⟩; exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_sub.1 ⟨p, rfl⟩, hb_sub_in_Fcol p⟩
  let V_seam : Set M := V_clear \ (A_col ∪ S_thin.toThickened.thickening)
  have hOrig_disj_thin : Disjoint (Set.range b_orig.map) S_thin.toThickened.thickening := by
    cases side
    · exact S_B.thinNormal_origBasisA_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
    · exact S_B.thinNormal_origBasisB_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
  have hbsub_sub_orig : Set.range b_sub.map ⊆ Set.range b_orig.map := by
    rw [hb_sub_eq]; exact Set.range_comp_subset_range _ b_orig.map
  obtain ⟨G_ext, hGext_body, hGext_caps, hGext_open⟩ := attachHeightAGropesToBase (a := a) (m := 1) le_rfl
    c r (fun _ => by norm_num) (fun _ => by simp [c, r]; norm_num)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    F_col U_col hUcol_open hFcol_cd hFcol_bij hFcol_dom hFcol_inj
    (S_B.toThickened.disjoint_K.mono_left hFcol_sub_SB) hFcol_b
    (fun _ => b_sub) hb_sub_match (fun _ => G_sub.1)
    (fun _ => hGsub_inter_Fcol)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    (fun _ => (hFcol_disj_Acol.mono_right subset_union_right).symm.mono_left
      (G_sub.2.2.2.1.trans (step1_grope_openCaps_sub_caps G)))
    (fun _ _ => step1_grope_openCaps_disj_body G_sub.1)
    V_seam (hVclear_open.sdiff (hAcol_cl.union S_thin.toThickened.isCompact_thickening.isClosed))
    (fun _ => by
      rintro _ ⟨p, rfl⟩
      exact ⟨hFcol_sub_Vclear (hb_sub_in_Fcol p), fun h => h.elim
        (Set.disjoint_left.mp hFcol_disj_Acol (hb_sub_in_Fcol p))
        (Set.disjoint_left.mp hOrig_disj_thin (hbsub_sub_orig ⟨p, rfl⟩))⟩)
    (hVclear_K.mono_left sdiff_subset)
    (fun _ => Set.disjoint_left.mpr fun _ hyV hyO =>
      hyV.2 (Or.inl (Or.inr (step1_grope_openCaps_sub_caps G (G_sub.2.2.2.1 hyO)))))
  refine ⟨G_ext,
    hGext_body.trans (union_subset (union_subset (hFcol_sub_Vclear.trans subset_union_right)
      (iUnion_subset fun _ => G_sub.2.1.trans subset_union_left)) (sdiff_subset.trans subset_union_right)),
    by rw [hGext_caps]; exact iUnion_subset fun _ => G_sub.2.2.1,
    by rw [hGext_open]; exact iUnion_subset fun _ => G_sub.2.2.2.1, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨hyG, hyTh⟩
      rcases hGext_body hyG with (hF | hGs) | hV
      · rcases hF with ⟨_, ⟨p, hp, rfl⟩, rfl⟩; have hb := hP_pre_bd p hp
        by_cases hp1 : ‖(p.1 : Euc2)‖ = 1
        · exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (hFcol_b _).symm⟩
        · have hnorm_lt : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ < 5 / 4 := by
            rw [pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
            linarith [lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1]
          have hgt := thinCollarModel4D_normV_gt_of_lt hρ0 hρ_lt1 side hb.1 hnorm_lt hb.2.2
          rcases thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2 with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, htw⟩
          dsimp only at htw
          have hvgt : ρ < ‖(v : Euc2)‖ := by
            rw [← (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
              (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2, htw]; exact hgt
          have hnot := S_B.thinNormal_exposedShell_notMem ρ hρ0 hρ_lt1.le
            (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
            (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
            (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
            l hpunc hvgt (mem_closedBall_zero_iff.mp v.2)
          rw [htw] at hnot; exact absurd hyTh hnot
      · rcases mem_iUnion.mp hGs with ⟨_, hyGs⟩
        have hySB := S_B.thinNormal_thickening_subset ρ hρ0 hρ_lt1.le _ _ _ _ _ _ hyTh
        have hyIn : y ∈ Set.range b_in.map := by
          by_contra hnb; exact Set.disjoint_left.mp hKinner_thin hyTh ⟨⟨G_sub.2.1 hyGs, hySB⟩, hnb⟩
        exact absurd hyTh (Set.disjoint_left.mp hOrig_disj_thin (Set.range_comp_subset_range _ b_orig.map hyIn))
      · exact absurd hyTh fun h => hV.2 (Or.inr h)
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_ext)
        (by cases side; exact S_thin.toThickened.basisA_subset l; exact S_thin.toThickened.basisB_subset l)
  · refine Disjoint.mono_left hGext_body (Disjoint.union_left (Disjoint.union_left
      (hFcol_disj_Acol.mono_right (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_left.mpr fun _ => hA_disj_Gbody.mono_left G_sub.2.1))
      (Set.disjoint_left.mpr fun _ hyV hA => hyV.2 (Or.inl (Or.inl (Or.inl hA)))))

end Poincare4DModern.Core
