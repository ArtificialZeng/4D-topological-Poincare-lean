import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContractAssemble4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 17: Full Smooth Symmetric Contraction of Surface Stages (`BKKPR17_18SymContractSurface4D`)

Assembles the full 4D smooth symmetric contraction of a punctured-torus handle and an arbitrary
positive-genus `SmoothModelSurfaceStage4D b` using BOTH dual caps `C_A j` and `C_B j`:

1. **`contractPuncturedTorusSym`**:
   Single `m = 3` call to `glueCapsIntoPuncturedBase4D` gluing the two thinned bent A-side caps
   (`torusBendCapThin4D`) and the B-side roof+tube+collar cap (`torusRoofCapB4D` on top of
   `archCapCore4D` → `archCapEllip4D` → `archCapBotCollar4D` → `archCapVertTube4D`) into the
   thinned pair-of-pants base `F_base ∘ thinNormalMap4D symCs (1/2)`.
2. **`symmetricContractSurfaceStage`**:
   Glues all `g` symmetrically contracted handles into `S.baseMap '' puncturedDiscBase`, returning
   `C : SmoothCap4D b`, outer collar radius `r_col < 1` fixing `{r_col ≤ ‖u‖ ≤ 1}` identically,
   and per-handle tube radii `R_tube j ∈ (0, 1/1024]` such that **every** point of
   `Set.range C.disc.framing` inside `S.torusMap j '' modelPuncturedTorus4DInt` satisfies ALL 6
   clauses of `SymTorusInvariant (R_tube j)` for ambient push-off!
-/

noncomputable section

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Poincare4DModern.Core

section SymTorusAndSurfaceContraction

/-- Any point in `torusThickOpenDom` with `0 < θ₀` and `7 / 8 < φ₀` (in particular, the entire
puncture-seam neighborhood of `modelPuncturedTorus4D`) automatically satisfies all 6 clauses of
`SymTorusInvariant R_tube`! -/
lemma symTorusInvariant_of_pos_theta_phi78 {R_tube : ℝ} (hR_le : R_tube ≤ 1 / 1024)
    {w : Euc4} (hw_dom : w ∈ torusThickOpenDom)
    (hθ : 0 < (torusThickInvTheta w) 0) (hφ : 7 / 8 < (torusThickInvPhi w) 0) :
    SymTorusInvariant R_tube w := by
  refine ⟨hw_dom, fun h => by
      rcases h.2 with h1 | h2
      · linarith only [hθ, h1]
      · linarith only [hφ, h2], ?_,
    fun h => by linarith only [hθ, h.2.2], fun h => by linarith only [hφ, h.2.1],
    fun h => by linarith only [hθ, h.2.1]⟩
  rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
  have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube / 3 := by
    have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
  have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hinv := torusThickInv_leftInverse hθ1 hφ1 hq2
  have hinv_θ : torusThickInvTheta (torusLocalChart4D q) = rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0 := hinv.1
  rw [← hEq, hinv_θ] at hθ
  simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero] at hθ
  have hα2 : ((euc4ToEuc2Prod q).1 0) ^ 2 ≤ (1 / 1024 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith only [hα_abs, hR_le, abs_nonneg ((euc4ToEuc2Prod q).1 0)]
  linarith only [hθ, Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod q).1 0), hα2]

/-- Geometric bounds for `torusBasisBMap`: lies inside `modelPuncturedTorus4D`, satisfies
`(torusThickInvTheta) 0 < -1/2`, and stays strictly away from the puncture seam! -/
lemma torusBasisBMap_props (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D ∧
    torusBasisBMap p ∈ torusThickOpenDom ∧
    (torusThickInvTheta (torusBasisBMap p)) 0 < -(1 / 2 : ℝ) ∧
    1 / 16 < ‖torusThickInvTheta (torusBasisBMap p) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (torusBasisBMap p) - torusBaseE0‖ ^ 2 := by
  have hφ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ ≤ 1 := by
    rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hcos : 3 / 4 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
    have h0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [h0]
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith only [ha, abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
  have hθ_gt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    nlinarith only [hcos, Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
  have htor : torusBasisBMap p ∈ modelPuncturedTorus4D :=
    ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨p.1.1.1, p.2⟩), ⟨_, mem_closedBall_zero_iff.mpr hv⟩),
      ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith only [hθ_gt, sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
  have hinv := torusThickInv_leftInverse hθ hφ hv
  have hinv_θ : torusThickInvTheta (torusBasisBMap p) = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 := hinv.1
  have hinv_φ : torusThickInvPhi (torusBasisBMap p) = p.1.1.1 := hinv.2.1
  refine ⟨htor, modelPuncturedTorus4D_subset_openDom htor, ?_, ?_⟩
  · rw [hinv_θ]; simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_neg, mul_one, mul_zero, sub_zero]; linarith only [hcos]
  · rw [hinv_θ, hinv_φ]; linarith only [hθ_gt, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

set_option maxHeartbeats 1600000 in
/-- **Single Punctured-Torus Handle Symmetric Contraction (`contractPuncturedTorusSym`)**:
Glues `D_A^-`, `D_A^+` (`torusBendCapThin4D`) and `D_B` (`archCapCore4D` → `archCapEllip4D` →
`archCapBotCollar4D` → `archCapVertTube4D` → `torusRoofCapB4D`) into `F_base ∘ thinNormalMap4D symCs (1/2)`
via a single `m = 3` call to `glueCapsIntoPuncturedBase4D`, returning `D : SmoothCap4D b_seam`,
open injective neighborhood `W_tor` (`S.torusMap j '' W_tor ⊆ V_amb`), and `R_tube ∈ (0, 1/1024]`
such that `Set.range D.disc.framing` satisfies `SymTorusInvariant R_tube` everywhere inside `W_tor`
and `D.openInt` is strictly disjoint from `S.baseMap '' puncturedDiscBase`! -/
theorem contractPuncturedTorusSym
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (b_seam : FramedDiskBoundary M K)
    (hb_seam : ∀ p : attachingRegion,
      b_seam.map p = S.baseMap (affDisc4D (punctureCenter S.toThickened.genus j)
        (punctureRadius S.toThickened.genus) (handleToEuc4 p.1)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (D : SmoothCap4D b_seam) (W_tor : Set Euc4) (R_tube : ℝ),
      IsOpen W_tor ∧
      modelPuncturedTorus4D ⊆ W_tor ∧
      W_tor ⊆ S.torusOpenDom j ∧
      Set.InjOn (S.torusMap j) W_tor ∧
      S.torusMap j '' W_tor ⊆ V_amb ∧
      0 < R_tube ∧
      R_tube ≤ 1 / 1024 ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
          C_A.symBand ∪ C_B.symBand ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ C_A.symBand ∪
          C_B.symBand ∪ V_amb ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  classical
  -- Step 1: Compactness of `modelPuncturedTorus4D` and tailored open injective neighborhood `W_tor`.
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))
  obtain ⟨W_tor0, _, hWtor0_open, htor_sub_W0, hW0_sub_dom, htor_injW0, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  have hKbase_closed : IsClosed K_base_M :=
    (((isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos).isCompact.image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)).isClosed
  -- Shrink `W_tor` so `S.torusMap j '' W_tor ⊆ V_amb` AND any `w ∈ W_tor` with `θ₀ < -1/2` or `φ₀ < 7/8` avoids `K_base_M`!
  let W_base : Set Euc4 := (W_tor0 ∩ torusThickOpenDom) ∩ S.torusMap j ⁻¹' V_amb
  have hWbase_open : IsOpen W_base :=
    ((S.contMDiffOn_torusMap j).continuousOn.mono (inter_subset_left.trans hW0_sub_dom)).isOpen_inter_preimage
      (hWtor0_open.inter isOpen_torusThickOpenDom) hVamb_open
  let W_tor : Set Euc4 :=
    W_base ∩ ((S.torusMap j ⁻¹' K_base_Mᶜ) ∪
      (torusThickOpenDom ∩ {w : Euc4 | -(1 / 4 : ℝ) < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0}))
  have hWtor_open : IsOpen W_tor := by
    have h1 : IsOpen (W_base ∩ S.torusMap j ⁻¹' K_base_Mᶜ) :=
      ((S.contMDiffOn_torusMap j).continuousOn.mono (inter_subset_left.trans (inter_subset_left.trans hW0_sub_dom))).isOpen_inter_preimage
        hWbase_open hKbase_closed.isOpen_compl
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hφ0 : ContinuousOn (fun w => (torusThickInvPhi w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have h2 : IsOpen (torusThickOpenDom ∩ {w : Euc4 | -(1 / 4 : ℝ) < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0}) := by
      have hEq : torusThickOpenDom ∩ {w : Euc4 | -(1 / 4 : ℝ) < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0} =
          (torusThickOpenDom ∩ {w | -(1 / 4 : ℝ) < (torusThickInvTheta w) 0}) ∩
            (torusThickOpenDom ∩ {w | 7 / 8 < (torusThickInvPhi w) 0}) := by
        ext w; simp only [mem_inter_iff, mem_setOf_eq]; tauto
      rw [hEq]
      exact (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi).inter
        (hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
    have hEq : W_tor = (W_base ∩ S.torusMap j ⁻¹' K_base_Mᶜ) ∪
        (W_base ∩ (torusThickOpenDom ∩ {w : Euc4 | -(1 / 4 : ℝ) < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0})) := by
      ext w; simp only [W_tor, mem_inter_iff, mem_union]; tauto
    rw [hEq]; exact h1.union (hWbase_open.inter h2)
  have htor_sub_W : modelPuncturedTorus4D ⊆ W_tor := fun w hw => by
    refine ⟨⟨⟨htor_sub_W0 hw, modelPuncturedTorus4D_subset_openDom hw⟩, hVamb_tor ⟨w, hw, rfl⟩⟩, ?_⟩
    by_cases hK : S.torusMap j w ∈ K_base_M
    · right
      have hseam : S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) :=
        S.base_inter_torus j ▸ ⟨hK, ⟨w, hw, rfl⟩⟩
      rcases hseam with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
      -- On `punctureSeam`, `‖θ - e₀‖² + ‖φ - e₀‖² = 1/16`, so `θ₀ ≥ 31/32 > -1/4` and `φ₀ ≥ 31/32 > 7/8`!
      have hlt_eq : ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 ≤ 1 / 16 := by
        by_contra hgt; push Not at hgt
        exact torusMap_not_mem_base_of_punct_gt S j hw hgt hK
      have hw_dom : w ∈ torusThickOpenDom := modelPuncturedTorus4D_subset_openDom hw
      rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      rw [hinv.1, hinv.2.1] at hlt_eq
      have hθsq : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by
        rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand θ.1; rw [mem_sphere_zero_iff_norm.mp θ.2] at hs; linarith only [hs]
      have hφsq : ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * φ.1 0 := by
        rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand φ.1; rw [mem_sphere_zero_iff_norm.mp φ.2] at hs; linarith only [hs]
      refine ⟨hw_dom, ?_, ?_⟩
      · rw [hinv.1]; linarith only [hθsq, hlt_eq, sq_nonneg ‖(φ : Euc2) - torusBaseE0‖]
      · rw [hinv.2.1]; linarith only [hφsq, hlt_eq, sq_nonneg ‖(θ : Euc2) - torusBaseE0‖]
    · exact Or.inl hK
  have hW_sub_dom : W_tor ⊆ S.torusOpenDom j := fun _ hw => hW0_sub_dom hw.1.1.1
  have htor_injW : Set.InjOn (S.torusMap j) W_tor := htor_injW0.mono fun _ hw => hw.1.1.1
  have hW_img_Vamb : S.torusMap j '' W_tor ⊆ V_amb := by rintro _ ⟨w, hw, rfl⟩; exact hw.1.2
  have hW_not_base_of_theta : ∀ {w : Euc4}, w ∈ W_tor → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) →
      S.torusMap j w ∉ K_base_M := fun {w} hw hθ => by
    rcases hw.2 with hK | ⟨_, h1, _⟩
    · exact hK
    · linarith only [hθ, h1]
  have hW_not_base_of_phi : ∀ {w : Euc4}, w ∈ W_tor → (torusThickInvPhi w) 0 < 7 / 8 →
      S.torusMap j w ∉ K_base_M := fun {w} hw hφ => by
    rcases hw.2 with hK | ⟨_, _, h2⟩
    · exact hK
    · linarith only [hφ, h2]
  -- Step 2: `V_int` and `V_pants` disjoint from BOTH `C_A` and `C_B` and keeping `0 < θ₀ ∧ 7/8 < φ₀`!
  let V_int : Set M := V_amb ∩ K_base_Mᶜ
  have hVint_open : IsOpen V_int := hVamb_open.inter hKbase_closed.isOpen_compl
  have hVint_K : Disjoint V_int K := hVamb_K.mono_left inter_subset_left
  have hCA_closed : IsClosed (Set.range C_A.disc.framing) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isCompact_range C_A.disc.framing.continuous).isClosed
  have hCB_closed : IsClosed (Set.range C_B.disc.framing) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isCompact_range C_B.disc.framing.continuous).isClosed
  let W_pos : Set Euc4 := W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | 0 < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0})
  have hWpos_open : IsOpen W_pos := by
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hφ0 : ContinuousOn (fun w => (torusThickInvPhi w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_pos = W_tor ∩ ((torusThickOpenDom ∩ {w | 0 < (torusThickInvTheta w) 0}) ∩
        (torusThickOpenDom ∩ {w | 7 / 8 < (torusThickInvPhi w) 0})) := by
      ext w; simp only [W_pos, mem_inter_iff, mem_setOf_eq]; tauto
    rw [hEq]
    exact hWtor_open.inter ((hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi).inter
      (hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi))
  let V_pants : Set M :=
    V_amb ∩ (Set.range C_A.disc.framing)ᶜ ∩ (Set.range C_B.disc.framing)ᶜ ∩ (S.torusMap j '' W_pos)
  have hVpants_open : IsOpen V_pants :=
    ((hVamb_open.inter hCA_closed.isOpen_compl).inter hCB_closed.isOpen_compl).inter
      (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
        (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWpos_open (inter_subset_left.trans hW_sub_dom))
  have hbasisA_props : ∀ p : attachingRegion,
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧
      torusBasisAMap p ∈ torusThickOpenDom ∧
      (torusThickInvPhi (torusBasisAMap p)) 0 < 1 / 4 ∧
      1 / 16 < ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisAMap p) - torusBaseE0‖ ^ 2 := fun p => by
    have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
      have h0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [h0]
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith only [ha, abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have hφ_gt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      nlinarith only [hcos, Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have htor : torusBasisAMap p ∈ modelPuncturedTorus4D :=
      ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ⟩), ⟨_, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith only [hφ_gt, sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    have hinv := torusThickInv_leftInverse hθ hφ hv
    have hinv_θ : torusThickInvTheta (torusBasisAMap p) = p.1.1.1 := hinv.1
    have hinv_φ : torusThickInvPhi (torusBasisAMap p) = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 := hinv.2.1
    refine ⟨htor, modelPuncturedTorus4D_subset_openDom htor, ?_, ?_⟩
    · rw [hinv_φ]; simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, mul_one, mul_zero, sub_zero]; linarith only [hcos]
    · rw [hinv_θ, hinv_φ]; linarith only [hφ_gt, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  have hVpants_tor : S.torusMap j '' (modelPuncturedTorus4D ∩
      (torusThickOpenDom ∩ {w : Euc4 | 0 < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0})) ⊆ V_pants := by
    rintro _ ⟨w, ⟨hw_tor, hw_dom, hw_θ, hw_φ⟩, rfl⟩
    refine ⟨⟨⟨hVamb_tor ⟨w, hw_tor, rfl⟩, ?_⟩, ?_⟩, ⟨w, ⟨htor_sub_W hw_tor, hw_dom, hw_θ, hw_φ⟩, rfl⟩⟩
    · rintro ⟨p, hpEq⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp hCA_disj ⟨p, mem_ball_zero_iff.mpr hlt, hpEq⟩
          (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw_tor, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have hbq : C_A.disc.framing p = S.torusMap j (torusBasisAMap q) :=
          (C_A.disc.agrees_boundary q).trans (S.basisA_eq j q)
        have hw_eq : w = torusBasisAMap q := S.injOn_torus j hw_tor (hbasisA_props q).1 (hpEq.symm.trans hbq)
        rw [hw_eq] at hw_φ; linarith only [hw_φ, (hbasisA_props q).2.2.1]
    · rintro ⟨p, hpEq⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp hCB_disj ⟨p, mem_ball_zero_iff.mpr hlt, hpEq⟩
          (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw_tor, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have hbq : C_B.disc.framing p = S.torusMap j (torusBasisBMap q) :=
          (C_B.disc.agrees_boundary q).trans (S.basisB_eq j q)
        have hw_eq : w = torusBasisBMap q := S.injOn_torus j hw_tor (torusBasisBMap_props q).1 (hpEq.symm.trans hbq)
        rw [hw_eq] at hw_θ; linarith only [hw_θ, (torusBasisBMap_props q).2.2.1]
  -- Step 3: Build the smooth pair-of-pants base `F_base` via `torusPantsBase4D`!
  obtain ⟨ε, U_base, F_base, hε, hUbase_open, hPpants_sub, hFbase_cd, hFbase_bij, hFbase_inj,
    hFbase_phi78, hFbase_img, hFbase_not_base, hFbase_outer, hFbase_neg, hFbase_pos, hFbase_pants⟩ :=
    torusPantsBase4D S j W_tor hWtor_open htor_sub_W hW_sub_dom V_pants hVpants_open hVpants_tor
  let P_pants : Set StandardHandle :=
    {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
      (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖}
  let F_thin : Euc4 → Euc4 := fun z => F_base (thinNormalMap4D symCs (1 / 2) z)
  have hthin_in_Ppants : ∀ p ∈ P_pants, thinNormalMap4D symCs (1 / 2) (handleToEuc4 p) ∈ handleToEuc4 '' P_pants := fun p hp => by
    have hsc := thinNormalScale_bounds (ρ := symCs) (r₀ := 1 / 2) (symCs_le.trans (by norm_num)) ‖(p.1 : Euc2)‖
    have hv1 : ‖thinNormalScale symCs (1 / 2) ‖(p.1 : Euc2)‖ • (p.2 : Euc2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [symCs_pos, hsc.1])]
      exact mul_le_one₀ hsc.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp p.2.2)
    exact ⟨(p.1, ⟨_, mem_closedBall_zero_iff.mpr hv1⟩), hp, by unfold thinNormalMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
  -- Key `InjOn F_base` Lemma: whenever `w = F_thin (handleToEuc4 p)` has `(torusThickInvTheta w) 0 ≤ 0`,
  -- `w ∈ modelPuncturedTorus4D`, `‖p.1‖ ≤ 1/4`, and `‖torusThickInvV w‖ ≤ symCs`!
  have hFthin_theta_nonpos : ∀ p ∈ P_pants,
      (torusThickInvTheta (F_thin (handleToEuc4 p))) 0 ≤ 0 →
      F_thin (handleToEuc4 p) ∈ modelPuncturedTorus4D ∧
      ‖(p.1 : Euc2)‖ ≤ 1 / 4 ∧
      ‖torusThickInvV (F_thin (handleToEuc4 p))‖ ≤ symCs := fun p hp hθ0_le => by
    have hzP := hthin_in_Ppants p hp
    have h78 := hFbase_phi78 _ hzP
    have hw_tor : F_thin (handleToEuc4 p) ∈ modelPuncturedTorus4D := by
      dsimp only [F_thin] at hθ0_le ⊢
      rcases hFbase_img _ hzP with ⟨w', hw', hw'Eq⟩ | hVp
      · have hEq := htor_injW h78.1 (htor_sub_W hw') hw'Eq.symm
        rwa [hEq]
      · rcases hVp.2 with ⟨w', ⟨hW', _, hθ', _⟩, hw'Eq⟩
        have hEq := htor_injW h78.1 hW' hw'Eq.symm
        rw [hEq] at hθ0_le; linarith only [hθ0_le, hθ']
    rcases hw_tor with ⟨⟨⟨θ, φ⟩, v⟩, hmem, hwEq⟩
    have hθ1 : ‖(θ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ1 : ‖(φ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hinv := torusThickInv_leftInverse hθ1 hφ1 hv1
    have hθ_le : θ.1 0 ≤ 0 := by rw [← hwEq, hinv.1] at hθ0_le; exact hθ0_le
    have hφ_ge : 7 / 8 ≤ φ.1 0 := by
      have := h78.2.2; dsimp only [F_thin] at hwEq; rw [← hwEq, hinv.2.1] at this; exact this
    set s := chordInv φ.1
    have hs_sq : s ^ 2 = 2 * (1 - φ.1 0) := by
      have hsq : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hφ1]; norm_num
      have hpos : 0 < (1 + φ.1 0) / 2 := by linarith only [hφ_ge]
      unfold s chordInv; rw [div_pow, Real.sq_sqrt hpos.le]
      have h1 : φ.1 1 ^ 2 = (1 - φ.1 0) * (1 + φ.1 0) := by nlinarith only [hsq]
      rw [h1]; field_simp [show (1 : ℝ) + φ.1 0 ≠ 0 by linarith only [hφ_ge]]
    have hs_abs : |s| ≤ 1 / 2 := by
      have hle : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith only [hs_sq, hφ_ge]
      rw [← sq_abs] at hle; nlinarith only [hle, abs_nonneg s]
    have h1s_lo : 1 / 2 ≤ 1 + s := by linarith only [(abs_le.mp hs_abs).1]
    have h1s_hi : 1 + s ≤ 3 / 2 := by linarith only [(abs_le.mp hs_abs).2]
    let y : Euc2 := (1 + s) • θ.1
    have hy_norm : ‖y‖ = 1 + s := by
      dsimp only [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [h1s_lo]), hθ1, mul_one]
    have hpol_eq : torusPolar4D (euc2ProdToEuc4 (y, v.1)) = F_thin (handleToEuc4 p) := by
      rw [← hwEq]; unfold torusPolar4D
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [hy_norm, show (1 + s) - 1 = s by ring, chordS1_chordInv hφ1 (by linarith only [hφ_ge])]
      dsimp only [y]; rw [smul_smul, inv_mul_cancel₀ (by linarith only [h1s_lo]), one_smul]
    have hny_dist : 1 ≤ ‖-y - torusAntiE0‖ := by
      have h0 : |(-y - torusAntiE0) 0| ≤ ‖-y - torusAntiE0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (-y - torusAntiE0) (0 : Fin 2)
      have hval : (-y - torusAntiE0) 0 = 1 - (1 + s) * θ.1 0 := by
        simp [y, torusAntiE0]; ring
      rw [hval] at h0
      have hge1 : 1 ≤ 1 - (1 + s) * θ.1 0 := by nlinarith only [h1s_lo, hθ_le]
      linarith only [(abs_le.mp h0).2, hge1]
    have hny_ne : -y ≠ torusAntiE0 := fun h => by
      rw [h, sub_self, norm_zero] at hny_dist; linarith only [hny_dist]
    let w' : Euc2 := mobiusPants2DInv (-y)
    let u' : Euc2 := conjEps2D ε w'
    have hmp_w' : mobiusPants2D w' = -y := mobiusPants2D_rightInv hny_ne
    have hw'_ne : w' ≠ 0 := fun h => by
      have h0 := congrArg (fun x : Euc2 => x 0) h
      have hd_pos : 0 < 4 * (((-y) 0 + 1) ^ 2 + (-y) 1 ^ 2) := by
        have hpos : 1 ≤ (-y) 0 + 1 := by simp [y]; nlinarith only [h1s_lo, hθ_le]
        nlinarith only [hpos, sq_nonneg ((-y) 1)]
      change ((-y) 0 + 1) / (4 * (((-y) 0 + 1) ^ 2 + (-y) 1 ^ 2)) = 0 at h0
      rw [div_eq_zero_iff] at h0
      rcases h0 with h1 | h2
      · simp [y] at h1; nlinarith only [h1, h1s_lo, hθ_le]
      · linarith only [hd_pos, h2]
    have hw'_le : ‖w'‖ ≤ 1 / 4 := by
      have hd := mobiusPants2D_dist_anti hw'_ne
      rw [hmp_w'] at hd
      have hpos : 0 < ‖w'‖ := norm_pos_iff.mpr hw'_ne
      rw [hd] at hny_dist
      rw [le_div_iff₀ (by positivity)] at hny_dist
      linarith only [hny_dist]
    have hu'_le : ‖u'‖ ≤ 1 / 4 := by dsimp only [u']; rwa [conjEps2D_norm_eq hε]
    have hw'_neg : 1 / 6 ≤ ‖w' - pantsHoleNeg‖ :=
      (mobiusPants2D_norm_ge_half_iff hw'_ne).mp (by rw [hmp_w', norm_neg, hy_norm]; exact h1s_lo)
    have hw'_pos : 3 / 10 ≤ ‖w' - pantsHolePos32‖ :=
      (mobiusPants2D_norm_le_three_halves_iff hw'_ne).mp (by rw [hmp_w', norm_neg, hy_norm]; exact h1s_hi)
    have hu'_neg : 1 / 6 ≤ ‖u' - pantsHoleNeg‖ := by
      have hEq : conjEps2D ε (u' - pantsHoleNeg) = w' - pantsHoleNeg := by
        ext i; fin_cases i
        · simp [u', conjEps2D, pantsHoleNeg]
        · rcases hε with rfl | rfl <;> (simp [u', conjEps2D, pantsHoleNeg]; try ring)
      rw [← hEq, conjEps2D_norm_eq hε] at hw'_neg; exact hw'_neg
    have hu'_pos : 3 / 10 ≤ ‖u' - pantsHolePos32‖ := by
      have hEq : conjEps2D ε (u' - pantsHolePos32) = w' - pantsHolePos32 := by
        ext i; fin_cases i
        · simp [u', conjEps2D, pantsHolePos32]
        · rcases hε with rfl | rfl <;> (simp [u', conjEps2D, pantsHolePos32]; try ring)
      rw [← hEq, conjEps2D_norm_eq hε] at hw'_pos; exact hw'_pos
    let p' : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (hu'_le.trans (by norm_num))⟩, v)
    have hp'_P : p' ∈ P_pants := ⟨hu'_neg, hu'_pos⟩
    have hFp'_eq : F_base (handleToEuc4 p') = F_thin (handleToEuc4 p) := by
      rw [hFbase_pants (handleToEuc4 p')
        (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu'_le])
        (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu'_neg)
        (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu'_pos)
        (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv1)]
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      dsimp only [p', u']; rw [conjEps2D_invol hε, hmp_w', neg_neg]
      exact hpol_eq
    have hz_eq : handleToEuc4 p' = thinNormalMap4D symCs (1 / 2) (handleToEuc4 p) :=
      hFbase_inj ⟨p', hp'_P, rfl⟩ hzP hFp'_eq
    have hp1_eq : (p.1 : Euc2) = u' := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1) hz_eq
      simpa only [handleToEuc4, thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h.symm
    have hp1_le : ‖(p.1 : Euc2)‖ ≤ 1 / 4 := by rw [hp1_eq]; exact hu'_le
    have hv_eq : (v : Euc2) = symCs • p.2.1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) hz_eq
      rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num)
        (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hp1_le])] at h
      simpa only [handleToEuc4, scaleV4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    refine ⟨⟨⟨⟨θ, φ⟩, v⟩, hmem, hwEq⟩, hp1_le, ?_⟩
    rw [← hwEq, hinv.2.2, hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]
    exact mul_le_of_le_one_right symCs_pos.le (mem_closedBall_zero_iff.mp p.2.2)
  -- Step 4: Choose `r_bot`, `r_top_max`, `δ_sep`, and `R_tube`!
  obtain ⟨r_bot, hrbot_pos, _, hrbot_spec⟩ := exists_botCollar_radius
  obtain ⟨r_top_max, hrtop_max_pos, hrtop_max_le, hpsi_b, hrtop_spec⟩ := exists_topCollar_radius hε
  -- Separation radius `δ_sep > 0` keeping `torusLocalChart4D (q.1, q.2)` disjoint from `K_far`!
  obtain ⟨δ_sep, hδ_pos, hδ_far⟩ : ∃ δ_sep > 0,
      ∀ (q : Euc4), ‖(euc4ToEuc2Prod q).1‖ ≤ δ_sep → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 →
        ∀ p : StandardHandle, (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ →
          (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ →
          3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖ →
          torusLocalChart4D q ≠ F_thin (handleToEuc4 p) := by
    let P_far : Set StandardHandle :=
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hPfar_cl : IsClosed P_far :=
      (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
        ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
          (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)))
    have hFthin_cont : ContinuousOn F_thin (handleToEuc4 '' P_far) :=
      hFbase_cd.continuousOn.comp (contDiff_thinNormalMap4D (by norm_num) (by norm_num)).continuous.continuousOn
        fun _ ⟨p, hp, hEq⟩ => hEq ▸ hPpants_sub (hthin_in_Ppants p ⟨hp.1, hp.2.1⟩)
    let K_far : Set Euc4 := F_thin '' (handleToEuc4 '' P_far)
    have hKfar_cl : IsClosed K_far :=
      ((hPfar_cl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn hFthin_cont).isClosed
    let U_q : Set Euc4 := torusLocalChart4D ⁻¹' K_farᶜ
    have hUq_open : IsOpen U_q := hKfar_cl.isOpen_compl.preimage contDiff_torusLocalChart4D.continuous
    let K_zero : Set Euc4 := euc2ProdToEuc4 '' ({(0 : Euc2)} ×ˢ Metric.closedBall (0 : Euc2) 1)
    have hKzero_cpt : IsCompact K_zero :=
      (isCompact_singleton.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    have hKzero_sub : K_zero ⊆ U_q := by
      rintro _ ⟨⟨u, v⟩, ⟨rfl, hv⟩, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, hEq⟩
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      have h0_eq : torusLocalChart4D (euc2ProdToEuc4 (0, v)) = torusThickMap torusAntiE0 torusBaseE0 v := by
        unfold torusLocalChart4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        congr 1
        · ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0]
        · ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      have hcenter_P : (⟨pantsBBaseCenter, mem_closedBall_zero_iff.mpr (by
          have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
          nlinarith only [hsq, norm_nonneg pantsBBaseCenter])⟩, ⟨v, hv⟩) ∈ P_pants := by
        constructor
        · change 1 / 6 ≤ ‖pantsBBaseCenter - pantsHoleNeg‖
          have hsq : ‖pantsBBaseCenter - pantsHoleNeg‖ ^ 2 = (5 / 24 : ℝ) ^ 2 := by
            rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter, pantsHoleNeg]; norm_num
          nlinarith only [hsq, norm_nonneg (pantsBBaseCenter - pantsHoleNeg)]
        · change 3 / 10 ≤ ‖pantsBBaseCenter - pantsHolePos32‖
          have hsq : ‖pantsBBaseCenter - pantsHolePos32‖ ^ 2 = (13 / 40 : ℝ) ^ 2 := by
            rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter, pantsHolePos32]; norm_num
          nlinarith only [hsq, norm_nonneg (pantsBBaseCenter - pantsHolePos32)]
      let p0 : StandardHandle := (⟨pantsBBaseCenter, mem_closedBall_zero_iff.mpr (by
        have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
        nlinarith only [hsq, norm_nonneg pantsBBaseCenter])⟩, ⟨v, hv⟩)
      have hFp0 : F_base (handleToEuc4 p0) = torusLocalChart4D (euc2ProdToEuc4 (0, v)) := by
        rw [hFbase_pants (handleToEuc4 p0)
          (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; change ‖pantsBBaseCenter‖ ≤ 1 / 2
              have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
              nlinarith only [hsq, norm_nonneg pantsBBaseCenter])
          (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hcenter_P.1)
          (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hcenter_P.2)
          (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv1)]
        rw [h0_eq]; unfold handleToEuc4 torusPolar4D
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [p0]
        have hmp0 : -(mobiusPants2D (conjEps2D ε pantsBBaseCenter)) = torusAntiE0 := by
          have := topPantsZ_zero ε; simpa [topPantsZ] using this
        have hn0 : ‖torusAntiE0‖ = 1 := by
          have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
          nlinarith only [hsq, norm_nonneg torusAntiE0]
        rw [hmp0, hn0, inv_one, one_smul, sub_self]
        congr 1; ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
      have hz_eq := hFbase_inj ⟨p0, hcenter_P, rfl⟩ (hthin_in_Ppants p ⟨hp.1, hp.2.1⟩) (hFp0.trans hEq.symm)
      have hp1_eq : (p.1 : Euc2) = pantsBBaseCenter := by
        have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hz_eq
        simpa only [handleToEuc4, thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h.symm
      have hfar := hp.2.2
      rw [hp1_eq, sub_self, norm_zero] at hfar
      linarith only [hfar, hrtop_max_pos]
    obtain ⟨δ, hδ0, hδ_sub⟩ := hKzero_cpt.exists_thickening_subset_open hUq_open hKzero_sub
    refine ⟨δ / 2, by positivity, fun q hq1 hq2 p hp1 hp2 hp3 hEq => ?_⟩
    have hq_in_th : q ∈ Metric.thickening δ K_zero := by
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2), ⟨(0, (euc4ToEuc2Prod q).2), ⟨rfl, mem_closedBall_zero_iff.mpr hq2⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2)‖ ^ 2 = ‖(euc4ToEuc2Prod q).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      have hnorm_eq : ‖q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2)‖ = ‖(euc4ToEuc2Prod q).1‖ := by
        nlinarith only [hsq, norm_nonneg (q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2)), norm_nonneg (euc4ToEuc2Prod q).1]
      rw [hnorm_eq]; linarith only [hq1, hδ0]
    exact hδ_sub hq_in_th ⟨handleToEuc4 p, ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩, hEq.symm⟩
  let R_tube : ℝ := min (16 * r_top_max) (min r_bot (min (1 / 1024) (δ_sep / 4)))
  have hR0 : 0 < R_tube := lt_min (by positivity) (lt_min hrbot_pos (lt_min (by norm_num) (by positivity)))
  have hR_le : R_tube ≤ 1 / 1024 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR_bot : R_tube ≤ r_bot := (min_le_right _ _).trans (min_le_left _ _)
  have hR_top : R_tube / 16 ≤ r_top_max := by have := min_le_left (16 * r_top_max) (min r_bot (min (1 / 1024) (δ_sep / 4))); linarith only [this]
  have hR_sep : 3 * R_tube ≤ δ_sep := by
    have h4 : R_tube ≤ δ_sep / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h4, hR0]
  -- Step 5: Universal helper to build `FramedDiskBoundary M K` from `S.torusMap j ∘ f`!
  have mkTorusBdy : ∀ (f : attachingRegion → Euc4), Continuous f → Function.Injective f →
      (∀ p, f p ∈ modelPuncturedTorus4D) →
      ∃ b' : FramedDiskBoundary M K, ∀ p : attachingRegion, b'.map p = S.torusMap j (f p) := fun f hfc hfi hft => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    have hcont : Continuous (fun p : attachingRegion => S.torusMap j (f p)) :=
      (S.contMDiffOn_torusMap j).continuousOn.comp_continuous hfc fun p => S.torus_subset_dom j (hft p)
    have hinj : Function.Injective (fun p : attachingRegion => S.torusMap j (f p)) := fun p₁ p₂ hEq =>
      hfi (S.injOn_torus j (hft p₁) (hft p₂) hEq)
    exact ⟨{ map := fun p => S.torusMap j (f p)
             isEmbedding := (hcont.isClosedEmbedding hinj).isEmbedding
             disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
               rintro _ ⟨p, rfl⟩; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hft p, rfl⟩)) },
      fun _ => rfl⟩
  have hatt_u_cont : Continuous (fun p : attachingRegion => (p.1.1 : Euc2)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hatt_v_cont : Continuous (fun p : attachingRegion => (p.1.2 : Euc2)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  -- Step 6: Build the two thinned bent A-side caps `D0` and `D1` via `torusBendCapThin4D`!
  have hmkA : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ b_s : FramedDiskBoundary M K,
        ∀ p : attachingRegion, b_s.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) (symCs • p.1.2.1)) := fun sgn hsgn => by
    have habs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with rfl | rfl <;> norm_num
    apply mkTorusBdy (fun p => torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) (symCs • p.1.2.1))
    · unfold torusThickMap
      have hsc : Continuous (fun p : attachingRegion => symCs • (p.1.2 : Euc2)) := hatt_v_cont.const_smul symCs
      exact euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hsc))).smul hatt_u_cont).prodMk
          ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hsc))).smul continuous_const))
    · intro p₁ p₂ hEq
      have hv1 : ‖symCs • (p₁.1.2 : Euc2)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p₁.1.2.2]
      have hv2 : ‖symCs • (p₂.1.2 : Euc2)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p₂.1.2.2]
      have hi1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₁.2) (norm_chordS1 habs) hv1
      have hi2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₂.2) (norm_chordS1 habs) hv2
      have hu : p₁.1.1.1 = p₂.1.1.1 := by rw [← hi1.1, ← hi2.1]; exact congrArg torusThickInvTheta hEq
      have hv : p₁.1.2.1 = p₂.1.2.1 := smul_right_injective Euc2 symCs_pos.ne' (by dsimp only; rw [← hi1.2.2, ← hi2.2.2]; exact congrArg torusThickInvV hEq)
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hv))
    · intro p
      have hv : ‖symCs • (p.1.2 : Euc2)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
      exact ⟨((⟨p.1.1.1, p.2⟩, ⟨chordS1 (sgn * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 habs)⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hv⟩), ⟨by
          change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (sgn * (1 / 2)) - torusBaseE0‖ ^ 2
          rw [norm_sq_chordS1_sub_e0 habs]; linarith only [hsq, sq_nonneg ‖p.1.1.1 - torusBaseE0‖], mem_univ _⟩, rfl⟩
  obtain ⟨b_neg_raw, hb_neg_raw⟩ := hmkA (-1) (Or.inr rfl)
  obtain ⟨b_pos_raw, hb_pos_raw⟩ := hmkA 1 (Or.inl rfl)
  have hbasisA_in_Vint : Set.range (S.toThickened.basisA j).map ⊆ V_int := by
    rintro _ ⟨p, rfl⟩; rw [S.basisA_eq j p]
    exact ⟨hVamb_tor ⟨_, (hbasisA_props p).1, rfl⟩,
      torusMap_not_mem_base_of_punct_gt S j (hbasisA_props p).1 (hbasisA_props p).2.2.2⟩
  have hbasisB_in_Vint : Set.range (S.toThickened.basisB j).map ⊆ V_int := by
    rintro _ ⟨p, rfl⟩; rw [S.basisB_eq j p]
    exact ⟨hVamb_tor ⟨_, (torusBasisBMap_props p).1, rfl⟩,
      torusMap_not_mem_base_of_punct_gt S j (torusBasisBMap_props p).1 (torusBasisBMap_props p).2.2.2⟩
  obtain ⟨D_neg_raw, hDn_rng_inv, hDn_rng_M, hDn_open⟩ :=
    torusBendCapThin4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_A hCA_disj (Or.inr rfl)
      hR0 (hR_le.trans (by norm_num)) b_neg_raw hb_neg_raw V_int hVint_open hbasisA_in_Vint hVint_K
  obtain ⟨D_pos_raw, hDp_rng_inv, hDp_rng_M, hDp_open⟩ :=
    torusBendCapThin4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_A hCA_disj (Or.inl rfl)
      hR0 (hR_le.trans (by norm_num)) b_pos_raw hb_pos_raw V_int hVint_open hbasisA_in_Vint hVint_K
  let D0 := ((D_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε)
  let D1 := ((D_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε)
  -- Step 7: Build the 5-step B-side roof+tube+collar cap `D2` (`D_arch → D_ellip → D_bot → D_tube → D_B`)!
  obtain ⟨b_arch, hb_arch⟩ : ∃ b_arch : FramedDiskBoundary M K,
      ∀ p : attachingRegion, b_arch.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))) := by
    have hmem : ∀ p : attachingRegion,
        31 / 32 ≤ ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ∧ ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ 33 / 32 := fun p => by
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      constructor
      · have htri := norm_sub_norm_le torusBaseE0 (-(1 / 32 : ℝ) • p.1.1.1)
        rw [neg_smul, sub_neg_eq_add, norm_torusBaseE0, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one] at htri
        linarith only [htri]
      · calc ‖torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1‖ ≤ ‖torusBaseE0‖ + ‖(1 / 32 : ℝ) • p.1.1.1‖ := norm_add_le _ _
          _ = 33 / 32 := by rw [norm_torusBaseE0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]; norm_num
    apply mkTorusBdy (fun p => archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1)))
    · exact (contDiffOn_archMap4D symCs).continuousOn.comp_continuous
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_const.add (hatt_u_cont.const_smul (1 / 32 : ℝ))).prodMk hatt_v_cont))
        fun p => ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).1],
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).2],
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp p.1.2.2]⟩
    · intro p₁ p₂ hEq
      have h1 := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₁).1],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₁).2],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p₁.1.2.2⟩
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₂).1],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₂).2],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p₂.1.2.2⟩ hEq
      have hpr := congrArg euc4ToEuc2Prod h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      have hu := smul_right_injective Euc2 (by norm_num : (1 / 32 : ℝ) ≠ 0) (add_left_cancel (Prod.mk.inj hpr).1)
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext (Prod.mk.inj hpr).2))
    · intro p
      exact (archMap4D_sym_bounds (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).1])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).2])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)).1
  obtain ⟨b_ellip, hb_ellip⟩ : ∃ b_ellip : FramedDiskBoundary M K,
      ∀ p : attachingRegion, b_ellip.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))) := by
    have hmem : ∀ p : attachingRegion,
        63 / 64 ≤ ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ∧
        ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 65 / 64 := fun p => by
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hl : ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 1 / 64 := by
        calc ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 8 * ‖(2 * R_tube) • p.1.1.1‖ := norm_botRoofLinCLM_le _
          _ = 16 * R_tube := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp1, mul_one]; ring
          _ ≤ 1 / 64 := by linarith only [hR_le]
      constructor
      · have htri := norm_sub_norm_le torusBaseE0 (-botRoofLinCLM ((2 * R_tube) • p.1.1.1))
        rw [sub_neg_eq_add, norm_torusBaseE0, norm_neg] at htri; linarith only [htri, hl]
      · calc ‖torusBaseE0 + _‖ ≤ ‖torusBaseE0‖ + ‖_‖ := norm_add_le _ _
          _ ≤ 65 / 64 := by rw [norm_torusBaseE0]; linarith only [hl]
    apply mkTorusBdy (fun p => archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1)))
    · exact (contDiffOn_archMap4D symCs).continuousOn.comp_continuous
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_const.add (botRoofLinCLM.continuous.comp (hatt_u_cont.const_smul (2 * R_tube)))).prodMk hatt_v_cont))
        fun p => ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).1],
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).2],
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp p.1.2.2]⟩
    · intro p₁ p₂ hEq
      have h1 := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₁).1],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₁).2],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p₁.1.2.2⟩
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₂).1],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p₂).2],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p₂.1.2.2⟩ hEq
      have hpr := congrArg euc4ToEuc2Prod h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      have hl_eq := add_left_cancel (Prod.mk.inj hpr).1
      have h2R := congrArg botRoofLinInvCLM hl_eq
      rw [botRoofLinInv_leftInv, botRoofLinInv_leftInv] at h2R
      have hu := smul_right_injective Euc2 (by positivity : (2 * R_tube) ≠ 0) h2R
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext (Prod.mk.inj hpr).2))
    · intro p
      exact (archMap4D_sym_bounds (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).1])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [(hmem p).2])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)).1
  obtain ⟨b_bot, hb_bot⟩ : ∃ b_bot : FramedDiskBoundary M K,
      ∀ p : attachingRegion, b_bot.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1]))) := by
    let vMap : attachingRegion → Euc2 := fun p => WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1]
    have hv_le : ∀ p : attachingRegion, ‖vMap p‖ ≤ 1 := fun p => by
      have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have hv0 : |p.1.2.1 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1.2.1 (0 : Fin 2) : |p.1.2.1 0| ≤ ‖p.1.2.1‖).trans hp2
      have hv1 : |p.1.2.1 1| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1.2.1 (1 : Fin 2) : |p.1.2.1 1| ≤ ‖p.1.2.1‖).trans hp2
      have hsq : ‖vMap p‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand]
        change (-(1 / 2 : ℝ) - symCs * p.1.2.1 0) ^ 2 + (symCs * p.1.2.1 1) ^ 2 ≤ 1
        have ha : |symCs * p.1.2.1 0| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hv0, abs_nonneg (p.1.2.1 0)]
        have hb : |symCs * p.1.2.1 1| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hv1, abs_nonneg (p.1.2.1 1)]
        nlinarith only [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2]
      nlinarith only [hsq, norm_nonneg (vMap p)]
    have hv_cont : Continuous vMap := by
      have hEq : vMap = fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] := rfl
      rw [hEq]; refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.sub (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hatt_v_cont))
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hatt_v_cont)
    apply mkTorusBdy (fun p => torusLocalChart4D (euc2ProdToEuc4 (R_tube • p.1.1.1, vMap p)))
    · exact contDiff_torusLocalChart4D.continuous.comp (euc2ProdToEuc4CLM.continuous.comp ((hatt_u_cont.const_smul R_tube).prodMk hv_cont))
    · intro p₁ p₂ hEq
      have h1 := torusLocalChart4D_injOn
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • p₁.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, mem_sphere_zero_iff_norm.mp p₁.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • p₁.1.1.1) (1 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, mem_sphere_zero_iff_norm.mp p₁.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_le p₁]⟩
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • p₂.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, mem_sphere_zero_iff_norm.mp p₂.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • p₂.1.1.1) (1 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, mem_sphere_zero_iff_norm.mp p₂.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_le p₂]⟩ hEq
      have hpr := congrArg euc4ToEuc2Prod h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      have hu := smul_right_injective Euc2 hR0.ne' (Prod.mk.inj hpr).1
      have hv : p₁.1.2.1 = p₂.1.2.1 := by
        have hveq := (Prod.mk.inj hpr).2
        ext i; fin_cases i
        · have h0 := congrArg (fun x : Euc2 => x 0) hveq
          change -(1 / 2 : ℝ) - symCs * p₁.1.2.1 0 = -(1 / 2 : ℝ) - symCs * p₂.1.2.1 0 at h0
          have hmul : symCs * p₁.1.2.1 0 = symCs * p₂.1.2.1 0 := by linarith only [h0]
          exact mul_left_cancel₀ symCs_pos.ne' hmul
        · have h1' := congrArg (fun x : Euc2 => x 1) hveq
          change symCs * p₁.1.2.1 1 = symCs * p₂.1.2.1 1 at h1'
          exact mul_left_cancel₀ symCs_pos.ne' h1'
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hv))
    · intro p
      exact torusLocalChart4D_mem_torus (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h := PiLp.norm_apply_le (R_tube • p.1.1.1) (0 : Fin 2)
        rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, mem_sphere_zero_iff_norm.mp p.2, mul_one] at h
        linarith only [h, hR_le]) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le p)
  obtain ⟨b_tube, hb_tube⟩ : ∃ b_tube : FramedDiskBoundary M K,
      ∀ p : attachingRegion, b_tube.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))) := by
    apply mkTorusBdy (fun p => torusLocalChart4D (euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1)))
    · exact contDiff_torusLocalChart4D.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp ((((contDiff_orthEps2D ε).continuous.comp hatt_u_cont).const_smul R_tube).prodMk (hatt_v_cont.const_smul symCs)))
    · intro p₁ p₂ hEq
      have hv1 : ‖symCs • p₁.1.2.1‖ ≤ 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p₁.1.2.2]
      have hv2 : ‖symCs • p₂.1.2.1‖ ≤ 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p₂.1.2.2]
      have h1 := torusLocalChart4D_injOn
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p₁.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, mem_sphere_zero_iff_norm.mp p₁.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p₁.1.1.1) (1 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, mem_sphere_zero_iff_norm.mp p₁.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv1]⟩
        ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p₂.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, mem_sphere_zero_iff_norm.mp p₂.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p₂.1.1.1) (1 : Fin 2); rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, mem_sphere_zero_iff_norm.mp p₂.2, mul_one] at h; linarith only [h, hR_le],
         by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv2]⟩ hEq
      have hpr := congrArg euc4ToEuc2Prod h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      have ho := smul_right_injective Euc2 hR0.ne' (Prod.mk.inj hpr).1
      have hu : p₁.1.1.1 = p₂.1.1.1 := by rw [← orthEps2D_leftInv hε p₁.1.1.1, ← orthEps2D_leftInv hε p₂.1.1.1, ho]
      have hv := smul_right_injective Euc2 symCs_pos.ne' (Prod.mk.inj hpr).2
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hv))
    · intro p
      have hv : ‖symCs • p.1.2.1‖ ≤ 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
      exact torusLocalChart4D_mem_torus (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p.1.1.1) (0 : Fin 2)
        rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, mem_sphere_zero_iff_norm.mp p.2, mul_one] at h
        linarith only [h, hR_le]) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv)
  let r_B : ℝ := R_tube / 8
  have hrB_pos : 0 < r_B := by dsimp [r_B]; positivity
  have hB_seam_eq : ∀ p : attachingRegion,
      F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
        torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε (r_B • p.1.1.1), symCs • p.1.2.1)) := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrb_lt64 : ‖r_B • p.1.1.1‖ < 1 / 64 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrB_pos, hp1, mul_one]; dsimp [r_B]; linarith only [hR_le]
    have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
      have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
      nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
    have hle12 : ‖(euc4ToEuc2Prod (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1))).1‖ ≤ 1 / 2 := by
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
        _ ≤ 1 / 2 := by linarith only [hcn, hrb_lt64]
    have hthin_eq : thinNormalMap4D symCs (1 / 2) (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) =
        euc2ProdToEuc4 (pantsBBaseCenter + r_B • p.1.1.1, symCs • p.1.2.1) := by
      rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) hle12]
      unfold scaleV4D affDisc4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hneg_ge : 1 / 6 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
      have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) (0 : Fin 2)
      have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
      have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0 = 1 / 8 + (r_B • p.1.1.1) 0 - 1 / 3 := by
        simp [pantsBBaseCenter, pantsHoleNeg]
      rw [hv0] at h0; linarith only [(abs_le.mp h0).1, (abs_lt.mp hr0_le).2]
    have hpos_ge : 3 / 10 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
      have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) (0 : Fin 2)
      have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
      have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0 = 1 / 8 + (r_B • p.1.1.1) 0 + 1 / 5 := by
        simp [pantsBBaseCenter, pantsHolePos32]
      rw [hv0] at h0; linarith only [(abs_le.mp h0).2, (abs_lt.mp hr0_le).1]
    have hv_le : ‖symCs • p.1.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
    dsimp only [F_thin]; rw [hthin_eq, hFbase_pants _
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simpa [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle12)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hneg_ge)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hpos_ge)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le),
      euc4ToEuc2Prod_euc2ProdToEuc4, torusLocalChart4D_topChartPsi hε hrb_lt64]; rfl
  obtain ⟨b_B, hb_B⟩ : ∃ b_B : FramedDiskBoundary M K,
      ∀ p : attachingRegion, b_B.map p = S.torusMap j (F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1))) := by
    have hpsi_le : ∀ p : attachingRegion, ‖topChartPsi ε (r_B • p.1.1.1)‖ ≤ 17 * r_B := fun p => by
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hnr : ‖r_B • p.1.1.1‖ = r_B := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrB_pos, hp1, mul_one]
      have h3 : ‖r_B • p.1.1.1‖ ≤ 3 * r_top_max := by rw [hnr]; dsimp [r_B]; linarith only [hR_top, hrtop_max_pos]
      have h := (hpsi_b (r_B • p.1.1.1) h3).2.1; rw [hnr] at h; exact h
    apply mkTorusBdy (fun p => F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)))
    · have hEq : (fun p : attachingRegion => F_thin (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1))) =
          fun p => torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε (r_B • p.1.1.1), symCs • p.1.2.1)) :=
        funext hB_seam_eq
      rw [hEq]
      refine contDiff_torusLocalChart4D.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((contDiffOn_topChartPsi hε).continuousOn.comp_continuous (hatt_u_cont.const_smul r_B) fun p => by
          rw [mem_ball_zero_iff]; change ‖r_B • p.1.1.1‖ < 1 / 64
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrB_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]
          dsimp [r_B]; linarith only [hR_le]).prodMk (hatt_v_cont.const_smul symCs)))
    · intro p₁ p₂ hEq
      have haff_in : ∀ p : attachingRegion, thinNormalMap4D symCs (1 / 2) (affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1)) ∈
          handleToEuc4 '' P_pants := fun p => by
        have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hrb_lt64 : ‖r_B • p.1.1.1‖ < 1 / 64 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrB_pos, hp1, mul_one]; dsimp [r_B]; linarith only [hR_le]
        have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
          have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
          nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
        have hu1 : ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ 1 := by
          calc ‖pantsBBaseCenter + r_B • p.1.1.1‖ ≤ ‖pantsBBaseCenter‖ + ‖r_B • p.1.1.1‖ := norm_add_le _ _
            _ ≤ 1 := by linarith only [hcn, hrb_lt64]
        let q : StandardHandle := (⟨pantsBBaseCenter + r_B • p.1.1.1, mem_closedBall_zero_iff.mpr hu1⟩, p.1.2)
        have hqP : q ∈ P_pants := by
          constructor
          · have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) (0 : Fin 2)
            have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
            have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg) 0 = 1 / 8 + (r_B • p.1.1.1) 0 - 1 / 3 := by
              simp [pantsBBaseCenter, pantsHoleNeg]
            rw [hv0] at h0
            change 1 / 6 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHoleNeg‖; linarith only [(abs_le.mp h0).1, (abs_lt.mp hr0_le).2]
          · have h0 : |(pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0| ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) (0 : Fin 2)
            have hr0_le : |(r_B • p.1.1.1) 0| < 1 / 64 := lt_of_le_of_lt
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_B • p.1.1.1) (0 : Fin 2)) hrb_lt64
            have hv0 : (pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32) 0 = 1 / 8 + (r_B • p.1.1.1) 0 + 1 / 5 := by
              simp [pantsBBaseCenter, pantsHolePos32]
            rw [hv0] at h0
            change 3 / 10 ≤ ‖pantsBBaseCenter + r_B • p.1.1.1 - pantsHolePos32‖; linarith only [(abs_le.mp h0).2, (abs_lt.mp hr0_le).1]
        have hq_aff : handleToEuc4 q = affDisc4D pantsBBaseCenter r_B (handleToEuc4 p.1) := by
          simp [q, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [← hq_aff]; exact hthin_in_Ppants q hqP
      have h1 := hFbase_inj (haff_in p₁) (haff_in p₂) hEq
      have h2 := congrArg (thinNormalInv4D symCs (1 / 2)) h1
      rw [thinNormalMap4D_leftInv symCs_pos (symCs_le.trans (by norm_num)),
        thinNormalMap4D_leftInv symCs_pos (symCs_le.trans (by norm_num))] at h2
      have hpr := congrArg euc4ToEuc2Prod h2
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      have hu := smul_right_injective Euc2 hrB_pos.ne' (add_left_cancel (Prod.mk.inj hpr).1)
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext (Prod.mk.inj hpr).2))
    · intro p
      rw [hB_seam_eq p]
      have hv : ‖symCs • p.1.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.1.2.2]
      exact torusLocalChart4D_mem_torus (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h := PiLp.norm_apply_le (topChartPsi ε (r_B • p.1.1.1)) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h; dsimp [r_B] at hpsi_le; linarith only [h, hpsi_le p, hR_le])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv)
  -- Run the 5-step B-side cap assembly!
  obtain ⟨D_arch, hDarch_rng_inv, hDarch_rng_M, hDarch_open⟩ :=
    archCapCore4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj hR0 hR_le
      b_arch hb_arch V_amb hVamb_open (fun y hy => (hbasisB_in_Vint hy).1) hVamb_K
  obtain ⟨D_ellip, hDel_rng_inv, hDel_rng_M, hDel_open⟩ :=
    archCapEllip4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj hR0 hR_le
      b_arch b_ellip hb_arch hb_ellip V_amb hVamb_open hVamb_tor hVamb_K
      D_arch hDarch_rng_inv hDarch_rng_M hDarch_open
  obtain ⟨hgbot1, hgbot2, hgbot_cd, hgbot_bij, hgbot_inj, hgbot_mv⟩ := hrbot_spec R_tube hR0 hR_bot
  obtain ⟨D_bot, hDbot_rng_inv, hDbot_rng_M, hDbot_open⟩ :=
    archCapBotCollar4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj hR0 hR_le
      hgbot1 hgbot2 hgbot_cd hgbot_bij hgbot_inj hgbot_mv
      b_ellip b_bot hb_ellip hb_bot V_amb hVamb_open hVamb_tor hVamb_K
      D_ellip hDel_rng_inv hDel_rng_M hDel_open
  obtain ⟨D_tube, hDtube_rng_inv, hDtube_rng_M, hDtube_open⟩ :=
    archCapVertTube4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj hε hR0 hR_le
      b_bot b_tube hb_bot hb_tube V_amb hVamb_open hVamb_tor hVamb_K
      D_bot hDbot_rng_inv hDbot_rng_M hDbot_open
  obtain ⟨g_ext, hgext1, hgext2, hgext_cd, hgext_bij, hgext_inj, hgext_norms⟩ :=
    hrtop_spec (R_tube / 16) (by positivity) hR_top
  have hKbase3_no_neg : ∀ w ∈ F_thin '' (handleToEuc4 ''
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
        R_tube / 8 ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖}),
      w ∈ torusThickOpenDom → (torusThickInvV w) 0 < -(1 / 6 : ℝ) → ¬((torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ hv0 hθ0
    have hnp := hFthin_theta_nonpos p ⟨hp.1, hp.2.1⟩ (by linarith only [hθ0])
    have hv0_abs : |(torusThickInvV (F_thin (handleToEuc4 p))) 0| ≤ symCs :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusThickInvV (F_thin (handleToEuc4 p))) (0 : Fin 2) :
        |(torusThickInvV (F_thin (handleToEuc4 p))) 0| ≤ ‖torusThickInvV (F_thin (handleToEuc4 p))‖).trans hnp.2.2
    linarith only [(abs_le.mp hv0_abs).1, hv0, symCs_le]
  obtain ⟨D2, hD2_rng_inv, hD2_rng_M, hD2_open⟩ :=
    torusRoofCapB4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_B hCB_disj hε
      F_base (hFbase_cd.continuousOn.mono hPpants_sub) hFbase_pants
      hrtop_max_pos hrtop_max_le (fun w hw => ⟨(hpsi_b w hw).1, (hpsi_b w hw).2.1⟩)
      hR0 hR_le hR_top hR_sep hδ_far hKbase3_no_neg
      hgext1 hgext2 hgext_cd hgext_bij hgext_inj hgext_norms
      b_tube b_B hb_tube hb_B V_amb hVamb_open hVamb_tor hVamb_K
      D_tube hDtube_rng_inv hDtube_rng_M hDtube_open
  -- Step 8: Single `m = 3` call to `glueCapsIntoPuncturedBase4D` on `F_M = S.torusMap j ∘ F_thin`!
  let c : Fin 3 → Euc2 := ![pantsHoleNeg, pantsHolePos32, pantsBBaseCenter]
  let r : Fin 3 → ℝ := ![1 / 6, 3 / 10, r_B]
  let P_pants3 : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 3, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hP3_iff : ∀ p : StandardHandle, p ∈ P_pants3 ↔
      (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
      (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖ ∧
      r_B ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖ := fun p => by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ k; fin_cases k <;> assumption
  have hcr_pos : ∀ k : Fin 3, 0 < r k := fun k => by
    fin_cases k
    · dsimp [r]; norm_num
    · dsimp [r]; norm_num
    · dsimp [r]; exact hrB_pos
  have hcr_in : ∀ k : Fin 3, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · change ‖pantsHoleNeg‖ + 1 / 6 < 1
      have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
      nlinarith only [hsq, norm_nonneg pantsHoleNeg]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith only [hsq, norm_nonneg pantsHolePos32]
    · change ‖pantsBBaseCenter‖ + r_B < 1
      have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
      dsimp [r_B]; nlinarith only [hsq, norm_nonneg pantsBBaseCenter, hR_le]
  have hcr_disj : Pairwise fun k₁ k₂ : Fin 3 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := by
    have h01 : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith only [hsq, norm_nonneg (pantsHoleNeg - pantsHolePos32)]
    have h02 : ‖pantsHoleNeg - pantsBBaseCenter‖ = 5 / 24 := by
      have hsq : ‖pantsHoleNeg - pantsBBaseCenter‖ ^ 2 = (5 / 24 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsBBaseCenter]; norm_num
      nlinarith only [hsq, norm_nonneg (pantsHoleNeg - pantsBBaseCenter)]
    have h12 : ‖pantsHolePos32 - pantsBBaseCenter‖ = 13 / 40 := by
      have hsq : ‖pantsHolePos32 - pantsBBaseCenter‖ ^ 2 = (13 / 40 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHolePos32, pantsBBaseCenter]; norm_num
      nlinarith only [hsq, norm_nonneg (pantsHolePos32 - pantsBBaseCenter)]
    intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · change (1 / 6 : ℝ) + 3 / 10 < ‖pantsHoleNeg - pantsHolePos32‖; linarith only [h01]
    · change (1 / 6 : ℝ) + r_B < ‖pantsHoleNeg - pantsBBaseCenter‖; dsimp [r_B]; linarith only [h02, hR_le]
    · change (3 / 10 : ℝ) + 1 / 6 < ‖pantsHolePos32 - pantsHoleNeg‖; rw [norm_sub_rev]; linarith only [h01]
    · exact absurd rfl hne
    · change (3 / 10 : ℝ) + r_B < ‖pantsHolePos32 - pantsBBaseCenter‖; dsimp [r_B]; linarith only [h12, hR_le]
    · change r_B + 1 / 6 < ‖pantsBBaseCenter - pantsHoleNeg‖; rw [norm_sub_rev]; dsimp [r_B]; linarith only [h02, hR_le]
    · change r_B + 3 / 10 < ‖pantsBBaseCenter - pantsHolePos32‖; rw [norm_sub_rev]; dsimp [r_B]; linarith only [h12, hR_le]
    · exact absurd rfl hne
  let F_M : Euc4 → M := S.torusMap j ∘ F_thin
  let U_M : Set Euc4 := (thinNormalMap4D symCs (1 / 2) ⁻¹' (U_base ∩ F_base ⁻¹' (S.torusOpenDom j)))
  have hUM_open : IsOpen U_M :=
    (hFbase_cd.continuousOn.isOpen_inter_preimage hUbase_open (S.isOpen_torusOpenDom j)).preimage
      (contDiff_thinNormalMap4D (by norm_num) (by norm_num)).continuous
  have hFM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_M U_M := by
    have h1 : ContDiffOn ℝ ∞ F_thin U_M :=
      hFbase_cd.comp (contDiff_thinNormalMap4D (by norm_num) (by norm_num)).contDiffOn fun _ hz => hz.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun _ hz => hz.2
  have hFM_bij : ∀ z ∈ U_M, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_M z) ∘ F_M) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (thinNormalMap4D symCs (1 / 2)) z :=
      ((contDiff_thinNormalMap4D (by norm_num) (by norm_num)).differentiable (by simp)) z
    have hd2 : DifferentiableAt ℝ F_base (thinNormalMap4D symCs (1 / 2) z) :=
      (hFbase_cd.contDiffAt (hUbase_open.mem_nhds hz.1)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (chartAt Euc4 (F_M z) ∘ S.torusMap j) (F_thin z) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_M z)) (F_M z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (F_thin z) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (F_M z) ∘ S.torusMap j) ∘ F_base) ∘ thinNormalMap4D symCs (1 / 2)) z)
    rw [fderiv_comp z (hd3.comp (thinNormalMap4D symCs (1 / 2) z) hd2) hd1,
      fderiv_comp (thinNormalMap4D symCs (1 / 2) z) hd3 hd2]
    exact ((S.bij_fderiv_torusMap j (F_thin z) hz.2).comp (hFbase_bij _ hz.1)).comp
      (thinNormalMap4D_bijective_fderiv symCs_pos (symCs_le.trans (by norm_num)) (by norm_num) (by norm_num) z)
  have hFM_dom : handleToEuc4 '' P_pants3 ⊆ U_M := by
    rintro _ ⟨p, hp, rfl⟩
    have hzP := hthin_in_Ppants p ⟨(hP3_iff p).mp hp |>.1, (hP3_iff p).mp hp |>.2.1⟩
    exact ⟨hPpants_sub hzP, hW_sub_dom (hFbase_phi78 _ hzP).1⟩
  have hFM_inj : Set.InjOn F_M (handleToEuc4 '' P_pants3) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hz1 := hthin_in_Ppants p₁ ⟨((hP3_iff p₁).mp hp₁).1, ((hP3_iff p₁).mp hp₁).2.1⟩
    have hz2 := hthin_in_Ppants p₂ ⟨((hP3_iff p₂).mp hp₂).1, ((hP3_iff p₂).mp hp₂).2.1⟩
    have h1 := hFbase_inj hz1 hz2 (htor_injW (hFbase_phi78 _ hz1).1 (hFbase_phi78 _ hz2).1 hEq)
    have h2 := congrArg (thinNormalInv4D symCs (1 / 2)) h1
    rwa [thinNormalMap4D_leftInv symCs_pos (symCs_le.trans (by norm_num)),
      thinNormalMap4D_leftInv symCs_pos (symCs_le.trans (by norm_num))] at h2
  have hFM_K : Disjoint (F_M '' (handleToEuc4 '' P_pants3)) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hyK
    have hzP := hthin_in_Ppants p ⟨((hP3_iff p).mp hp).1, ((hP3_iff p).mp hp).2.1⟩
    rcases hFbase_img _ hzP with hT | hV
    · exact Set.disjoint_left.mp S.toThickened.disjoint_K (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)) hyK
    · exact Set.disjoint_left.mp hVamb_K hV.1.1.1 hyK
  have hFM_b : ∀ p : attachingRegion, F_M (handleToEuc4 p.1) = b_seam.map p := fun p => by
    have h1 : (1 + (1 / 2 : ℝ)) / 2 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num
    change S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2) (handleToEuc4 p.1))) = _
    rw [thinNormalMap4D_eq_id_of_ge (by norm_num) h1]
    exact (hFbase_outer p).trans (hb_seam p).symm
  -- Crucial: EVERY point of `F_thin '' (handleToEuc4 '' P_pants3)` satisfies `SymTorusInvariant R_tube`!
  have hFthin_P3_inv : ∀ p ∈ P_pants3, SymTorusInvariant R_tube (F_thin (handleToEuc4 p)) := fun p hp => by
    have hp' := (hP3_iff p).mp hp
    have hzP := hthin_in_Ppants p ⟨hp'.1, hp'.2.1⟩
    have h78 := hFbase_phi78 _ hzP
    have h78_phi : 7 / 8 ≤ (torusThickInvPhi (F_thin (handleToEuc4 p))) 0 := h78.2.2
    refine ⟨h78.2.1, ?_, ?_, ?_, fun h => by linarith only [h.2.1, h78_phi], ?_⟩
    · rintro ⟨_, hθ | hφ⟩
      · have hnp := hFthin_theta_nonpos p ⟨hp'.1, hp'.2.1⟩ (by linarith only [hθ])
        have hv1 : |(torusThickInvV (F_thin (handleToEuc4 p))) 1| ≤ symCs :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusThickInvV (F_thin (handleToEuc4 p))) (1 : Fin 2) :
            |(torusThickInvV (F_thin (handleToEuc4 p))) 1| ≤ ‖torusThickInvV (F_thin (handleToEuc4 p))‖).trans hnp.2.2
        linarith only [hv1, symCs_le]
      · linarith only [hφ, h78_phi]
    · rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
      by_cases hfar : 3 * r_top_max ≤ ‖(p.1 : Euc2) - pantsBBaseCenter‖
      · exact hδ_far q (by linarith only [hq1, hR_sep, hR0]) hq2 p hp'.1 hp'.2.1 hfar hEq
      · push Not at hfar
        let y_p : Euc2 := (p.1 : Euc2) - pantsBBaseCenter
        have hyp_lt64 : ‖y_p‖ < 1 / 64 := by linarith only [hfar, hrtop_max_le]
        have hp1_le12 : ‖(p.1 : Euc2)‖ ≤ 1 / 2 := by
          have htri : ‖(p.1 : Euc2)‖ ≤ ‖y_p‖ + ‖pantsBBaseCenter‖ := by
            simpa [y_p] using norm_add_le ((p.1 : Euc2) - pantsBBaseCenter) pantsBBaseCenter
          have hcn : ‖pantsBBaseCenter‖ = 1 / 8 := by
            have hsq : ‖pantsBBaseCenter‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsBBaseCenter]
            nlinarith only [hsq, norm_nonneg pantsBBaseCenter]
          linarith only [htri, hyp_lt64, hcn]
        have hthin_eq : thinNormalMap4D symCs (1 / 2) (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, symCs • p.2.1) := by
          rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) (by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp1_le12)]
          unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hvp_le : ‖symCs • p.2.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, mem_closedBall_zero_iff.mp p.2.2]
        have hFp_eq : F_thin (handleToEuc4 p) = torusLocalChart4D (euc2ProdToEuc4 (topChartPsi ε y_p, symCs • p.2.1)) := by
          dsimp only [F_thin]; rw [hthin_eq, hFbase_pants _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp1_le12)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp'.1) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp'.2.1)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvp_le), euc4ToEuc2Prod_euc2ProdToEuc4,
            torusLocalChart4D_topChartPsi hε hyp_lt64]
          unfold topPantsZ; rw [show pantsBBaseCenter + y_p = p.1.1 by dsimp [y_p]; abel]
        rw [hFp_eq] at hEq
        have hpsi_hi : ‖topChartPsi ε y_p‖ ≤ 17 * (3 * r_top_max) := by
          have := (hpsi_b y_p hfar.le).2.1; linarith only [this, hfar]
        have hq_eq : q = euc2ProdToEuc4 (topChartPsi ε y_p, symCs • p.2.1) := torusLocalChart4D_injOn
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by linarith only [hq2]⟩
          ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (topChartPsi ε y_p) (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hpsi_hi, hrtop_max_le],
           by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have h := PiLp.norm_apply_le (topChartPsi ε y_p) (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hpsi_hi, hrtop_max_le],
           by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hvp_le]⟩ hEq
        have hfst : (euc4ToEuc2Prod q).1 = topChartPsi ε y_p := by
          have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hq_eq; simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using h
        rw [hfst] at hq1
        have h15 := (hpsi_b y_p hfar.le).1
        have hy_ge : r_B ≤ ‖y_p‖ := hp'.2.2
        dsimp [r_B] at hy_ge; linarith only [hq1, h15, hy_ge, hR0]
    · rintro ⟨_, _, hθ0⟩
      have hnp := hFthin_theta_nonpos p ⟨hp'.1, hp'.2.1⟩ hθ0
      have hv0 : |(torusThickInvV (F_thin (handleToEuc4 p))) 0| ≤ symCs :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusThickInvV (F_thin (handleToEuc4 p))) (0 : Fin 2) :
          |(torusThickInvV (F_thin (handleToEuc4 p))) 0| ≤ ‖torusThickInvV (F_thin (handleToEuc4 p))‖).trans hnp.2.2
      linarith only [(abs_le.mp hv0).1, symCs_le]
    · rintro ⟨_, hθ0, hv0⟩
      have hnp := hFthin_theta_nonpos p ⟨hp'.1, hp'.2.1⟩ (by linarith only [hθ0])
      have hv0_abs : |(torusThickInvV (F_thin (handleToEuc4 p))) 0| ≤ symCs :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusThickInvV (F_thin (handleToEuc4 p))) (0 : Fin 2) :
          |(torusThickInvV (F_thin (handleToEuc4 p))) 0| ≤ ‖torusThickInvV (F_thin (handleToEuc4 p))‖).trans hnp.2.2
      linarith only [(abs_le.mp hv0_abs).2, hv0, symCs_le]
  let b_k : Fin 3 → FramedDiskBoundary M K := fun k => match k with
    | ⟨0, _⟩ => (((b_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε))
    | ⟨1, _⟩ => (((b_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε))
    | ⟨2, _⟩ => b_B
  let D_k : ∀ k : Fin 3, SmoothCap4D (b_k k) := fun k => match k with
    | ⟨0, _⟩ => D0
    | ⟨1, _⟩ => D1
    | ⟨2, _⟩ => D2
  have hb_k_eq : ∀ (k : Fin 3) (p : attachingRegion),
      (b_k k).map p = F_M (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    fin_cases k
    · change b_neg_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusNeg.attachingCoord ((DiscAuto2D.conjEps hε).attachingCoord p))) =
        S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2) (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1))))
      have hle : ‖(euc4ToEuc2Prod (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1))).1‖ ≤ 1 / 2 := by
        simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
        have hn : ‖pantsHoleNeg‖ = 1 / 3 := by nlinarith only [hsq, norm_nonneg pantsHoleNeg]
        calc ‖pantsHoleNeg + (1 / 6 : ℝ) • p.1.1.1‖ ≤ ‖pantsHoleNeg‖ + ‖(1 / 6 : ℝ) • p.1.1.1‖ := norm_add_le _ _
          _ = 1 / 2 := by rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]; norm_num
      rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) hle]
      have hsc_aff : scaleV4D symCs (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)) =
          affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 (p.1.1, ⟨symCs • p.1.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hp2])⟩)) := by
        simp [scaleV4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsc_aff, hFbase_neg ⟨(p.1.1, ⟨symCs • p.1.2.1, _⟩), p.2⟩, hb_neg_raw]; rfl
    · change b_pos_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusPos.attachingCoord ((DiscAuto2D.conjEps hε).attachingCoord p))) =
        S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2) (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1))))
      have hle : ‖(euc4ToEuc2Prod (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1))).1‖ ≤ 1 / 2 := by
        simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
        have hn : ‖pantsHolePos32‖ = 1 / 5 := by nlinarith only [hsq, norm_nonneg pantsHolePos32]
        calc ‖pantsHolePos32 + (3 / 10 : ℝ) • p.1.1.1‖ ≤ ‖pantsHolePos32‖ + ‖(3 / 10 : ℝ) • p.1.1.1‖ := norm_add_le _ _
          _ = 1 / 2 := by rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]; norm_num
      rw [thinNormalMap4D_eq_scaleV4D_of_le (by norm_num) hle]
      have hsc_aff : scaleV4D symCs (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)) =
          affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 (p.1.1, ⟨symCs • p.1.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hp2])⟩)) := by
        simp [scaleV4D, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsc_aff, hFbase_pos ⟨(p.1.1, ⟨symCs • p.1.2.1, _⟩), p.2⟩, hb_pos_raw]; rfl
    · exact hb_B p
  have hD_open_disj : ∀ k : Fin 3,
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_M '' (handleToEuc4 '' P_pants3)) := fun k => by
    rw [Set.disjoint_left]; rintro y hyD ⟨_, ⟨p, hp, rfl⟩, hyEq⟩
    have hp' := (hP3_iff p).mp hp
    have hzP := hthin_in_Ppants p ⟨hp'.1, hp'.2.1⟩
    fin_cases k
    · change y ∈ D0.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hyD
      dsimp only [D0] at hyD
      rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq] at hyD
      rcases hDn_open hyD with ⟨w, hw, hwEq⟩ | hCA
      · have hwEq' := htor_injW hw.1 (hFbase_phi78 _ hzP).1 (hwEq.trans hyEq.symm)
        have hlt := hw.2.2.1; rw [hwEq'] at hlt; linarith only [hlt, (hFbase_phi78 _ hzP).2.2]
      · rcases hFbase_img _ hzP with hT | hVp
        · exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt hCA) (by rw [← hyEq, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩))
        · rcases hCA with ⟨q, _, hqEq⟩; exact hVp.1.1.2 ⟨q, hqEq.trans hyEq.symm⟩
    · change y ∈ D1.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hyD
      dsimp only [D1] at hyD
      rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq] at hyD
      rcases hDp_open hyD with ⟨w, hw, hwEq⟩ | hCA
      · have hwEq' := htor_injW hw.1 (hFbase_phi78 _ hzP).1 (hwEq.trans hyEq.symm)
        have hlt := hw.2.2.1; rw [hwEq'] at hlt; linarith only [hlt, (hFbase_phi78 _ hzP).2.2]
      · rcases hFbase_img _ hzP with hT | hVp
        · exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt hCA) (by rw [← hyEq, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩))
        · rcases hCA with ⟨q, _, hqEq⟩; exact hVp.1.1.2 ⟨q, hqEq.trans hyEq.symm⟩
    · change y ∈ D2.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hyD
      rcases hD2_open hyD with ⟨w, hw, hwEq⟩ | hCB
      · have hwEq' := htor_injW hw.1 (hFbase_phi78 _ hzP).1 (hwEq.trans hyEq.symm)
        exact hw.2.2.2 (hwEq' ▸ ⟨handleToEuc4 p, ⟨p, hp', rfl⟩, rfl⟩)
      · rcases hFbase_img _ hzP with hT | hVp
        · exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by rw [← hyEq, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩))
        · rcases hCB with ⟨q, _, hqEq⟩; exact hVp.1.2 ⟨q, hqEq.trans hyEq.symm⟩
  -- Open seam zone `V_seam` preserving `SymTorusInvariant R_tube`, `0 < φ₀`, AND disjoint from `K_base_M`!
  let W_seam : Set Euc4 := W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w} ∩
    (fun w => (torusThickInvPhi w) 0) ⁻¹' Set.Ioi (0 : ℝ)
  have hWseam_open : IsOpen W_seam := by
    have hcont : ContinuousOn (fun w => (torusThickInvPhi w) 0) (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w}) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn)).mono
          (fun _ hw => hw.2.1)
    exact hcont.isOpen_inter_preimage (hWtor_open.inter (isOpen_symTorusInvariant R_tube)) isOpen_Ioi
  let V_seam : Set M := V_int ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVint_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open
      (inter_subset_left.trans (inter_subset_left.trans hW_sub_dom)))
  have hVseam_k : ∀ k : Fin 3, Set.range (b_k k).map ⊆ V_seam := fun k => by
    rintro _ ⟨p, rfl⟩
    rw [hb_k_eq k p]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hu_le : ‖c k + r k • p.1.1.1‖ ≤ 1 := by
      calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
        _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcr_pos k), hp1, mul_one]
        _ ≤ 1 := (hcr_in k).le
    have hu_lt : ‖c k + r k • p.1.1.1‖ < 1 := by
      calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
        _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcr_pos k), hp1, mul_one]
        _ < 1 := hcr_in k
    let q : StandardHandle := (⟨c k + r k • p.1.1.1, mem_closedBall_zero_iff.mpr hu_le⟩, p.1.2)
    have hqP3 : q ∈ P_pants3 := fun l => by
      by_cases hlk : l = k
      · subst hlk; dsimp [q]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hcr_pos l), hp1, mul_one]
      · have htri : ‖c l - c k‖ ≤ ‖c k + r k • p.1.1.1 - c l‖ + ‖r k • p.1.1.1‖ := by
          rw [show c l - c k = r k • p.1.1.1 - (c k + r k • p.1.1.1 - c l) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcr_pos k), hp1, mul_one] at htri
        dsimp [q]; linarith only [htri, hcr_disj hlk]
    have hq_aff : handleToEuc4 q = affDisc4D (c k) (r k) (handleToEuc4 p.1) := by
      simp [q, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hzP := hthin_in_Ppants q ⟨((hP3_iff q).mp hqP3).1, ((hP3_iff q).mp hqP3).2.1⟩
    rcases hzP with ⟨q', hq'P, hq'Eq⟩
    have hq'u_lt : ‖(q'.1 : Euc2)‖ < 1 := by
      have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hq'Eq
      simp only [handleToEuc4, thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      rw [h]; exact hu_lt
    have hnb : F_M (handleToEuc4 q) ∉ K_base_M := by
      change S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2) (handleToEuc4 q))) ∉ K_base_M
      rw [← hq'Eq]; exact hFbase_not_base q' hq'P hq'u_lt
    have hWmem := hFbase_phi78 _ (hthin_in_Ppants q ⟨((hP3_iff q).mp hqP3).1, ((hP3_iff q).mp hqP3).2.1⟩)
    rw [← hq_aff]
    exact ⟨⟨hW_img_Vamb ⟨_, hWmem.1, rfl⟩, hnb⟩,
      ⟨_, ⟨⟨hWmem.1, hFthin_P3_inv q hqP3⟩, by change 0 < (torusThickInvPhi (F_thin (handleToEuc4 q))) 0; linarith only [hWmem.2.2]⟩, rfl⟩⟩
  have hVseam_b : Disjoint V_seam (Set.range b_seam.map) := by
    rw [Set.disjoint_left]; rintro _ hV ⟨p, rfl⟩
    apply hV.1.2; rw [hb_seam p]
    have hps_base : punctureSeamMap S.toThickened.genus S.genus_pos j p ∈
        puncturedDiscBase S.toThickened.genus S.genus_pos := by
      intro k
      have hdist : ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 -
          punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus := by
        simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (punctureRadius_pos S.genus_pos), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      by_cases hkj : k = j
      · subst hkj; exact le_of_eq hdist.symm
      · have hg' : (0 : ℝ) < (S.toThickened.genus : ℝ) := Nat.cast_pos.mpr (by have := S.genus_pos; omega)
        have hne_val : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
        have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
          · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]
        have hcoord : |(punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j) 0| ≤
            ‖punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
        have hsub0 : (punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j) 0 =
            ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (S.toThickened.genus : ℝ)) := by
          simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
        rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (S.toThickened.genus : ℝ) by positivity)] at hcoord
        have h1 : 1 / (4 * (S.toThickened.genus : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (S.toThickened.genus : ℝ)) :=
          div_le_div_of_nonneg_right hdiff_ge (by positivity)
        have h2 : 2 * punctureRadius S.toThickened.genus < 1 / (4 * (S.toThickened.genus : ℝ)) := by
          unfold punctureRadius
          rw [show (2 : ℝ) * (1 / (16 * (S.toThickened.genus : ℝ))) = 1 / (8 * (S.toThickened.genus : ℝ)) by
            field_simp [hg'.ne']; ring]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hg']
        have htri : ‖punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j‖ ≤
            ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus k‖ +
            ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus j‖ := by
          rw [show punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j =
              ((punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus j) -
              ((punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus k) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        linarith only [htri, hdist, hcoord, h1, h2]
    have haff : affDisc4D (punctureCenter S.toThickened.genus j) (punctureRadius S.toThickened.genus) (handleToEuc4 p.1) =
        handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p) := by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [haff]; exact ⟨_, ⟨_, hps_base, rfl⟩, rfl⟩
  obtain ⟨D, _, _, _, _, hD_rng⟩ := glueCapsIntoPuncturedBase4D c r hcr_pos hcr_in hcr_disj
    F_M U_M hUM_open hFM_cd hFM_bij hFM_dom hFM_inj hFM_K hFM_b b_k hb_k_eq D_k hD_open_disj
    V_seam hVseam_open hVseam_k (hVint_K.mono_left inter_subset_left) hVseam_b
  -- Check `D_k` range inclusions and disjointness from `K_base_M`!
  have hDk_disj_base : ∀ k : Fin 3, Disjoint (Set.range (D_k k).disc.framing) K_base_M := fun k => by
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyB
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · have hm : (D_k k).disc.framing p ∈ (D_k k).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
        ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
      fin_cases k
      · change D0.disc.framing p ∈ D0.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hm
        dsimp only [D0] at hm
        rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq] at hm
        rcases hDn_open hm with ⟨w, hw, hwEq⟩ | hCA
        · exact hW_not_base_of_phi hw.1 hw.2.2.1 (hwEq.symm ▸ hyB)
        · exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt hCA) (by rw [S.thickening_eq]; exact Or.inl hyB)
      · change D1.disc.framing p ∈ D1.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hm
        dsimp only [D1] at hm
        rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq] at hm
        rcases hDp_open hm with ⟨w, hw, hwEq⟩ | hCA
        · exact hW_not_base_of_phi hw.1 hw.2.2.1 (hwEq.symm ▸ hyB)
        · exact Set.disjoint_left.mp hCA_disj (C_A.symBandOpen_subset_openInt hCA) (by rw [S.thickening_eq]; exact Or.inl hyB)
      · change D2.disc.framing p ∈ D2.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hm
        rcases hD2_open hm with ⟨w, hw, hwEq⟩ | hCB
        · exact hW_not_base_of_theta hw.1 hw.2.2.1 (hwEq.symm ▸ hyB)
        · exact Set.disjoint_left.mp hCB_disj (C_B.symBandOpen_subset_openInt hCB) (by rw [S.thickening_eq]; exact Or.inl hyB)
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      have hmem := (D_k k).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      exact (hVseam_k k ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hmem.symm⟩).1.2 hyB
  refine ⟨D, W_tor, R_tube, hWtor_open, htor_sub_W, hW_sub_dom, htor_injW, hW_img_Vamb, hR0, hR_le, ?_, ?_, ?_⟩
  · -- `Set.range D.disc.framing ⊆ S.torusMap j '' (W_tor ∩ (SymTorusInvariant R_tube ∧ B-wall)) ∪ C_A ∪ C_B`
    refine hD_rng.trans ?_
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | ⟨_, ⟨w, ⟨⟨hW, hInv⟩, hφpos⟩, rfl⟩⟩)
    · have hzP := hthin_in_Ppants p ⟨((hP3_iff p).mp hp).1, ((hP3_iff p).mp hp).2.1⟩
      have h78 := hFbase_phi78 _ hzP
      exact Or.inl (Or.inl ⟨_, ⟨h78.1, hFthin_P3_inv p hp, fun _ hφ0 _ => by
        change (torusThickInvPhi (F_base (thinNormalMap4D symCs (1 / 2) (handleToEuc4 p)))) 0 ≤ _ at hφ0
        linarith only [h78.2.2, hφ0]⟩, rfl⟩)
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      rcases hk with ⟨p, rfl⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · have hopen : (D_k k).disc.framing p ∈ (D_k k).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
          ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
        fin_cases k
        · change D0.disc.framing p ∈ D0.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hopen
          dsimp only [D0] at hopen
          rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq] at hopen
          rcases hDn_open hopen with ⟨w, ⟨hW, hInv, _, hv0⟩, hwEq⟩ | hCA
          · refine Or.inl (Or.inl ⟨w, ⟨hW, hInv, fun hv1 hφ0 hφ1 => ?_⟩, hwEq⟩)
            have hlt6 := hInv.2.2.2.2.1 ⟨hv1, hφ0, hφ1⟩; linarith only [hv0, hlt6]
          · exact Or.inl (Or.inr (C_A.symBandOpen_subset_symBand hCA))
        · change D1.disc.framing p ∈ D1.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hopen
          dsimp only [D1] at hopen
          rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq] at hopen
          rcases hDp_open hopen with ⟨w, ⟨hW, hInv, _, hv0⟩, hwEq⟩ | hCA
          · refine Or.inl (Or.inl ⟨w, ⟨hW, hInv, fun hv1 hφ0 hφ1 => ?_⟩, hwEq⟩)
            have hlt6 := hInv.2.2.2.2.1 ⟨hv1, hφ0, hφ1⟩; linarith only [hv0, hlt6]
          · exact Or.inl (Or.inr (C_A.symBandOpen_subset_symBand hCA))
        · change D2.disc.framing p ∈ D2.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hopen
          rcases hD2_open hopen with ⟨w, ⟨hW, hInv, hθ0, _⟩, hwEq⟩ | hCB
          · exact Or.inl (Or.inl ⟨w, ⟨hW, hInv, fun _ _ _ => hθ0⟩, hwEq⟩)
          · exact Or.inr (C_B.symBandOpen_subset_symBand hCB)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hbd := (D_k k).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        rcases (hVseam_k k ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbd.symm⟩).2 with ⟨w, ⟨⟨hW, hInv⟩, hφpos⟩, hwEq⟩
        exact Or.inl (Or.inl ⟨w, ⟨hW, hInv, fun _ hφ0 _ => by have hpos : (0 : ℝ) < (torusThickInvPhi w) 0 := hφpos; linarith only [hpos, hφ0]⟩, hwEq⟩)
    · exact Or.inl (Or.inl ⟨w, ⟨hW, hInv, fun _ hφ0 _ => by have hpos : (0 : ℝ) < (torusThickInvPhi w) 0 := hφpos; linarith only [hpos, hφ0]⟩, rfl⟩)
  · -- `Set.range D.disc.framing ⊆ (S.torusMap j '' modelPuncturedTorus4D) ∪ C_A ∪ C_B ∪ V_amb`
    refine hD_rng.trans ?_
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | ⟨hVi, _⟩)
    · have hzP := hthin_in_Ppants p ⟨((hP3_iff p).mp hp).1, ((hP3_iff p).mp hp).2.1⟩
      rcases hFbase_img _ hzP with hT | hVp
      · exact Or.inl (Or.inl (Or.inl hT))
      · exact Or.inr hVp.1.1.1
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      fin_cases k
      · change y ∈ Set.range D0.disc.framing at hk; dsimp only [D0] at hk
        rw [SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq] at hk
        rcases hDn_rng_M hk with (hT | hCA) | hVi
        · exact Or.inl (Or.inl (Or.inl hT))
        · exact Or.inl (Or.inl (Or.inr hCA))
        · exact Or.inr hVi.1
      · change y ∈ Set.range D1.disc.framing at hk; dsimp only [D1] at hk
        rw [SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq] at hk
        rcases hDp_rng_M hk with (hT | hCA) | hVi
        · exact Or.inl (Or.inl (Or.inl hT))
        · exact Or.inl (Or.inl (Or.inr hCA))
        · exact Or.inr hVi.1
      · change y ∈ Set.range D2.disc.framing at hk
        rcases hD2_rng_M hk with (hT | hCB) | hV
        · exact Or.inl (Or.inl (Or.inl hT))
        · exact Or.inl (Or.inr hCB)
        · exact Or.inr hV
    · exact Or.inr hVi.1
  · -- `Disjoint D.openInt K_base_M`
    rw [Set.disjoint_left]; rintro y hyOpen hyB
    have hyRng : y ∈ Set.range D.disc.framing := by rcases hyOpen with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hD_rng hyRng with (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hDk) | ⟨hVi, _⟩
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · rcases hthin_in_Ppants p ⟨((hP3_iff p).mp hp).1, ((hP3_iff p).mp hp).2.1⟩ with ⟨q', hq'P, hq'Eq⟩
        have hq'u_lt : ‖(q'.1 : Euc2)‖ < 1 := by
          have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hq'Eq
          simp only [handleToEuc4, thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h
          rw [h]; exact hlt
        change S.torusMap j (F_base (thinNormalMap4D symCs (1 / 2) (handleToEuc4 p))) ∈ K_base_M at hyB
        rw [← hq'Eq] at hyB
        exact hFbase_not_base q' hq'P hq'u_lt hyB
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Set.disjoint_left.mp D.open_disj_bdy hyOpen ⟨q, (hFM_b q).symm⟩
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      exact Set.disjoint_left.mp (hDk_disj_base k) hk hyB
    · exact hVi.2 hyB

set_option maxHeartbeats 1200000 in
/-- **Smooth Symmetric Surface-Stage Contraction (`symmetricContractSurfaceStage`)**:
Given ANY smooth surface stage `S : SmoothModelSurfaceStage4D b`, dual smooth caps `C_A j` on
`basisA j` and `C_B j` on `basisB j` (with open interiors disjoint from `S.toThickened.thickening`),
and ANY open neighborhood `V_amb` of `⋃ j, S.torusMap j '' modelPuncturedTorus4D` disjoint from `K`,
produces a genuine `SmoothCap4D b` that:
1. Fixes an outer collar `{r_col ≤ ‖u‖ ≤ 1} × D²` identically (`C.disc.framing p = S.baseMap (handleToEuc4 p)`),
2. Carries per-handle tube radii `R_tube j ∈ (0, 1/1024]` such that **every** point `w ∈ modelPuncturedTorus4DInt`
   with `S.torusMap j w ∈ Set.range C.disc.framing` satisfies ALL 6 clauses of `SymTorusInvariant (R_tube j)`,
3. Lies inside `S.toThickened.thickening ∪ (⋃ j, range C_A j) ∪ (⋃ j, range C_B j) ∪ V_amb`, and
4. Has open interior inside `(S.toThickened.thickening \ range b.map) ∪ (⋃ j, (C_A j).openInt) ∪ (⋃ j, (C_B j).openInt) ∪ V_amb`! -/
theorem symmetricContractSurfaceStage
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ) (R_tube : Fin S.toThickened.genus → ℝ)
      (W_tor : Fin S.toThickened.genus → Set Euc4),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      (∀ j : Fin S.toThickened.genus, 0 < R_tube j ∧ R_tube j ≤ 1 / 1024) ∧
      (∀ j : Fin S.toThickened.genus,
        IsOpen (W_tor j) ∧ modelPuncturedTorus4D ⊆ W_tor j ∧ W_tor j ⊆ S.torusOpenDom j ∧
        Set.InjOn (S.torusMap j) (W_tor j) ∧ S.torusMap j '' W_tor j ⊆ V_amb) ∧
      Pairwise (fun j₁ j₂ : Fin S.toThickened.genus => Disjoint (S.torusMap j₁ '' W_tor j₁) (S.torusMap j₂ '' W_tor j₂)) ∧
      (∀ (j : Fin S.toThickened.genus) (w : Euc4), w ∈ W_tor j →
        S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) →
        (∀ k : Fin S.toThickened.genus, S.torusMap j w ∉ (C_A k).symBand) →
        (∀ k : Fin S.toThickened.genus, S.torusMap j w ∉ (C_B k).symBand) →
        S.torusMap j w ∈ Set.range C.disc.framing →
        SymTorusInvariant (R_tube j) w ∧
          (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))) ∧
      Set.range C.disc.framing ⊆
        S.toThickened.thickening ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).symBand) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).symBand) ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hb_closed : IsClosed (Set.range b.map) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    exact (isCompact_range b.isEmbedding.continuous).isClosed
  let V_nb : Set M := V_amb ∩ (Set.range b.map)ᶜ
  have hVnb_open : IsOpen V_nb := hVamb_open.inter hb_closed.isOpen_compl
  have hVnb_K : Disjoint V_nb K := hVamb_K.mono_left inter_subset_left
  have hVnb_b : Disjoint V_nb (Set.range b.map) := disjoint_compl_left.mono_left inter_subset_right
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))
  -- Isolate each handle's open neighborhood `V_j` PAIRWISE DISJOINTLY inside `V_nb`!
  have hKtor_cpt : ∀ j : Fin g, IsCompact (S.torusMap j '' modelPuncturedTorus4D) := fun j =>
    htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  have hδ_handle : ∀ j : Fin g, ∃ δ > 0,
      Metric.thickening δ (S.torusMap j '' modelPuncturedTorus4D) ⊆
        V_nb ∩ (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ := fun j => by
    have hcl : IsClosed (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun l => (hKtor_cpt l.1).isClosed
    refine (hKtor_cpt j).exists_thickening_subset_open (hVnb_open.inter hcl.isOpen_compl) fun y hy => ?_
    refine ⟨⟨hVamb_tor j hy, Set.disjoint_left.mp (torusMap_disjoint_bdy S j) hy⟩, ?_⟩
    intro hU; rcases mem_iUnion.mp hU with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hl hy
  choose δ_h hδh_pos hδh_sub using hδ_handle
  let sδ : Finset ℝ := Finset.univ.image δ_h
  have hsδ_ne : sδ.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let δ_all : ℝ := sδ.min' hsδ_ne
  have hδall_pos : 0 < δ_all := by
    dsimp only [δ_all]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδh_pos j
  have hδall_le : ∀ j : Fin g, δ_all ≤ δ_h j := fun j =>
    Finset.min'_le sδ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let V_j : Fin g → Set M := fun j =>
    Metric.thickening (δ_all / 2) (S.torusMap j '' modelPuncturedTorus4D)
  have hVj_open : ∀ j : Fin g, IsOpen (V_j j) := fun j => Metric.isOpen_thickening
  have hVj_sub_Vnb : ∀ j : Fin g, V_j j ⊆ V_nb := fun j =>
    (Metric.thickening_mono (by linarith only [hδall_pos, hδall_le j]) _).trans
      ((hδh_sub j).trans inter_subset_left)
  have hVj_pw : Pairwise (fun j₁ j₂ : Fin g => Disjoint (V_j j₁) (V_j j₂)) := fun j k hjk => by
    dsimp only; rw [Set.disjoint_left]; intro x hxj hxk
    rcases Metric.mem_thickening_iff.mp hxj with ⟨a, ha, hda⟩
    rcases Metric.mem_thickening_iff.mp hxk with ⟨b, hb, hdb⟩
    have hab : dist b a < δ_h j := by
      calc dist b a ≤ dist b x + dist x a := dist_triangle b x a
        _ = dist x b + dist x a := by rw [dist_comm b x]
        _ < δ_all / 2 + δ_all / 2 := add_lt_add hdb hda
        _ = δ_all := by ring
        _ ≤ δ_h j := hδall_le j
    exact (hδh_sub j (Metric.mem_thickening_iff.mpr ⟨a, ha, hab⟩)).2
      (mem_iUnion.mpr ⟨⟨k, Ne.symm hjk⟩, hb⟩)
  have hVj_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_j j := fun j =>
    Metric.self_subset_thickening (by positivity) _
  -- Build puncture seam boundaries `b_seam j` and symmetrically contract each handle!
  have hps_base : ∀ (j : Fin g) (p : attachingRegion),
      punctureSeamMap g hg j p ∈ puncturedDiscBase g hg := fun j p k => by
    have hdist : ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ = punctureRadius g := by
      simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    by_cases hkj : k = j
    · subst hkj; exact le_of_eq hdist.symm
    · have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hne_val : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
      have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
        · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]
      have hcoord : |(punctureCenter g k - punctureCenter g j) 0| ≤ ‖punctureCenter g k - punctureCenter g j‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
      have hsub0 : (punctureCenter g k - punctureCenter g j) 0 = ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
        simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
      rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
      have h1 : 1 / (4 * (g : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (g : ℝ)) :=
        div_le_div_of_nonneg_right hdiff_ge (by positivity)
      have h2 : 2 * punctureRadius g < 1 / (4 * (g : ℝ)) := by
        unfold punctureRadius
        rw [show (2 : ℝ) * (1 / (16 * (g : ℝ))) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hg']
      have htri : ‖punctureCenter g k - punctureCenter g j‖ ≤
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g k‖ +
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ := by
        rw [show punctureCenter g k - punctureCenter g j =
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g j) -
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      linarith only [htri, hdist, hcoord, h1, h2]
  have hmk_seam : ∀ j : Fin g, ∃ b_j : FramedDiskBoundary M K,
      ∀ p : attachingRegion,
        b_j.map p = S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1)) := fun j => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    have haff : ∀ p : attachingRegion,
        affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
          handleToEuc4 (punctureSeamMap g hg j p) := fun p => by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcont : Continuous (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) :=
      (S.contMDiffOn_baseMap).continuousOn.comp_continuous
        ((contDiff_affDisc4D _ _).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
        fun p => by rw [haff p]; exact S.base_subset_dom ⟨_, hps_base j p, rfl⟩
    have hinj : Function.Injective (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) := fun p₁ p₂ hEq => by
      dsimp only at hEq; rw [haff p₁, haff p₂] at hEq
      have h1 := S.injOn_base ⟨_, hps_base j p₁, rfl⟩ ⟨_, hps_base j p₂, rfl⟩ hEq
      have h2 := isEmbedding_handleToEuc4.injective h1
      have h3 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) h2
      have h4 := congrArg Prod.snd h2
      dsimp only [punctureSeamMap] at h3 h4
      have hu : p₁.1.1.1 = p₂.1.1.1 :=
        smul_right_injective Euc2 (punctureRadius_pos hg).ne' (add_left_cancel h3)
      exact Subtype.ext (Prod.ext (Subtype.ext hu) h4)
    refine ⟨{ map := fun p => S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))
              isEmbedding := (hcont.isClosedEmbedding hinj).isEmbedding
              disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
                rintro _ ⟨p, rfl⟩; dsimp only; rw [haff p, S.thickening_eq]
                exact Or.inl ⟨_, ⟨_, hps_base j p, rfl⟩, rfl⟩) }, fun _ => rfl⟩
  choose b_seam hb_seam using hmk_seam
  have hcontract_j : ∀ j : Fin g, ∃ (D : SmoothCap4D (b_seam j)) (W_tor : Set Euc4) (R_tube : ℝ),
      IsOpen W_tor ∧ modelPuncturedTorus4D ⊆ W_tor ∧ W_tor ⊆ S.torusOpenDom j ∧ Set.InjOn (S.torusMap j) W_tor ∧
      S.torusMap j '' W_tor ⊆ V_j j ∧ 0 < R_tube ∧ R_tube ≤ 1 / 1024 ∧
      Set.range D.disc.framing ⊆ (S.torusMap j '' (W_tor ∩ {w | SymTorusInvariant R_tube w ∧
        (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
          |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
        (C_A j).symBand ∪ (C_B j).symBand ∧
      Set.range D.disc.framing ⊆ (S.torusMap j '' modelPuncturedTorus4D) ∪ (C_A j).symBand ∪
        (C_B j).symBand ∪ V_j j ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) := fun j =>
    contractPuncturedTorusSym S j (C_A j) (hCA_disj j) (C_B j) (hCB_disj j) (b_seam j) (hb_seam j)
      (V_j j) (hVj_open j) (hVj_tor j) (hVnb_K.mono_left (hVj_sub_Vnb j))
  choose D_handle W_tor R_tube hWtor_open htor_sub_W hW_sub_dom htor_injW hW_sub_Vj hR0 hR_le
    hD_rng_inv hD_rng_M hD_disj using hcontract_j
  -- Outer seam neighborhood `V_outer` preserving `SymTorusInvariant (R_tube j)` and `0 < φ₀` inside EVERY `W_tor j`!
  let W_outer : Fin g → Set Euc4 := fun j =>
    W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w} ∩
      (fun w => (torusThickInvPhi w) 0) ⁻¹' Set.Ioi (0 : ℝ)
  have hWouter_open : ∀ j : Fin g, IsOpen (W_outer j) := fun j => by
    have hcont : ContinuousOn (fun w => (torusThickInvPhi w) 0)
        (W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w}) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn)).mono
          (fun _ hw => hw.2.1)
    exact hcont.isOpen_inter_preimage ((hWtor_open j).inter (isOpen_symTorusInvariant (R_tube j))) isOpen_Ioi
  let V_outer : Set M :=
    V_nb ∩ (⋃ j : Fin g, S.torusMap j '' W_outer j)
  have hVouter_open : IsOpen V_outer :=
    hVnb_open.inter (isOpen_iUnion fun j =>
      isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
        (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j)
        (hWouter_open j)
        (inter_subset_left.trans (inter_subset_left.trans (hW_sub_dom j))))
  have hVouter_seam : ∀ j : Fin g, Set.range (b_seam j).map ⊆ V_outer := fun j => by
    rintro _ ⟨p, rfl⟩
    rw [hb_seam j p]
    have haff : affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
        handleToEuc4 (punctureSeamMap g hg j p) := by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [haff, S.seam_glue j p]
    set θ := (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1
    set φ := (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2
    have hsum : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
      (S.seamParam j ⟨p.1.1.1, p.2⟩).2
    have htor : torusThickMap θ.1 φ.1 p.1.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), p.1.2), ⟨le_of_eq hsum.symm, mem_univ _⟩, rfl⟩
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp p.1.2.2)
    have hθsq : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hs := euc2_norm_sq_expand θ.1; rw [mem_sphere_zero_iff_norm.mp θ.2] at hs; linarith only [hs]
    have hφsq : ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * φ.1 0 := by
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hs := euc2_norm_sq_expand φ.1; rw [mem_sphere_zero_iff_norm.mp φ.2] at hs; linarith only [hs]
    have hθ0 : 0 < (torusThickInvTheta (torusThickMap θ.1 φ.1 p.1.2.1)) 0 := by
      rw [hinv.1]; linarith only [hθsq, hsum, sq_nonneg ‖(φ : Euc2) - torusBaseE0‖]
    have hφ0 : 7 / 8 < (torusThickInvPhi (torusThickMap θ.1 φ.1 p.1.2.1)) 0 := by
      rw [hinv.2.1]; linarith only [hφsq, hsum, sq_nonneg ‖(θ : Euc2) - torusBaseE0‖]
    exact ⟨⟨hVamb_tor j ⟨_, htor, rfl⟩, Set.disjoint_left.mp (torusMap_disjoint_bdy S j) ⟨_, htor, rfl⟩⟩,
      mem_iUnion.mpr ⟨j, _, ⟨⟨htor_sub_W j htor, symTorusInvariant_of_pos_theta_phi78 (hR_le j)
        (modelPuncturedTorus4D_subset_openDom htor) hθ0 hφ0⟩,
        Set.mem_preimage.mpr (Set.mem_Ioi.mpr (by linarith only [hφ0]))⟩, rfl⟩⟩
  -- Glue all `g` contracted handles into `S.baseMap`!
  have hcr_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 := fun j => by
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg j; linarith only [hlt]
  have hcr_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne_val : (j₁.1 : ℕ) ≠ j₂.1 := fun h => hne (Fin.ext h)
    have hdiff_ge : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
      · have h1 : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]
    have hcoord : |(punctureCenter g j₁ - punctureCenter g j₂) 0| ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
    have hsub0 : (punctureCenter g j₁ - punctureCenter g j₂) 0 = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (4 * (g : ℝ)) := by
      simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
    rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
    have h1 : 1 / (4 * (g : ℝ)) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| / (4 * (g : ℝ)) :=
      div_le_div_of_nonneg_right hdiff_ge (by positivity)
    have h2 : punctureRadius g + punctureRadius g < 1 / (4 * (g : ℝ)) := by
      unfold punctureRadius
      rw [show (1 / (16 * (g : ℝ))) + 1 / (16 * (g : ℝ)) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hg']
    linarith only [hcoord, h1, h2]
  have hbase_K : Disjoint (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) K :=
    S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact subset_union_left)
  obtain ⟨C, ε_col, hε_pos, hε_in, hC_far, hC_rng⟩ :=
    glueCapsIntoPuncturedBase4D (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => punctureRadius_pos hg) hcr_in hcr_disj
      S.baseMap S.baseOpenDom S.isOpen_baseOpenDom S.contMDiffOn_baseMap S.bij_fderiv_baseMap
      S.base_subset_dom S.injOn_base hbase_K S.agrees_b
      b_seam hb_seam D_handle hD_disj V_outer hVouter_open hVouter_seam
      (hVnb_K.mono_left inter_subset_left) (hVnb_b.mono_left inter_subset_left)
  -- Verify EVERY point `w ∈ modelPuncturedTorus4D` away from the puncture seam and `basisA/basisB`
  -- with `S.torusMap j w ∈ Set.range C.disc.framing` satisfies `SymTorusInvariant (R_tube j)` AND the B-wall bound!
  -- Prove full `W_tor j` invariant + B-wall bound!
  have hW_pw : Pairwise (fun j₁ j₂ : Fin g => Disjoint (S.torusMap j₁ '' W_tor j₁) (S.torusMap j₂ '' W_tor j₂)) := fun j k hjk =>
    (hVj_pw hjk).mono (hW_sub_Vj j) (hW_sub_Vj k)
  have hC_sym : ∀ (j : Fin g) (w : Euc4), w ∈ W_tor j →
      S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) →
      (∀ k : Fin g, S.torusMap j w ∉ (C_A k).symBand) →
      (∀ k : Fin g, S.torusMap j w ∉ (C_B k).symBand) →
      S.torusMap j w ∈ Set.range C.disc.framing →
      SymTorusInvariant (R_tube j) w ∧
        (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
          |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) :=
    fun j w hwW hnotBase hnot_CA hnot_CB hwC => by
    have hfrom_W : ∀ k : Fin g, S.torusMap j w ∈ S.torusMap k '' (W_tor k ∩ {w' | SymTorusInvariant (R_tube k) w' ∧
          (‖torusThickInvV w'‖ ≤ 3 / 2 → (torusThickInvPhi w') 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w') 1| ≤ 1 / 64 → (torusThickInvTheta w') 0 < -(1 / 2 : ℝ))}) →
        SymTorusInvariant (R_tube j) w ∧
          (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) := fun k ⟨w', ⟨hWk, hSk, hBwall⟩, hEq⟩ => by
      by_cases hkj : k = j
      · subst hkj
        have hwEq := htor_injW k hWk hwW hEq
        rw [← hwEq]; exact ⟨hSk, hBwall⟩
      · exact False.elim (Set.disjoint_left.mp (hW_pw hkj) ⟨w', hWk, rfl⟩ ⟨w, hwW, hEq.symm⟩)
    rcases hC_rng hwC with (hB | hD) | ⟨_, hV⟩
    · exact False.elim (hnotBase hB)
    · rcases mem_iUnion.mp hD with ⟨k, hk⟩
      rcases hD_rng_inv k hk with (hWk | hCA) | hCB
      · exact hfrom_W k hWk
      · exact False.elim (hnot_CA k hCA)
      · exact False.elim (hnot_CB k hCB)
    · rcases mem_iUnion.mp hV with ⟨k, ⟨w', ⟨⟨hWk, hSk⟩, hφpos⟩, hEq⟩⟩
      exact hfrom_W k ⟨w', ⟨hWk, hSk, fun _ hφ0 _ => by have hpos : (0 : ℝ) < (torusThickInvPhi w') 0 := hφpos; linarith only [hpos, hφ0]⟩, hEq⟩
  -- Standard ambient range & open-interior containment!
  have hC_rng' : Set.range C.disc.framing ⊆
      S.toThickened.thickening ∪ (⋃ j : Fin g, (C_A j).symBand) ∪
        (⋃ j : Fin g, (C_B j).symBand) ∪ V_amb := by
    intro y hy
    rcases hC_rng hy with (hB | hD) | hV
    · exact Or.inl (Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inl hB)))
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      rcases hD_rng_M j hj with ((hT | hCA) | hCB) | hVj
      · exact Or.inl (Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩))))
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCA⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCB⟩))
      · exact Or.inr (hVj_sub_Vnb j hVj).1
    · exact Or.inr hV.1.1
  have hC_open' : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.toThickened.thickening \ Set.range b.map) ∪
        (⋃ j : Fin g, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ V_amb := by
    intro y hy
    have hy_nb : y ∉ Set.range b.map := Set.disjoint_left.mp C.open_disj_bdy hy
    have hy_rng : y ∈ Set.range C.disc.framing := by rcases hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hC_rng' hy_rng with ((hTh | hCA) | hCB) | hV
    · exact Or.inl (Or.inl (Or.inl ⟨hTh, hy_nb⟩))
    · rcases mem_iUnion.mp hCA with ⟨j, ⟨p, _, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩)))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor j ((S.basisA_subset_bdry j ⟨_, hmem.symm⟩).1))
    · rcases mem_iUnion.mp hCB with ⟨j, ⟨p, _, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_B j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor j ((S.basisB_subset_bdry j ⟨_, hmem.symm⟩).1))
    · exact Or.inr hV
  let sR : Finset ℝ := Finset.univ.image fun j : Fin g => ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g
  have hsR_ne : sR.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let r_col : ℝ := sR.max' hsR_ne
  have hrcol_lt : r_col < 1 := by
    dsimp only [r_col]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hε_in j
  refine ⟨C, r_col, R_tube, W_tor, hrcol_lt, fun p hp => hC_far p fun j => ?_, fun j => ⟨hR0 j, hR_le j⟩,
    fun j => ⟨hWtor_open j, htor_sub_W j, hW_sub_dom j, htor_injW j, (hW_sub_Vj j).trans ((hVj_sub_Vnb j).trans inter_subset_left)⟩,
    hW_pw, hC_sym, hC_rng', hC_open'⟩
  have hle : ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g ≤ r_col :=
    Finset.le_max' sR _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have htri : ‖(p.1 : Euc2)‖ - ‖punctureCenter g j‖ ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ :=
    norm_sub_norm_le _ _
  linarith only [hp, hle, htri]

end SymTorusAndSurfaceContraction

end Poincare4DModern.Core
