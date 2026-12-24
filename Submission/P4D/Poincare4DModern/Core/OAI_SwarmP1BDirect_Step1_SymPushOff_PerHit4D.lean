import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_HitPrep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 2c): Per-Handle Sharp Symmetric Contraction & Single-Hit Prep
(`OAI_SwarmP1BDirect_Step1_SymPushOff_PerHit4D`)

Provides the two exact local geometric primitives for multi-surface symmetric push-off:
1. `step1_symmetricContractSurfaceStage_perHandle`: per-handle open-room version of
   `v2Asm_symmetricContractSurfaceStage_sharp`, guaranteeing `S.torusMap j '' W_tor j ⊆ V_j j`
   inside user-supplied pairwise-disjoint open handle rooms `V_j : Fin g → Set M`.
2. `step1_single_hit_prep`: for one simple transverse hit `D.core x₀ = C_self.core u₀`, builds
   the interior arc `γ₁` (to `r₁ • torusAntiE0`), straightening diffeomorphism `Φ_str`, open
   arc-tube width `δ_u`, and thinning bound `ρ_hit` so the closed tube `cthickening (δ_u / 2) A_arc`
   avoids closed `Z_cl` and every thinned overlapping cap `C_oth q`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section PerHandleSharpSymContract

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- **Per-Handle Sharp Symmetric Surface-Stage Contraction (`step1_symmetricContractSurfaceStage_perHandle`)**:
Given pairwise-disjoint open rooms `V_j : Fin g → Set M` around each handle torus
`S.torusMap j '' modelPuncturedTorus4D` (disjoint from `K` and `Set.range b.map`), contracts `S`
symmetrically so each contracted handle torus stays strictly inside `S.torusMap j '' W_tor j ⊆ V_j j`. -/
theorem step1_symmetricContractSurfaceStage_perHandle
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
    (V_j : Fin S.toThickened.genus → Set M)
    (hVj_open : ∀ j, IsOpen (V_j j))
    (hVj_tor : ∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆ V_j j)
    (hVj_K : ∀ j, Disjoint (V_j j) K)
    (hVj_bdy : ∀ j, Disjoint (V_j j) (Set.range b.map)) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ) (R_tube : Fin S.toThickened.genus → ℝ)
      (W_tor : Fin S.toThickened.genus → Set Euc4),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      (∀ j : Fin S.toThickened.genus, 0 < R_tube j ∧ R_tube j ≤ 1 / 1024) ∧
      (∀ j : Fin S.toThickened.genus,
        IsOpen (W_tor j) ∧ modelPuncturedTorus4D ⊆ W_tor j ∧ W_tor j ⊆ S.torusOpenDom j ∧
        Set.InjOn (S.torusMap j) (W_tor j) ∧ S.torusMap j '' W_tor j ⊆ V_j j) ∧
      Set.range C.disc.framing ⊆
        S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∪
          (⋃ j : Fin S.toThickened.genus,
            S.torusMap j '' (W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w ∧
              (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
                |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).symBand) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).symBand) ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (⋃ j : Fin S.toThickened.genus, V_j j) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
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
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) := fun j => by
    obtain ⟨D, W_tor, R_tube, h1, h2, h3, h4, h5, h6, h7, h8, -, h10⟩ :=
      contractPuncturedTorusSym S j (C_A j) (hCA_disj j) (C_B j) (hCB_disj j) (b_seam j) (hb_seam j)
        (V_j j) (hVj_open j) (hVj_tor j) (hVj_K j)
    exact ⟨D, W_tor, R_tube, h1, h2, h3, h4, h5, h6, h7, h8, h10⟩
  choose D_handle W_tor R_tube hWtor_open htor_sub_W hW_sub_dom htor_injW hW_sub_Vj hR0 hR_le
    hD_rng_inv hD_disj using hcontract_j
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
  let V_outer : Set M := ⋃ j : Fin g, S.torusMap j '' W_outer j
  have hVouter_open : IsOpen V_outer :=
    isOpen_iUnion fun j =>
      isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
        (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j)
        (hWouter_open j) (inter_subset_left.trans (inter_subset_left.trans (hW_sub_dom j)))
  have hVouter_sub_U : V_outer ⊆ ⋃ j : Fin g, V_j j := by
    rintro _ ⟨_, ⟨j, rfl⟩, w, ⟨⟨hWj, _⟩, _⟩, rfl⟩
    exact mem_iUnion.mpr ⟨j, hW_sub_Vj j ⟨w, hWj, rfl⟩⟩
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
    exact mem_iUnion.mpr ⟨j, _, ⟨⟨htor_sub_W j htor, symTorusInvariant_of_pos_theta_phi78 (hR_le j)
      (modelPuncturedTorus4D_subset_openDom htor) hθ0 hφ0⟩,
      Set.mem_preimage.mpr (Set.mem_Ioi.mpr (by linarith only [hφ0]))⟩, rfl⟩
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
  obtain ⟨C, ε_col, _, hε_in, hC_far, hC_rng⟩ :=
    glueCapsIntoPuncturedBase4D (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => punctureRadius_pos hg) hcr_in hcr_disj
      S.baseMap S.baseOpenDom S.isOpen_baseOpenDom S.contMDiffOn_baseMap S.bij_fderiv_baseMap
      S.base_subset_dom S.injOn_base hbase_K S.agrees_b
      b_seam hb_seam D_handle hD_disj V_outer hVouter_open hVouter_seam
      ((disjoint_iUnion_left.mpr hVj_K).mono_left hVouter_sub_U)
      ((disjoint_iUnion_left.mpr hVj_bdy).mono_left hVouter_sub_U)
  have hC_sharp : Set.range C.disc.framing ⊆
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) ∪
        (⋃ j : Fin g, S.torusMap j '' (W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w ∧
          (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
        (⋃ j : Fin g, (C_A j).symBand) ∪ (⋃ j : Fin g, (C_B j).symBand) := by
    intro y hy
    rcases hC_rng hy with (hB | hD) | hV
    · exact Or.inl (Or.inl (Or.inl hB))
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      rcases hD_rng_inv j hj with (hWk | hCA) | hCB
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hWk⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCA⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨j, hCB⟩)
    · rcases mem_iUnion.mp hV with ⟨j, ⟨w, ⟨⟨hWj, hSj⟩, hφpos⟩, rfl⟩⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, w,
        ⟨hWj, hSj, fun _ hφ0 _ => by have hpos : (0 : ℝ) < (torusThickInvPhi w) 0 := hφpos; linarith only [hpos, hφ0]⟩, rfl⟩)))
  have hC_open : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.toThickened.thickening \ Set.range b.map) ∪
        (⋃ j : Fin g, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, V_j j) := by
    intro y hy
    have hy_nb : y ∉ Set.range b.map := Set.disjoint_left.mp C.open_disj_bdy hy
    have hy_rng : y ∈ Set.range C.disc.framing := by rcases hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hC_sharp hy_rng with ((hB | hW) | hCA) | hCB
    · exact Or.inl (Or.inl (Or.inl ⟨by rw [S.thickening_eq]; exact Or.inl hB, hy_nb⟩))
    · rcases mem_iUnion.mp hW with ⟨j, ⟨w, ⟨hWj, _⟩, rfl⟩⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, hW_sub_Vj j ⟨w, hWj, rfl⟩⟩)
    · rcases mem_iUnion.mp hCA with ⟨j, ⟨p, _, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩)))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, hVj_tor j ((S.basisA_subset_bdry j ⟨_, hmem.symm⟩).1)⟩)
    · rcases mem_iUnion.mp hCB with ⟨j, ⟨p, _, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_B j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, hVj_tor j ((S.basisB_subset_bdry j ⟨_, hmem.symm⟩).1)⟩)
  let sR : Finset ℝ := Finset.univ.image fun j : Fin g => ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g
  have hsR_ne : sR.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let r_col : ℝ := sR.max' hsR_ne
  have hrcol_lt : r_col < 1 := by
    dsimp only [r_col]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hε_in j
  refine ⟨C, r_col, R_tube, W_tor, hrcol_lt, fun p hp => hC_far p fun j => ?_, fun j => ⟨hR0 j, hR_le j⟩,
    fun j => ⟨hWtor_open j, htor_sub_W j, hW_sub_dom j, htor_injW j, hW_sub_Vj j⟩, hC_sharp, hC_open⟩
  have hle : ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g ≤ r_col :=
    Finset.le_max' sR _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have htri : ‖(p.1 : Euc2)‖ - ‖punctureCenter g j‖ ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ := norm_sub_norm_le _ _
  linarith only [hp, hle, htri]

end PerHandleSharpSymContract

section SingleHitPrep

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Single-Hit Preparation (`step1_single_hit_prep`)**:
Given one simple transverse hit `D.core x₀ = C_self.core u₀` (`‖u₀‖ < r_clean < r₁ < r_thin < 1`),
constructs the interior embedded arc `γ₁` (avoiding self-DPs, closed `Z_cl`, and finitely many
overlapping clean-collar caps `C_oth`), straightening diffeomorphism `Φ_str`, arc-tube width `δ_u`,
and thinning bound `ρ_hit` so that for ANY `ρ_self ≤ ρ_hit` and `ρ_oth q ≤ ρ_hit`:
1. `Φ_str` fixes everything outside compact `B_str ⊆ Ω_hit` and straightens `D.core` on `‖x - x₀‖ ≤ r_ball / 2`
   into the fiber `C_self' (u₀, w)`.
2. `C_self'` has an embedded open tube `(W_tube, inv_tube)` covering `thickening δ_u A_arc × ClosedD2`.
3. Every point of the CLOSED tube `C_self' '' ((cthickening (δ_u / 2) A_arc ∩ ClosedD2) × ClosedD2)` avoids
   `Z_cl` AND avoids `Set.range (C_oth' q).disc.framing` for every `q`! -/
theorem step1_single_hit_prep
    {K : Set M} {b_s b_D : FramedDiskBoundary M K}
    (C_self : SmoothCap4D b_s) (D : SmoothCap4D b_D)
    {r_clean r₁ r_thin : ℝ}
    (hrc0 : 0 < r_clean) (hrc_r1 : r_clean < r₁) (hr1_rt : r₁ < r_thin) (hrt1 : r_thin < 1)
    (hCol_inj : Set.InjOn C_self.disc.framing {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
    (hCol_disj : Disjoint
      (C_self.disc.framing '' {p : StandardHandle | r_clean ≤ ‖(p.1 : Euc2)‖})
      (C_self.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r_clean}))
    {u₀ x₀ : Euc2} (hu₀_lt : ‖u₀‖ < r_clean) (hx₀_lt : ‖x₀‖ < 1)
    (hHit : D.disc.extMap (euc2ProdToEuc4 (x₀, 0)) = C_self.disc.extMap (euc2ProdToEuc4 (u₀, 0)))
    (hTr : IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D C_self.disc) x₀ u₀)
    {r_ball : ℝ}
    (hOnly_hit : ∀ x ∈ Metric.closedBall x₀ (r_ball / 2), x ≠ x₀ → ∀ y ∈ ClosedD2,
      D.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C_self.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (hD_col_disj : ∀ x ∈ Metric.closedBall x₀ (r_ball / 2), ∀ p : StandardHandle,
      r_clean ≤ ‖(p.1 : Euc2)‖ → D.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C_self.disc.framing p)
    {F_self : Set Euc2} (hFself_fin : F_self.Finite) (hu₀_Fself : u₀ ∉ F_self)
    (hFself_sub : ∀ u ∈ F_self, ‖u‖ < r_clean)
    (hSelf_in_F : ∀ u ∈ ClosedD2, ∀ y ∈ ClosedD2, u ≠ y →
      C_self.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_self.disc.extMap (euc2ProdToEuc4 (y, 0)) → u ∈ F_self)
    {Z_cl : Set M} (hZ_closed : IsClosed Z_cl)
    {F_Z : Set Euc2} (hFZ_fin : F_Z.Finite) (hu₀_FZ : u₀ ∉ F_Z)
    (hFZ_sub : ∀ u ∈ F_Z, ‖u‖ < r_clean)
    (hZ_core : ∀ u ∈ ClosedD2, C_self.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ Z_cl → u ∈ F_Z)
    (hZ_col : ∀ u ∈ ClosedD2, r_clean ≤ ‖u‖ → ∀ w ∈ ClosedD2,
      C_self.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Z_cl)
    {Ω_hit : Set M} (hΩ_open : IsOpen Ω_hit)
    (hHit_Ω : C_self.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ Ω_hit)
    {n_oth : ℕ} (b_oth : Fin n_oth → FramedDiskBoundary M K)
    (C_oth : ∀ q : Fin n_oth, SmoothCap4D (b_oth q))
    (rc_o rt_o : Fin n_oth → ℝ)
    (hrco0 : ∀ q, 0 < rc_o q) (hrco_lt : ∀ q, rc_o q < rt_o q) (hrto1 : ∀ q, rt_o q < 1)
    (F_oth : Fin n_oth → Set Euc2)
    (hFoth_fin : ∀ q, (F_oth q).Finite) (hu₀_Foth : ∀ q, u₀ ∉ F_oth q)
    (hFoth_sub : ∀ q, ∀ u ∈ F_oth q, ‖u‖ < r_clean)
    (hOth_cc : ∀ q, ∀ u ∈ ClosedD2, ∀ y ∈ ClosedD2,
      C_self.disc.extMap (euc2ProdToEuc4 (u, 0)) = (C_oth q).disc.extMap (euc2ProdToEuc4 (y, 0)) →
      u ∈ F_oth q)
    (hOth_c_col : ∀ q, ∀ u ∈ ClosedD2, ∀ y ∈ ClosedD2, rc_o q ≤ ‖y‖ → ∀ w₂ ∈ ClosedD2,
      C_self.disc.extMap (euc2ProdToEuc4 (u, 0)) ≠ (C_oth q).disc.extMap (euc2ProdToEuc4 (y, w₂)))
    (hOth_col_c : ∀ q, ∀ u ∈ ClosedD2, r_clean ≤ ‖u‖ → ∀ w₁ ∈ ClosedD2, ∀ y ∈ ClosedD2,
      C_self.disc.extMap (euc2ProdToEuc4 (u, w₁)) ≠ (C_oth q).disc.extMap (euc2ProdToEuc4 (y, 0)))
    (hOth_col_col : ∀ q, ∀ u ∈ ClosedD2, r_clean ≤ ‖u‖ → ∀ w₁ ∈ ClosedD2, ∀ y ∈ ClosedD2,
      rc_o q ≤ ‖y‖ → ∀ w₂ ∈ ClosedD2,
      C_self.disc.extMap (euc2ProdToEuc4 (u, w₁)) ≠ (C_oth q).disc.extMap (euc2ProdToEuc4 (y, w₂))) :
    ∃ (γ₁ : ℝ → Euc2) (δ_u r_max ρ_hit : ℝ) (Φ_str : SmoothDiffeo4D M),
      ContDiff ℝ ∞ γ₁ ∧ Function.Injective γ₁ ∧ (∀ t : ℝ, deriv γ₁ t ≠ 0) ∧
      γ₁ 0 = u₀ ∧ γ₁ 1 = r₁ • torusAntiE0 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ t‖ ≤ r₁) ∧
      0 < δ_u ∧ 0 < r_max ∧ ‖u₀‖ + r_max < r_thin ∧ 0 < ρ_hit ∧ ρ_hit ≤ 1 ∧
      C_self.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max ⊆ Ω_hit ∧
      (∀ y ∉ C_self.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max, Φ_str y = y) ∧
      (∀ y ∈ C_self.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max,
        Φ_str y ∈ C_self.disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u₀, 0)) r_max) ∧
      (∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ ≤ ρ_hit → ∀ (hρ1 : ρ ≤ 1),
        let C' : SmoothCap4D b_s := C_self.thinNormal hρ0 hρ1 (hrc0.trans (hrc_r1.trans hr1_rt)) hrt1
        (∀ x : Euc2, ‖x - x₀‖ ≤ r_ball / 2 →
          Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) ∈ Set.range C'.disc.framing →
          ∃ w : Euc2, ‖w‖ ≤ 1 ∧
            Φ_str (D.disc.extMap (euc2ProdToEuc4 (x, 0))) = C'.disc.extMap (euc2ProdToEuc4 (u₀, w))) ∧
        (∃ (W_tube : Set Euc4) (inv_tube : M → Euc4),
          IsOpen W_tube ∧ IsOpen (C'.disc.extMap '' W_tube) ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (C'.disc.extMap '' W_tube) ∧
          (∀ z ∈ W_tube, inv_tube (C'.disc.extMap z) = z) ∧
          (∀ y ∈ C'.disc.extMap '' W_tube, C'.disc.extMap (inv_tube y) = y) ∧
          (∀ u ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
              ((fun r : ℝ => r • torusAntiE0) '' Set.Icc r₁ 1)),
            ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube) ∧
          (∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
              ((fun r : ℝ => r • torusAntiE0) '' Set.Icc r₁ 1)) →
            ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
            C'.disc.extMap z = C'.disc.framing p → handleToEuc4 p = z)) ∧
        (∀ u ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
            ((fun r : ℝ => r • torusAntiE0) '' Set.Icc r₁ 1)),
          ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → C'.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Z_cl) ∧
        (∀ (q : Fin n_oth) {ρ_q : ℝ} (hρq0 : 0 < ρ_q), ρ_q ≤ ρ_hit → ∀ (hρq1 : ρ_q ≤ 1),
          ∀ u ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
              ((fun r : ℝ => r • torusAntiE0) '' Set.Icc r₁ 1)),
            ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
            C'.disc.extMap (euc2ProdToEuc4 (u, w)) ∉
              Set.range ((C_oth q).thinNormal hρq0 hρq1 ((hrco0 q).trans (hrco_lt q)) (hrto1 q)).disc.framing)) := by
  classical
  have hr1_0 : 0 < r₁ := hrc0.trans hrc_r1
  have hr1_1 : r₁ < 1 := hr1_rt.trans hrt1
  have hrc_rt : r_clean < r_thin := hrc_r1.trans hr1_rt
  let F_bad : Set Euc2 := F_self ∪ F_Z ∪ ⋃ q : Fin n_oth, F_oth q
  have hFbad_fin : F_bad.Finite :=
    (hFself_fin.union hFZ_fin).union (finite_iUnion hFoth_fin)
  have hu₀_not_Fbad : u₀ ∉ F_bad := by
    rintro ((h | h) | h)
    · exact hu₀_Fself h
    · exact hu₀_FZ h
    · rcases mem_iUnion.mp h with ⟨q, hq⟩; exact hu₀_Foth q hq
  have hFbad_lt : ∀ u ∈ F_bad, ‖u‖ < r_clean := by
    rintro u ((h | h) | h)
    · exact hFself_sub u h
    · exact hFZ_sub u h
    · rcases mem_iUnion.mp h with ⟨q, hq⟩; exact hFoth_sub q u hq
  have hend_not_Fbad : r₁ • torusAntiE0 ∉ F_bad := fun h => by
    have hlt := hFbad_lt _ h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr1_0, v2Asm_norm_torusAntiE0, mul_one] at hlt
    linarith only [hlt, hrc_r1]
  obtain ⟨γ₁, hγ₁_cd, hγ₁_0, hγ₁_1, hγ₁_inj, hγ₁_imm, -, hγ₁_le, hγ₁_disj⟩ :=
    v2Asm_scaled_quad_arc hr1_0 (lt_trans hu₀_lt hrc_r1) hFbad_fin hu₀_not_Fbad hend_not_Fbad
  let A_arc : Set Euc2 := (γ₁ '' Set.Icc (0 : ℝ) 1) ∪ ((fun r : ℝ => r • torusAntiE0) '' Set.Icc r₁ 1)
  have hAarc_cpt : IsCompact A_arc :=
    (isCompact_Icc.image hγ₁_cd.continuous).union
      (isCompact_Icc.image (continuous_id.smul continuous_const))
  have hAarc_sub : A_arc ⊆ ClosedD2 := by
    rintro u (⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact mem_closedBall_zero_iff.mpr ((hγ₁_le t ht).trans hr1_1.le)
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr1_0 hr.1),
        v2Asm_norm_torusAntiE0, mul_one]
      exact hr.2
  have hAarc_not_Fbad : ∀ u ∈ A_arc, u ∉ F_bad := by
    rintro u (⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩) hF
    · exact Set.disjoint_left.mp hγ₁_disj ⟨t, ht, rfl⟩ hF
    · have hlt := hFbad_lt _ hF
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr1_0 hr.1),
        v2Asm_norm_torusAntiE0, mul_one] at hlt
      linarith only [hlt, hr.1, hrc_r1]
  obtain ⟨r_max, ρ_str, Φ_str, hrmax0, hu₀_rmax, hρstr0, hρstr1, hBstr_Ω, hStr_fix, hStr_pres, hStr_hit⟩ :=
    step1_singleHit_straighten_fixed C_self D hrc0 hrc_rt hrt1 hCol_disj hu₀_lt hx₀_lt hHit hTr
      (fun y hy hne hEq => hu₀_Fself (hSelf_in_F u₀ (mem_closedBall_zero_iff.mpr (by linarith)) y hy hne.symm hEq))
      hOnly_hit hD_col_disj hΩ_open hHit_Ω
  obtain ⟨ρ_tube, δ_tube, hρtube0, -, hδtube0, hTube⟩ :=
    step1_compact_arc_tube_emb_fixed C_self hrc0 hrc_rt hrt1 hCol_inj hCol_disj hAarc_cpt hAarc_sub
      (fun u hu y hy hne hEq => hAarc_not_Fbad u hu (Or.inl (Or.inl (hSelf_in_F u (hAarc_sub hu) y hy hne hEq))))
  obtain ⟨ρ_cl, δ_cl, hρcl0, -, hδcl0, hAvoid_cl⟩ :=
    step1_thinNormal_disjoint_closed_fixed C_self hrc0 hrc_rt hrt1 hAarc_cpt hZ_closed
      (fun u hu hmem => hAarc_not_Fbad u hu (Or.inl (Or.inr (hZ_core u (hAarc_sub hu) hmem))))
      (fun u hu hrc w hw => hZ_col u (hAarc_sub hu) hrc w hw)
  have hOth_ex : ∀ q : Fin n_oth, ∃ (ρ_q δ_q : ℝ), 0 < ρ_q ∧ ρ_q ≤ 1 ∧ 0 < δ_q ∧
      ∀ {ρ₁ ρ₂ : ℝ} (hρ₁0 : 0 < ρ₁), ρ₁ ≤ ρ_q → ∀ (hρ₁1 : ρ₁ ≤ 1)
        (hρ₂0 : 0 < ρ₂), ρ₂ ≤ ρ_q → ∀ (hρ₂1 : ρ₂ ≤ 1),
        ∀ u ∈ Metric.thickening δ_q A_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          (C_self.thinNormal hρ₁0 hρ₁1 (hrc0.trans hrc_rt) hrt1).disc.extMap (euc2ProdToEuc4 (u, w)) ∉
            Set.range ((C_oth q).thinNormal hρ₂0 hρ₂1 ((hrco0 q).trans (hrco_lt q)) (hrto1 q)).disc.framing := fun q =>
    step1_thinNormal_disjoint_cap_fixed C_self (C_oth q) hrc0 hrc_rt hrt1 (hrco0 q) (hrco_lt q) (hrto1 q)
      hAarc_cpt
      (fun u hu y hy hEq => hAarc_not_Fbad u hu (Or.inr (mem_iUnion.mpr ⟨q, hOth_cc q u (hAarc_sub hu) y hy hEq⟩)))
      (fun u hu y hy hrc w₂ hw₂ => hOth_c_col q u (hAarc_sub hu) y hy hrc w₂ hw₂)
      (fun u hu hrc w₁ hw₁ y hy => hOth_col_c q u (hAarc_sub hu) hrc w₁ hw₁ y hy)
      (fun u hu hrc₁ w₁ hw₁ y hy hrc₂ w₂ hw₂ => hOth_col_col q u (hAarc_sub hu) hrc₁ w₁ hw₁ y hy hrc₂ w₂ hw₂)
  choose ρ_o δ_o hρo0 _ hδo0 hAvoid_o using hOth_ex
  let δ_o_min : ℝ := if h : (Finset.univ : Finset (Fin n_oth)).Nonempty then
    (Finset.univ.image δ_o).min' (h.image _) else 1
  let ρ_o_min : ℝ := if h : (Finset.univ : Finset (Fin n_oth)).Nonempty then
    (Finset.univ.image ρ_o).min' (h.image _) else 1
  have hδomin0 : 0 < δ_o_min := by
    dsimp only [δ_o_min]; split_ifs with h
    · rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨q, -, rfl⟩; exact hδo0 q
    · exact one_pos
  have hρomin0 : 0 < ρ_o_min := by
    dsimp only [ρ_o_min]; split_ifs with h
    · rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨q, -, rfl⟩; exact hρo0 q
    · exact one_pos
  have hδomin_le : ∀ q : Fin n_oth, δ_o_min ≤ δ_o q := fun q => by
    have hne : (Finset.univ : Finset (Fin n_oth)).Nonempty := ⟨q, Finset.mem_univ q⟩
    dsimp only [δ_o_min]; rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
  have hρomin_le : ∀ q : Fin n_oth, ρ_o_min ≤ ρ_o q := fun q => by
    have hne : (Finset.univ : Finset (Fin n_oth)).Nonempty := ⟨q, Finset.mem_univ q⟩
    dsimp only [ρ_o_min]; rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
  let δ_u : ℝ := min δ_tube (min δ_cl δ_o_min)
  let ρ_hit : ℝ := min 1 (min ρ_str (min ρ_tube (min ρ_cl ρ_o_min)))
  have hδu0 : 0 < δ_u := lt_min hδtube0 (lt_min hδcl0 hδomin0)
  have hρhit0 : 0 < ρ_hit := lt_min one_pos (lt_min hρstr0 (lt_min hρtube0 (lt_min hρcl0 hρomin0)))
  refine ⟨γ₁, δ_u, r_max, ρ_hit, Φ_str, hγ₁_cd, hγ₁_inj, hγ₁_imm, hγ₁_0, hγ₁_1, hγ₁_le,
    hδu0, hrmax0, hu₀_rmax, hρhit0, min_le_left _ _, hBstr_Ω, hStr_fix, hStr_pres, ?_⟩
  intro ρ hρ0 hρle hρ1
  dsimp only
  have hρ_str : ρ ≤ ρ_str := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_tube : ρ ≤ ρ_tube := hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_cl : ρ ≤ ρ_cl := hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_omin : ρ ≤ ρ_o_min := hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨hStr_hit hρ0 hρ_str hρ1, ?_, ?_, ?_⟩
  · obtain ⟨W_tube, inv_tube, h1, h2, h3, h4, h5, h6, h7⟩ := hTube hρ0 hρ_tube hρ1
    refine ⟨W_tube, inv_tube, h1, h2, h3, h4, h5,
      fun u hu => h6 u (Metric.thickening_mono (min_le_left _ _) A_arc hu),
      fun z hz hu => h7 z hz (Metric.thickening_mono (min_le_left _ _) A_arc hu)⟩
  · intro u hu hu1 w hw
    exact hAvoid_cl hρ0 hρ_cl hρ1 u
      (Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) A_arc hu) hu1 w hw
  · intro q ρ_q hρq0 hρqle hρq1 u hu hu1 w hw
    have hρq_o : ρ_q ≤ ρ_o q := (hρqle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).trans (hρomin_le q)
    exact hAvoid_o q hρ0 (hρ_omin.trans (hρomin_le q)) hρ1 hρq0 hρq_o hρq1 u
      (Metric.thickening_mono (((min_le_right _ _).trans (min_le_right _ _)).trans (hδomin_le q)) A_arc hu) hu1 w hw

end SingleHitPrep

end Poincare4DModern.Core
