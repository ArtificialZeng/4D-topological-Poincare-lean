import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymBalance4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_02_Stage2TubingEngine

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 5B1: Embedded Asymmetric Surface-Stage Contraction

Proves:
1. **`p1bStep3_embedded_framing_of_core_inj`**: upgrades any core-injective `SmoothCap4D b` to a
   globally framing-injective (`Function.Injective C'.disc.framing`) `SmoothCap4D b` inside
   `Set.range C.disc.framing` (fixing an outer collar near `S¹`), via `SmoothCap4D.exists_thinNormal_injOn_punctured`.
2. **`p1bStep3_asymContract_embedded_4d`** & **`p1bStep3_asymContractB_embedded_4d`**:
   given any positive-genus `S : SmoothModelSurfaceStage4D b` with pairwise-disjoint EMBEDDED
   `A`-caps (resp. `B`-caps), contracts `S` asymmetrically into an **EMBEDDED** `SmoothCap4D b`
   (`Function.Injective C.disc.framing`) inside `S.toThickened.thickening ∪ ⋃ j, range (C_A j).disc.framing ∪ V_amb`
   agreeing with `S.baseMap` near `S¹`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section EmbeddedAsymContract

/-- Upgrade any core-injective `SmoothCap4D b` to a globally framing-injective `SmoothCap4D b`
strictly inside `Set.range C.disc.framing`, agreeing identically with `C` on an outer collar near `S¹`. -/
theorem p1bStep3_embedded_framing_of_core_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hCore : Function.Injective C.disc.core) :
    ∃ (C' : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Function.Injective C'.disc.framing := by
  obtain ⟨r_inj, ρ_inj, hr0, hr1, hρ0, hρ1, hinj⟩ :=
    C.exists_thinNormal_injOn_punctured isClosed_univ (fun _ _ _ _ h => hCore h)
  let C' := C.thinNormal hρ0 hρ1 hr0 hr1
  have hC'_inj : Function.Injective C'.disc.framing := by
    intro p₁ p₂ hEq
    have h1 : C'.disc.extMap (handleToEuc4 p₁) = C'.disc.extMap (handleToEuc4 p₂) := by
      rw [C'.disc.extMap_eq, C'.disc.extMap_eq]; exact hEq
    have h2 := hinj hρ0 hρ1 hr0 hr1 le_rfl le_rfl ⟨p₁, trivial, rfl⟩ ⟨p₂, trivial, rfl⟩ h1
    exact isEmbedding_handleToEuc4.injective h2
  refine ⟨C', (1 + r_inj) / 2, by linarith only [hr1], fun p hp => ?_,
    C.thinNormal_range_subset hρ0 hρ1 hr0 hr1, C.thinNormal_open_subset hρ0 hρ1 hr0 hr1, hC'_inj⟩
  rw [← C'.disc.extMap_eq p, ← C.disc.extMap_eq p]
  change C.disc.extMap (thinNormalMap4D ρ_inj r_inj (handleToEuc4 p)) = C.disc.extMap (handleToEuc4 p)
  rw [thinNormalMap4D_eq_id_of_ge hr1 (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]

/-- Helper: when `C_A` is globally framing-injective, `bendSubCap4D C_A false` and `bendSubCap4D C_A true`
have strictly disjoint framing ranges! -/
private lemma p1bStep3_bendSubCap_disjoint_of_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C_A : SmoothCap4D b) (hCA_inj : Function.Injective C_A.disc.framing) :
    Disjoint (Set.range (bendSubCap4D C_A false).disc.framing)
      (Set.range (bendSubCap4D C_A true).disc.framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hp0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hq0 : |q.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 0).trans (mem_closedBall_zero_iff.mp q.2.2)
  have hpair := hCA_inj hq.symm
  have h0 : (1 / 2 : ℝ) + bendRho * p.2.1 0 = -(1 / 2 : ℝ) + bendRho * (-q.2.1 0) := by
    have := congrArg (fun x : StandardHandle => x.2.1 0) hpair
    simpa [bendSubCap4D, SmoothCap4D.subCapW0, SmoothCap4D.flipV0, flipV0_2D] using this
  have hbr := bendRho_pos; have hbr8 := bendRho_le_eighth
  nlinarith [(abs_le.mp hp0).1, (abs_le.mp hp0).2, (abs_le.mp hq0).1, (abs_le.mp hq0).2]

private lemma p1bStep3_conjEps2D_norm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    ‖conjEps2D ε u‖ = ‖u‖ := by
  have hsq : ‖conjEps2D ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    rcases hε with rfl | rfl <;> simp [conjEps2D]
  nlinarith [norm_nonneg (conjEps2D ε u), norm_nonneg u]

private lemma p1bStep3_conjEps2D_invol {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    conjEps2D ε (conjEps2D ε u) = u := by
  ext i; fin_cases i <;> rcases hε with rfl | rfl <;> simp [conjEps2D]

set_option maxHeartbeats 1200000 in
/-- **Single Punctured-Torus Embedded Asymmetric Contraction**:
Contracts handle `j` of `S` along an EMBEDDED `A`-cap `C_A` (`Function.Injective C_A.disc.framing`),
producing an **EMBEDDED** handle cap `D : SmoothCap4D b_seam` (`Function.Injective D.disc.framing`)! -/
private theorem p1bStep3_contractPuncturedTorusA_embedded
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCA_inj : Function.Injective C_A.disc.framing)
    (b_seam : FramedDiskBoundary M K)
    (hb_seam : ∀ p : attachingRegion,
      b_seam.map p = S.baseMap (affDisc4D (punctureCenter S.toThickened.genus j)
        (punctureRadius S.toThickened.genus) (handleToEuc4 p.1)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ D : SmoothCap4D b_seam,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∧
      Function.Injective D.disc.framing := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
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
  obtain ⟨W_tor, _, hWtor_open, htor_sub_W, hW_sub_dom, htor_injW, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  have hKbase_closed : IsClosed K_base_M :=
    (((isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos).isCompact.image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)).isClosed
  let V_int : Set M := V_amb ∩ K_base_Mᶜ
  have hVint_open : IsOpen V_int := hVamb_open.inter hKbase_closed.isOpen_compl
  have hVint_K : Disjoint V_int K := hVamb_K.mono_left inter_subset_left
  let V_pants : Set M := V_amb ∩ (Set.range C_A.disc.framing)ᶜ
  have hVpants_open : IsOpen V_pants := hVamb_open.inter (isCompact_range C_A.disc.framing.continuous).isClosed.isOpen_compl
  have hbasisA_props : ∀ p : attachingRegion,
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧ torusBasisAMap p ∈ torusThickOpenDom ∧
      (torusThickInvPhi (torusBasisAMap p)) 0 < 1 / 4 ∧
      1 / 16 < ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisAMap p) - torusBaseE0‖ ^ 2 := fun p => by
    have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith [norm_nonneg torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
      have h0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have hφ_gt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have htor : torusBasisAMap p ∈ modelPuncturedTorus4D :=
      ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ⟩), ⟨_, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    have hinv := torusThickInv_leftInverse hθ hφ hv
    refine ⟨htor, modelPuncturedTorus4D_subset_openDom htor, ?_, ?_⟩
    · change (torusThickInvPhi (torusThickMap _ _ _)) 0 < 1 / 4
      rw [hinv.2.1]; simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, mul_one, mul_zero, sub_zero]; linarith
    · change 1 / 16 < ‖torusThickInvTheta (torusThickMap _ _ _) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusThickMap _ _ _) - torusBaseE0‖ ^ 2
      rw [hinv.1, hinv.2.1]; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  have hVpants_tor : S.torusMap j '' (modelPuncturedTorus4D ∩
      (torusThickOpenDom ∩ {w : Euc4 | 0 < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0})) ⊆ V_pants := by
    rintro _ ⟨w, ⟨hw_tor, _, _, hw_gt⟩, rfl⟩
    refine ⟨hVamb_tor ⟨w, hw_tor, rfl⟩, ?_⟩
    rintro ⟨p, hpEq⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · exact Set.disjoint_left.mp hCA_disj ⟨p, mem_ball_zero_iff.mpr hlt, hpEq⟩
        (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw_tor, rfl⟩))
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      have hw_eq : w = torusBasisAMap q :=
        S.injOn_torus j hw_tor (hbasisA_props q).1 (hpEq.symm.trans ((C_A.disc.agrees_boundary q).trans (S.basisA_eq j q)))
      have h78 : 7 / 8 < (torusThickInvPhi w) 0 := hw_gt
      rw [hw_eq] at h78; linarith [(hbasisA_props q).2.2.1]
  obtain ⟨ε, U_base, F_base, hε, hUbase_open, hPpants_sub, hFbase_cd, hFbase_bij, hFbase_inj,
    hFbase_phi78, hFbase_img, hFbase_not_base, hFbase_outer, hFbase_neg, hFbase_pos, _⟩ :=
    torusPantsBase4D S j W_tor hWtor_open htor_sub_W hW_sub_dom V_pants hVpants_open hVpants_tor
  have hbasisA_in_Vint : Set.range (S.toThickened.basisA j).map ⊆ V_int := by
    rintro _ ⟨p, rfl⟩; rw [S.basisA_eq j p]
    exact ⟨hVamb_tor ⟨_, (hbasisA_props p).1, rfl⟩,
      torusMap_not_mem_base_of_punct_gt S j (hbasisA_props p).1 (hbasisA_props p).2.2.2⟩
  have mkBdy : ∀ (pos : Bool), ∃ b_s : FramedDiskBoundary M K,
      ∀ p : attachingRegion,
        b_s.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (bendSgn pos * (1 / 2))) p.1.2.1) := fun pos => by
    have habs : |bendSgn pos * (1 / 2 : ℝ)| ≤ 2 := by cases pos <;> simp [bendSgn] <;> norm_num
    let f : attachingRegion → Euc4 := fun p => torusThickMap p.1.1.1 (chordS1 (bendSgn pos * (1 / 2))) p.1.2.1
    have hf_tor : ∀ p, f p ∈ modelPuncturedTorus4D := fun p =>
      ⟨((⟨p.1.1.1, p.2⟩, ⟨chordS1 (bendSgn pos * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 habs)⟩),
        p.1.2), ⟨by
          change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (bendSgn pos * (1 / 2)) - torusBaseE0‖ ^ 2
          rw [norm_sq_chordS1_sub_e0 habs]
          have hsq : (bendSgn pos * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by cases pos <;> simp [bendSgn] <;> norm_num
          linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖, hsq], mem_univ _⟩, rfl⟩
    have hf_cont : Continuous f := by
      unfold f torusThickMap
      have h1 : Continuous (fun p : attachingRegion => (p.1.1 : Euc2)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc2)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      exact euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h2))).smul h1).prodMk
          ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h2))).smul continuous_const))
    have hcomp_cont : Continuous (fun p : attachingRegion => S.torusMap j (f p)) :=
      (S.contMDiffOn_torusMap j).continuousOn.comp_continuous hf_cont fun p => S.torus_subset_dom j (hf_tor p)
    have hcomp_inj : Function.Injective (fun p : attachingRegion => S.torusMap j (f p)) := fun p₁ p₂ hEq => by
      have hfEq := S.injOn_torus j (hf_tor p₁) (hf_tor p₂) hEq
      have hi1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₁.2) (norm_chordS1 habs) (mem_closedBall_zero_iff.mp p₁.1.2.2)
      have hi2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₂.2) (norm_chordS1 habs) (mem_closedBall_zero_iff.mp p₂.1.2.2)
      exact Subtype.ext (Prod.ext (Subtype.ext (by rw [← hi1.1, ← hi2.1]; exact congrArg torusThickInvTheta hfEq))
        (Subtype.ext (by rw [← hi1.2.2, ← hi2.2.2]; exact congrArg torusThickInvV hfEq)))
    refine ⟨{ map := fun p => S.torusMap j (f p)
              isEmbedding := (hcomp_cont.isClosedEmbedding hcomp_inj).isEmbedding
              disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
                rintro _ ⟨p, rfl⟩; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hf_tor p, rfl⟩)) }, fun _ => rfl⟩
  obtain ⟨b_neg_raw, hb_neg_raw⟩ := mkBdy false
  obtain ⟨b_pos_raw, hb_pos_raw⟩ := mkBdy true
  have hCA_col : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → C_A.disc.framing p = C_A.disc.framing q → p = q :=
    fun _ _ _ h => hCA_inj h
  obtain ⟨D_neg_raw, hDn_rng, hDn_openW, hDn_openM, hDn_col, _, hDn_ch_col, hDn_disj_opp, hDn_inner, hDn_germ⟩ :=
    torusBendCap4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_A hCA_disj hCA_col false
      b_neg_raw hb_neg_raw V_int hVint_open hbasisA_in_Vint hVint_K
  obtain ⟨D_pos_raw, hDp_rng, hDp_openW, hDp_openM, hDp_col, _, hDp_ch_col, hDp_disj_opp, hDp_inner, hDp_germ⟩ :=
    torusBendCap4D_exact S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_A hCA_disj hCA_col true
      b_pos_raw hb_pos_raw V_int hVint_open hbasisA_in_Vint hVint_K
  have hbend_disj := p1bStep3_bendSubCap_disjoint_of_inj C_A hCA_inj
  have hraw_disj_all : Disjoint (Set.range D_neg_raw.disc.framing) (Set.range D_pos_raw.disc.framing) := by
    rw [Set.disjoint_left]; rintro y ⟨p0, rfl⟩ ⟨p1, hEq⟩
    by_cases hp0 : 1 / 3 ≤ ‖(p0.1 : Euc2)‖
    · by_cases hp1 : 1 / 3 ≤ ‖(p1.1 : Euc2)‖
      · have hy0 : D_neg_raw.disc.framing p0 ∈ D_neg_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} := ⟨p0, hp0, rfl⟩
        have hy1 : D_neg_raw.disc.framing p0 ∈ D_pos_raw.disc.framing '' {p : StandardHandle | 1 / 3 ≤ ‖(p.1 : Euc2)‖} := ⟨p1, hp1, hEq⟩
        rcases hDn_ch_col hy0 with ⟨w0, hw0, hw0Eq⟩ | ⟨q0, _, hq0Eq⟩
        · rcases hDp_ch_col hy1 with ⟨w1, hw1, hw1Eq⟩ | ⟨q1, _, hq1Eq⟩
          · have hw := htor_injW hw0.1 hw1.1 (hw0Eq.trans hw1Eq.symm)
            have h0 : 0 < (-1 : ℝ) * (torusThickInvPhi w0) 1 := by simpa [bendSgn] using hw0.2.2
            have h1 : 0 < (1 : ℝ) * (torusThickInvPhi w1) 1 := by simpa [bendSgn] using hw1.2.2
            rw [hw] at h0; linarith
          · exact Set.disjoint_left.mp hDn_disj_opp hy0 ⟨q1, hq1Eq⟩
        · exact Set.disjoint_left.mp hDp_disj_opp hy1 ⟨q0, hq0Eq⟩
      · exact Set.disjoint_left.mp hDn_disj_opp ⟨p0, hp0, rfl⟩ (hEq ▸ hDp_inner p1 (not_le.mp hp1))
    · by_cases hp1 : 1 / 3 ≤ ‖(p1.1 : Euc2)‖
      · exact Set.disjoint_left.mp hDp_disj_opp ⟨p1, hp1, rfl⟩ (hEq ▸ hDn_inner p0 (not_le.mp hp0))
      · exact Set.disjoint_left.mp hbend_disj (hDn_inner p0 (not_le.mp hp0)) (hEq ▸ hDp_inner p1 (not_le.mp hp1))
  have hraw_core_inj : ∀ (pos : Bool) (D_r : SmoothCap4D (if pos then b_pos_raw else b_neg_raw)),
      (∀ p q : StandardHandle, 1 / 3 ≤ ‖(p.1 : Euc2)‖ → D_r.disc.framing p = D_r.disc.framing q → p = q) →
      (∀ u : Euc2, ‖u‖ < 1 / 3 → discCoreMap4D D_r.disc =ᶠ[𝓝 u] fun x =>
        C_A.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • x, WithLp.toLp 2 ![-(bendSgn pos * (1 / 2)), 0]))) →
      Function.Injective D_r.disc.core := by
    intro pos D_r hcol hgerm x y hEq
    by_cases hx : 1 / 3 ≤ ‖(x : Euc2)‖
    · exact (Prod.mk.inj (hcol (x, ⟨0, mem_closedBall_self zero_le_one⟩) (y, ⟨0, mem_closedBall_self zero_le_one⟩) hx hEq)).1
    · by_cases hy : 1 / 3 ≤ ‖(y : Euc2)‖
      · exact ((Prod.mk.inj (hcol (y, ⟨0, mem_closedBall_self zero_le_one⟩) (x, ⟨0, mem_closedBall_self zero_le_one⟩) hy hEq.symm)).1).symm
      · have hx1 : ‖(x : Euc2)‖ < 1 / 3 := not_le.mp hx
        have hy1 : ‖(y : Euc2)‖ < 1 / 3 := not_le.mp hy
        have hgx := (hgerm x.1 hx1).self_of_nhds
        have hgy := (hgerm y.1 hy1).self_of_nhds
        have hcx : D_r.disc.core x = discCoreMap4D D_r.disc x.1 := (D_r.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        have hcy : D_r.disc.core y = discCoreMap4D D_r.disc y.1 := (D_r.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rw [hcx, hcy, hgx, hgy] at hEq
        have hv_mem : (WithLp.toLp 2 ![-(bendSgn pos * (1 / 2)), 0] : Euc2) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![-(bendSgn pos * (1 / 2)), 0] : Euc2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
            rw [euc2_norm_sq_expand]; cases pos <;> simp [bendSgn]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![-(bendSgn pos * (1 / 2)), 0] : Euc2)]
        have hx32 : (3 / 2 : ℝ) • x.1 ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
        have hy32 : (3 / 2 : ℝ) • y.1 ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
        let px : StandardHandle := (⟨(3 / 2 : ℝ) • x.1, hx32⟩, ⟨_, hv_mem⟩)
        let py : StandardHandle := (⟨(3 / 2 : ℝ) • y.1, hy32⟩, ⟨_, hv_mem⟩)
        have hfr : C_A.disc.framing px = C_A.disc.framing py := by
          rw [← C_A.disc.extMap_eq px, ← C_A.disc.extMap_eq py]; exact hEq
        have hpxy := hCA_inj hfr
        have hsm : (3 / 2 : ℝ) • x.1 = (3 / 2 : ℝ) • y.1 := congrArg (fun p : StandardHandle => p.1.1) hpxy
        exact Subtype.ext (smul_right_injective Euc2 (by norm_num : (3 / 2 : ℝ) ≠ 0) hsm)
  have hDn_core_inj : Function.Injective D_neg_raw.disc.core := hraw_core_inj false D_neg_raw hDn_col hDn_germ
  have hDp_core_inj : Function.Injective D_pos_raw.disc.core := hraw_core_inj true D_pos_raw hDp_col hDp_germ
  -- Reparametrize and glue `D0, D1` into `F_M := S.torusMap j ∘ F_base` via `glueCapsIntoPuncturedBase4D_exact`!
  have ha42 : (1 : ℝ) ≤ 42 := by norm_num
  have ha42_ge : (4 : ℝ) / (1 - (19 / 20 : ℝ) ^ 2) ≤ 42 := by norm_num
  let D0_pre := ((D_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε)
  let D1_pre := ((D_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε)
  let D0 := D0_pre.radZoom ha42
  let D1 := D1_pre.radZoom ha42
  let c : Fin 2 → Euc2 := ![pantsHoleNeg, pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 6, 3 / 10]
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => Fin.cases
    (((b_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε))
    (fun _ => (((b_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε))) k
  let D_k : ∀ k : Fin 2, SmoothCap4D (b_k k) := fun k => Fin.cases D0 (fun _ => D1) k
  let ψ : Fin 2 → Euc2 → Euc2 := fun k u =>
    -(if k = 0 then mobiusNeg2D (conjEps2D ε (radZoom2D 42 u)) else mobiusPos2D (conjEps2D ε (radZoom2D 42 u)))
  let ψ_inv : Fin 2 → Euc2 → Euc2 := fun k z =>
    radZoomInv2D 42 (conjEps2D ε (if k = 0 then mobiusNeg2D (-z) else mobiusPos2DInv (-z)))
  have hψ_le1 : ∀ (k : Fin 2) (u : Euc2), ‖u‖ ≤ 1 → ‖ψ k u‖ ≤ 1 := fun k u hu => by
    have hr1 : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by
      rw [p1bStep3_conjEps2D_norm hε]; exact (radZoom2D_norm_le_one_iff ha42 u).mpr hu
    dsimp only [ψ]; rw [norm_neg]; split_ifs
    · exact (DiscAuto2D.mobiusNeg.norm_le_one_iff _ (by linarith)).mpr hr1
    · exact (DiscAuto2D.mobiusPos.norm_le_one_iff _ (by linarith)).mpr hr1
  have hψ_leftInv : ∀ (k : Fin 2) (u : Euc2), ‖u‖ ≤ 1 → ψ_inv k (ψ k u) = u := fun k u hu => by
    have hr1 : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by
      rw [p1bStep3_conjEps2D_norm hε]; exact (radZoom2D_norm_le_one_iff ha42 u).mpr hu
    dsimp only [ψ_inv, ψ]; rw [neg_neg]
    split_ifs
    · rw [mobiusNeg2D_invol (by linarith), p1bStep3_conjEps2D_invol hε, radZoom2D_leftInv ha42]
    · rw [mobiusPos2D_leftInv (by linarith), p1bStep3_conjEps2D_invol hε, radZoom2D_leftInv ha42]
  have hψ_collar_gt : ∀ (k : Fin 2) (u : Euc2), 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → 1 / 3 < ‖ψ k u‖ := fun k u hlo hhi => by
    have hr_gt : 19 / 20 < ‖radZoom2D 42 u‖ := radZoom2D_norm_gt_of_ge_half (by norm_num) (by norm_num) ha42 ha42_ge hlo
    have hr_le : ‖radZoom2D 42 u‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha42 u).mpr hhi
    have hc_gt : 19 / 20 ≤ ‖conjEps2D ε (radZoom2D 42 u)‖ := by rw [p1bStep3_conjEps2D_norm hε]; exact hr_gt.le
    have hc_le : ‖conjEps2D ε (radZoom2D 42 u)‖ ≤ 1 := by rw [p1bStep3_conjEps2D_norm hε]; exact hr_le
    dsimp only [ψ]; rw [norm_neg]; split_ifs
    · exact mobiusNeg2D_norm_gt_third_of_ge hc_gt hc_le
    · exact mobiusPos2D_norm_gt_third_of_ge hc_gt hc_le
  let mkRawH : Fin 2 → StandardHandle → StandardHandle := fun k p =>
    (⟨ψ k p.1.1, mem_closedBall_zero_iff.mpr (hψ_le1 k p.1.1 (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  have hD0_framing : ∀ p : StandardHandle, D0.disc.framing p = D_neg_raw.disc.framing (mkRawH 0 p) := fun _ => rfl
  have hD1_framing : ∀ p : StandardHandle, D1.disc.framing p = D_pos_raw.disc.framing (mkRawH 1 p) := fun _ => rfl
  have hDk_core_inj : ∀ k : Fin 2, Function.Injective (D_k k).disc.core := fun k x y hEq => by
    fin_cases k
    · have h1 := hDn_core_inj ((hD0_framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
        (hEq.trans (hD0_framing (y, ⟨0, mem_closedBall_self zero_le_one⟩))))
      have hψ := congrArg Subtype.val h1
      exact Subtype.ext (by
        have := congrArg (ψ_inv 0) hψ
        rwa [hψ_leftInv 0 _ (mem_closedBall_zero_iff.mp x.2), hψ_leftInv 0 _ (mem_closedBall_zero_iff.mp y.2)] at this)
    · have h1 := hDp_core_inj ((hD1_framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
        (hEq.trans (hD1_framing (y, ⟨0, mem_closedBall_self zero_le_one⟩))))
      have hψ := congrArg Subtype.val h1
      exact Subtype.ext (by
        have := congrArg (ψ_inv 1) hψ
        rwa [hψ_leftInv 1 _ (mem_closedBall_zero_iff.mp x.2), hψ_leftInv 1 _ (mem_closedBall_zero_iff.mp y.2)] at this)
  have hDk_disj : Pairwise fun k l : Fin 2 => Disjoint (Set.range (D_k k).disc.framing) (Set.range (D_k l).disc.framing) := by
    intro k l hkl; fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact hraw_disj_all.mono (by rintro _ ⟨p, rfl⟩; exact ⟨mkRawH 0 p, (hD0_framing p).symm⟩)
        (by rintro _ ⟨p, rfl⟩; exact ⟨mkRawH 1 p, (hD1_framing p).symm⟩)
    · exact hraw_disj_all.symm.mono (by rintro _ ⟨p, rfl⟩; exact ⟨mkRawH 1 p, (hD1_framing p).symm⟩)
        (by rintro _ ⟨p, rfl⟩; exact ⟨mkRawH 0 p, (hD0_framing p).symm⟩)
    · exact absurd rfl hkl
  let F_M : Euc4 → M := S.torusMap j ∘ F_base
  let U_M : Set Euc4 := U_base ∩ F_base ⁻¹' (S.torusOpenDom j)
  have hUM_open : IsOpen U_M := hFbase_cd.continuousOn.isOpen_inter_preimage hUbase_open (S.isOpen_torusOpenDom j)
  have hFM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_M U_M :=
    (S.contMDiffOn_torusMap j).comp (hFbase_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFM_bij : ∀ z ∈ U_M, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_M z) ∘ F_M) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (F_base z)) ∘ S.torusMap j) (F_base z) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.torusMap j (F_base z))) (S.torusMap j (F_base z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (F_base z) hcd)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ F_base z := (hFbase_cd.contDiffAt (hUbase_open.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (F_base z)) ∘ S.torusMap j) ∘ F_base) z)
    rw [fderiv_comp z h1 h2]
    exact (S.bij_fderiv_torusMap j (F_base z) hz.2).comp (hFbase_bij z hz.1)
  have hPeq : {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖} =
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖} := by
    ext p; constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ k; fin_cases k <;> assumption
  have hFM_dom : handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖} ⊆ U_M := by
    rw [hPeq]; intro z hz; exact ⟨hPpants_sub hz, hW_sub_dom (hFbase_phi78 z hz).1⟩
  have hFM_inj : Set.InjOn F_M (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}) := by
    rw [hPeq]; intro z₁ hz₁ z₂ hz₂ hEq
    exact hFbase_inj hz₁ hz₂ (htor_injW (hFbase_phi78 z₁ hz₁).1 (hFbase_phi78 z₂ hz₂).1 hEq)
  have hFM_K : Disjoint (F_M '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖})) K := by
    rw [hPeq, Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyK
    rcases hFbase_img z hz with hT | hV
    · exact Set.disjoint_left.mp S.toThickened.disjoint_K (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)) hyK
    · exact Set.disjoint_left.mp hVamb_K hV.1 hyK
  have hD_open_disj : ∀ k : Fin 2,
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_M '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin 2, r l ≤ ‖(p.1 : Euc2) - c l‖})) := fun k => by
    rw [hPeq, Set.disjoint_left]; rintro y hyD ⟨z, hzP, hyEq⟩
    have hD_sub : y ∈ (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
      fin_cases k
      · change y ∈ D0.disc.framing '' _ at hyD; dsimp only [D0, D0_pre] at hyD
        rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
          SmoothCap4D.reparamDiscAuto_open_eq] at hyD; exact hDn_openW hyD
      · change y ∈ D1.disc.framing '' _ at hyD; dsimp only [D1, D1_pre] at hyD
        rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
          SmoothCap4D.reparamDiscAuto_open_eq] at hyD; exact hDp_openW hyD
    rcases hD_sub with ⟨w, hw, hwEq⟩ | hCA'
    · have hwEq' : w = F_base z := htor_injW hw.1 (hFbase_phi78 z hzP).1 (hwEq.trans hyEq.symm)
      have hlt : (torusThickInvPhi w) 0 < 7 / 8 := hw.2.2
      rw [hwEq'] at hlt; linarith [(hFbase_phi78 z hzP).2.2]
    · rcases hFbase_img z hzP with hT | hVp
      · exact Set.disjoint_left.mp hCA_disj hCA' (by rw [← hyEq, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩))
      · rcases hCA' with ⟨p, _, hpEq⟩; exact hVp.2 ⟨p, hpEq.trans hyEq.symm⟩
  have hDk_col_inj : ∀ (k : Fin 2) (p q : StandardHandle),
      1 / 2 ≤ ‖(p.1 : Euc2)‖ → (D_k k).disc.framing p = (D_k k).disc.framing q → p = q := fun k p q hp hEq => by
    have hgt := hψ_collar_gt k p.1.1 hp (mem_closedBall_zero_iff.mp p.1.2)
    fin_cases k
    · change D0.disc.framing p = D0.disc.framing q at hEq; rw [hD0_framing p, hD0_framing q] at hEq
      have hpair := hDn_col (mkRawH 0 p) (mkRawH 0 q) hgt.le hEq
      have hu : p.1.1 = q.1.1 := by
        have := congrArg (ψ_inv 0) (congrArg Subtype.val (Prod.mk.inj hpair).1)
        rwa [hψ_leftInv 0 _ (mem_closedBall_zero_iff.mp p.1.2), hψ_leftInv 0 _ (mem_closedBall_zero_iff.mp q.1.2)] at this
      exact Prod.ext (Subtype.ext hu) (Prod.mk.inj hpair).2
    · change D1.disc.framing p = D1.disc.framing q at hEq; rw [hD1_framing p, hD1_framing q] at hEq
      have hpair := hDp_col (mkRawH 1 p) (mkRawH 1 q) hgt.le hEq
      have hu : p.1.1 = q.1.1 := by
        have := congrArg (ψ_inv 1) (congrArg Subtype.val (Prod.mk.inj hpair).1)
        rwa [hψ_leftInv 1 _ (mem_closedBall_zero_iff.mp p.1.2), hψ_leftInv 1 _ (mem_closedBall_zero_iff.mp q.1.2)] at this
      exact Prod.ext (Subtype.ext hu) (Prod.mk.inj hpair).2
  have hcr_pos : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> simp [r]
  have hcr_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · change ‖pantsHoleNeg‖ + 1 / 6 < 1
      have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
      nlinarith [norm_nonneg pantsHoleNeg]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith [norm_nonneg pantsHolePos32]
  have hcr_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := by
    have hsep : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith [norm_nonneg (pantsHoleNeg - pantsHolePos32)]
    intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · change (1 / 6 : ℝ) + 3 / 10 < ‖pantsHoleNeg - pantsHolePos32‖; linarith
    · change (3 / 10 : ℝ) + 1 / 6 < ‖pantsHolePos32 - pantsHoleNeg‖; rw [norm_sub_rev]; linarith
    · exact absurd rfl hne
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_M (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    fin_cases k
    · change b_neg_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusNeg.attachingCoord
        ((DiscAuto2D.conjEps hε).attachingCoord p))) = S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)))
      rw [hb_neg_raw, hFbase_neg p]; rfl
    · change b_pos_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusPos.attachingCoord
        ((DiscAuto2D.conjEps hε).attachingCoord p))) = S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)))
      rw [hb_pos_raw, hFbase_pos p]; rfl
  -- Separate `range (D_k 0).disc.framing` and `range (D_k 1).disc.framing` via `exists_pairwise_disjoint_open_nhds_of_compact`!
  obtain ⟨V_sep, hVsep_open, hDk_Vsep, _, hVsep_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact (fun k : Fin 2 => Set.range (D_k k).disc.framing)
      Set.univ isOpen_univ (fun k => isCompact_range (D_k k).disc.framing.continuous) (fun _ => subset_univ _) hDk_disj
  let V_k : Fin 2 → Set M := fun k => V_int ∩ V_sep k
  have hVk_open : ∀ k, IsOpen (V_k k) := fun k => hVint_open.inter (hVsep_open k)
  have hVk_seam : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_k k := fun k => by
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, hDk_Vsep k ⟨p.1, (D_k k).disc.agrees_boundary p⟩⟩
    rw [hb_k_eq k p]; fin_cases k
    · change S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1))) ∈ V_int; rw [hFbase_neg p]
      have hθ1 : ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1))‖ = 1 := by
        rw [norm_neg]; exact mobiusNeg2D_norm_eq_one_of (by rw [p1bStep3_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
      have hφ1 : ‖chordS1 ((-1) * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
      have htor : torusThickMap (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) (chordS1 ((-1) * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
          ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖], mem_univ _⟩, rfl⟩
      have hinv := torusThickInv_leftInverse hθ1 hφ1 (mem_closedBall_zero_iff.mp p.1.2.2)
      exact ⟨hVamb_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor (by
        rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖])⟩
    · change S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1))) ∈ V_int; rw [hFbase_pos p]
      have hθ1 : ‖-(mobiusPos2D (conjEps2D ε p.1.1.1))‖ = 1 := by
        rw [norm_neg]; exact mobiusPos2D_norm_eq_one_of (by rw [p1bStep3_conjEps2D_norm hε, mem_sphere_zero_iff_norm.mp p.2])
      have hφ1 : ‖chordS1 (1 * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
      have htor : torusThickMap (-(mobiusPos2D (conjEps2D ε p.1.1.1))) (chordS1 (1 * (1 / 2))) p.1.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
          ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖], mem_univ _⟩, rfl⟩
      have hinv := torusThickInv_leftInverse hθ1 hφ1 (mem_closedBall_zero_iff.mp p.1.2.2)
      exact ⟨hVamb_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor (by
        rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖])⟩
  obtain ⟨D0_glued, _, _, _, _, hD_rng, hD_core_ev, hD_noncore_inj⟩ :=
    glueCapsIntoPuncturedBase4D_exact c r hcr_pos hcr_in hcr_disj
      F_M U_M hUM_open hFM_cd hFM_bij hFM_dom hFM_inj hFM_K
      (fun p => (hFbase_outer p).trans (hb_seam p).symm)
      b_k hb_k_eq D_k hD_open_disj hDk_col_inj (fun k l hkl => (hDk_disj hkl).mono_left (image_subset_range _ _))
      V_k hVk_open hVk_seam (fun k => hVint_K.mono_left inter_subset_left)
      (fun k l hkl => (hVsep_pw hkl).mono inter_subset_right inter_subset_right)
      (fun k l hkl => (hVsep_pw hkl).mono inter_subset_right (hDk_Vsep l))
  -- Core injectivity of `D0_glued`:
  have hD_core_inj : Function.Injective D0_glued.disc.core := by
    intro u₁ u₂ hEq
    by_cases h1 : ∀ k : Fin 2, (1 / 2) * r k ≤ ‖(u₁ : Euc2) - c k‖
    · exact (Prod.mk.inj (hD_noncore_inj (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
        (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) h1 hEq)).1
    · by_cases h2 : ∀ k : Fin 2, (1 / 2) * r k ≤ ‖(u₂ : Euc2) - c k‖
      · exact ((Prod.mk.inj (hD_noncore_inj (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
          (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) h2 hEq.symm)).1).symm
      · push Not at h1 h2; rcases h1 with ⟨k₁, hk₁⟩; rcases h2 with ⟨k₂, hk₂⟩
        have he1 := (hD_core_ev k₁ (euc2ProdToEuc4 (u₁.1, 0))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hk₁) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
        have he2 := (hD_core_ev k₂ (euc2ProdToEuc4 (u₂.1, 0))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hk₂) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
        have hw1 : (r k₁)⁻¹ • (u₁.1 - c k₁) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hcr_pos k₁).le),
            inv_mul_le_iff₀ (hcr_pos k₁)]; linarith only [hk₁, hcr_pos k₁]
        have hw2 : (r k₂)⁻¹ • (u₂.1 - c k₂) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hcr_pos k₂).le),
            inv_mul_le_iff₀ (hcr_pos k₂)]; linarith only [hk₂, hcr_pos k₂]
        have hEq' : (D_k k₁).disc.core ⟨_, hw1⟩ = (D_k k₂).disc.core ⟨_, hw2⟩ := by
          have hs1 : D0_glued.disc.core u₁ = (D_k k₁).disc.core ⟨_, hw1⟩ := by
            change D0_glued.disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
              (D_k k₁).disc.framing (⟨_, hw1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
            rw [← D0_glued.disc.extMap_eq, ← (D_k k₁).disc.extMap_eq]
            simpa [handleToEuc4, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using he1
          have hs2 : D0_glued.disc.core u₂ = (D_k k₂).disc.core ⟨_, hw2⟩ := by
            change D0_glued.disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) =
              (D_k k₂).disc.framing (⟨_, hw2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
            rw [← D0_glued.disc.extMap_eq, ← (D_k k₂).disc.extMap_eq]
            simpa [handleToEuc4, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using he2
          exact hs1.symm.trans (hEq.trans hs2)
        have hkk : k₁ = k₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hDk_disj hne) ((D_k k₁).disc.range_core_subset ⟨_, rfl⟩)
            ((D_k k₂).disc.range_core_subset ⟨_, hEq'.symm⟩)
        subst hkk
        have hwEq : (r k₁)⁻¹ • (u₁.1 - c k₁) = (r k₁)⁻¹ • (u₂.1 - c k₁) := congrArg Subtype.val (hDk_core_inj k₁ hEq')
        have hsub := smul_right_injective Euc2 (inv_ne_zero (hcr_pos k₁).ne') hwEq
        exact Subtype.ext (sub_left_inj.mp hsub)
  -- Upgrade to globally framing-injective `D`!
  obtain ⟨D, _, _, _, hD_sub_rng, hD_sub_open, hD_inj⟩ := p1bStep3_embedded_framing_of_core_inj D0_glued hD_core_inj
  have hDk_rng_sub : ∀ k : Fin 2, Set.range (D_k k).disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_int := fun k => by
    fin_cases k
    · change Set.range D0.disc.framing ⊆ _; dsimp only [D0, D0_pre]
      rw [SmoothCap4D.radZoom_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq]; exact hDn_rng
    · change Set.range D1.disc.framing ⊆ _; dsimp only [D1, D1_pre]
      rw [SmoothCap4D.radZoom_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq]; exact hDp_rng
  have hD_rng_final : Set.range D.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb := by
    intro y hy
    rcases hD_rng (hD_sub_rng hy) with (hB | hDk) | hV
    · rw [hPeq] at hB; rcases hB with ⟨z, hzP, rfl⟩
      rcases hFbase_img z hzP with hT | hVp
      · exact Or.inl (Or.inl hT)
      · exact Or.inr hVp.1
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      rcases hDk_rng_sub k hk with (hT | hC) | hVi
      · exact Or.inl (Or.inl hT)
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hVi.1
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩; exact Or.inr hk.1.1
  have hD_open_disj_base : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) K_base_M := by
    rw [Set.disjoint_left]; intro y hy hyB
    have hy0 := hD_sub_open hy
    have hnb : y ∉ Set.range b_seam.map := Set.disjoint_left.mp D0_glued.open_disj_bdy hy0
    rcases hD_rng (image_subset_range _ _ hy0) with (hB | hDk) | hV
    · rw [hPeq] at hB; rcases hB with ⟨_, ⟨p, hpP, rfl⟩, rfl⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact hFbase_not_base p hpP hlt hyB
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact hnb ⟨q, ((hFbase_outer q).trans (hb_seam q).symm).symm⟩
    · rcases mem_iUnion.mp hDk with ⟨k, ⟨p, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · have hyOpen : (D_k k).disc.framing p ∈
            (S.torusMap j '' (modelPuncturedTorus4D ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
            V_int ∪ (C_A.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) := by
          have hm : (D_k k).disc.framing p ∈ (D_k k).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
            ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
          fin_cases k
          · change D0.disc.framing p ∈ D0.disc.framing '' _ at hm; dsimp only [D0, D0_pre] at hm
            rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
              SmoothCap4D.reparamDiscAuto_open_eq] at hm; exact hDn_openM hm
          · change D1.disc.framing p ∈ D1.disc.framing '' _ at hm; dsimp only [D1, D1_pre] at hm
            rw [SmoothCap4D.radZoom_open_eq, SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
              SmoothCap4D.reparamDiscAuto_open_eq] at hm; exact hDp_openM hm
        rcases hyOpen with (⟨w, ⟨hw_tor, _, hw_lt⟩, hwEq⟩ | hVi) | hCA'
        · have hw_phi1 : ‖torusThickInvPhi w‖ = 1 := by
            rcases hw_tor with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
            rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
              (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.1]
            exact mem_sphere_zero_iff_norm.mp φ.2
          have hgt16 : 1 / 16 < ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 := by
            have hsq : ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 = 2 - 2 * (torusThickInvPhi w) 0 := by
              rw [euc2_norm_sq_expand]
              simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
              have hs := euc2_norm_sq_expand (torusThickInvPhi w); rw [hw_phi1] at hs; nlinarith
            nlinarith [sq_nonneg ‖torusThickInvTheta w - torusBaseE0‖, show (torusThickInvPhi w) 0 < 7 / 8 from hw_lt]
          exact torusMap_not_mem_base_of_punct_gt S j hw_tor hgt16 (hwEq.symm ▸ hyB)
        · exact hVi.2 hyB
        · exact Set.disjoint_left.mp hCA_disj hCA' (by rw [S.thickening_eq]; exact Or.inl hyB)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact (hVk_seam k ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((D_k k).disc.agrees_boundary _).symm⟩).1.2 hyB
    · rcases mem_iUnion.mp hV with ⟨k, hk⟩; exact hk.1.2 hyB
  exact ⟨D, hD_rng_final, hD_open_disj_base, hD_inj⟩

set_option maxHeartbeats 1200000 in
/-- **Embedded Smooth Asymmetric Surface-Stage Contraction along the A-Side (`p1bStep3_asymContract_embedded_4d`)**:
Given any positive-genus `S : SmoothModelSurfaceStage4D b` with pairwise-disjoint EMBEDDED `A`-caps
`C_A j` (`Function.Injective (C_A j).disc.framing`), contracts `S` asymmetrically into an
**EMBEDDED** `SmoothCap4D b` (`Function.Injective C.disc.framing`) inside
`S.toThickened.thickening ∪ ⋃ j, range (C_A j).disc.framing ∪ V_amb`, agreeing with `S.baseMap` near `S¹`! -/
theorem p1bStep3_asymContract_embedded_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (hCA_pw : Pairwise fun j l : Fin S.toThickened.genus =>
      Disjoint (Set.range (C_A j).disc.framing) (Set.range (C_A l).disc.framing))
    (hCA_inj : ∀ j : Fin S.toThickened.genus, Function.Injective (C_A j).disc.framing)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        S.toThickened.thickening ∪ (⋃ j : Fin S.toThickened.genus, Set.range (C_A j).disc.framing) ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb ∧
      Function.Injective C.disc.framing := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hb_closed : IsClosed (Set.range b.map) := (isCompact_range b.isEmbedding.continuous).isClosed
  let V_nb : Set M := V_amb ∩ (Set.range b.map)ᶜ
  have hVnb_open : IsOpen V_nb := hVamb_open.inter hb_closed.isOpen_compl
  have hVnb_K : Disjoint V_nb K := hVamb_K.mono_left inter_subset_left
  have hVnb_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_nb := fun j y hy =>
    ⟨hVamb_tor j hy, Set.disjoint_left.mp (torusMap_disjoint_bdy S j) hy⟩
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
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
  let K_j : Fin g → Set M := fun j => (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range (C_A j).disc.framing
  have hKj_cpt : ∀ j : Fin g, IsCompact (K_j j) := fun j =>
    (htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))).union
      (isCompact_range (C_A j).disc.framing.continuous)
  have hKj_pw : Pairwise fun j l : Fin g => Disjoint (K_j j) (K_j l) := by
    intro j l hjl
    have hT_disj_C : ∀ (a c : Fin g), a ≠ c →
        Disjoint (S.torusMap a '' modelPuncturedTorus4D) (Set.range (C_A c).disc.framing) := fun a c hac => by
      rw [Set.disjoint_left]; rintro y hyT ⟨p, hpEq⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp (hCA_disj c) ⟨p, mem_ball_zero_iff.mpr hlt, hpEq⟩
          (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨a, hyT⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A c).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Set.disjoint_left.mp (S.torus_pw_disjoint hac) hyT
          ((S.basisA_subset_bdry c ⟨_, (hpEq.symm.trans hmem).symm⟩).1)
    exact Disjoint.union_left (Disjoint.union_right (S.torus_pw_disjoint hjl) (hT_disj_C j l hjl))
      (Disjoint.union_right (hT_disj_C l j hjl.symm).symm (hCA_pw hjl))
  obtain ⟨U_sep, hUsep_open, hKj_sub_Usep, _, hUsep_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact K_j Set.univ isOpen_univ hKj_cpt (fun _ => subset_univ _) hKj_pw
  let V_j : Fin g → Set M := fun j => V_nb ∩ U_sep j
  have hVj_open : ∀ j : Fin g, IsOpen (V_j j) := fun j => hVnb_open.inter (hUsep_open j)
  have hVj_K : ∀ j : Fin g, Disjoint (V_j j) K := fun j => hVnb_K.mono_left inter_subset_left
  have hVj_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_j j := fun j y hy =>
    ⟨hVnb_tor j hy, hKj_sub_Usep j (Or.inl hy)⟩
  have hVj_pw : Pairwise fun j l : Fin g => Disjoint (V_j j) (V_j l) := fun j l hjl =>
    (hUsep_pw hjl).mono inter_subset_right inter_subset_right
  have hps_base : ∀ (j : Fin g) (p : attachingRegion), punctureSeamMap g hg j p ∈ puncturedDiscBase g hg := fun j p => by
    intro k
    by_cases hkj : k = j
    · subst hkj
      change punctureRadius g ≤ ‖(punctureCenter g k + punctureRadius g • p.1.1.1) - punctureCenter g k‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg).le,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    · have hge1 : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
        have hne : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcoord : |(punctureCenter g k - punctureCenter g j) 0| ≤ ‖punctureCenter g k - punctureCenter g j‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      have hsub0 : (punctureCenter g k - punctureCenter g j) 0 = ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
        simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
      rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
      have h1 : 1 / (4 * (g : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (g : ℝ)) :=
        div_le_div_of_nonneg_right hge1 (by positivity)
      have h2 : 2 * punctureRadius g < 1 / (4 * (g : ℝ)) := by
        unfold punctureRadius
        rw [show (2 : ℝ) * (1 / (16 * (g : ℝ))) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have hrad : ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ = punctureRadius g := by
        change ‖(punctureCenter g j + punctureRadius g • p.1.1.1) - punctureCenter g j‖ = _
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg).le,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have htri : ‖punctureCenter g k - punctureCenter g j‖ ≤
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g k‖ +
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ := by
        rw [show punctureCenter g k - punctureCenter g j =
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g j) -
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      linarith
  have hmk_seam : ∀ j : Fin g, ∃ b_j : FramedDiskBoundary M K,
      ∀ p : attachingRegion,
        b_j.map p = S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1)) := fun j => by
    have haff : ∀ p : attachingRegion,
        affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) = handleToEuc4 (punctureSeamMap g hg j p) :=
      fun p => by simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcont : Continuous (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) :=
      (S.contMDiffOn_baseMap).continuousOn.comp_continuous
        ((contDiff_affDisc4D _ _).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
        fun p => by rw [haff p]; exact S.base_subset_dom ⟨_, hps_base j p, rfl⟩
    have hinj : Function.Injective (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) := fun p₁ p₂ hEq => by
      dsimp only at hEq; rw [haff p₁, haff p₂] at hEq
      have h2 := isEmbedding_handleToEuc4.injective (S.injOn_base ⟨_, hps_base j p₁, rfl⟩ ⟨_, hps_base j p₂, rfl⟩ hEq)
      have h3 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) h2
      have h4 := congrArg Prod.snd h2
      dsimp only [punctureSeamMap] at h3 h4
      exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective Euc2 (punctureRadius_pos hg).ne' (add_left_cancel h3))) h4)
    refine ⟨{ map := fun p => S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))
              isEmbedding := (hcont.isClosedEmbedding hinj).isEmbedding
              disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
                rintro _ ⟨p, rfl⟩; dsimp only; rw [haff p, S.thickening_eq]; exact Or.inl ⟨_, ⟨_, hps_base j p, rfl⟩, rfl⟩) }, fun _ => rfl⟩
  choose b_seam hb_seam using hmk_seam
  choose D_h hDh_rng hDh_disj hDh_inj using fun j : Fin g =>
    p1bStep3_contractPuncturedTorusA_embedded S j (C_A j) (hCA_disj j) (hCA_inj j)
      (b_seam j) (hb_seam j) (V_j j) (hVj_open j) (hVj_tor j) (hVj_K j)
  have hDh_sub_Usep : ∀ j : Fin g, Set.range (D_h j).disc.framing ⊆ U_sep j := fun j y hy => by
    rcases hDh_rng j hy with (hT | hC) | hV
    · exact hKj_sub_Usep j (Or.inl hT)
    · exact hKj_sub_Usep j (Or.inr hC)
    · exact hV.2
  have hDh_pw : Pairwise fun j l : Fin g =>
      Disjoint (Set.range (D_h j).disc.framing) (Set.range (D_h l).disc.framing) := fun j l hjl =>
    (hUsep_pw hjl).mono (hDh_sub_Usep j) (hDh_sub_Usep l)
  have hVj_disj_other : ∀ j l : Fin g, j ≠ l → Disjoint (V_j j) (Set.range (D_h l).disc.framing) := fun j l hjl =>
    (hUsep_pw hjl).mono inter_subset_right (hDh_sub_Usep l)
  have hcr_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 := fun j => by
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg j; linarith
  have hcr_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff_ge : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      have hne_val : (j₁.1 : ℕ) ≠ j₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hcoord : |(punctureCenter g j₁ - punctureCenter g j₂) 0| ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
    have hsub0 : (punctureCenter g j₁ - punctureCenter g j₂) 0 = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (4 * (g : ℝ)) := by
      simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
    rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
    have h1 : 1 / (4 * (g : ℝ)) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| / (4 * (g : ℝ)) :=
      div_le_div_of_nonneg_right hdiff_ge (by positivity)
    have h2 : 2 * punctureRadius g < 1 / (4 * (g : ℝ)) := by
      unfold punctureRadius
      rw [show (2 : ℝ) * (1 / (16 * (g : ℝ))) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hVj_seam : ∀ j : Fin g, Set.range (b_seam j).map ⊆ V_j j := fun j => by
    rintro _ ⟨p, rfl⟩
    have hmem : (b_seam j).map p ∈ S.torusMap j '' modelPuncturedTorus4D := by
      rw [hb_seam j p]
      have haff : affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
          handleToEuc4 (punctureSeamMap g hg j p) := by
        simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [haff, S.seam_glue j p]
      exact ⟨_, ⟨((S.seamParam j ⟨p.1.1.1, p.2⟩).1, p.1.2), ⟨le_of_eq (S.seamParam j ⟨p.1.1.1, p.2⟩).2.symm, mem_univ _⟩, rfl⟩, rfl⟩
    exact hVj_tor j hmem
  have hbase_K : Disjoint (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) K :=
    S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact subset_union_left)
  obtain ⟨C₀, ε_col, _, hε_in, hC0_far, hC0_rng, hC0_core_ev, hC0_noncore_inj⟩ :=
    glueCapsIntoPuncturedBase4D_exact (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => punctureRadius_pos hg) hcr_in hcr_disj
      S.baseMap S.baseOpenDom S.isOpen_baseOpenDom S.contMDiffOn_baseMap S.bij_fderiv_baseMap
      S.base_subset_dom S.injOn_base hbase_K S.agrees_b
      b_seam hb_seam D_h hDh_disj (fun j _ _ _ h => hDh_inj j h)
      (fun j l hjl => (hDh_pw hjl).mono_left (image_subset_range _ _))
      V_j hVj_open hVj_seam hVj_K hVj_pw hVj_disj_other
  have hC0_core_inj : Function.Injective C₀.disc.core := by
    intro u₁ u₂ hEq
    by_cases h1 : ∀ j : Fin g, (1 / 2) * punctureRadius g ≤ ‖(u₁ : Euc2) - punctureCenter g j‖
    · exact (Prod.mk.inj (hC0_noncore_inj (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
        (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) h1 hEq)).1
    · by_cases h2 : ∀ j : Fin g, (1 / 2) * punctureRadius g ≤ ‖(u₂ : Euc2) - punctureCenter g j‖
      · exact ((Prod.mk.inj (hC0_noncore_inj (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
          (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) h2 hEq.symm)).1).symm
      · push Not at h1 h2; rcases h1 with ⟨j₁, hj₁⟩; rcases h2 with ⟨j₂, hj₂⟩
        have hrp := punctureRadius_pos hg
        have he1 := (hC0_core_ev j₁ (euc2ProdToEuc4 (u₁.1, 0))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hj₁) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
        have he2 := (hC0_core_ev j₂ (euc2ProdToEuc4 (u₂.1, 0))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hj₂) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])).self_of_nhds
        have hw1 : (punctureRadius g)⁻¹ • (u₁.1 - punctureCenter g j₁) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),
            inv_mul_le_iff₀ hrp]; linarith only [hj₁, hrp]
        have hw2 : (punctureRadius g)⁻¹ • (u₂.1 - punctureCenter g j₂) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),
            inv_mul_le_iff₀ hrp]; linarith only [hj₂, hrp]
        have hEq' : (D_h j₁).disc.core ⟨_, hw1⟩ = (D_h j₂).disc.core ⟨_, hw2⟩ := by
          have hs1 : C₀.disc.core u₁ = (D_h j₁).disc.core ⟨_, hw1⟩ := by
            change C₀.disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
              (D_h j₁).disc.framing (⟨_, hw1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
            rw [← C₀.disc.extMap_eq, ← (D_h j₁).disc.extMap_eq]
            simpa [handleToEuc4, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using he1
          have hs2 : C₀.disc.core u₂ = (D_h j₂).disc.core ⟨_, hw2⟩ := by
            change C₀.disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) =
              (D_h j₂).disc.framing (⟨_, hw2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
            rw [← C₀.disc.extMap_eq, ← (D_h j₂).disc.extMap_eq]
            simpa [handleToEuc4, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using he2
          exact hs1.symm.trans (hEq.trans hs2)
        have hjj : j₁ = j₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hDh_pw hne) ((D_h j₁).disc.range_core_subset ⟨_, rfl⟩)
            ((D_h j₂).disc.range_core_subset ⟨_, hEq'.symm⟩)
        subst hjj
        have hfrEq : (D_h j₁).disc.framing (⟨_, hw1⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (D_h j₁).disc.framing (⟨_, hw2⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := hEq'
        have hwEq : (punctureRadius g)⁻¹ • (u₁.1 - punctureCenter g j₁) =
            (punctureRadius g)⁻¹ • (u₂.1 - punctureCenter g j₁) := congrArg (fun p : StandardHandle => p.1.1) (hDh_inj j₁ hfrEq)
        exact Subtype.ext (sub_left_inj.mp (smul_right_injective Euc2 (inv_ne_zero hrp.ne') hwEq))
  obtain ⟨C, r_thin, hrthin_lt, hC_col_thin, hC_sub_rng, hC_sub_open, hC_inj⟩ :=
    p1bStep3_embedded_framing_of_core_inj C₀ hC0_core_inj
  have hC0_rng' : Set.range C₀.disc.framing ⊆
      S.toThickened.thickening ∪ (⋃ j : Fin g, Set.range (C_A j).disc.framing) ∪ V_amb := by
    intro y hy
    rcases hC0_rng hy with (hB | hD) | hV
    · exact Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inl hB))
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      rcases hDh_rng j hj with (hT | hCA) | hVi
      · exact Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCA⟩))
      · exact Or.inr hVi.1.1
    · rcases mem_iUnion.mp hV with ⟨j, hj⟩; exact Or.inr hj.1.1
  have hC_open' : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.toThickened.thickening \ Set.range b.map) ∪
        (⋃ j : Fin g, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ V_amb := by
    intro y hy
    have hy_nb : y ∉ Set.range b.map := Set.disjoint_left.mp C.open_disj_bdy hy
    rcases hC0_rng' (hC_sub_rng (image_subset_range _ _ hy)) with (hTh | hCA) | hV
    · exact Or.inl (Or.inl ⟨hTh, hy_nb⟩)
    · rcases mem_iUnion.mp hCA with ⟨j, ⟨p, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor j ((S.basisA_subset_bdry j ⟨_, hmem.symm⟩).1))
    · exact Or.inr hV
  let sR : Finset ℝ := Finset.univ.image fun j : Fin g => ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g
  have hsR_ne : sR.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let r_col0 : ℝ := sR.max' hsR_ne
  have hrcol0_lt : r_col0 < 1 := by
    dsimp only [r_col0]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hε_in j
  refine ⟨C, max r_col0 r_thin, max_lt hrcol0_lt hrthin_lt, fun p hp => ?_,
    hC_sub_rng.trans hC0_rng', hC_open', hC_inj⟩
  rw [hC_col_thin p ((le_max_right _ _).trans hp)]
  refine hC0_far p fun j => ?_
  have hj_le : ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g ≤ r_col0 :=
    Finset.le_max' sR _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have htri : ‖(p.1 : Euc2)‖ ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ + ‖punctureCenter g j‖ := by
    simpa [sub_add_cancel] using norm_add_le ((p.1 : Euc2) - punctureCenter g j) (punctureCenter g j)
  linarith [(le_max_left _ _).trans hp]

/-- Symmetric companion along the `B`-side via `S.swapBasis`! -/
theorem p1bStep3_asymContractB_embedded_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (hCB_pw : Pairwise fun j l : Fin S.toThickened.genus =>
      Disjoint (Set.range (C_B j).disc.framing) (Set.range (C_B l).disc.framing))
    (hCB_inj : ∀ j : Fin S.toThickened.genus, Function.Injective (C_B j).disc.framing)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        S.toThickened.thickening ∪ (⋃ j : Fin S.toThickened.genus, Set.range (C_B j).disc.framing) ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb ∧
      Function.Injective C.disc.framing :=
  p1bStep3_asymContract_embedded_4d S.swapBasis C_B hCB_disj hCB_pw hCB_inj V_amb hVamb_open
    (fun j => by
      change (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorus4D ⊆ V_amb
      rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
      exact hVamb_tor j)
    hVamb_K

end EmbeddedAsymContract

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_embedded_framing_of_core_inj
#print axioms Poincare4DModern.Core.p1bStep3_asymContract_embedded_4d
#print axioms Poincare4DModern.Core.p1bStep3_asymContractB_embedded_4d
