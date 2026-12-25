import Submission.P4D.Port436
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_04B_Stage2AttachSliceExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# An attaching-slice exit at prescribed collar width

The free radius in the Euclidean seam inversion in BdyV2_04B can also be bounded
by a positive caller-supplied width. All bounds of the signed exit and the
disjointness conclusion for the cylinder are retained.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

open private bdyV2E0 bdyV2E1 bdyV2E2 bdyV2E3 bdyV2SeamK0 bdyV2_euc4_proj_cd bdyV2_isCompact_seamK0 bdyV2_mem_thickening_seamK0 bdyV2_torusThickMap_sub_v_norm bdyV2_seam_fderiv_cols bdyV2_seam_slice_euc4 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_04B_Stage2AttachSliceExit4D

set_option maxHeartbeats 800000 in
theorem cdxAstraV3B_attach_slice_exit_bounded
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (isB ancPos : Bool) {width : ℝ} (hwidth : 0 < width)
    {G_tor : Euc4 → M} {U_tor : Set Euc4}
    (hUtor_open : IsOpen U_tor)
    (hTor_dom : modelPuncturedTorus4D ⊆ U_tor)
    (hTor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_tor U_tor)
    (hTor_bij : ∀ z ∈ U_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_tor z) ∘ G_tor) z))
    (hTor_inj : Set.InjOn G_tor modelPuncturedTorus4D)
    {G_base : Euc4 → M} {U_base : Set Euc4}
    (hUbase_open : IsOpen U_base)
    (hBase_dom : handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U_base)
    (hBase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_base U_base)
    (hBase_bij : ∀ x ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_base x) ∘ G_base) x))
    (hAgree : ∀ p : attachingRegion,
      G_base (handleToEuc4 p.1) = G_tor (if isB then torusBasisBMap p else torusBasisAMap p))
    (hDisj_int : ∀ (u v : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      G_base (euc2ProdToEuc4 (u, v)) ∉ G_tor '' modelPuncturedTorus4D) :
    ∃ (δ_seam ε_star : ℝ), 0 < δ_seam ∧ δ_seam ≤ width ∧ δ_seam ≤ 1 / 4 ∧ 0 < ε_star ∧ ε_star ≤ 1 / 8 ∧
      (∀ (y x s : ℝ), |s| ≤ ε_star →
        bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) ∈ U_tor) ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ ε_star →
        ∃ (t_lo t_hi α_hi t_anc r_pos : ℝ),
          0 < t_lo ∧ t_lo ≤ t_anc ∧ t_anc ≤ t_hi ∧ t_hi < δ_seam ∧
          0 < α_hi ∧ α_hi < δ_seam ∧ 0 < r_pos ∧ r_pos ≤ 1 / 16 ∧
          ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_pos →
            ∃ (p_in : C(BoundaryS1, Euc 2)) (θ₀ : ℝ) (H_seam : C(unitInterval × BoundaryS1, M)),
              (∀ z : BoundaryS1,
                (3 / 32 : ℝ) ≤ ‖p_in z‖ ∧ |(p_in z) 0| ≤ 3 / 20 ∧ |(p_in z) 1| ≤ 3 / 20) ∧
              θ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
              (p_in (r2bUnitCircle θ₀)) 0 = 0 ∧
              (1 / 16 : ℝ) < (p_in (r2bUnitCircle θ₀)) 1 ∧
              (∀ (z : BoundaryS1) (lam : ℝ), 1 ≤ lam →
                |lam * (p_in z) 0| ≤ Real.pi → |lam * (p_in z) 1| ≤ Real.pi →
                ∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
                  G_tor (bdyV2_tau isB ancPos
                      (WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁])) ≠
                    G_base (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v))) ∧
              (∀ (y : ℝ), |y| ≤ Real.pi →
                ∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
                  G_tor (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, Real.pi, ε₁])) ≠
                    G_base (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v))) ∧
              (∀ z : BoundaryS1, H_seam (0, z) =
                G_base (euc2ProdToEuc4 ((1 - t_anc) • (bdyV2Ortho ancPos).1, (1 + r₀) • z.1))) ∧
              (∀ z : BoundaryS1, H_seam (1, z) =
                G_tor (bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, (p_in z) 1, (p_in z) 0, ε₁]))) ∧
              (∀ (τ : unitInterval) (z : BoundaryS1),
                ∃ (α t : ℝ), |α| ≤ α_hi ∧ t_lo ≤ t ∧ t ≤ t_hi ∧
                  H_seam (τ, z) =
                    G_base (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1,
                      (1 + r₀) • z.1))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  -- 1. Injective open collar `U_tor_inj` + `C^∞` inverse `G_tor_inv`:
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_tor, hrtor0, hrtor_sub, hrtor_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUtor_open hMod_cpt hTor_dom hTor_cd hTor_bij hTor_inj
  let U_tor_inj : Set Euc4 := Metric.thickening r_tor modelPuncturedTorus4D
  obtain ⟨hWtor_open, G_tor_inv, hGti_cd, hGti_left, _⟩ :=
    bdyV2_open_inv_of_injOn Metric.isOpen_thickening (hTor_cd.mono hrtor_sub)
      (fun z hz => hTor_bij z (hrtor_sub hz)) hrtor_inj
  let ε_cyl : ℝ := min (1 / 8 : ℝ) (r_tor / 2)
  have hεcyl0 : 0 < ε_cyl := lt_min (by norm_num) (by positivity)
  have hCyl_in_Uti : ∀ (y x s : ℝ), |s| ≤ ε_cyl →
      bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) ∈ U_tor_inj := fun y x s hs => by
    let u0 : BoundaryS1 := bdyV2Ortho ancPos
    let dφ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    let nv0 : ClosedD2 := ⟨bdyV2NormSgn isB • (r2bUnitCircle x : Euc 2), by
      rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
        norm_eq_one_of_boundaryS1, mul_one]⟩
    have hmem0 : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0]) ∈ modelPuncturedTorus4D := by
      have hq : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0]) =
          if isB then torusThickMap dφ.1 u0.1 nv0.1 else torusThickMap u0.1 dφ.1 nv0.1 := by
        unfold bdyV2_tau; simp [u0, dφ, nv0, rotAngle2D_zero]
      rw [hq]; cases isB
      · exact ⟨((u0, dφ), nv0), ⟨bdyV2Ortho_mem_torusPunctured2D_left ancPos dφ, trivial⟩, rfl⟩
      · exact ⟨((dφ, u0), nv0), ⟨bdyV2Ortho_mem_torusPunctured2D_right ancPos dφ, trivial⟩, rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨_, hmem0, ?_⟩
    rw [dist_eq_norm]
    let nv_s : Euc 2 := ((1 + s) * bdyV2NormSgn isB) • (r2bUnitCircle x : Euc 2)
    have hvn : ‖nv_s - nv0.1‖ = |s| := by
      dsimp only [nv_s, nv0]
      rw [← sub_smul, show (1 + s) * bdyV2NormSgn isB - bdyV2NormSgn isB = s * bdyV2NormSgn isB by ring,
        norm_smul, Real.norm_eq_abs, abs_mul,
        show |bdyV2NormSgn isB| = 1 by cases isB <;> simp [bdyV2NormSgn],
        mul_one, norm_eq_one_of_boundaryS1, mul_one]
    have hnd : ‖bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) -
        bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0])‖ = (1 / 4 : ℝ) * |s| := by
      have hq_s : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, s]) =
          if isB then torusThickMap dφ.1 u0.1 nv_s else torusThickMap u0.1 dφ.1 nv_s := by
        unfold bdyV2_tau; simp [u0, dφ, nv_s, rotAngle2D_zero]
      have hq_0 : bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, y, x, 0]) =
          if isB then torusThickMap dφ.1 u0.1 nv0.1 else torusThickMap u0.1 dφ.1 nv0.1 := by
        unfold bdyV2_tau; simp [u0, dφ, nv0, rotAngle2D_zero]
      rw [hq_s, hq_0]; cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [bdyV2_torusThickMap_sub_v_norm, hvn]
      · simp only [↓reduceIte]; rw [bdyV2_torusThickMap_sub_v_norm, hvn]
    rw [hnd]; linarith [hs.trans (min_le_right _ _)]
  -- 2. Define transition map `Ψ x = bdyV2_tau_inv (G_tor_inv (G_base (E_col x)))`:
  let E_col := bdyV2BaseCollarMap ancPos
  let W_dom : Set M := G_tor '' (U_tor_inj ∩ bdyV2_tauDom isB ancPos)
  have hWdom_open : IsOpen W_dom :=
    (bdyV2_open_inv_of_injOn (Metric.isOpen_thickening.inter (bdyV2_tauDom_isOpen isB ancPos))
      (hTor_cd.mono (inter_subset_left.trans hrtor_sub))
      (fun z hz => hTor_bij z (hrtor_sub hz.1)) (hrtor_inj.mono inter_subset_left)).1
  let U_Ψ : Set Euc4 := E_col ⁻¹' (U_base ∩ G_base ⁻¹' W_dom)
  have hUΨ_open : IsOpen U_Ψ :=
    (hBase_cd.continuousOn.isOpen_inter_preimage hUbase_open hWdom_open).preimage
      (bdyV2BaseCollarMap_contDiff ancPos).continuous
  let Ψ : Euc4 → Euc4 := fun x => bdyV2_tau_inv isB ancPos (G_tor_inv (G_base (E_col x)))
  have hG_rec : ∀ x ∈ U_Ψ, bdyV2_tau isB ancPos (Ψ x) ∈ U_tor_inj ∧
      G_base (E_col x) = G_tor (bdyV2_tau isB ancPos (Ψ x)) := fun x hx => by
    rcases hx.2 with ⟨z, ⟨hz_uti, hz_td⟩, hz_eq⟩
    dsimp only [Ψ]; rw [← hz_eq, hGti_left z hz_uti, bdyV2_tau_rightInv isB ancPos hz_td]
    exact ⟨hz_uti, rfl⟩
  have hseam : ∀ (α v₀ v₁ : ℝ), |α| < Real.pi / 2 → v₀ ^ 2 + v₁ ^ 2 ≤ 1 →
      WithLp.toLp 2 ![α, 0, v₀, v₁] ∈ U_Ψ ∧
      Ψ (WithLp.toLp 2 ![α, 0, v₀, v₁]) = WithLp.toLp 2 ![α, (1 / 8 : ℝ) * v₀, (1 / 8 : ℝ) * v₁, 0] := by
    intro α v₀ v₁ hα hv
    let uα : BoundaryS1 := ⟨rotAngle2D α (bdyV2Ortho ancPos).1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
    let vD : ClosedD2 := ⟨WithLp.toLp 2 ![v₀, v₁], by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have : ‖(WithLp.toLp 2 ![v₀, v₁] : Euc 2)‖ ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![v₀, v₁] : Euc 2)]⟩
    let p_att : attachingRegion := ⟨(⟨uα.1, sphere_subset_closedBall uα.2⟩, vD), uα.2⟩
    have hEx : E_col (WithLp.toLp 2 ![α, 0, v₀, v₁]) = handleToEuc4 p_att.1 := by
      simp [E_col, bdyV2BaseCollarMap, handleToEuc4, p_att, uα, vD]
    have hEx_base : E_col (WithLp.toLp 2 ![α, 0, v₀, v₁]) ∈ U_base := hBase_dom ⟨p_att.1, by
      change (1 / 2 : ℝ) ≤ ‖uα.1‖; rw [norm_eq_one_of_boundaryS1]; norm_num, hEx.symm⟩
    let q : Euc4 := WithLp.toLp 2 ![α, (1 / 8 : ℝ) * v₀, (1 / 8 : ℝ) * v₁, 0]
    have hv0 : |v₀| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v₁]
    have hv1 : |v₁| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg v₀]
    have hq1 : |q 1| < Real.pi / 2 := by
      change |(1 / 8 : ℝ) * v₀| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hq2 : |q 2| < Real.pi / 2 := by
      change |(1 / 8 : ℝ) * v₁| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hq_tau := bdyV2_tau_mem_tauDom_and_leftInv isB ancPos (q := q) hα hq1 hq2 (by simp [q])
    have hq_mod : bdyV2_tau isB ancPos q ∈ modelPuncturedTorus4D :=
      (bdyV2_tau_mem_modelPunc_iff isB ancPos hq1 (by simp [q])).mpr (by simp [q])
    have hGeq : G_base (E_col (WithLp.toLp 2 ![α, 0, v₀, v₁])) = G_tor (bdyV2_tau isB ancPos q) := by
      rw [hEx, hAgree p_att]; exact congrArg G_tor (bdyV2_tau_basis_eq isB ancPos α vD).symm
    have hq_uti := Metric.self_subset_thickening hrtor0 modelPuncturedTorus4D hq_mod
    refine ⟨⟨hEx_base, _, ⟨hq_uti, hq_tau.1⟩, hGeq.symm⟩, ?_⟩
    dsimp only [Ψ]; rw [hGeq, hGti_left _ hq_uti, hq_tau.2]
  have hK0_UΨ : bdyV2SeamK0 ⊆ U_Ψ := fun x hx => by
    have : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
    rw [this]; exact (hseam 0 (x 2) (x 3) (by simp; positivity) hx.2.2).1
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ U_Ψ := fun x hx => by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G_base ∘ E_col) x :=
      (hBase_cd.contMDiffAt (hUbase_open.mem_nhds hx.1)).comp x
        (contMDiffAt_iff_contDiffAt.mpr (bdyV2BaseCollarMap_contDiff ancPos).contDiffAt)
    rcases hx.2 with ⟨z, ⟨hz_uti, hz_td⟩, hz_eq⟩
    have h2 := hGti_cd.contMDiffAt (hWtor_open.mem_nhds ⟨z, hz_uti, hz_eq⟩)
    have h3 : ContDiffAt ℝ ∞ (bdyV2_tau_inv isB ancPos) (G_tor_inv (G_base (E_col x))) := by
      rw [← hz_eq, hGti_left z hz_uti]
      exact (bdyV2_tau_inv_contDiffOn isB ancPos).contDiffAt
        ((bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td)
    exact (h3.comp x (contMDiffAt_iff_contDiffAt.mp (h2.comp x h1))).contDiffWithinAt
  let U_sm : Set Euc4 := U_Ψ ∩
    {x | |Ψ x 1| < Real.pi / 4 ∧ |Ψ x 2| < Real.pi / 4 ∧ |Ψ x 3| < 1 / 4}
  have hUsm_open : IsOpen U_sm := by
    have hp (i : Fin 4) := (bdyV2_euc4_proj_cd i).continuous.abs.comp_continuousOn hΨ_cd.continuousOn
    have hEq : U_sm = (U_Ψ ∩ {x | |Ψ x 1| < Real.pi / 4}) ∩
        (U_Ψ ∩ {x | |Ψ x 2| < Real.pi / 4}) ∩ (U_Ψ ∩ {x | |Ψ x 3| < 1 / 4}) := by
      ext x; simp only [U_sm, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hEq]
    exact (((hp 1).isOpen_inter_preimage hUΨ_open isOpen_Iio).inter
      ((hp 2).isOpen_inter_preimage hUΨ_open isOpen_Iio)).inter
      ((hp 3).isOpen_inter_preimage hUΨ_open isOpen_Iio)
  have hK0_sm : bdyV2SeamK0 ⊆ U_sm := fun x hx => by
    have hxeq : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
    have hs := hseam 0 (x 2) (x 3) (by simp; positivity) hx.2.2
    have hv0 : |x 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2.2, sq_nonneg (x 3)]
    have hv1 : |x 3| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hx.2.2, sq_nonneg (x 2)]
    rw [hxeq]; refine ⟨hs.1, ?_, ?_, ?_⟩
    · rw [hs.2]; change |(1 / 8 : ℝ) * x 2| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    · rw [hs.2]; change |(1 / 8 : ℝ) * x 3| < _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    · rw [hs.2]; change |(0 : ℝ)| < 1 / 4; norm_num
  obtain ⟨r_Ψ_raw, hrΨ_raw, hrΨ_sub⟩ := bdyV2_isCompact_seamK0.exists_thickening_subset_open hUsm_open hK0_sm
  let r_Ψ : ℝ := min r_Ψ_raw (1 / 4)
  have hrΨ0 : 0 < r_Ψ := lt_min hrΨ_raw (by norm_num)
  -- 3. Strict Hopf derivative `0 < (fderiv ℝ Ψ x bdyV2E1) 3` on `bdyV2SeamK0`:
  have hcols := bdyV2_seam_fderiv_cols hUΨ_open hK0_UΨ hΨ_cd fun α v₀ v₁ hα hv => (hseam α v₀ v₁ hα hv).2
  have hc_pos : ∀ x ∈ bdyV2SeamK0, 0 < (fderiv ℝ Ψ x bdyV2E1) 3 := fun x hx => by
    have hxU := hK0_UΨ hx
    have hbij : Function.Bijective (fderiv ℝ Ψ x) := by
      rcases hxU.2 with ⟨z, ⟨hz_uti, hz_td⟩, hz_eq⟩
      let y : M := G_base (E_col x)
      let ψM := chartAt Euc4 y
      have hy_src : y ∈ ψM.source := mem_chart_source Euc4 y
      have hE_bij : Function.Bijective (fderiv ℝ E_col x) := by
        have : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
        rw [this]; exact bdyV2BaseCollarMap_fderiv_bij ancPos (x 2) (x 3)
      have hGti_cd_at : ContDiffAt ℝ ∞ (G_tor_inv ∘ ψM.symm) (ψM y) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_tor_inv (ψM.symm (ψM y)) := by
          rw [ψM.left_inv hy_src]; exact hGti_cd.contMDiffAt (hWtor_open.mem_nhds ⟨z, hz_uti, hz_eq⟩)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψM.symm (ψM y) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt
            (ψM.open_target.mem_nhds (ψM.map_source hy_src))
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp (ψM y) h2)
      have hGt_cd_at : ContDiffAt ℝ ∞ (ψM ∘ G_tor) z := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψM (G_tor z) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt
            (ψM.open_source.mem_nhds (by rw [hz_eq]; exact hy_src))
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp z
          (hTor_cd.contMDiffAt (hUtor_open.mem_nhds (hrtor_sub hz_uti))))
      have hGti_bij : Function.Bijective (fderiv ℝ (G_tor_inv ∘ ψM.symm) (ψM y)) := by
        have hcid : (G_tor_inv ∘ ψM.symm) ∘ (ψM ∘ G_tor) =ᶠ[𝓝 z] id := by
          have hO := (hTor_cd.mono hrtor_sub).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening ψM.open_source
          filter_upwards [hO.mem_nhds ⟨hz_uti, show G_tor z ∈ ψM.source by rw [hz_eq]; exact hy_src⟩] with w hw
          change G_tor_inv (ψM.symm (ψM (G_tor w))) = w; rw [ψM.left_inv hw.2, hGti_left w hw.1]
        have hgz : (ψM ∘ G_tor) z = ψM y := congrArg ψM hz_eq
        have hd := fderiv_comp z (hgz.symm ▸ hGti_cd_at.differentiableAt (by simp))
          (hGt_cd_at.differentiableAt (by simp))
        rw [hcid.fderiv_eq, fderiv_id, hgz] at hd
        have hsurj : Function.Surjective (fderiv ℝ (G_tor_inv ∘ ψM.symm) (ψM y)) := fun w =>
          ⟨fderiv ℝ (ψM ∘ G_tor) z w, by
            simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hd.symm⟩
        exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hTau_bij : Function.Bijective (fderiv ℝ (bdyV2_tau_inv isB ancPos) z) := by
        have hcid : bdyV2_tau isB ancPos ∘ bdyV2_tau_inv isB ancPos =ᶠ[𝓝 z] id := by
          filter_upwards [(bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td] with w hw
          exact bdyV2_tau_rightInv isB ancPos hw
        have hd := fderiv_comp z ((bdyV2_tau_contDiff isB ancPos).contDiffAt.differentiableAt (by simp))
          (((bdyV2_tau_inv_contDiffOn isB ancPos).contDiffAt
            ((bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td)).differentiableAt (by simp))
        rw [hcid.fderiv_eq, fderiv_id] at hd
        have hinj : Function.Injective (fderiv ℝ (bdyV2_tau_inv isB ancPos) z) := fun u v huv => by
          have hu := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hd.symm
          have hv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hd.symm
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
          rw [huv] at hu; exact hu.symm.trans hv
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hΨ_ev : Ψ =ᶠ[𝓝 x]
          bdyV2_tau_inv isB ancPos ∘ (G_tor_inv ∘ ψM.symm) ∘ (ψM ∘ G_base) ∘ E_col := by
        have hO := (hBase_cd.continuousOn.isOpen_inter_preimage hUbase_open ψM.open_source).preimage
          (bdyV2BaseCollarMap_contDiff ancPos).continuous
        filter_upwards [hO.mem_nhds ⟨hxU.1, hy_src⟩] with w hw
        change bdyV2_tau_inv isB ancPos (G_tor_inv (G_base (E_col w))) =
          bdyV2_tau_inv isB ancPos (G_tor_inv (ψM.symm (ψM (G_base (E_col w)))))
        rw [ψM.left_inv hw.2]
      have hGb_cd : ContDiffAt ℝ ∞ (ψM ∘ G_base) (E_col x) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt
            (ψM.open_source.mem_nhds hy_src)).comp (E_col x)
            (hBase_cd.contMDiffAt (hUbase_open.mem_nhds hxU.1))
      have hd1 := (hGb_cd.differentiableAt (by simp)).hasFDerivAt.comp x
        ((bdyV2BaseCollarMap_contDiff ancPos).contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hd2 := (hGti_cd_at.differentiableAt (by simp)).hasFDerivAt.comp x hd1
      have hti_at : HasFDerivAt (bdyV2_tau_inv isB ancPos) (fderiv ℝ (bdyV2_tau_inv isB ancPos) z)
          ((G_tor_inv ∘ ψM.symm) (ψM y)) := by
        have hzy : (G_tor_inv ∘ ψM.symm) (ψM y) = z := by
          change G_tor_inv (ψM.symm (ψM y)) = z; rw [ψM.left_inv hy_src]
          change G_tor_inv (G_base (E_col x)) = z; rw [← hz_eq, hGti_left z hz_uti]
        rw [hzy]
        exact (((bdyV2_tau_inv_contDiffOn isB ancPos).contDiffAt
          ((bdyV2_tauDom_isOpen isB ancPos).mem_nhds hz_td)).differentiableAt (by simp)).hasFDerivAt
      rw [hΨ_ev.fderiv_eq, (hti_at.comp x hd2).fderiv]
      exact hTau_bij.comp (hGti_bij.comp ((hBase_bij (E_col x) hxU.1).comp hE_bij))
    have hne : (fderiv ℝ Ψ x bdyV2E1) 3 ≠ 0 := fun h0 => by
      obtain ⟨hc0, hc2, hc3⟩ := hcols x hx
      let a := (fderiv ℝ Ψ x bdyV2E1) 0; let b := (fderiv ℝ Ψ x bdyV2E1) 1; let c := (fderiv ℝ Ψ x bdyV2E1) 2
      have hcomb : fderiv ℝ Ψ x bdyV2E1 =
          fderiv ℝ Ψ x (a • bdyV2E0 + (8 * b) • bdyV2E2 + (8 * c) • bdyV2E3) := by
        rw [map_add, map_add, map_smul, map_smul, map_smul, hc0, hc2, hc3]
        ext i; fin_cases i
        · simp [a, bdyV2E0, bdyV2E1, bdyV2E2]
        · simp [b, bdyV2E0, bdyV2E1, bdyV2E2]; ring
        · simp [c, bdyV2E0, bdyV2E1, bdyV2E2]; ring
        · show ((fderiv ℝ Ψ x) bdyV2E1) 3 =
              (a • bdyV2E0 + (8 * b) • (1 / 8 : ℝ) • bdyV2E1 + (8 * c) • (1 / 8 : ℝ) • bdyV2E2) 3
          rw [h0]
          change (0 : ℝ) = a * 0 + (8 * b) * ((1 / 8 : ℝ) * 0) + (8 * c) * ((1 / 8 : ℝ) * 0)
          ring
      have := congrArg (fun w : Euc4 => w 1) (hbij.1 hcomb)
      simp [bdyV2E0, bdyV2E1, bdyV2E2, bdyV2E3] at this
    refine lt_of_le_of_ne ?_ hne.symm
    by_contra hlt; push Not at hlt
    have hfd_x : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
      ((hΨ_cd.contDiffAt (hUΨ_open.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hfd : HasFDerivAt Ψ (fderiv ℝ Ψ x) (x + (0 : ℝ) • bdyV2E1) := by
      rwa [zero_smul, add_zero]
    have hln : HasDerivAt (fun t : ℝ => x + t • bdyV2E1) bdyV2E1 (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => t • bdyV2E1) ((1 : ℝ) • bdyV2E1) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const bdyV2E1
      rw [one_smul] at h1; exact h1.const_add x
    have hd : HasDerivAt (fun t : ℝ => Ψ (x + t • bdyV2E1) 3) ((fderiv ℝ Ψ x bdyV2E1) 3) (0 : ℝ) := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp
        (x + (0 : ℝ) • bdyV2E1) hfd).comp_hasDerivAt (0 : ℝ) hln
      exact h1
    have hx3 : Ψ x 3 = 0 := by
      have hxeq : x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by ext i; fin_cases i <;> simp [hx.1, hx.2.1]
      rw [hxeq, (hseam 0 (x 2) (x 3) (by simp; positivity) hx.2.2).2]; rfl
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (Iio_mem_nhds hlt)
    let t : ℝ := min (δ / 2) (r_Ψ / 8)
    have ht0 : 0 < t := lt_min (half_pos hδ0) (by positivity)
    have hsp : t⁻¹ * (Ψ (x + t • bdyV2E1) 3 - Ψ x 3) < 0 := by
      have := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
                     exact (min_le_left _ _).trans_lt (half_lt_self hδ0)) ht0.ne'
      simpa [slope_def_module, smul_eq_mul] using this
    rw [hx3, sub_zero] at hsp
    have hneg : Ψ (x + t • bdyV2E1) 3 < 0 := by have := inv_pos.mpr ht0; nlinarith
    have hxt_eq : x + t • bdyV2E1 = WithLp.toLp 2 ![0, t, x 2, x 3] := by
      ext i; fin_cases i <;> simp [hx.1, hx.2.1, bdyV2E1]
    have hvn : ‖(WithLp.toLp 2 ![x 2, x 3] : Euc 2)‖ ≤ 1 := by
      have : ‖(WithLp.toLp 2 ![x 2, x 3] : Euc 2)‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.2.2, norm_nonneg (WithLp.toLp 2 ![x 2, x 3] : Euc 2)]
    have hxt_sm : x + t • bdyV2E1 ∈ U_sm := hrΨ_sub <| by
      rw [hxt_eq]
      exact Metric.thickening_mono (min_le_left r_Ψ_raw (1 / 4 : ℝ)) bdyV2SeamK0 <|
        bdyV2_mem_thickening_seamK0 (by simp; positivity)
          (by rw [abs_of_pos ht0]; exact (min_le_right _ _).trans_lt (by linarith)) (by linarith)
    have hmod := (bdyV2_tau_mem_modelPunc_iff isB ancPos (by linarith [hxt_sm.2.1])
      (by linarith [hxt_sm.2.2.2])).mpr hneg.le
    have ht_half : t < 1 / 2 := (min_le_right _ _).trans_lt (by linarith [min_le_right r_Ψ_raw (1 / 4 : ℝ)])
    have hE_eq : E_col (x + t • bdyV2E1) =
        euc2ProdToEuc4 ((1 - t) • (bdyV2Ortho ancPos).1, WithLp.toLp 2 ![x 2, x 3]) := by
      rw [hxt_eq]; simp [E_col, bdyV2BaseCollarMap, rotAngle2D_zero]
    exact hDisj_int _ _
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      hvn ⟨_, hmod, hE_eq ▸ (hG_rec _ hxt_sm.1).2.symm⟩
  -- 4. Call pure-Euclidean constant-slice inversion `bdyV2_seam_slice_euc4`:
  obtain ⟨δ_s, ε_h, r_1, U_H, H_inv, hδs0, hδs_le, hεh0, hr10, hr1_le, _, hUH_sub,
    hUH_box, hHinv_left, hSlice⟩ :=
    bdyV2_seam_slice_euc4 (r_cap := min (r_Ψ / 4) width) (lt_min (by positivity) hwidth) hUsm_open hK0_sm
      (hΨ_cd.mono inter_subset_left) (fun α v₀ v₁ hα hv => (hseam α v₀ v₁ hα hv).2) hc_pos
  have hδs_bound : δ_s ≤ min (r_Ψ / 4) width := hδs_le.trans (min_le_left _ _)
  have hδs_rΨ : δ_s ≤ r_Ψ / 4 := hδs_bound.trans (min_le_left _ _)
  let ε_star : ℝ := min ε_cyl ε_h
  refine ⟨δ_s, ε_star, hδs0, hδs_bound.trans (min_le_right _ _), hδs_le.trans (min_le_right _ _),
    lt_min hεcyl0 hεh0, (min_le_left _ _).trans (min_le_left _ _),
    fun y x s hs => hrtor_sub (hCyl_in_Uti y x s (hs.trans (min_le_left _ _))), ?_⟩
  intro ε₁ hε₁0 hε₁le
  obtain ⟨t_lo, t_anc, r_pos_raw, htlo0, htanc_lo, htanc_hi, hrpos_raw0, hrpos_r1,
    hV_ok, hHinv_c, _, hStar⟩ := hSlice ε₁ hε₁0 (hε₁le.trans (min_le_right _ _))
  let r_pos : ℝ := min r_pos_raw (r_Ψ / 8)
  have hrpos0 : 0 < r_pos := lt_min hrpos_raw0 (by positivity)
  have hε₁_cyl : |ε₁| ≤ ε_cyl := by rw [abs_of_pos hε₁0]; exact hε₁le.trans (min_le_left _ _)
  have hε₁_8 : ε₁ ≤ 1 / 8 := (hε₁le.trans (min_le_left _ _)).trans (min_le_left _ _)
  refine ⟨t_lo, δ_s / 2, δ_s / 2, t_anc, r_pos, htlo0, htanc_lo, htanc_hi, by linarith,
    by positivity, by linarith, hrpos0, (min_le_left _ _).trans (hrpos_r1.trans hr1_le), ?_⟩
  · intro r₀ hr₀0 hr₀le
    have hr₀_raw : r₀ ≤ r_pos_raw := hr₀le.trans (min_le_left _ _)
    have hr₀_16 : r₀ ≤ 1 / 16 := (hr₀_raw.trans hrpos_r1).trans hr1_le
    obtain ⟨herr64, hsph_lb, hray_disj, hh_c⟩ := hStar r₀ hr₀0 hr₀_raw
    let h : Euc 2 → Euc 2 := fun v =>
      let q := Ψ (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1]))
      WithLp.toLp 2 ![8 * q 1, 8 * q 2]
    obtain ⟨θ₀, hθ₀_Icc, hθ₀_z, hθ₀_pos⟩ := bdyV2_near_id_ivt_zero hr₀0 (by linarith) hh_c
      fun v hv => by linarith [herr64 v hv, norm_nonneg v]
    let p_in : C(BoundaryS1, Euc 2) :=
      ⟨fun z => WithLp.toLp 2 ![(1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 1,
          (1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 0], by
        have hsc_c : Continuous (fun z : BoundaryS1 => (1 + r₀) • z.1) :=
          continuous_subtype_val.const_smul (1 + r₀)
        have hzc : Continuous (fun z : BoundaryS1 => h ((1 + r₀) • z.1)) :=
          hh_c.comp_continuous hsc_c fun z =>
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i => by
          fin_cases i
          · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hzc)
          · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hzc)⟩
    let α_fn (v : Euc 2) : ℝ := (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1])) 0
    let t_fn (v : Euc 2) : ℝ := (H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1])) 1
    let H_seam : C(unitInterval × BoundaryS1, M) :=
      ⟨fun q => G_base (E_col (WithLp.toLp 2
          ![(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1),
            (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1),
            ((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1])), by
        have hvc : Continuous (fun q : unitInterval × BoundaryS1 => (1 + r₀) • q.2.1) :=
          (continuous_subtype_val.comp continuous_snd).const_smul (1 + r₀)
        have hvin : ∀ q : unitInterval × BoundaryS1,
            (1 + r₀) • q.2.1 ∈ Metric.closedBall (0 : Euc 2) (1 + r_pos_raw) := fun q =>
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
        have hic := hHinv_c.comp_continuous hvc hvin
        have hαc := (bdyV2_euc4_proj_cd 0).continuous.comp hic
        have htc := (bdyV2_euc4_proj_cd 1).continuous.comp hic
        have harg : Continuous (fun q : unitInterval × BoundaryS1 =>
            (WithLp.toLp 2 ![(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1),
              (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1),
              ((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1] : Euc4)) :=
          (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp <| continuous_pi fun i => by
            fin_cases i
            · exact (continuous_subtype_val.comp continuous_fst).mul hαc
            · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul htc)
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvc
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvc
        refine hBase_cd.continuousOn.comp_continuous
          ((bdyV2BaseCollarMap_contDiff ancPos).continuous.comp harg) fun q => ?_
        have hvn : ‖(1 + r₀) • q.2.1‖ = 1 + r₀ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
        have hok := hV_ok _ (by linarith)
        have hα_lt : |(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1)| < r_Ψ / 4 := by
          rw [abs_mul, abs_of_nonneg q.1.2.1]
          have h1 : (q.1 : ℝ) * |α_fn ((1 + r₀) • q.2.1)| ≤ 1 * (δ_s / 2) :=
            mul_le_mul q.1.2.2 hok.2.2.2.2.2.1 (abs_nonneg _) zero_le_one
          linarith [hδs_rΨ]
        have ht_lt : |(1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1)| < r_Ψ / 4 := by
          have hnn : 0 ≤ (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1) := by
            nlinarith [q.1.2.1, q.1.2.2, htlo0, htanc_lo, hok.2.2.2.2.2.2.1]
          have hle : (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1) ≤ δ_s / 2 := by
            nlinarith [q.1.2.1, q.1.2.2, htanc_hi, hok.2.2.2.2.2.2.2]
          rw [abs_of_nonneg hnn]; linarith [hδs_rΨ]
        have hmem : WithLp.toLp 2 ![(q.1 : ℝ) * α_fn ((1 + r₀) • q.2.1),
            (1 - (q.1 : ℝ)) * t_anc + (q.1 : ℝ) * t_fn ((1 + r₀) • q.2.1),
            ((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1] ∈ U_sm :=
          hrΨ_sub <| Metric.thickening_mono (min_le_left r_Ψ_raw (1 / 4 : ℝ)) bdyV2SeamK0 <|
            bdyV2_mem_thickening_seamK0 (r := r_Ψ) hα_lt ht_lt
              (by have : (WithLp.toLp 2 ![((1 + r₀) • q.2.1) 0, ((1 + r₀) • q.2.1) 1] : Euc 2) = (1 + r₀) • q.2.1 := by
                    ext i; fin_cases i <;> rfl
                  rw [this, hvn]; linarith [hr₀le.trans (min_le_right _ _)])
        exact hmem.1.1⟩
    refine ⟨p_in, θ₀, H_seam, ?_, hθ₀_Icc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      have hzn : ‖(1 + r₀) • z.1‖ = 1 + r₀ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hlb := hsph_lb _ (mem_sphere_zero_iff_norm.mpr hzn)
      have herr := herr64 _ (mem_closedBall_zero_iff.mpr hzn.le); rw [hzn] at herr
      have hnp : ‖p_in z‖ = (1 / 8 : ℝ) * ‖h ((1 + r₀) • z.1)‖ := by
        have hsq : ‖p_in z‖ ^ 2 = ((1 / 8 : ℝ) * ‖h ((1 + r₀) • z.1)‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          have hp0 : (p_in z) 0 = (1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 1 := rfl
          have hp1 : (p_in z) 1 = (1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 0 := rfl
          rw [hp0, hp1]; ring
        nlinarith [norm_nonneg (p_in z), norm_nonneg (h ((1 + r₀) • z.1))]
      have hub : ‖h ((1 + r₀) • z.1)‖ ≤ 6 / 5 := by
        have := norm_sub_norm_le (h ((1 + r₀) • z.1)) ((1 + r₀) • z.1); rw [hzn] at this; linarith
      refine ⟨by linarith, ?_, ?_⟩
      · have := PiLp.norm_apply_le (p_in z) 0; rw [Real.norm_eq_abs, hnp] at this; linarith
      · have := PiLp.norm_apply_le (p_in z) 1; rw [Real.norm_eq_abs, hnp] at this; linarith
    · change (1 / 8 : ℝ) * (h ((1 + r₀) • (r2bUnitCircle θ₀ : Euc 2))) 1 = 0
      rw [hθ₀_z, mul_zero]
    · change (1 / 16 : ℝ) < (1 / 8 : ℝ) * (h ((1 + r₀) • (r2bUnitCircle θ₀ : Euc 2))) 0
      linarith
    · intro z lam hlam hlam0 hlam1 α t v hα ht0 ht hv hEq
      let x : Euc4 := WithLp.toLp 2 ![α, t, v 0, v 1]
      have hx_UH : x ∈ U_H := hUH_box α t v hα (by rw [abs_of_nonneg ht0]; exact ht) hv
      have hx_sm := hUH_sub hx_UH
      have hEx : E_col x = euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v) := by
        simp [E_col, bdyV2BaseCollarMap, x]
      rw [← hEx, (hG_rec x hx_sm.1).2] at hEq
      have htau_eq := hrtor_inj (hCyl_in_Uti _ _ ε₁ hε₁_cyl) (hG_rec x hx_sm.1).1 hEq
      obtain ⟨hy_eq, hx_eq⟩ := bdyV2_tau_eq_imp_yx isB ancPos
        (by linarith [hx_sm.2.1]) (by linarith [hx_sm.2.2.1]) (by linarith [hx_sm.2.2.2])
        hlam1 hlam0 (by change |ε₁| < 1 / 2; rw [abs_of_pos hε₁0]; linarith) htau_eq.symm
      have hy_eq' : Ψ x 1 = lam * (p_in z) 1 := hy_eq
      have hx_eq' : Ψ x 2 = lam * (p_in z) 0 := hx_eq
      have hq_td := bdyV2_tau_mem_tauDom_and_leftInv isB ancPos
        (q := WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁])
        (by simp; positivity) (by change |lam * (p_in z) 1| < _; rw [← hy_eq']; linarith [hx_sm.2.1])
        (by change |lam * (p_in z) 0| < _; rw [← hx_eq']; linarith [hx_sm.2.2.1])
        (by change |ε₁| < 1 / 2; rw [abs_of_pos hε₁0]; linarith)
      have hΨx : Ψ x = WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁] := by
        rcases hx_sm.1.2 with ⟨zt, ⟨hzt_u, hzt_t⟩, hzt_e⟩
        have hzt_tau : bdyV2_tau isB ancPos (Ψ x) = zt := by
          dsimp only [Ψ]; rw [← hzt_e, hGti_left zt hzt_u, bdyV2_tau_rightInv isB ancPos hzt_t]
        have h1 : zt = bdyV2_tau isB ancPos (WithLp.toLp 2 ![0, lam * (p_in z) 1, lam * (p_in z) 0, ε₁]) :=
          hzt_tau.symm.trans htau_eq.symm
        dsimp only [Ψ]; rw [← hzt_e, hGti_left zt hzt_u, h1, hq_td.2]
      have hx_inv : x = H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1]) := by
        have h1 := hHinv_left x hx_UH
        have h2 : (WithLp.toLp 2 ![Ψ x 0, Ψ x 3, x 2, x 3] : Euc4) = WithLp.toLp 2 ![0, ε₁, v 0, v 1] := by
          ext i; fin_cases i <;> simp [hΨx, x]
        rw [h2] at h1; exact h1.symm
      refine hray_disj v (mem_closedBall_zero_iff.mpr hv) ((1 + r₀) • z.1)
        (mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg (by linarith),
          norm_eq_one_of_boundaryS1, mul_one])) lam hlam ?_
      change WithLp.toLp 2 ![8 * Ψ (H_inv _) 1, 8 * Ψ (H_inv _) 2] = lam • h ((1 + r₀) • z.1)
      rw [← hx_inv, hΨx]
      ext i; fin_cases i
      · change 8 * (lam * ((1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 0)) = lam * (h ((1 + r₀) • z.1)) 0; ring
      · change 8 * (lam * ((1 / 8 : ℝ) * (h ((1 + r₀) • z.1)) 1)) = lam * (h ((1 + r₀) • z.1)) 1; ring
    · intro y hy α t v hα ht0 ht hv hEq
      let x : Euc4 := WithLp.toLp 2 ![α, t, v 0, v 1]
      have hx_sm := hUH_sub (hUH_box α t v hα (by rw [abs_of_nonneg ht0]; exact ht) hv)
      have hEx : E_col x = euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, v) := by
        simp [E_col, bdyV2BaseCollarMap, x]
      rw [← hEx, (hG_rec x hx_sm.1).2] at hEq
      have htau_eq := hrtor_inj (hCyl_in_Uti y Real.pi ε₁ hε₁_cyl) (hG_rec x hx_sm.1).1 hEq
      have hx_eq := (bdyV2_tau_eq_imp_yx isB ancPos
        (by linarith [hx_sm.2.1]) (by linarith [hx_sm.2.2.1]) (by linarith [hx_sm.2.2.2])
        hy (by change |Real.pi| ≤ Real.pi; rw [abs_of_pos Real.pi_pos])
        (by change |ε₁| < 1 / 2; rw [abs_of_pos hε₁0]; linarith) htau_eq.symm).2
      change Ψ x 2 = Real.pi at hx_eq
      have := hx_sm.2.2.1; rw [hx_eq, abs_of_pos Real.pi_pos] at this; linarith
    · intro z; change G_base (E_col _) = _
      have hv_id : (WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1] : Euc 2) = (1 + r₀) • z.1 := by
        ext i; fin_cases i <;> rfl
      have h0 : E_col (WithLp.toLp 2 ![(0 : ℝ) * α_fn ((1 + r₀) • z.1),
          (1 - (0 : ℝ)) * t_anc + (0 : ℝ) * t_fn ((1 + r₀) • z.1),
          ((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1]) =
          euc2ProdToEuc4 ((1 - t_anc) • (bdyV2Ortho ancPos).1, (1 + r₀) • z.1) := by
        change euc2ProdToEuc4 ((1 - ((1 - 0) * t_anc + 0 * t_fn _)) •
          rotAngle2D (0 * α_fn _) (bdyV2Ortho ancPos).1,
          WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1]) = _
        rw [hv_id]; simp [rotAngle2D_zero]
      exact congrArg G_base h0
    · intro z
      let v : Euc 2 := (1 + r₀) • z.1
      have hok := hV_ok v (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      let x : Euc4 := H_inv (WithLp.toLp 2 ![0, ε₁, v 0, v 1])
      have hx_eq : WithLp.toLp 2 ![α_fn v, t_fn v, v 0, v 1] = x := by
        ext i; fin_cases i
        · rfl
        · rfl
        · exact hok.2.2.2.1.symm
        · exact hok.2.2.2.2.1.symm
      have hΨx : Ψ x = WithLp.toLp 2 ![0, (p_in z) 1, (p_in z) 0, ε₁] := by
        ext i; fin_cases i
        · exact hok.2.1
        · change Ψ x 1 = (1 / 8 : ℝ) * (8 * Ψ x 1); ring
        · change Ψ x 2 = (1 / 8 : ℝ) * (8 * Ψ x 2); ring
        · exact hok.2.2.1
      change G_base (E_col (WithLp.toLp 2 ![1 * α_fn v, (1 - 1) * t_anc + 1 * t_fn v, v 0, v 1])) = _
      simp only [one_mul, sub_self, zero_mul, zero_add]
      rw [hx_eq, (hG_rec x (hUH_sub hok.1).1).2, hΨx]
    · intro τ z
      have hok := hV_ok ((1 + r₀) • z.1) (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
      refine ⟨(τ : ℝ) * α_fn ((1 + r₀) • z.1),
        (1 - (τ : ℝ)) * t_anc + (τ : ℝ) * t_fn ((1 + r₀) • z.1), ?_, ?_, ?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg τ.2.1]
        exact (mul_le_mul τ.2.2 hok.2.2.2.2.2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · nlinarith [τ.2.1, τ.2.2, htanc_lo, hok.2.2.2.2.2.2.1]
      · nlinarith [τ.2.1, τ.2.2, htanc_hi, hok.2.2.2.2.2.2.2]
      · change G_base (euc2ProdToEuc4 (_, WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1])) = _
        have hv_id : (WithLp.toLp 2 ![((1 + r₀) • z.1) 0, ((1 + r₀) • z.1) 1] : Euc 2) = (1 + r₀) • z.1 := by
          ext i; fin_cases i <;> rfl
        rw [hv_id]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

#print axioms cdxAstraV3B_attach_slice_exit_bounded

end Poincare4DModern.Core
