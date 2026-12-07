import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1b_SurfaceCoreClear4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03C2b2:
# Full Surface-Stage Thickening Expulsion (`OAI_SwarmP1BDirect_Step3_FillTwist_03C2b2_SurfaceThickClear4D`)

Upgrades `p1bStep3_clear_surfaceStage_core_and_slabs` (`03C2b1b`) into **full surface-stage thickening
clearing** `p1bStep3_clear_surfaceStage_fullThickening`:
1. **`p1bStep3_exists_torus_radialExpel_mono`**: round-cone torus radial expulsion (`03C2a`) exporting
   the radial monotonicity conjunct `Φ y = F (torusThickMap θ φ v) → ∃ t ∈ (0, 1], y = F (torusThickMap θ φ (t • v))`
   across the entire domain `‖v‖ ≤ 1`.
2. **`ft03c2b2_expel_baseMap_thickening`**: expels `S.baseMap '' (handleToEuc4 '' puncturedDiscBase)`
   via `p1bStep3_exists_radialExpel_euc4`, keeping `K_prot`, all torus cores, all torus `A/B` slabs,
   and all `basisA/basisB` attaching regions completely disjoint (hence automatically clearing all `g`
   puncture seams `{d(θ, φ) = 1/16, ‖v‖ ≤ 1}`!).
3. **`ft03c2b2_expel_single_torus_thickening`**: on each torus `j`, composes `coneExpel_A` →
   `coneExpel_B` → `torus_radialExpel_mono` inside `S.torusMap j '' W_big j`, clearing 100% of
   `S.torusMap j '' modelPuncturedTorus4D` while preserving `K_prot`, `baseMap`, and all other tori!
4. **`p1bStep3_clear_surfaceStage_fullThickening`**: clears ANY generic 2-disc core `C : SmoothCap4D b_C`
   off ALL of `S.toThickened.thickening` via one compactly supported ambient diffeomorphism inside `Ω_S`,
   preserving `P1BStep2GenericCap`, `discSelfInterSignSum`, `𝓝ˢ attachingCircle` germ, and `K_prot`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real InnerProductSpace
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop Poincare4DModern.Outer

open private ft03c2_comp_hasDerivAt_eq ft03c2_apply_symm ft03c2_symm_apply
  ft03c2_rc2D_eq_self_of_psi_eq ft03c2_rc2D_zero_s ft03c2_rc2D_norm ft03c2_rc2D_unit
  ft03c2_contDiff_rc2D ft03c2_rc2D_radInv_deriv_inj ft03c2_rc2D_radInv_bij
  ft03c2_contDiff_torusThickMap ft03c2_contDiffOn_torusThickInv
  ft03c2_rotAngle2D_neg ft03c2_torusBaseE0_eq_neg ft03c2_norm_torusAntiE0 ft03c2_norm_torusBaseE0
  ft03c2_abs_le_norm ft03c2_mkEuc2_cd
  ft03c2_coneCutoff_bnd ft03c2_coneCutoff_zero ft03c2_coneCutoff_one ft03c2_contDiffAt_coneCutoff
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D

open private ft03c2b_euc2_norm_sq ft03c2b_torusDist_ge_of_neg_half
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1a_TorusSlabAndSqExpel4D

open private ft03c2b1b_apply_compact_diffeo ft03c2b1b_basis_disj_coreSurface
  ft03c2b1b_basis_disj_torusInt ft03c2b1b_exists_torus_openEmb
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b1b_SurfaceCoreClear4D

section SurfaceThickClear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Monotonicity-Exporting Round-Cone Torus Radial Expulsion -/

set_option maxHeartbeats 1000000 in
/-- **Step T2-Mono (`p1bStep3_exists_torus_radialExpel_mono`)**:
Strengthens `p1bStep3_exists_torus_radialExpel` (`03C2a`) by also exporting radial monotonicity
(`∃ t ∈ (0, 1], y = F (torusThickMap θ φ (t • v))`) across ALL `‖v‖ ≤ 1`, including the seam and
`A/B`-cone transition bands! -/
theorem p1bStep3_exists_torus_radialExpel_mono
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (_hW_tor : W ⊆ torusThickOpenDom)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {ε_r R_r δ_seam c_lo c_hi : ℝ}
    (hε0 : 0 < ε_r) (hε1 : ε_r < 1) (h1R : 1 < R_r) (hR2 : R_r < 3 / 2)
    (hδ0 : 0 < δ_seam) (hclo : 0 < c_lo) (hch : c_lo < c_hi) (hchi : c_hi < 1 / 4)
    (hK_sub_W : ft03c2_torusT2Support ε_r R_r δ_seam c_lo ⊆ W) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ F '' ft03c2_torusT2Support ε_r R_r δ_seam c_lo, Φ x = x) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        (1 / 16 : ℝ) + 2 * δ_seam ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
        ¬(φ 0 < 0 ∧ 0 < v 0 ∧
            ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ < c_hi) →
        ¬(θ 0 < 0 ∧ v 0 < 0 ∧
            ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ < c_hi) →
        Φ y = F (torusThickMap θ φ v) →
        ∃ v₀ : Euc2, ‖v₀‖ < ε_r ∧ y = F (torusThickMap θ φ v₀)) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        Φ y = F (torusThickMap θ φ v) →
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ y = F (torusThickMap θ φ (t • v))) := by
  classical
  obtain ⟨ψ, η, c, hc0, _, hψ_cd, _, hψ_deriv, hη_ge, hψ_lo, hψ_hi, hψ_1, hψ_le_id, hψ_sm, hblend⟩ :=
    p1bStep3_exists_radialContract1D hε0 hε1 h1R
  have hψ0 : ψ 0 = 0 := hψ_lo 0 (by positivity)
  let K_T2 := ft03c2_torusT2Support ε_r R_r δ_seam c_lo
  have hKT2_cpt : IsCompact K_T2 := ft03c2_torusT2Support_isCompact hε0 (by linarith)
  let χs (θ φ : Euc2) : ℝ :=
    Real.smoothTransition ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
  let χang (θ φ v : Euc2) : ℝ :=
    if v = 0 then 0 else
      χs θ φ * ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) * ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v)
  have hχ_bnd (θ φ v : Euc2) : χang θ φ v ∈ Icc (0 : ℝ) 1 := by
    dsimp [χang]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · have h1 := Real.smoothTransition.nonneg ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h2 := Real.smoothTransition.le_one ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h3 := ft03c2_coneCutoff_bnd c_lo c_hi φ (-(‖v‖⁻¹ • v))
      have h4 := ft03c2_coneCutoff_bnd c_lo c_hi θ (‖v‖⁻¹ • v)
      exact ⟨mul_nonneg (mul_nonneg h1 h3.1) h4.1,
        by calc χs θ φ * ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) * ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v)
              ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h2 h3.2 h3.1 zero_le_one) h4.2 h4.1 (by norm_num)
            _ = 1 := by ring⟩
  have hχ_rad (θ φ v : Euc2) (t : ℝ) (ht : 0 < t) : χang θ φ (t • v) = χang θ φ v := by
    by_cases hv : v = 0
    · simp [hv, χang]
    · have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
      have hu : ‖t • v‖⁻¹ • (t • v) = ‖v‖⁻¹ • v := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul,
          show t⁻¹ * ‖v‖⁻¹ * t = ‖v‖⁻¹ by field_simp [ht.ne']]
      dsimp [χang]; rw [if_neg htv, if_neg hv, hu]
  let U_v : Set Euc4 := torusThickOpenDom ∩ {z | ε_r / 8 < ‖torusThickInvV z‖} ∩ {z | ‖torusThickInvV z‖ < 7 / 4}
  have hUv_o : IsOpen U_v := by
    have ⟨_, _, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have h1 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := ε_r / 8))
    have h2 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (7 / 4 : ℝ)))
    convert h1.inter h2 using 1; ext z; simp [U_v, and_left_comm, and_comm]
  let H : Euc4 → Euc4 := fun z =>
    if z ∈ torusThickOpenDom then
      torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
        (ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) (torusThickInvV z))
    else z
  have hH_id : ∀ z ∉ K_T2, H z = z := fun z hz => by
    dsimp only [H]; split_ifs with hdom
    · suffices hrc : ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) = torusThickInvV z by
        rw [hrc]; exact torusThickMap_rightInverse hdom
      by_cases hlo : ‖torusThickInvV z‖ ≤ ε_r / 4
      · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_lo _ hlo)
      · push Not at hlo
        by_cases hhi : R_r ≤ ‖torusThickInvV z‖
        · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hhi)
        · push Not at hhi
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith)
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hdom
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
          suffices hχ0 : χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) = 0 by
            rw [hχ0]; exact ft03c2_rc2D_zero_s ψ _
          by_cases hds : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ≤ 1 / 16 + δ_seam
          · dsimp [χang, χs]; rw [if_neg hvne, Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le), zero_mul, zero_mul]
          · push Not at hds
            have hnot_both : ((torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
                ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
                  (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖ < c_lo) ∨
              ((torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
                ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
                  (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖ < c_lo) := by
              by_contra hno; push Not at hno
              exact hz ⟨hdom, hlo.le, hhi.le, hds.le,
                fun h => by linarith [hno.1 h.1 h.2.1, h.2.2],
                fun h => by linarith [hno.2 h.1 h.2.1, h.2.2]⟩
            dsimp [χang]; rw [if_neg hvne]
            rcases hnot_both with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · rw [ft03c2_coneCutoff_zero hclo hch hchi hφn (by rwa [norm_neg]) h1
                (by simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
                    linarith [mul_pos (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2])
                h3.le, mul_zero, zero_mul]
            · rw [ft03c2_coneCutoff_zero hclo hch hchi hθn homn h1
                (by simp only [PiLp.smul_apply, smul_eq_mul]
                    exact mul_neg_of_pos_of_neg (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2)
                h3.le, mul_zero]
    · rfl
  have hχ_cd_on : ContDiffOn ℝ ∞
      (fun z => χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) U_v := fun z hz => by
    have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hvne : torusThickInvV z ≠ 0 :=
      norm_pos_iff.mp (by have hz2 : ε_r / 8 < ‖torusThickInvV z‖ := hz.1.2; linarith)
    have hvna : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖) z :=
      (contDiffAt_norm ℝ (n := ∞) hvne).comp z hva
    have homa : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖⁻¹ • torusThickInvV y) z :=
      (hvna.inv (norm_ne_zero_iff.mpr hvne)).smul hva
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1.1
    have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
    have hsq_a : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) z := by
      let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
      have hfsq : ContDiff ℝ ∞ fsq :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      have heq : (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) =
          fun y => fsq (torusThickInvTheta y - torusBaseE0) + fsq (torusThickInvPhi y - torusBaseE0) := by
        funext y; simp [fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [heq]
      exact (hfsq.contDiffAt.comp z (hθa.sub contDiffAt_const)).add
        (hfsq.contDiffAt.comp z (hφa.sub contDiffAt_const))
    have hcs : ContDiffAt ℝ ∞ (fun y => χs (torusThickInvTheta y) (torusThickInvPhi y)) z :=
      Real.smoothTransition.contDiff.contDiffAt.comp z ((hsq_a.sub contDiffAt_const).div_const δ_seam)
    have hcA := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hφn (by rwa [norm_neg])).comp z (hφa.prodMk homa.neg)
    have hcB := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hθn homn).comp z (hθa.prodMk homa)
    exact (((hcs.mul hcA).mul hcB).congr_of_eventuallyEq (by
      filter_upwards [hUv_o.mem_nhds hz] with y hy
      dsimp [χang]
      rw [if_neg (norm_pos_iff.mp (by have hy2 : ε_r / 8 < ‖torusThickInvV y‖ := hy.1.2; linarith))])).contDiffWithinAt
  have hH_cd : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hzv : z ∈ U_v
    · have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hrc := (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp z
        ((hχ_cd_on.contDiffAt (hUv_o.mem_nhds hzv)).prodMk hva)
      exact (ft03c2_contDiff_torusThickMap.contDiffAt.comp z ((hθa.prodMk hφa).prodMk hrc)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUv_o.mem_nhds hzv) fun y hy => by dsimp [H]; rw [if_pos hy.1.1])
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds fun hk =>
          hzv ⟨⟨hk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hk.2.1]⟩,
               show ‖torusThickInvV z‖ < 7 / 4 by linarith [hk.2.2.1]⟩) hH_id)
  have hH_coords {z : Euc4} (hz : z ∈ torusThickOpenDom) (hv2 : ‖torusThickInvV z‖ < 2) :
      H z ∈ torusThickOpenDom ∧
      torusThickInvTheta (H z) = torusThickInvTheta z ∧
      torusThickInvPhi (H z) = torusThickInvPhi z ∧
      torusThickInvV (H z) =
        ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) := by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz
    let v' := ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
      (torusThickInvV z)
    have hv'2 : ‖v'‖ < 2 := by
      rw [ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _)]
      have hψl : ψ ‖torusThickInvV z‖ < 2 := by
        calc ψ ‖torusThickInvV z‖ < ψ 2 := hψ_sm hv2
          _ = 2 := hψ_hi 2 (by linarith)
      have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
      have hmax : (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
          χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ ≤
          max ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖) := by
        nlinarith [le_max_left ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖),
          le_max_right ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖), hb.1, hb.2]
      exact lt_of_le_of_lt hmax (max_lt hv2 hψl)
    have hHz : H z = torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) v' := by
      dsimp [H]; rw [if_pos hz]
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn hv'2
    exact ⟨hHz ▸ ft03c2_torusThickMap_mem_openDom hθn hφn hv'2,
      hHz ▸ hi.1, hHz ▸ hi.2.1, hHz ▸ hi.2.2⟩
  have hH_in_KT2 {z : Euc4} (hz : z ∈ K_T2) : H z ∈ K_T2 := by
    have hc := hH_coords hz.1 (by linarith [hz.2.2.1])
    have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.1])
    have hu := ft03c2_rc2D_unit hψ_sm hψ0 (hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) hvne
    have hnorm : ‖torusThickInvV (H z)‖ =
        (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
        χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ := by
      rw [hc.2.2.2]; exact ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _) (torusThickInvV z)
    have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
    have hlo : ε_r / 4 ≤ ‖torusThickInvV (H z)‖ := by
      rw [hnorm]
      have : ε_r / 4 ≤ ψ ‖torusThickInvV z‖ := by
        rw [← hψ_lo (ε_r / 4) le_rfl]; exact hψ_sm.monotone hz.2.1
      nlinarith [hb.1, hb.2, hz.2.1]
    have hhi : ‖torusThickInvV (H z)‖ ≤ R_r := by
      rw [hnorm]
      have : ψ ‖torusThickInvV z‖ ≤ R_r := by
        rw [← hψ_hi R_r le_rfl]; exact hψ_sm.monotone hz.2.2.1
      nlinarith [hb.1, hb.2, hz.2.2.1]
    have hvp' : 0 < ‖torusThickInvV (H z)‖ := by linarith
    have hv0_eq : (torusThickInvV (H z)) 0 =
        (‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹) * (torusThickInvV z) 0 := by
      have := congrArg (fun w : Euc2 => (‖torusThickInvV (H z)‖ • w) 0) (hc.2.2.2 ▸ hu)
      simp only [smul_smul, mul_inv_cancel₀ hvp'.ne', one_smul, PiLp.smul_apply, smul_eq_mul] at this
      exact this
    have hsc_pos : 0 < ‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹ :=
      mul_pos hvp' (inv_pos.mpr (by linarith [hz.2.1]))
    refine ⟨hc.1, hlo, hhi, by rw [hc.2.1, hc.2.2.1]; exact hz.2.2.2.1, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.1
      rw [hc.2.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h3
      exact ⟨h1, (mul_pos_iff_of_pos_left hsc_pos).mp (hv0_eq ▸ h2), h3⟩
    · rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.2
      rw [hc.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h3
      exact ⟨h1, by nlinarith [hv0_eq, h2, hsc_pos], h3⟩
  have hH_bij : Bijective H := by
    constructor
    · intro z₁ z₂ hEq
      by_cases h1 : z₁ ∈ K_T2 <;> by_cases h2 : z₂ ∈ K_T2
      · have c1 := hH_coords h1.1 (by linarith [h1.2.2.1])
        have c2 := hH_coords h2.1 (by linarith [h2.2.2.1])
        have hθe : torusThickInvTheta z₁ = torusThickInvTheta z₂ := by rw [← c1.2.1, ← c2.2.1, hEq]
        have hφe : torusThickInvPhi z₁ = torusThickInvPhi z₂ := by rw [← c1.2.2.1, ← c2.2.2.1, hEq]
        have hve : torusThickInvV z₁ = torusThickInvV z₂ := by
          have := c1.2.2.2.symm.trans ((congrArg torusThickInvV hEq).trans c2.2.2.2)
          rw [hθe, hφe] at this
          exact (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend (hχ_bnd _ _) (hχ_rad _ _)).1 this
        rw [← torusThickMap_rightInverse h1.1, ← torusThickMap_rightInverse h2.1, hθe, hφe, hve]
      · rw [hH_id z₂ h2] at hEq; exact absurd (hEq ▸ hH_in_KT2 h1) h2
      · rw [hH_id z₁ h1] at hEq; exact absurd (hEq.symm ▸ hH_in_KT2 h2) h1
      · rwa [hH_id z₁ h1, hH_id z₂ h2] at hEq
    · intro y
      by_cases hy : y ∈ K_T2
      · have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hy.1
        obtain ⟨v, hv⟩ := (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend
          (hχ_bnd (torusThickInvTheta y) (torusThickInvPhi y))
          (hχ_rad (torusThickInvTheta y) (torusThickInvPhi y))).2 (torusThickInvV y)
        have hv' : ft03c2_rc2D ψ (χang (torusThickInvTheta y) (torusThickInvPhi y) v) v = torusThickInvV y := hv
        have hv_le : ‖v‖ ≤ R_r := by
          by_contra hgt; push Not at hgt
          rw [ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hgt.le)] at hv'
          linarith [show ‖v‖ = ‖torusThickInvV y‖ from congrArg norm hv', hy.2.2.1]
        let z := torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) v
        have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith)
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith)
        refine ⟨z, ?_⟩
        dsimp [H]; rw [if_pos hdom, hi.1, hi.2.1, hi.2.2, hv']; exact torusThickMap_rightInverse hy.1
      · exact ⟨y, hH_id y hy⟩
  have hH_fd (z : Euc4) : Bijective (fderiv ℝ H z) := by
    by_cases hzk : z ∈ K_T2
    · have hzv : z ∈ U_v :=
        ⟨⟨hzk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hzk.2.1]⟩,
         show ‖torusThickInvV z‖ < 7 / 4 by linarith [hzk.2.2.1]⟩
      have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hinj : Injective (fderiv ℝ H z) := fun a b hab => by
        let dz : Euc4 := a - b
        have hdz0 : fderiv ℝ H z dz = 0 := by simp [dz, map_sub, hab]
        let γ : ℝ → Euc4 := fun t => z + t • dz
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ_d : HasDerivAt γ dz 0 := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z
        have hHγ0 : HasDerivAt (fun t => H (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq (hH_cd.differentiable (by simp) z).hasFDerivAt hγ_d hγ0
          rwa [hdz0] at hc
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U_v :=
          hγ_d.continuousAt.preimage_mem_nhds (hUv_o.mem_nhds (hγ0.symm ▸ hzv))
        have hHz_d : H z ∈ torusThickOpenDom := (hH_in_KT2 hzk).1
        have hθ_d0 : HasDerivAt (fun t => torusThickInvTheta (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.1.symm)
        have hφ_d0 : HasDerivAt (fun t => torusThickInvPhi (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.1.symm)
        have hrc_d0 : HasDerivAt (fun t => ft03c2_rc2D ψ
            (χang (torusThickInvTheta (γ t)) (torusThickInvPhi (γ t)) (torusThickInvV (γ t)))
            (torusThickInvV (γ t))) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.2.symm)
        let dv : Euc2 := fderiv ℝ torusThickInvV z dz
        have hdv_def : HasDerivAt (fun t => torusThickInvV (γ t)) dv 0 :=
          ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzk.1)).differentiableAt (by simp)).hasFDerivAt
            hγ_d hγ0
        let p0 : (Euc2 × Euc2) × Euc2 := ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z)
        let G3 : (Euc2 × Euc2) × Euc2 → Euc2 := fun p => ft03c2_rc2D ψ (χang p.1.1 p.1.2 p.2) p.2
        have hG3_cd : ContDiffAt ℝ ∞ G3 p0 := by
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hzk.1
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hzk.2.1])
          have hvn : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖) p0 :=
            (contDiffAt_norm ℝ (n := ∞) hvne).comp p0 contDiffAt_snd
          have hom : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖⁻¹ • p.2) p0 :=
            (hvn.inv (norm_ne_zero_iff.mpr hvne)).smul contDiffAt_snd
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
          let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
          have hfsq : ContDiff ℝ ∞ fsq :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
          have hcs : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) p0 := by
            have heq : (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) = fun p =>
                Real.smoothTransition ((fsq (p.1.1 - torusBaseE0) + fsq (p.1.2 - torusBaseE0) - (1 / 16 + δ_seam)) / δ_seam) := by
              funext p; simp [χs, fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            rw [heq]
            exact Real.smoothTransition.contDiff.contDiffAt.comp p0
              ((((hfsq.contDiffAt.comp p0 ((contDiffAt_fst.comp p0 contDiffAt_fst).sub contDiffAt_const)).add
                (hfsq.contDiffAt.comp p0 ((contDiffAt_snd.comp p0 contDiffAt_fst).sub contDiffAt_const))).sub
                  contDiffAt_const).div_const δ_seam)
          have hcA := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hφn (by rwa [norm_neg])).comp p0
            ((contDiffAt_snd.comp p0 contDiffAt_fst).prodMk hom.neg)
          have hcB := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hθn homn).comp p0
            ((contDiffAt_fst.comp p0 contDiffAt_fst).prodMk hom)
          have hχa : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χang p.1.1 p.1.2 p.2) p0 :=
            ((hcs.mul hcA).mul hcB).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hvne) fun p hp => by
                dsimp [χang]; rw [if_neg hp])
          exact (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp p0 (hχa.prodMk contDiffAt_snd)
        have hG3_d := (hG3_cd.differentiableAt (by simp)).hasFDerivAt
        have hc1 := ft03c2_comp_hasDerivAt_eq hG3_d ((hθ_d0.prodMk hφ_d0).prodMk hdv_def)
          (by simp [p0, hγ0])
        have hval : fderiv ℝ G3 p0 ((0, 0), dv) = 0 := hc1.unique hrc_d0
        have hlin : HasDerivAt (fun t : ℝ => ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z + t • dv))
            ((0, 0), dv) 0 :=
          ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_const (0 : ℝ) _)).prodMk
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add (torusThickInvV z))
        have hrc_d1 : HasDerivAt (fun t : ℝ => ft03c2_rc2D ψ
            (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z + t • dv))
            (torusThickInvV z + t • dv)) 0 (0 : ℝ) := by
          have hc2 := ft03c2_comp_hasDerivAt_eq hG3_d hlin (by simp [p0])
          rw [hval] at hc2; exact hc2
        have hdv0 : dv = 0 :=
          ft03c2_rc2D_radInv_deriv_inj hc0 (by positivity) hψ_deriv hη_ge hψ_sm hψ0 hψ_lo
            (hχ_bnd _ _) (hχ_rad _ _) hrc_d1
        have hv_d0 : HasDerivAt (fun t => torusThickInvV (γ t)) 0 0 := hdv0 ▸ hdv_def
        have hγ_d0 : HasDerivAt γ 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            (ft03c2_contDiff_torusThickMap.differentiable (by simp) _).hasFDerivAt
            ((hθ_d0.prodMk hφ_d0).prodMk hv_d0) rfl
          rw [show ((0, 0), 0) = (0 : (Euc2 × Euc2) × Euc2) from rfl, map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (torusThickMap_rightInverse ht.1.1).symm)
        exact sub_eq_zero.mp (hγ_d.unique hγ_d0)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    · have hev : H =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds hzk) hH_id
      rw [hev.fderiv_eq, fderiv_id]; exact bijective_id
  obtain ⟨Φ_c, hΦc_eq, _, _, hΦci_out, _⟩ :=
    p1bStep3_lift_openEmb_diffeo hW_o hKT2_cpt hK_sub_W hFW_o hF_cd hinv_cd hleft hright
      hH_cd hH_bij (fun z _ => hH_fd z) hH_id
  refine ⟨Φ_c.symm, hΦci_out, ?_, ?_⟩
  · intro y θ φ v hθn hφn hv1 hzW hds hnA hnB hΦy
    let z := torusThickMap θ φ v
    have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (show ‖v‖ < 2 by linarith)
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hzW] at this; exact this
    by_cases hzk : z ∈ K_T2
    · have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
      have hvne : v ≠ 0 := norm_pos_iff.mp (by
        have h1 : ε_r / 4 ≤ ‖torusThickInvV z‖ := hzk.2.1; rw [hi.2.2] at h1; linarith)
      have hχ1 : χang θ φ v = 1 := by
        dsimp [χang]; rw [if_neg hvne]
        have h1 : χs θ φ = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
        have h2 : ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) = 1 :=
          ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnA ⟨ha, by
            simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hb
            exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hvne))).mp (by linarith), hc'⟩
        have h3 : ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v) = 1 :=
          ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnB ⟨ha, by
            simp only [PiLp.smul_apply, smul_eq_mul] at hb
            nlinarith [inv_pos.mpr (norm_pos_iff.mpr hvne)], hc'⟩
        rw [h1, h2, h3]; ring
      refine ⟨torusThickInvV (H z), ?_, ?_⟩
      · rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
        linarith [hψ_sm.monotone hv1]
      · rw [hy]; congr 1; exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1])
    · rw [hH_id z hzk] at hy
      have hv_sm : ‖v‖ < ε_r := by
        by_contra hge; push Not at hge
        refine hzk ⟨hdom, by rw [hi.2.2]; linarith, by rw [hi.2.2]; linarith,
          by rw [hi.1, hi.2.1]; linarith, ?_, ?_⟩
        · rw [hi.2.1, hi.2.2]; rintro ⟨h1, h2, h3⟩; exact hnA ⟨h1, h2, h3.trans hch⟩
        · rw [hi.1, hi.2.2]; rintro ⟨h1, h2, h3⟩; exact hnB ⟨h1, h2, h3.trans hch⟩
      exact ⟨v, hv_sm, hy⟩
  · intro y θ φ v hθn hφn hv1 hzW hΦy
    let z := torusThickMap θ φ v
    have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (show ‖v‖ < 2 by linarith)
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hzW] at this; exact this
    by_cases hv0 : v = 0
    · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
      have hzk : z ∉ K_T2 := fun hk => by have := hk.2.1; rw [hi.2.2, hv0, norm_zero] at this; linarith
      rw [hy, hH_id z hzk, one_smul]
    · have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
      let s := χang θ φ v
      have hs := hχ_bnd θ φ v
      have hnp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hψp : 0 < ψ ‖v‖ := by rw [← hψ0]; exact hψ_sm hnp
      have hψle : ψ ‖v‖ ≤ ‖v‖ := hψ_le_id ‖v‖ (norm_nonneg v) hv1
      let t : ℝ := ((1 - s) * ‖v‖ + s * ψ ‖v‖) / ‖v‖
      have ht0 : 0 < t := div_pos (by nlinarith [hs.1, hs.2]) hnp
      have ht1 : t ≤ 1 := (div_le_one hnp).mpr (by nlinarith [hs.1, hs.2])
      refine ⟨t, ht0, ht1, ?_⟩
      have hv_eq : torusThickInvV (H z) = t • v := by
        rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2]
        dsimp only [ft03c2_rc2D, t, s]; rw [if_neg hv0]
      rw [hy]; congr 1
      exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1, hv_eq])

/-! ## Section 2 — Torus Lipschitz Bounds, Basis Cones & Slab Containment -/

private lemma ft03c2b2_torusThickMap_dist_le {θ θ' φ φ' v v' : Euc2}
    (hθ' : ‖θ'‖ = 1) (hφ' : ‖φ'‖ = 1) (hv : ‖v‖ ≤ 2) :
    ‖torusThickMap θ φ v - torusThickMap θ' φ' v'‖ ≤ 2 * ‖θ - θ'‖ + 2 * ‖φ - φ'‖ + ‖v - v'‖ := by
  have h1 : ‖(1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v' 0) • θ'‖ ≤
      (3 / 2 : ℝ) * ‖θ - θ'‖ + (1 / 4 : ℝ) * ‖v - v'‖ := by
    have hsplit : (1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v' 0) • θ' =
        (1 + (1 / 4 : ℝ) * v 0) • (θ - θ') + ((1 / 4 : ℝ) * (v 0 - v' 0)) • θ' := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hv0 : |v 0| ≤ 2 := (ft03c2_abs_le_norm v 0).trans hv
    have hab : |1 + (1 / 4 : ℝ) * v 0| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hv0).2]⟩
    have hdv : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using ft03c2_abs_le_norm (v - v') 0
    calc ‖(1 + (1 / 4 : ℝ) * v 0) • (θ - θ') + ((1 / 4 : ℝ) * (v 0 - v' 0)) • θ'‖
        ≤ ‖(1 + (1 / 4 : ℝ) * v 0) • (θ - θ')‖ + ‖((1 / 4 : ℝ) * (v 0 - v' 0)) • θ'‖ := norm_add_le _ _
      _ = |1 + (1 / 4 : ℝ) * v 0| * ‖θ - θ'‖ + (1 / 4 : ℝ) * |v 0 - v' 0| * ‖θ'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (3 / 2 : ℝ) * ‖θ - θ'‖ + (1 / 4 : ℝ) * ‖v - v'‖ := by
          rw [hθ', mul_one]; nlinarith [norm_nonneg (θ - θ')]
  have h2 : ‖(1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v' 1) • φ'‖ ≤
      (3 / 2 : ℝ) * ‖φ - φ'‖ + (1 / 4 : ℝ) * ‖v - v'‖ := by
    have hsplit : (1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v' 1) • φ' =
        (1 + (1 / 4 : ℝ) * v 1) • (φ - φ') + ((1 / 4 : ℝ) * (v 1 - v' 1)) • φ' := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hv1 : |v 1| ≤ 2 := (ft03c2_abs_le_norm v 1).trans hv
    have hab : |1 + (1 / 4 : ℝ) * v 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hv1).1], by linarith [(abs_le.mp hv1).2]⟩
    have hdv : |v 1 - v' 1| ≤ ‖v - v'‖ := by simpa using ft03c2_abs_le_norm (v - v') 1
    calc ‖(1 + (1 / 4 : ℝ) * v 1) • (φ - φ') + ((1 / 4 : ℝ) * (v 1 - v' 1)) • φ'‖
        ≤ ‖(1 + (1 / 4 : ℝ) * v 1) • (φ - φ')‖ + ‖((1 / 4 : ℝ) * (v 1 - v' 1)) • φ'‖ := norm_add_le _ _
      _ = |1 + (1 / 4 : ℝ) * v 1| * ‖φ - φ'‖ + (1 / 4 : ℝ) * |v 1 - v' 1| * ‖φ'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (3 / 2 : ℝ) * ‖φ - φ'‖ + (1 / 4 : ℝ) * ‖v - v'‖ := by
          rw [hφ', mul_one]; nlinarith [norm_nonneg (φ - φ')]
  have hsq : ‖torusThickMap θ φ v - torusThickMap θ' φ' v'‖ ^ 2 =
      ‖(1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v' 0) • θ'‖ ^ 2 +
      ‖(1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v' 1) • φ'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]
    simp [torusThickMap, euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs]
    ring
  have hle_sum : ‖torusThickMap θ φ v - torusThickMap θ' φ' v'‖ ≤
      ‖(1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v' 0) • θ'‖ +
      ‖(1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v' 1) • φ'‖ := by
    nlinarith [hsq, norm_nonneg (torusThickMap θ φ v - torusThickMap θ' φ' v'),
      norm_nonneg ((1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v' 0) • θ'),
      norm_nonneg ((1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v' 1) • φ')]
  linarith [norm_nonneg (θ - θ'), norm_nonneg (φ - φ'), norm_nonneg (v - v')]

private lemma ft03c2b2_rotAngle2D_dist_le (a b : ℝ) {u : Euc2} (hu : ‖u‖ = 1) :
    ‖rotAngle2D a u - rotAngle2D b u‖ ≤ 2 * |a - b| := by
  have hc : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  have hs : |Real.sin a - Real.sin b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  have hu0 : |u 0| ≤ 1 := hu ▸ ft03c2_abs_le_norm u 0
  have hu1 : |u 1| ≤ 1 := hu ▸ ft03c2_abs_le_norm u 1
  have hsq : ‖rotAngle2D a u - rotAngle2D b u‖ ^ 2 =
      ((Real.cos a - Real.cos b) * u 0 - (Real.sin a - Real.sin b) * u 1) ^ 2 +
      ((Real.sin a - Real.sin b) * u 0 + (Real.cos a - Real.cos b) * u 1) ^ 2 := by
    rw [ft03c2b_euc2_norm_sq]; simp only [rotAngle2D, PiLp.sub_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hident : ((Real.cos a - Real.cos b) * u 0 - (Real.sin a - Real.sin b) * u 1) ^ 2 +
      ((Real.sin a - Real.sin b) * u 0 + (Real.cos a - Real.cos b) * u 1) ^ 2 =
      ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← ft03c2b_euc2_norm_sq, hu]; norm_num
  rw [hident, hu_sq, mul_one] at hsq
  have hle : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ (2 * |a - b|) ^ 2 := by
    have h1 : (Real.cos a - Real.cos b) ^ 2 ≤ |a - b| ^ 2 := by rw [← sq_abs (Real.cos a - Real.cos b)]; nlinarith [abs_nonneg (Real.cos a - Real.cos b), abs_nonneg (a - b)]
    have h2 : (Real.sin a - Real.sin b) ^ 2 ≤ |a - b| ^ 2 := by rw [← sq_abs (Real.sin a - Real.sin b)]; nlinarith [abs_nonneg (Real.sin a - Real.sin b), abs_nonneg (a - b)]
    nlinarith [sq_nonneg |a - b|]
  nlinarith [norm_nonneg (rotAngle2D a u - rotAngle2D b u), abs_nonneg (a - b)]

private lemma ft03c2b2_torusThickMap_mem_basisA_of_cone {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {θ : Euc2} (hθ : ‖θ‖ = 1) {β σ : ℝ} (hw : ‖mkEuc2 β σ‖ ≤ 1 / 8) :
    S.torusMap j (torusThickMap θ (rotAngle2D β torusAntiE0) (rotAngle2D σ torusBaseE0)) ∈
      range (S.toThickened.basisA j).map := by
  let w : Euc2 := mkEuc2 (8 * β) (8 * σ)
  have hwn : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 = 64 * ‖mkEuc2 β σ‖ ^ 2 := by
      rw [ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]; simp [w, mkEuc2]; ring
    nlinarith [norm_nonneg w, norm_nonneg (mkEuc2 β σ)]
  let p : attachingRegion := ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hwn⟩),
    mem_sphere_zero_iff_norm.mpr hθ⟩
  refine ⟨p, ?_⟩
  rw [S.basisA_eq j p]
  congr 1; simp only [torusBasisAMap, p, w, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2 <;> ring

private lemma ft03c2b2_torusThickMap_mem_basisB_of_cone {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {φ : Euc2} (hφ : ‖φ‖ = 1) {α σ : ℝ} (hw : ‖mkEuc2 α σ‖ ≤ 1 / 8) :
    S.torusMap j (torusThickMap (rotAngle2D α torusAntiE0) φ (rotAngle2D σ torusAntiE0)) ∈
      range (S.toThickened.basisB j).map := by
  let w : Euc2 := mkEuc2 (8 * α) (8 * σ)
  have hwn : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 = 64 * ‖mkEuc2 α σ‖ ^ 2 := by
      rw [ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]; simp [w, mkEuc2]; ring
    nlinarith [norm_nonneg w, norm_nonneg (mkEuc2 α σ)]
  let p : attachingRegion := ⟨(⟨φ, mem_closedBall_zero_iff.mpr hφ.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hwn⟩),
    mem_sphere_zero_iff_norm.mpr hφ⟩
  refine ⟨p, ?_⟩
  rw [S.basisB_eq j p]
  congr 1; simp only [torusBasisBMap, p, w, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2 <;> ring

private lemma ft03c2b2_basis_disj_base {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  rw [disjoint_left]; intro y hyB hyBase
  have hyT : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
    rcases hyB with hA | hB
    · exact (S.basisA_subset_bdry j hA).1
    · exact (S.basisB_subset_bdry j hB).1
  have hinter : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
      (S.torusMap j '' modelPuncturedTorus4D) := ⟨hyBase, hyT⟩
  rw [S.base_inter_torus j] at hinter
  obtain ⟨_, ⟨p, hp, rfl⟩, hEq_b⟩ := hinter
  let θ_u : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ • (p.1.1 - punctureCenter S.toThickened.genus j),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
        show ‖p.1.1 - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus from hp,
        inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne'])⟩
  let q : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
  have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j q = p := by
    ext <;> simp [punctureSeamMap, q, θ_u, smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne']
  have hglue := S.seam_glue j q
  rw [hp_eq] at hglue
  let sp := S.seamParam j ⟨q.1.1.1, q.2⟩
  have hsp_mem : torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 ∈ modelPuncturedTorus4D :=
    ⟨(sp.1, q.1.2), ⟨le_of_eq sp.2.symm, trivial⟩, rfl⟩
  have hsp_dist : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
  have hsp_inv := ft03c2_torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp sp.1.1.2) (mem_sphere_zero_iff_norm.mp sp.1.2.2)
    (v := q.1.2.1) (by linarith [mem_closedBall_zero_iff.mp q.1.2.2])
  rcases hyB with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [S.basisA_eq j r] at hr
    have hrm : torusBasisAMap r ∈ modelPuncturedTorus4D := by
      have hφn : ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
      have hφ_neg : (rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hle : |(1 / 8 : ℝ) * (r.1.2 : Euc2) 0| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          linarith [ft03c2_abs_le_norm (r.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp r.1.2.2]
        have hsq : ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
      have hdist : (1 / 16 : ℝ) ≤ ‖r.1.1.1 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hφ_neg; nlinarith [sq_nonneg ‖r.1.1.1 - torusBaseE0‖]
      exact ⟨((⟨r.1.1.1, r.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hvn.le⟩), ⟨hdist, trivial⟩, rfl⟩
    have hz_eq : torusBasisAMap r = torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 :=
      S.injOn_torus j hrm hsp_mem (hr.trans (hEq_b.symm.trans hglue))
    have hr_inv := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp r.2)
      (φ := rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 1) torusBaseE0)
      (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]) (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]; norm_num)
    have hφ_eq : sp.1.2.1 = rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0 := by
      rw [← hsp_inv.2.1, ← hz_eq]; exact hr_inv.2.1
    have hφ_neg : sp.1.2.1 0 ≤ -(1 / 2 : ℝ) := by
      rw [hφ_eq]; simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hle : |(1 / 8 : ℝ) * (r.1.2 : Euc2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith [ft03c2_abs_le_norm (r.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp r.1.2.2]
      have hsq : ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
    have := ft03c2b_torusDist_ge_of_neg_half hφ_neg
    nlinarith [sq_nonneg ‖sp.1.1.1 - torusBaseE0‖]
  · rw [S.basisB_eq j r] at hr
    have hrm : torusBasisBMap r ∈ modelPuncturedTorus4D := by
      have hθn : ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 1) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hθ_neg : (rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
        simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hle : |(1 / 8 : ℝ) * (r.1.2 : Euc2) 0| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          linarith [ft03c2_abs_le_norm (r.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp r.1.2.2]
        have hsq : ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
      have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
          ‖r.1.1.1 - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hθ_neg; nlinarith [sq_nonneg ‖r.1.1.1 - torusBaseE0‖]
      exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨r.1.1.1, r.2⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hvn.le⟩), ⟨hdist, trivial⟩, rfl⟩
    have hz_eq : torusBasisBMap r = torusThickMap sp.1.1.1 sp.1.2.1 q.1.2.1 :=
      S.injOn_torus j hrm hsp_mem (hr.trans (hEq_b.symm.trans hglue))
    have hr_inv := ft03c2_torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 1) torusAntiE0)
      (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp r.2)
      (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]; norm_num)
    have hθ_eq : sp.1.1.1 = rotAngle2D ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) torusAntiE0 := by
      rw [← hsp_inv.1, ← hz_eq]; exact hr_inv.1
    have hθ_neg : sp.1.1.1 0 ≤ -(1 / 2 : ℝ) := by
      rw [hθ_eq]; simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hle : |(1 / 8 : ℝ) * (r.1.2 : Euc2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith [ft03c2_abs_le_norm (r.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp r.1.2.2]
      have hsq : ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (r.1.2 : Euc2) 0)]
    have := ft03c2b_torusDist_ge_of_neg_half hθ_neg
    nlinarith [sq_nonneg ‖sp.1.2.1 - torusBaseE0‖]

private lemma ft03c2b2_coneA_mem_slabA {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) {w₀ : ℝ}
    {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hvn : ‖v‖ ≤ 1)
    (hφ0 : φ 0 ≤ -(1 / 2 : ℝ)) (hv0 : 0 < v 0)
    (hw : ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ≤ w₀) :
    S.torusMap j (torusThickMap θ φ v) ∈ p1bStep3_torusSlabA S j w₀ := by
  have hvne : v ≠ 0 := fun h => by rw [h] at hv0; simp at hv0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have homn : ‖-(‖v‖⁻¹ • v)‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
  have hom0 : (-(‖v‖⁻¹ • v)) 0 < 1 := by
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [mul_pos (inv_pos.mpr hvp) hv0]
  have hβ : |torusUnitAngle φ| ≤ w₀ := by
    have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))) 0
    simpa [mkEuc2] using this.trans hw
  have hσ : |torusUnitAngle (-(‖v‖⁻¹ • v))| ≤ w₀ := by
    have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))) 1
    simpa [mkEuc2] using this.trans hw
  have hv1_eq : -(‖v‖⁻¹ * v 1) = -Real.sin (torusUnitAngle (-(‖v‖⁻¹ • v))) := by
    have hrot := congrArg (fun u : Euc2 => u 1) (rotAngle2D_torusUnitAngle homn hom0)
    simpa [rotAngle2D, torusAntiE0] using hrot.symm
  have hv1 : |v 1| ≤ w₀ := by
    have h1 : v 1 = ‖v‖ * Real.sin (torusUnitAngle (-(‖v‖⁻¹ • v))) := by
      have : ‖v‖⁻¹ * v 1 = Real.sin (torusUnitAngle (-(‖v‖⁻¹ • v))) := by linarith
      calc v 1 = ‖v‖ * (‖v‖⁻¹ * v 1) := by field_simp [hvp.ne']
        _ = ‖v‖ * Real.sin (torusUnitAngle (-(‖v‖⁻¹ • v))) := by rw [this]
    rw [h1, abs_mul, abs_of_pos hvp]
    calc ‖v‖ * |Real.sin (torusUnitAngle (-(‖v‖⁻¹ • v)))|
        ≤ 1 * |torusUnitAngle (-(‖v‖⁻¹ • v))| :=
          mul_le_mul hvn (Real.abs_sin_le_abs) (abs_nonneg _) zero_le_one
      _ ≤ w₀ := by linarith
  exact ⟨torusThickMap θ φ v, ⟨θ, φ, v, hθ, hφ, by linarith, hβ, hv1, hv0.le, hvn, rfl⟩, rfl⟩

private lemma ft03c2b2_coneB_mem_slabB {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) {w₀ : ℝ}
    {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hvn : ‖v‖ ≤ 1)
    (hθ0 : θ 0 ≤ -(1 / 2 : ℝ)) (hv0 : v 0 < 0)
    (hw : ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ ≤ w₀) :
    S.torusMap j (torusThickMap θ φ v) ∈ p1bStep3_torusSlabB S j w₀ := by
  have hvne : v ≠ 0 := fun h => by rw [h] at hv0; simp at hv0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have homn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
  have hom0 : (‖v‖⁻¹ • v) 0 < 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith [inv_pos.mpr hvp]
  have hα : |torusUnitAngle θ| ≤ w₀ := by
    have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))) 0
    simpa [mkEuc2] using this.trans hw
  have hσ : |torusUnitAngle (‖v‖⁻¹ • v)| ≤ w₀ := by
    have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))) 1
    simpa [mkEuc2] using this.trans hw
  have hv1_eq : ‖v‖⁻¹ * v 1 = -Real.sin (torusUnitAngle (‖v‖⁻¹ • v)) := by
    have hrot := congrArg (fun u : Euc2 => u 1) (rotAngle2D_torusUnitAngle homn hom0)
    simpa [rotAngle2D, torusAntiE0] using hrot.symm
  have hv1 : |v 1| ≤ w₀ := by
    have h1 : v 1 = -(‖v‖ * Real.sin (torusUnitAngle (‖v‖⁻¹ • v))) := by
      calc v 1 = ‖v‖ * (‖v‖⁻¹ * v 1) := by field_simp [hvp.ne']
        _ = -(‖v‖ * Real.sin (torusUnitAngle (‖v‖⁻¹ • v))) := by rw [hv1_eq]; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos hvp]
    calc ‖v‖ * |Real.sin (torusUnitAngle (‖v‖⁻¹ • v))|
        ≤ 1 * |torusUnitAngle (‖v‖⁻¹ • v)| :=
          mul_le_mul hvn (Real.abs_sin_le_abs) (abs_nonneg _) zero_le_one
      _ ≤ w₀ := by linarith
  exact ⟨torusThickMap θ φ v, ⟨θ, φ, v, hθ, hφ, by linarith, hα, hv1, hv0.le, hvn, rfl⟩, rfl⟩

private lemma ft03c2b2_punctureCenter_dist_ge {g : ℕ} (hg : 1 ≤ g) {j l : Fin g} (hne : j ≠ l) :
    4 * punctureRadius g ≤ ‖punctureCenter g j - punctureCenter g l‖ := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdif : (1 : ℝ) ≤ |(j.1 : ℝ) - (l.1 : ℝ)| := by
    have : j.1 ≠ l.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne this with h | h
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]
      have hle : (j.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast h
      linarith
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
      have hle : (l.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
      linarith
  have hcomp : |(punctureCenter g j - punctureCenter g l) 0| = 2 * |(j.1 : ℝ) - (l.1 : ℝ)| / (8 * (g : ℝ)) := by
    simp only [punctureCenter, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero]
    have hring : -(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ)) -
        (-(1 / 8 : ℝ) + (2 * (l.1 : ℝ) + 1) / (8 * (g : ℝ))) =
        2 * ((j.1 : ℝ) - (l.1 : ℝ)) / (8 * (g : ℝ)) := by ring
    rw [hring, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < 8 * (g : ℝ))]
  have h1 : 4 * punctureRadius g = 2 / (8 * (g : ℝ)) := by
    unfold punctureRadius; field_simp [hg'.ne']; ring
  calc 4 * punctureRadius g = 2 * 1 / (8 * (g : ℝ)) := by rw [h1]; ring
    _ ≤ 2 * |(j.1 : ℝ) - (l.1 : ℝ)| / (8 * (g : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = |(punctureCenter g j - punctureCenter g l) 0| := hcomp.symm
    _ ≤ ‖punctureCenter g j - punctureCenter g l‖ := ft03c2_abs_le_norm _ 0

/-! ## Section 3 — Stage 2: Base-Disc Thickening Expulsion (`ft03c2b2_expel_baseMap_thickening`) -/

set_option maxHeartbeats 1200000 in
/-- Expels `S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)` from `C` via
`p1bStep3_exists_radialExpel_euc4`, assuming `C` already avoids `S.baseMap '' (puncturedDiscBase ∩ {v = 0})`
and `K_avoid`, while keeping `K_avoid` (which includes `K_prot`, torus cores, `A/B` slabs, and
`basisA/basisB`) completely disjoint! -/
private lemma ft03c2b2_expel_baseMap_thickening
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    {Ω_S K_avoid : Set M} (hΩS_o : IsOpen Ω_S) (hKa_cl : IsClosed K_avoid)
    (hBase_sub_Ω : S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ⊆ Ω_S)
    (hKa_disj_base_pos : ∀ p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos,
      (p.2 : Euc2) ≠ 0 → S.baseMap (handleToEuc4 p) ∉ K_avoid)
    {b_C : FramedDiskBoundary M K_obs}
    (hΩ_obs : Disjoint Ω_S K_obs) (hΩ_bC : Disjoint Ω_S (range b_C.map))
    (C : SmoothCap4D b_C) (hGen : P1BStep2GenericCap orient C)
    (hC_disj_Ka : Disjoint (range C.disc.core) K_avoid)
    (hC_disj_baseCore : Disjoint (range C.disc.core)
      (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
        {p : StandardHandle | (p.2 : Euc2) = 0})))) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_S \ K_avoid ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_avoid ∧
      Disjoint (range C'.disc.core)
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let ρ : ℝ := punctureRadius g
  have hρ0 : 0 < ρ := punctureRadius_pos hg
  let B_base : Set Euc4 := handleToEuc4 '' puncturedDiscBase g hg
  have hBb_cpt : IsCompact B_base :=
    (isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous
  let U0 : Set Euc4 := S.baseOpenDom ∩ S.baseMap ⁻¹' Ω_S
  have hU0_o : IsOpen U0 :=
    S.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S.isOpen_baseOpenDom hΩS_o
  have hBb_U0 : B_base ⊆ U0 := fun z hz => ⟨S.base_subset_dom hz, hBase_sub_Ω ⟨z, hz, rfl⟩⟩
  obtain ⟨W_b, inv_b, hWb_o, hBb_Wb, hWb_U0, _, hFWb_o, hinvb_cd, hleft_b, hright_b⟩ :=
    exists_open_diffeo_of_compact_injOn hU0_o hBb_cpt hBb_U0
      (S.contMDiffOn_baseMap.mono inter_subset_left)
      (fun z hz => S.bij_fderiv_baseMap z hz.1) S.injOn_base
  have hWb_dom : W_b ⊆ S.baseOpenDom := hWb_U0.trans inter_subset_left
  have hFb_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S.baseMap W_b :=
    S.contMDiffOn_baseMap.mono hWb_dom
  have hFWb_Ω : S.baseMap '' W_b ⊆ Ω_S := by rintro _ ⟨z, hz, rfl⟩; exact (hWb_U0 hz).2
  -- Step 1: Thickening `η_w > 0` around `B_base` inside `W_b`, and `η_c > 0` around `B_core` avoiding `C.core`:
  obtain ⟨η_w, hηw0, hηw_sub⟩ := hBb_cpt.exists_thickening_subset_open hWb_o hBb_Wb
  let B_core : Set Euc4 := handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0})
  have hBc_cpt : IsCompact B_core :=
    ((isCompact_puncturedDiscBase g hg).inter_right
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        isEmbedding_handleToEuc4.continuous
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hC_cl : IsClosed (range C.disc.core) := (isCompact_range C.disc.core.continuous).isClosed
  have hUc_o : IsOpen (W_b ∩ S.baseMap ⁻¹' (range C.disc.core)ᶜ) :=
    hFb_cd.continuousOn.isOpen_inter_preimage hWb_o hC_cl.isOpen_compl
  have hBc_Uc : B_core ⊆ W_b ∩ S.baseMap ⁻¹' (range C.disc.core)ᶜ := by
    rintro z ⟨p, ⟨hp, hv0⟩, rfl⟩
    exact ⟨hBb_Wb ⟨p, hp, rfl⟩, fun hc => disjoint_left.mp hC_disj_baseCore hc ⟨_, ⟨p, ⟨hp, hv0⟩, rfl⟩, rfl⟩⟩
  obtain ⟨η_c, hηc0, hηc_sub⟩ := hBc_cpt.exists_thickening_subset_open hUc_o hBc_Uc
  let ε_b : ℝ := min (1 / 2) (η_c / 3)
  have hεb0 : 0 < ε_b := lt_min (by norm_num) (by positivity)
  have hεb1 : ε_b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  -- Step 2: Compact `B_out := B_base ∩ {ε_b / 4 ≤ ‖v‖}` avoids `K_avoid`; pick `η_a > 0` around `B_out`!
  let B_out : Set Euc4 := handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | ε_b / 4 ≤ ‖(p.2 : Euc2)‖})
  have hBout_cpt : IsCompact B_out :=
    ((isCompact_puncturedDiscBase g hg).inter_right
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm)).image
        isEmbedding_handleToEuc4.continuous
  have hUa_o : IsOpen (W_b ∩ S.baseMap ⁻¹' K_avoidᶜ) :=
    hFb_cd.continuousOn.isOpen_inter_preimage hWb_o hKa_cl.isOpen_compl
  have hBout_Ua : B_out ⊆ W_b ∩ S.baseMap ⁻¹' K_avoidᶜ := by
    rintro z ⟨p, ⟨hp, hvn⟩, rfl⟩
    have hvn' : ε_b / 4 ≤ ‖(p.2 : Euc2)‖ := hvn
    exact ⟨hBb_Wb ⟨p, hp, rfl⟩, hKa_disj_base_pos p hp (norm_pos_iff.mp (by linarith))⟩
  obtain ⟨η_a, hηa0, hηa_sub⟩ := hBout_cpt.exists_thickening_subset_open hUa_o hBout_Ua
  -- Step 3: Pick `δ_u > 0` and `R_b > 1` strictly below `min (ρ/2) (min (η_w/3) (min (η_c/3) (η_a/3)))`:
  let δ : ℝ := min (ρ / 2) (min (η_w / 3) (min (η_c / 3) (η_a / 3)))
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ_ρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδ_w : δ ≤ η_w / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_c : δ ≤ η_c / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_a : δ ≤ η_a / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let δ_u : ℝ := δ
  let R_b : ℝ := 1 + δ
  have h1Rb : 1 < R_b := by dsimp [R_b]; linarith
  -- Projection helper from `u ∈ {‖u‖ ≤ 1 + δ_u, ∀ j, ρ - δ_u ≤ ‖u - c_j‖}` to `puncturedDiscBase`:
  have hproj_u : ∀ u : Euc2, ‖u‖ ≤ 1 + δ_u → (∀ j : Fin g, ρ - δ_u ≤ ‖u - punctureCenter g j‖) →
      ∃ u₁ : Euc2, ‖u₁‖ ≤ 1 ∧ (∀ j : Fin g, ρ ≤ ‖u₁ - punctureCenter g j‖) ∧ ‖u - u₁‖ ≤ δ_u := by
    intro u hu1 hup
    by_cases hgt : 1 < ‖u‖
    · let u₁ : Euc2 := ‖u‖⁻¹ • u
      have hu1n : ‖u₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      refine ⟨u₁, hu1n.le, fun j => ?_, ?_⟩
      · let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu1n.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact outerAnnulus_subset_puncturedDiscBase g hg (by simp [q, hu1n]; norm_num : (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖) j
      · have hsub : u - u₁ = ((‖u‖ - 1) / ‖u‖) • u := by
          dsimp [u₁]; rw [sub_div, div_self (by linarith : ‖u‖ ≠ 0), sub_smul, one_smul, one_div]
        rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_mul_cancel₀ _ (by linarith : ‖u‖ ≠ 0)]; linarith
    · push Not at hgt
      by_cases hall : ∀ j : Fin g, ρ ≤ ‖u - punctureCenter g j‖
      · exact ⟨u, hgt, hall, by rw [sub_self, norm_zero]; exact hδ0.le⟩
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hpos : 0 < ‖u - punctureCenter g j₀‖ := by linarith [hup j₀]
        let u₁ : Euc2 := punctureCenter g j₀ + (ρ / ‖u - punctureCenter g j₀‖) • (u - punctureCenter g j₀)
        have hdist_j0 : ‖u₁ - punctureCenter g j₀‖ = ρ := by
          rw [show u₁ - punctureCenter g j₀ = (ρ / ‖u - punctureCenter g j₀‖) • (u - punctureCenter g j₀) by
            dsimp [u₁]; abel, norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le hpos.le),
            div_mul_cancel₀ _ hpos.ne']
        refine ⟨u₁, (punctureBall_norm_lt_quarter hg j₀ hdist_j0.le).le.trans (by norm_num), fun l => ?_, ?_⟩
        · by_cases hlj : l = j₀
          · rw [hlj, hdist_j0]
          · have hsep := ft03c2b2_punctureCenter_dist_ge hg hlj
            have htri : ‖punctureCenter g j₀ - punctureCenter g l‖ ≤
                ‖punctureCenter g j₀ - u₁‖ + ‖u₁ - punctureCenter g l‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (punctureCenter g j₀ - u₁) (u₁ - punctureCenter g l)
            rw [norm_sub_rev (punctureCenter g j₀) u₁, hdist_j0] at htri
            rw [norm_sub_rev] at hsep; linarith
        · have hsub : u - u₁ = (-(ρ - ‖u - punctureCenter g j₀‖) / ‖u - punctureCenter g j₀‖) • (u - punctureCenter g j₀) := by
            have : u - u₁ = (u - punctureCenter g j₀) - (ρ / ‖u - punctureCenter g j₀‖) • (u - punctureCenter g j₀) := by
              dsimp [u₁]; abel
            rw [this, neg_div, neg_smul, sub_div, div_self hpos.ne', sub_smul, one_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, neg_div, abs_neg,
            abs_of_nonneg (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']
          linarith [hup j₀]
  have hproj_v : ∀ v : Euc2, ‖v‖ ≤ R_b → ∃ v₁ : Euc2, ‖v₁‖ ≤ 1 ∧ ‖v - v₁‖ ≤ δ ∧ (ε_b / 4 ≤ ‖v‖ → ε_b / 4 ≤ ‖v₁‖) := by
    intro v hv
    by_cases hle : ‖v‖ ≤ 1
    · exact ⟨v, hle, by rw [sub_self, norm_zero]; exact hδ0.le, id⟩
    · push Not at hle
      refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)], ?_, ?_⟩
      · have hsub : v - ‖v‖⁻¹ • v = ((‖v‖ - 1) / ‖v‖) • v := by
          rw [sub_div, div_self (by linarith : ‖v‖ ≠ 0), sub_smul, one_smul, one_div]
        rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_mul_cancel₀ _ (by linarith : ‖v‖ ≠ 0)]; dsimp [R_b] at hv; linarith
      · intro _; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]; linarith
  -- Smooth cutoff `χ_base`: `1` on `puncturedDiscBase`, `0` outside `{‖u‖ ≤ 1 + δ_u, ∀ j, ρ - δ_u ≤ ‖u - c_j‖}`!
  let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
  have hfsq_cd : ContDiff ℝ ∞ fsq :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hfsq_eq (u : Euc2) : fsq u = ‖u‖ ^ 2 := by rw [ft03c2b_euc2_norm_sq]
  let χ_out : Euc2 → ℝ := fun u =>
    1 - Real.smoothTransition ((fsq u - 1) / ((1 + δ_u) ^ 2 - 1))
  let χ_hole (j : Fin g) : Euc2 → ℝ := fun u =>
    Real.smoothTransition ((fsq (u - punctureCenter g j) - (ρ - δ_u) ^ 2) / (ρ ^ 2 - (ρ - δ_u) ^ 2))
  let χ_base : Euc2 → ℝ := fun u => χ_out u * ∏ j : Fin g, χ_hole j u
  have hχ_cd : ContDiff ℝ ∞ χ_base := by
    have ho : ContDiff ℝ ∞ χ_out :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hfsq_cd.sub contDiff_const).div_const _))
    have hh : ∀ j : Fin g, ContDiff ℝ ∞ (χ_hole j) := fun j =>
      Real.smoothTransition.contDiff.comp (((hfsq_cd.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
    have hprod : ∀ s : Finset (Fin g), ContDiff ℝ ∞ (fun u => ∏ j ∈ s, χ_hole j u) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc2 => (1 : ℝ)))
      | @insert a s ha ih =>
        simpa [Finset.prod_insert ha] using (hh a).mul ih
    exact ho.mul (hprod Finset.univ)
  have hχ_bnd (u : Euc2) : χ_base u ∈ Icc (0 : ℝ) 1 := by
    have h1 : χ_out u ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [χ_out]; linarith [Real.smoothTransition.le_one ((fsq u - 1) / ((1 + δ_u) ^ 2 - 1))],
      by dsimp [χ_out]; linarith [Real.smoothTransition.nonneg ((fsq u - 1) / ((1 + δ_u) ^ 2 - 1))]⟩
    have h2 : ∀ j : Fin g, χ_hole j u ∈ Icc (0 : ℝ) 1 := fun j =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hp : 0 ≤ (∏ j : Fin g, χ_hole j u) ∧ (∏ j : Fin g, χ_hole j u) ≤ 1 := by
      have hind : ∀ s : Finset (Fin g), 0 ≤ (∏ j ∈ s, χ_hole j u) ∧ (∏ j ∈ s, χ_hole j u) ≤ 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact ⟨mul_nonneg (h2 a).1 ih.1, by nlinarith [(h2 a).1, (h2 a).2, ih.1, ih.2]⟩
      exact hind Finset.univ
    exact ⟨mul_nonneg h1.1 hp.1, by nlinarith [h1.1, h1.2, hp.1, hp.2]⟩
  have hχ_one (p : StandardHandle) (hp : p ∈ puncturedDiscBase g hg) : χ_base p.1.1 = 1 := by
    have ho : χ_out p.1.1 = 1 := by
      dsimp [χ_out]; rw [hfsq_eq]
      have hle : ‖(p.1 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.1.2, norm_nonneg (p.1 : Euc2)]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)), sub_zero]
    have hh : ∀ j : Fin g, χ_hole j p.1.1 = 1 := fun j => by
      dsimp [χ_hole]; rw [hfsq_eq]
      have hge : ρ ^ 2 ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ ^ 2 := by nlinarith [hp j]
      have hden : 0 < ρ ^ 2 - (ρ - δ_u) ^ 2 := by nlinarith
      exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))
    dsimp [χ_base]; rw [ho, one_mul, Finset.prod_eq_one fun j _ => hh j]
  have hχ_nz (u : Euc2) (h : χ_base u ≠ 0) : ‖u‖ ≤ 1 + δ_u ∧ ∀ j : Fin g, ρ - δ_u ≤ ‖u - punctureCenter g j‖ := by
    have h1 : χ_out u ≠ 0 := fun hz => h (by dsimp [χ_base]; rw [hz, zero_mul])
    have h2 : ∀ j : Fin g, χ_hole j u ≠ 0 := fun j hz => h (by
      dsimp [χ_base]; rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero])
    refine ⟨?_, fun j => ?_⟩
    · by_contra hgt; push Not at hgt
      apply h1; dsimp [χ_out]; rw [hfsq_eq]
      have hden : 0 < (1 + δ_u) ^ 2 - 1 := by nlinarith
      have hsq : (1 + δ_u) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith)), sub_self]
    · by_contra hlt; push Not at hlt
      apply h2 j; dsimp [χ_hole]; rw [hfsq_eq]
      have hden : 0 < ρ ^ 2 - (ρ - δ_u) ^ 2 := by nlinarith
      have hsq : ‖u - punctureCenter g j‖ ^ 2 ≤ (ρ - δ_u) ^ 2 := by nlinarith [norm_nonneg (u - punctureCenter g j)]
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  -- Compact box `K_box ⊆ W_b` and active support `K_act := K_box ∩ {ε_b / 4 ≤ ‖v‖}` inside `W_b \ S.baseMap⁻¹' K_avoid`:
  let K_box : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_u ∧
    (∀ j : Fin g, ρ - δ_u ≤ ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖) ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ R_b}
  have hKbox_cl : IsClosed K_box := by
    have heq : K_box = {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 + δ_u} ∩
        ((⋂ j : Fin g, {z : Euc4 | ρ - δ_u ≤ ‖euc4FstCLM z - punctureCenter g j‖}) ∩
          {z : Euc4 | ‖euc4SndCLM z‖ ≤ R_b}) := by
      ext z; simp [K_box, euc4FstCLM, euc4SndCLM]
    rw [heq]
    exact (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
      ((isClosed_iInter fun j : Fin g =>
        isClosed_le continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hKbox_cpt : IsCompact K_box := by
    refine Metric.isCompact_of_isClosed_isBounded hKbox_cl (isBounded_iff_forall_norm_le.mpr ⟨(1 + δ_u) + R_b, fun z hz => ?_⟩)
    have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]
      simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.1, hz.2.2]
  have hKbox_Wb : K_box ⊆ W_b := fun z ⟨hu1, hup, hv⟩ => by
    obtain ⟨u₁, hu₁1, hu₁p, hdu⟩ := hproj_u _ hu1 hup
    obtain ⟨v₁, hv₁1, hdv, _⟩ := hproj_v _ hv
    let p₁ : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁1⟩, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁1⟩)
    apply hηw_sub
    refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₁, ⟨p₁, hu₁p, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - handleToEuc4 p₁‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - u₁‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - v₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]
      simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, mkEuc4, p₁, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (z - handleToEuc4 p₁), norm_nonneg ((euc4ToEuc2Prod z).1 - u₁),
      norm_nonneg ((euc4ToEuc2Prod z).2 - v₁)]
  let K_act : Set Euc4 := K_box ∩ {z : Euc4 | ε_b / 4 ≤ ‖(euc4ToEuc2Prod z).2‖}
  have hKact_cpt : IsCompact K_act :=
    hKbox_cpt.inter_right (isClosed_le continuous_const euc4SndCLM.continuous.norm)
  have hKact_Ua : K_act ⊆ W_b ∩ S.baseMap ⁻¹' K_avoidᶜ := fun z ⟨⟨hu1, hup, hv⟩, hvl⟩ => by
    obtain ⟨u₁, hu₁1, hu₁p, hdu⟩ := hproj_u _ hu1 hup
    obtain ⟨v₁, hv₁1, hdv, hv₁l⟩ := hproj_v _ hv
    let p₁ : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁1⟩, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁1⟩)
    apply hηa_sub
    refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₁, ⟨p₁, ⟨hu₁p, hv₁l hvl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - handleToEuc4 p₁‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - u₁‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - v₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]
      simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, mkEuc4, p₁, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (z - handleToEuc4 p₁), norm_nonneg ((euc4ToEuc2Prod z).1 - u₁),
      norm_nonneg ((euc4ToEuc2Prod z).2 - v₁)]
  obtain ⟨Φ, hΦ_out_box, hΦ_fix, hΦ_expel, _⟩ :=
    p1bStep3_exists_radialExpel_euc4 hWb_o hKbox_cpt hKbox_Wb hFWb_o hFb_cd hinvb_cd hleft_b hright_b
      hεb0 hεb1 h1Rb hχ_cd hχ_bnd (fun z hχ hv => ⟨(hχ_nz _ hχ).1, (hχ_nz _ hχ).2, hv⟩)
  let K_supp : Set M := S.baseMap '' K_act
  have hKs_cpt : IsCompact K_supp :=
    hKact_cpt.image_of_continuousOn (hFb_cd.continuousOn.mono (inter_subset_left.trans hKbox_Wb))
  have hKs_sub : K_supp ⊆ Ω_S \ K_avoid := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨hFWb_Ω ⟨z, (hKact_Ua hz).1, rfl⟩, (hKact_Ua hz).2⟩
  have hΦ_out : ∀ x ∉ K_supp, Φ x = x := fun x hx => by
    by_cases hxb : x ∈ S.baseMap '' K_box
    · obtain ⟨z, hz, rfl⟩ := hxb
      have hlt : ‖(euc4ToEuc2Prod z).2‖ < ε_b / 4 := by
        by_contra hge; push Not at hge; exact hx ⟨z, ⟨hz, hge⟩, rfl⟩
      exact hΦ_fix z (hKbox_Wb hz) (Or.inr (Or.inl hlt.le))
    · exact hΦ_out_box x hxb
  obtain ⟨C', hFr', hCo', hCopt', hG', hsi', hgm'⟩ :=
    ft03c2b1b_apply_compact_diffeo orient C hGen hKs_cpt (hKs_sub.trans sdiff_subset) hΩ_obs hΩ_bC Φ hΦ_out
  refine ⟨K_supp, Φ, C', hKs_cpt, hKs_sub, hΦ_out, hFr', hCo', hCopt', hG', hsi', hgm', ?_, ?_⟩
  · rw [hCo', disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKa
    by_cases hyK : y ∈ K_supp
    · have hΦK : Φ y ∈ K_supp := by by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
      exact (hKs_sub hΦK).2 hKa
    · rw [hΦ_out y hyK] at hKa; exact disjoint_left.mp hC_disj_Ka hy hKa
  · rw [hCo', disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    have hzW : handleToEuc4 p ∈ W_b := hBb_Wb ⟨p, hp, rfl⟩
    have hχ1 : χ_base (euc4ToEuc2Prod (handleToEuc4 p)).1 = 1 := by
      simpa [handleToEuc4] using hχ_one p hp
    have hv1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    obtain ⟨v₀, _, hv₀_lt, hy_eq⟩ := hΦ_expel y (handleToEuc4 p) hzW hχ1 hv1 hEq.symm
    have hy_in_Uc : euc2ProdToEuc4 (p.1.1, v₀) ∈ W_b ∩ S.baseMap ⁻¹' (range C.disc.core)ᶜ := by
      apply hηc_sub
      let p₀ : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, ⟨p₀, ⟨hp, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (p.1.1, v₀) - handleToEuc4 p₀‖ ^ 2 = ‖v₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ft03c2b_euc2_norm_sq]
        simp [euc2ProdToEuc4, handleToEuc4, mkEuc4, p₀]
      have hnorm : ‖euc2ProdToEuc4 (p.1.1, v₀) - handleToEuc4 p₀‖ = ‖v₀‖ := by
        nlinarith [hsq, norm_nonneg (euc2ProdToEuc4 (p.1.1, v₀) - handleToEuc4 p₀), norm_nonneg v₀]
      rw [hnorm]; exact hv₀_lt.trans_le ((min_le_right _ _).trans (by linarith))
    have hy_eq' : y = S.baseMap (euc2ProdToEuc4 (p.1.1, v₀)) := by
      simpa [handleToEuc4] using hy_eq
    exact hy_in_Uc.2 (hy_eq' ▸ hy)

/-! ## Section 4 — Stage 3: Single-Torus Thickening Expulsion (`ft03c2b2_expel_single_torus_thickening`) -/

set_option maxHeartbeats 1800000 in
/-- On a single torus handle `j₀` inside open embedding `(W_j, S.torusMap j₀, inv_j)`, assuming
`C` already avoids `modelPuncturedTorusCore`, `A/B` slabs (`w₀`), `basisA/basisB`, and `punctureSeam`,
expels ALL of `S.torusMap j₀ '' modelPuncturedTorus4D` via `coneExpel_A → coneExpel_B → torus_radialExpel_mono`,
keeping compact `K_avoid` (disjoint from `torus \ (basisA ∪ basisB ∪ punctureSeam)`) untouched! -/
private lemma ft03c2b2_expel_single_torus_thickening
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    (j₀ : Fin S.toThickened.genus)
    {W_j : Set Euc4} {inv_j : M → Euc4}
    (hWj_o : IsOpen W_j) (htor_Wj : modelPuncturedTorus4D ⊆ W_j)
    (hWj_dom : W_j ⊆ S.torusOpenDom j₀) (hWj_tdom : W_j ⊆ torusThickOpenDom)
    (hFWj_o : IsOpen (S.torusMap j₀ '' W_j))
    (hinvj_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_j (S.torusMap j₀ '' W_j))
    (hleft_j : ∀ z ∈ W_j, inv_j (S.torusMap j₀ z) = z)
    (hright_j : ∀ y ∈ S.torusMap j₀ '' W_j, S.torusMap j₀ (inv_j y) = y)
    {K_avoid : Set M} (hKa_cl : IsClosed K_avoid)
    (hKa_disj_tor_open : ∀ z ∈ modelPuncturedTorus4D,
      S.torusMap j₀ z ∉ range (S.toThickened.basisA j₀).map →
      S.torusMap j₀ z ∉ range (S.toThickened.basisB j₀).map →
      (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      S.torusMap j₀ z ∉ K_avoid)
    {b_C : FramedDiskBoundary M K_obs}
    (hWj_obs : Disjoint (S.torusMap j₀ '' W_j) K_obs)
    (hWj_bC : Disjoint (S.torusMap j₀ '' W_j) (range b_C.map))
    (C : SmoothCap4D b_C) (hGen : P1BStep2GenericCap orient C)
    (hC_disj_Ka : Disjoint (range C.disc.core) K_avoid)
    {w₀ : ℝ} (hw0 : 0 < w₀) (hw016 : w₀ < 1 / 16)
    (hC_disj_core : Disjoint (range C.disc.core) (S.torusMap j₀ '' modelPuncturedTorusCore))
    (hC_disj_slA : Disjoint (range C.disc.core) (p1bStep3_torusSlabA S j₀ w₀))
    (hC_disj_slB : Disjoint (range C.disc.core) (p1bStep3_torusSlabB S j₀ w₀))
    (hC_disj_bA : Disjoint (range C.disc.core) (range (S.toThickened.basisA j₀).map))
    (hC_disj_bB : Disjoint (range C.disc.core) (range (S.toThickened.basisB j₀).map))
    (hC_disj_seam : Disjoint (range C.disc.core)
      (S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j₀))) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ (S.torusMap j₀ '' W_j) \ K_avoid ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_avoid ∧
      Disjoint (range C'.disc.core) (S.torusMap j₀ '' modelPuncturedTorus4D) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have hFj_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S.torusMap j₀) W_j :=
    (S.contMDiffOn_torusMap j₀).mono hWj_dom
  have hC_cl : IsClosed (range C.disc.core) := (isCompact_range C.disc.core.continuous).isClosed
  have hUC_o : IsOpen (W_j ∩ S.torusMap j₀ ⁻¹' (range C.disc.core)ᶜ) :=
    hFj_cd.continuousOn.isOpen_inter_preimage hWj_o hC_cl.isOpen_compl
  -- Gap 1: `ε_core ∈ (0, 1/4)` such that `‖v‖ ≤ ε_core` on `modelPuncturedTorus4D` avoids `C.core`:
  have hCore_cpt : IsCompact modelPuncturedTorusCore := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact hcl.isCompact.image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))
  have hCore_UC : modelPuncturedTorusCore ⊆ W_j ∩ S.torusMap j₀ ⁻¹' (range C.disc.core)ᶜ := fun z hz =>
    ⟨htor_Wj (by rcases hz with ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩),
     fun hc => disjoint_left.mp hC_disj_core hc ⟨z, hz, rfl⟩⟩
  obtain ⟨η_core, hηcore0, hηcore_sub⟩ := hCore_cpt.exists_thickening_subset_open hUC_o hCore_UC
  let ε_core : ℝ := min (1 / 8) (η_core / 2)
  have hεc0 : 0 < ε_core := lt_min (by norm_num) (by positivity)
  have hεc4 : ε_core < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hC_disj_vle : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 → ‖v‖ ≤ ε_core →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C.disc.core := fun θ φ v hθ hφ hd hv => by
    have hmem : torusThickMap θ φ v ∈ Metric.thickening η_core modelPuncturedTorusCore := by
      refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ φ 0,
        ⟨(⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩), hd, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hle := ft03c2b2_torusThickMap_dist_le hθ hφ (show ‖v‖ ≤ 2 by linarith) (θ := θ) (φ := φ) (v' := 0)
      simp only [sub_self, norm_zero, mul_zero, add_zero, sub_zero] at hle
      have hle' : ‖torusThickMap θ φ v - torusThickMap θ φ 0‖ ≤ ‖v‖ := by linarith
      have hε_le : ε_core ≤ η_core / 2 := min_le_right _ _
      linarith
    exact (hηcore_sub hmem).2
  -- Gap 2: `δ_seam ∈ (0, 1/16)` such that `{1/16 ≤ d(θ, φ) ≤ 1/16 + 2 * δ_seam, ‖v‖ ≤ 1}` avoids `C.core`:
  have hSeam_tor : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
      ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 = 1 / 16 → ‖v‖ ≤ 1 →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C.disc.core := fun θ φ v hθ hφ hd hv => by
    let sp : torusPuncturedBdry := ⟨(⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩), hd⟩
    let uS1 : BoundaryS1 := (S.seamParam j₀).symm sp
    let q : attachingRegion := ⟨(⟨uS1.1, sphere_subset_closedBall uS1.2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), uS1.2⟩
    have hgl := S.seam_glue j₀ q
    have hsp : S.seamParam j₀ ⟨q.1.1.1, q.2⟩ = sp := by
      change S.seamParam j₀ uS1 = sp; exact (S.seamParam j₀).apply_symm_apply sp
    rw [hsp] at hgl
    change S.baseMap (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j₀ q)) =
      S.torusMap j₀ (torusThickMap θ φ v) at hgl
    rw [← hgl]
    refine fun hc => disjoint_left.mp hC_disj_seam hc ⟨_, ⟨punctureSeamMap S.toThickened.genus S.genus_pos j₀ q, ?_, rfl⟩, rfl⟩
    change ‖(punctureCenter S.toThickened.genus j₀ + punctureRadius S.toThickened.genus • (q.1.1 : Euc2)) -
      punctureCenter S.toThickened.genus j₀‖ = punctureRadius S.toThickened.genus
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos S.genus_pos),
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
  let P_tor : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) := torusPunctured2D ×ˢ Set.univ
  have hPtor_cpt : IsCompact P_tor :=
    (isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact.prod isCompact_univ
  let f_tor : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hftor_cont : Continuous f_tor :=
    ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hδseam_ex : ∃ δ_seam ∈ Ioo (0 : ℝ) (1 / 16), ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * δ_seam →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C.disc.core := by
    let g_d : (BoundaryS1 × BoundaryS1) × ClosedD2 → ℝ := fun p =>
      ‖(p.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(p.1.2 : Euc2) - torusBaseE0‖ ^ 2
    have hgd_cont : Continuous g_d :=
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2)
    let E_hit : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
      P_tor ∩ f_tor ⁻¹' (W_j ∩ S.torusMap j₀ ⁻¹' range C.disc.core)
    have hE_cl : IsClosed E_hit := by
      have hC_pre : IsClosed (P_tor ∩ (S.torusMap j₀ ∘ f_tor) ⁻¹' range C.disc.core) :=
        ((hFj_cd.continuousOn.comp hftor_cont.continuousOn (fun p hp => htor_Wj ⟨p, hp, rfl⟩))).preimage_isClosed_of_isClosed
          hPtor_cpt.isClosed hC_cl
      convert hC_pre using 1; ext p; constructor
      · rintro ⟨hp, -, hc⟩; exact ⟨hp, hc⟩
      · rintro ⟨hp, hc⟩; exact ⟨hp, htor_Wj ⟨p, hp, rfl⟩, hc⟩
    have hE_cpt : IsCompact E_hit := hPtor_cpt.of_isClosed_subset hE_cl inter_subset_left
    by_cases hne : E_hit.Nonempty
    · obtain ⟨p₀, hp₀E, hp₀min⟩ := hE_cpt.exists_isMinOn hne hgd_cont.continuousOn
      have hgt : (1 / 16 : ℝ) < g_d p₀ := by
        refine lt_of_le_of_ne hp₀E.1.1 fun heq => ?_
        exact hSeam_tor p₀.1.1.1 p₀.1.2.1 p₀.2.1 (mem_sphere_zero_iff_norm.mp p₀.1.1.2)
          (mem_sphere_zero_iff_norm.mp p₀.1.2.2) heq.symm (mem_closedBall_zero_iff.mp p₀.2.2) hp₀E.2.2
      let δ_seam : ℝ := min (1 / 32) ((g_d p₀ - 1 / 16) / 4)
      refine ⟨δ_seam, ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
      intro θ φ v hθ hφ hv hd1 hd2 hhit
      let p : (BoundaryS1 × BoundaryS1) × ClosedD2 :=
        ((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩), ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
      have hpE : p ∈ E_hit := ⟨⟨hd1, trivial⟩, htor_Wj ⟨p, ⟨hd1, trivial⟩, rfl⟩, hhit⟩
      have hle := hp₀min hpE
      have : δ_seam ≤ (g_d p₀ - 1 / 16) / 4 := min_le_right _ _
      dsimp [g_d, p] at hle; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 32, ⟨by norm_num, by norm_num⟩, fun θ φ v hθ hφ hv hd1 _ hhit => ?_⟩
      let p : (BoundaryS1 × BoundaryS1) × ClosedD2 :=
        ((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩), ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
      have hpE : p ∈ E_hit := ⟨⟨hd1, trivial⟩, htor_Wj ⟨p, ⟨hd1, trivial⟩, rfl⟩, hhit⟩
      rw [hne] at hpE; exact hpE
  obtain ⟨δ_seam, ⟨hδs0, hδs16⟩, hC_disj_seamCol⟩ := hδseam_ex
  -- Gap 3: `(δ_AB, r_hi_in)` such that `A`-shell and `B`-shell (`r_hi_in ≤ ‖v‖ ≤ 1`, `‖w‖ ≤ 1/8 + δ_AB`) avoid `C.core`:
  let K_bAB : Set Euc4 := range torusBasisAMap ∪ range torusBasisBMap
  have hKbAB_cpt : IsCompact K_bAB := by
    have hcA : Continuous torusBasisAMap :=
      ft03c2_contDiff_torusThickMap.continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (contDiff_rotAngle2D.continuous.comp
            ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk continuous_const))).prodMk
          (contDiff_rotAngle2D.continuous.comp
            ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk continuous_const)))
    have hcB : Continuous torusBasisBMap :=
      ft03c2_contDiff_torusThickMap.continuous.comp
        (((contDiff_rotAngle2D.continuous.comp
            ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk continuous_const)).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
          (contDiff_rotAngle2D.continuous.comp
            ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).prodMk continuous_const)))
    exact (isCompact_range hcA).union (isCompact_range hcB)
  have hKbAB_UC : K_bAB ⊆ W_j ∩ S.torusMap j₀ ⁻¹' (range C.disc.core)ᶜ := by
    rintro z (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · have hmem : S.torusMap j₀ (torusBasisAMap p) ∈ range (S.toThickened.basisA j₀).map := ⟨p, S.basisA_eq j₀ p⟩
      exact ⟨htor_Wj (by
        have hφn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
        have hφ_neg : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
          simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hle : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp p.1.2.2]
          have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
          linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
        have hdist : (1 / 16 : ℝ) ≤ ‖(p.1.1 : Euc2) - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
          have := ft03c2b_torusDist_ge_of_neg_half hφ_neg; nlinarith [sq_nonneg ‖(p.1.1 : Euc2) - torusBaseE0‖]
        exact ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨_, mem_closedBall_zero_iff.mpr hvn.le⟩), ⟨hdist, trivial⟩, rfl⟩),
        fun hc => disjoint_left.mp hC_disj_bA hc hmem⟩
    · have hmem : S.torusMap j₀ (torusBasisBMap p) ∈ range (S.toThickened.basisB j₀).map := ⟨p, S.basisB_eq j₀ p⟩
      exact ⟨htor_Wj (by
        have hθn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hvn : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hθ_neg : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
          simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hle : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp p.1.2.2]
          have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
          linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
        have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
            ‖(p.1.1 : Euc2) - torusBaseE0‖ ^ 2 := by
          have := ft03c2b_torusDist_ge_of_neg_half hθ_neg; nlinarith [sq_nonneg ‖(p.1.1 : Euc2) - torusBaseE0‖]
        exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨p.1.1.1, p.2⟩),
          ⟨_, mem_closedBall_zero_iff.mpr hvn.le⟩), ⟨hdist, trivial⟩, rfl⟩),
        fun hc => disjoint_left.mp hC_disj_bB hc hmem⟩
  obtain ⟨η_AB, hηAB0, hηAB_sub⟩ := hKbAB_cpt.exists_thickening_subset_open hUC_o hKbAB_UC
  let δ_AB : ℝ := min (1 / 16) (η_AB / 32)
  have hδAB0 : 0 < δ_AB := lt_min (by norm_num) (by positivity)
  have hδAB16 : δ_AB ≤ 1 / 16 := min_le_left _ _
  let r_hi_in : ℝ := max (1 / 2) (1 - η_AB / 4)
  have hrhi_lo : 1 / 2 ≤ r_hi_in := le_max_left _ _
  have hrhi_lt1 : r_hi_in < 1 := max_lt (by norm_num) (by linarith)
  have hC_disj_shellA : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → r_hi_in ≤ ‖v‖ → ‖v‖ ≤ 1 →
      φ 0 < 0 → 0 < v 0 →
      ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ≤ 1 / 8 + δ_AB →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C.disc.core := fun θ φ v hθ hφ hvl hvu hφ0 hv0 hw => by
    have hvp : 0 < ‖v‖ := by linarith
    let β := torusUnitAngle φ
    let σ := torusUnitAngle (-(‖v‖⁻¹ • v))
    let r_w := ‖mkEuc2 β σ‖
    let s : ℝ := if r_w ≤ 1 / 8 then 1 else (1 / 8) / r_w
    have hs1 : s ≤ 1 := by
      dsimp [s]; split_ifs with h
      · exact le_rfl
      · exact (div_le_one (by linarith)).mpr (le_of_not_ge h)
    have hs0 : 0 < s := by
      dsimp [s]; split_ifs with h
      · exact zero_lt_one
      · exact div_pos (by norm_num) (by linarith)
    have h1ms : 1 - s ≤ 8 * δ_AB := by
      dsimp [s]; split_ifs with h
      · linarith
      · have hrp : 0 < r_w := by linarith
        have : 1 - (1 / 8 : ℝ) / r_w = (r_w - 1 / 8) / r_w := by field_simp [hrp.ne']
        rw [this, div_le_iff₀ hrp]; nlinarith [show r_w ≤ 1 / 8 + δ_AB from hw, show 1 / 8 ≤ r_w by linarith]
    have hβ_le : |β| ≤ 1 / 4 := (ft03c2_abs_le_norm (mkEuc2 β σ) 0).trans (by simpa [mkEuc2] using hw.trans (by linarith))
    have hσ_le : |σ| ≤ 1 / 4 := (ft03c2_abs_le_norm (mkEuc2 β σ) 1).trans (by simpa [mkEuc2] using hw.trans (by linarith))
    let φ' := rotAngle2D (s * β) torusAntiE0
    let v' := rotAngle2D (s * σ) torusBaseE0
    have hφ'_n : ‖φ'‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hv'_n : ‖v'‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
    have hw' : ‖mkEuc2 (s * β) (s * σ)‖ ≤ 1 / 8 := by
      have hsq : ‖mkEuc2 (s * β) (s * σ)‖ = s * r_w := by
        have : mkEuc2 (s * β) (s * σ) = s • mkEuc2 β σ := by
          ext i; fin_cases i <;> simp [mkEuc2]
        rw [this, norm_smul, Real.norm_of_nonneg hs0.le]
      rw [hsq]; dsimp [s]; split_ifs with h
      · linarith
      · rw [div_mul_cancel₀ _ (by linarith)]
    have hz'_in : torusThickMap θ φ' v' ∈ range torusBasisAMap := by
      let w : Euc2 := mkEuc2 (8 * (s * β)) (8 * (s * σ))
      have hwn : ‖w‖ ≤ 1 := by
        have hsq : ‖w‖ ^ 2 = 64 * ‖mkEuc2 (s * β) (s * σ)‖ ^ 2 := by
          rw [ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]; simp [w, mkEuc2]; ring
        nlinarith [norm_nonneg w, norm_nonneg (mkEuc2 (s * β) (s * σ))]
      refine ⟨⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hwn⟩),
        mem_sphere_zero_iff_norm.mpr hθ⟩, ?_⟩
      simp only [torusBasisAMap, w, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, φ', v']
      congr 2 <;> ring
    have hφ_eq : φ = rotAngle2D β torusAntiE0 := (rotAngle2D_torusUnitAngle hφ (by linarith)).symm
    have homn : ‖-(‖v‖⁻¹ • v)‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
    have hom0 : (-(‖v‖⁻¹ • v)) 0 < 1 := by
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; linarith [mul_pos (inv_pos.mpr hvp) hv0]
    have hv_unit_eq : ‖v‖⁻¹ • v = rotAngle2D σ torusBaseE0 := by
      have hrot := rotAngle2D_torusUnitAngle homn hom0
      rw [ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg]
      have hneg := congrArg Neg.neg hrot.symm
      simpa using hneg
    have hdφ : ‖φ - φ'‖ ≤ 4 * δ_AB := by
      rw [hφ_eq]
      calc ‖rotAngle2D β torusAntiE0 - rotAngle2D (s * β) torusAntiE0‖
          ≤ 2 * |β - s * β| := ft03c2b2_rotAngle2D_dist_le β (s * β) ft03c2_norm_torusAntiE0
        _ = 2 * ((1 - s) * |β|) := by rw [show β - s * β = (1 - s) * β by ring, abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ 2 * (8 * δ_AB * (1 / 4)) := by nlinarith [abs_nonneg β]
        _ = 4 * δ_AB := by ring
    have hdv : ‖v - v'‖ ≤ (1 - r_hi_in) + 4 * δ_AB := by
      have h1 : ‖v - ‖v‖⁻¹ • v‖ = 1 - ‖v‖ := by
        have hsub : v - ‖v‖⁻¹ • v = ((‖v‖ - 1) / ‖v‖) • v := by
          rw [sub_div, div_self hvp.ne', sub_smul, one_smul, one_div]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonpos (by linarith), abs_of_pos hvp,
          div_mul_cancel₀ _ hvp.ne']; ring
      have h2 : ‖‖v‖⁻¹ • v - v'‖ ≤ 4 * δ_AB := by
        rw [hv_unit_eq]
        calc ‖rotAngle2D σ torusBaseE0 - rotAngle2D (s * σ) torusBaseE0‖
            ≤ 2 * |σ - s * σ| := ft03c2b2_rotAngle2D_dist_le σ (s * σ) ft03c2_norm_torusBaseE0
          _ = 2 * ((1 - s) * |σ|) := by rw [show σ - s * σ = (1 - s) * σ by ring, abs_mul, abs_of_nonneg (by linarith)]
          _ ≤ 2 * (8 * δ_AB * (1 / 4)) := by nlinarith [abs_nonneg σ]
          _ = 4 * δ_AB := by ring
      have htri : ‖v - v'‖ ≤ ‖v - ‖v‖⁻¹ • v‖ + ‖‖v‖⁻¹ • v - v'‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (v - ‖v‖⁻¹ • v) (‖v‖⁻¹ • v - v')
      linarith
    have hdist : ‖torusThickMap θ φ v - torusThickMap θ φ' v'‖ < η_AB := by
      have hle := ft03c2b2_torusThickMap_dist_le hθ hφ'_n (show ‖v‖ ≤ 2 by linarith) (θ := θ) (φ := φ) (v' := v')
      simp only [sub_self, norm_zero, mul_zero, zero_add] at hle
      have h1 : δ_AB ≤ η_AB / 32 := min_le_right _ _
      have h2 : 1 - η_AB / 4 ≤ r_hi_in := le_max_right _ _
      linarith
    exact (hηAB_sub (Metric.mem_thickening_iff.mpr ⟨torusThickMap θ φ' v', Or.inl hz'_in, by rwa [dist_eq_norm]⟩)).2
  have hC_disj_shellB : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → r_hi_in ≤ ‖v‖ → ‖v‖ ≤ 1 →
      θ 0 < 0 → v 0 < 0 →
      ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ ≤ 1 / 8 + δ_AB →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C.disc.core := fun θ φ v hθ hφ hvl hvu hθ0 hv0 hw => by
    have hvp : 0 < ‖v‖ := by linarith
    let α := torusUnitAngle θ
    let σ := torusUnitAngle (‖v‖⁻¹ • v)
    let r_w := ‖mkEuc2 α σ‖
    let s : ℝ := if r_w ≤ 1 / 8 then 1 else (1 / 8) / r_w
    have hs1 : s ≤ 1 := by
      dsimp [s]; split_ifs with h
      · exact le_rfl
      · exact (div_le_one (by linarith)).mpr (le_of_not_ge h)
    have hs0 : 0 < s := by
      dsimp [s]; split_ifs with h
      · exact zero_lt_one
      · exact div_pos (by norm_num) (by linarith)
    have h1ms : 1 - s ≤ 8 * δ_AB := by
      dsimp [s]; split_ifs with h
      · linarith
      · have hrp : 0 < r_w := by linarith
        have : 1 - (1 / 8 : ℝ) / r_w = (r_w - 1 / 8) / r_w := by field_simp [hrp.ne']
        rw [this, div_le_iff₀ hrp]; nlinarith [show r_w ≤ 1 / 8 + δ_AB from hw, show 1 / 8 ≤ r_w by linarith]
    have hα_le : |α| ≤ 1 / 4 := (ft03c2_abs_le_norm (mkEuc2 α σ) 0).trans (by simpa [mkEuc2] using hw.trans (by linarith))
    have hσ_le : |σ| ≤ 1 / 4 := (ft03c2_abs_le_norm (mkEuc2 α σ) 1).trans (by simpa [mkEuc2] using hw.trans (by linarith))
    let θ' := rotAngle2D (s * α) torusAntiE0
    let v' := rotAngle2D (s * σ) torusAntiE0
    have hθ'_n : ‖θ'‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hw' : ‖mkEuc2 (s * α) (s * σ)‖ ≤ 1 / 8 := by
      have hsq : ‖mkEuc2 (s * α) (s * σ)‖ = s * r_w := by
        have : mkEuc2 (s * α) (s * σ) = s • mkEuc2 α σ := by ext i; fin_cases i <;> simp [mkEuc2]
        rw [this, norm_smul, Real.norm_of_nonneg hs0.le]
      rw [hsq]; dsimp [s]; split_ifs with h
      · linarith
      · rw [div_mul_cancel₀ _ (by linarith)]
    have hz'_in : torusThickMap θ' φ v' ∈ range torusBasisBMap := by
      let w : Euc2 := mkEuc2 (8 * (s * α)) (8 * (s * σ))
      have hwn : ‖w‖ ≤ 1 := by
        have hsq : ‖w‖ ^ 2 = 64 * ‖mkEuc2 (s * α) (s * σ)‖ ^ 2 := by
          rw [ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]; simp [w, mkEuc2]; ring
        nlinarith [norm_nonneg w, norm_nonneg (mkEuc2 (s * α) (s * σ))]
      refine ⟨⟨(⟨φ, mem_closedBall_zero_iff.mpr hφ.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hwn⟩),
        mem_sphere_zero_iff_norm.mpr hφ⟩, ?_⟩
      simp only [torusBasisBMap, w, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, θ', v']
      congr 2 <;> ring
    have hθ_eq : θ = rotAngle2D α torusAntiE0 := (rotAngle2D_torusUnitAngle hθ (by linarith)).symm
    have homn : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']
    have hom0 : (‖v‖⁻¹ • v) 0 < 1 := by
      simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith [inv_pos.mpr hvp]
    have hv_unit_eq : ‖v‖⁻¹ • v = rotAngle2D σ torusAntiE0 := (rotAngle2D_torusUnitAngle homn hom0).symm
    have hdθ : ‖θ - θ'‖ ≤ 4 * δ_AB := by
      rw [hθ_eq]
      calc ‖rotAngle2D α torusAntiE0 - rotAngle2D (s * α) torusAntiE0‖
          ≤ 2 * |α - s * α| := ft03c2b2_rotAngle2D_dist_le α (s * α) ft03c2_norm_torusAntiE0
        _ = 2 * ((1 - s) * |α|) := by rw [show α - s * α = (1 - s) * α by ring, abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ 2 * (8 * δ_AB * (1 / 4)) := by nlinarith [abs_nonneg α]
        _ = 4 * δ_AB := by ring
    have hdv : ‖v - v'‖ ≤ (1 - r_hi_in) + 4 * δ_AB := by
      have h1 : ‖v - ‖v‖⁻¹ • v‖ = 1 - ‖v‖ := by
        have hsub : v - ‖v‖⁻¹ • v = ((‖v‖ - 1) / ‖v‖) • v := by
          rw [sub_div, div_self hvp.ne', sub_smul, one_smul, one_div]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonpos (by linarith), abs_of_pos hvp,
          div_mul_cancel₀ _ hvp.ne']; ring
      have h2 : ‖‖v‖⁻¹ • v - v'‖ ≤ 4 * δ_AB := by
        rw [hv_unit_eq]
        calc ‖rotAngle2D σ torusAntiE0 - rotAngle2D (s * σ) torusAntiE0‖
            ≤ 2 * |σ - s * σ| := ft03c2b2_rotAngle2D_dist_le σ (s * σ) ft03c2_norm_torusAntiE0
          _ = 2 * ((1 - s) * |σ|) := by rw [show σ - s * σ = (1 - s) * σ by ring, abs_mul, abs_of_nonneg (by linarith)]
          _ ≤ 2 * (8 * δ_AB * (1 / 4)) := by nlinarith [abs_nonneg σ]
          _ = 4 * δ_AB := by ring
      have htri : ‖v - v'‖ ≤ ‖v - ‖v‖⁻¹ • v‖ + ‖‖v‖⁻¹ • v - v'‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (v - ‖v‖⁻¹ • v) (‖v‖⁻¹ • v - v')
      linarith
    have hdist : ‖torusThickMap θ φ v - torusThickMap θ' φ v'‖ < η_AB := by
      have hle := ft03c2b2_torusThickMap_dist_le hθ'_n hφ (show ‖v‖ ≤ 2 by linarith) (θ := θ) (φ := φ) (v' := v')
      simp only [sub_self, norm_zero, mul_zero, add_zero] at hle
      have h1 : δ_AB ≤ η_AB / 32 := min_le_right _ _
      have h2 : 1 - η_AB / 4 ≤ r_hi_in := le_max_right _ _
      linarith
    exact (hηAB_sub (Metric.mem_thickening_iff.mpr ⟨torusThickMap θ' φ v', Or.inr hz'_in, by rwa [dist_eq_norm]⟩)).2
  -- Parameters for T1-A, T1-B, and T2 (crucially `ε_r = ε_core / 3 < r_lo = ε_core / 2 < r_lo_in = 3 * ε_core / 4 < ε_core`!):
  let r_lo : ℝ := ε_core / 2
  let r_lo_in : ℝ := 3 * ε_core / 4
  let r_hi_r : ℝ := (r_hi_in + 1) / 2
  let ε_r : ℝ := ε_core / 3
  let ε_w : ℝ := w₀ / 2
  let c_lo : ℝ := 1 / 8 + δ_AB / 4
  let w_hi : ℝ := 1 / 8 + δ_AB / 2
  let w_R : ℝ := 1 / 8 + 3 * δ_AB / 4
  have hr0 : 0 < r_lo := by dsimp [r_lo]; linarith
  have hr1 : r_lo < r_lo_in := by dsimp [r_lo, r_lo_in]; linarith
  have hr2 : r_lo_in < r_hi_in := by dsimp [r_lo_in]; linarith
  have hr3 : r_hi_in < r_hi_r := by dsimp [r_hi_r]; linarith
  have hr4 : r_hi_r < 1 := by dsimp [r_hi_r]; linarith
  have hεr0 : 0 < ε_r := by dsimp [ε_r]; linarith
  have hεr1 : ε_r < 1 := by dsimp [ε_r]; linarith
  have hεw0 : 0 < ε_w := by dsimp [ε_w]; linarith
  have hεw_whi : ε_w < w_hi := by dsimp [ε_w, w_hi]; linarith
  have hwhi_wR : w_hi < w_R := by dsimp [w_hi, w_R]; linarith
  have hwR4 : w_R < 1 / 4 := by dsimp [w_R]; linarith
  have hclo0 : 0 < c_lo := by dsimp [c_lo]; linarith
  have hclo_chi : c_lo < w_hi := by dsimp [c_lo, w_hi]; linarith
  have hchi4 : w_hi < 1 / 4 := by dsimp [w_hi]; linarith
  -- Shared compact support bound `K_AB_supp ⊆ (S.torusMap j₀ '' W_j) \ K_avoid` for BOTH `Φ_A` and `Φ_B`:
  let K_int_r : Set Euc4 := {z ∈ modelPuncturedTorus4D | z ∈ torusThickOpenDom ∧
    (1 / 16 + 1 / 2 : ℝ) ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ∧
    r_lo ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ r_hi_r}
  have hKintr_cpt : IsCompact K_int_r := by
    have htor_cpt : IsCompact modelPuncturedTorus4D := hPtor_cpt.image hftor_cont
    have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    let f_d : Euc4 → ℝ := fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2
    have hfd_cont : ContinuousOn f_d torusThickOpenDom :=
      ((hθc.continuousOn.sub continuousOn_const).norm.pow 2).add ((hφc.continuousOn.sub continuousOn_const).norm.pow 2)
    have h1 : IsClosed (modelPuncturedTorus4D ∩ f_d ⁻¹' Ici (1 / 16 + 1 / 2 : ℝ)) :=
      (hfd_cont.mono modelPuncturedTorus4D_subset_openDom).preimage_isClosed_of_isClosed htor_cpt.isClosed isClosed_Ici
    have h2 : IsClosed (modelPuncturedTorus4D ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' Icc r_lo r_hi_r) :=
      (hvc.continuousOn.norm.mono modelPuncturedTorus4D_subset_openDom).preimage_isClosed_of_isClosed htor_cpt.isClosed isClosed_Icc
    have hcl : IsClosed K_int_r := by
      have heq : K_int_r = (modelPuncturedTorus4D ∩ f_d ⁻¹' Ici (1 / 16 + 1 / 2 : ℝ)) ∩
          (modelPuncturedTorus4D ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' Icc r_lo r_hi_r) := by
        ext z; constructor
        · rintro ⟨hm, _, hd, hv1, hv2⟩; exact ⟨⟨hm, hd⟩, ⟨hm, hv1, hv2⟩⟩
        · rintro ⟨⟨hm, hd⟩, ⟨_, hv1, hv2⟩⟩; exact ⟨hm, modelPuncturedTorus4D_subset_openDom hm, hd, hv1, hv2⟩
      rw [heq]; exact h1.inter h2
    exact htor_cpt.of_isClosed_subset hcl (fun _ h => h.1)
  let K_AB_supp : Set M := S.torusMap j₀ '' K_int_r
  have hKAB_cpt : IsCompact K_AB_supp :=
    hKintr_cpt.image_of_continuousOn (hFj_cd.continuousOn.mono fun _ hz => htor_Wj hz.1)
  have hKAB_sub : K_AB_supp ⊆ (S.torusMap j₀ '' W_j) \ K_avoid := by
    rintro _ ⟨z, ⟨hzM, hzd, hdd, _, hvn⟩, rfl⟩
    have hv_lt1 : ‖torusThickInvV z‖ < 1 := lt_of_le_of_lt hvn hr4
    have hd_gt : (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := by linarith
    have hint : S.torusMap j₀ z ∈ S.toThickened.intSet := by
      rw [S.intSet_eq]; refine Or.inl (Or.inr (mem_iUnion.mpr ⟨j₀, z, ?_, rfl⟩))
      have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hzd
      exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hv_lt1.le⟩), ⟨hd_gt, mem_ball_zero_iff.mpr hv_lt1⟩,
        torusThickMap_rightInverse hzd⟩
    exact ⟨⟨z, htor_Wj hzM, rfl⟩, hKa_disj_tor_open z hzM
      (fun hA => (S.basisA_subset_bdry j₀ hA).2 hint)
      (fun hB => (S.basisB_subset_bdry j₀ hB).2 hint) hd_gt⟩
  -- Step T1-A: `coneExpel_A`
  have hKA_sub_W : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 → torusThickMap θ φ v ∈ W_j := fun θ φ v hθ hφ hφ0 hβ hv => by
    have hφ_neg := ft03c2_theta0_le_neg_half hφ hφ0 hβ
    have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have := ft03c2b_torusDist_ge_of_neg_half hφ_neg; nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
    exact htor_Wj ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hdist, trivial⟩, rfl⟩
  obtain ⟨Φ_A, hΦA_out, hΦA_exp, hΦA_pres⟩ :=
    p1bStep3_exists_torus_coneExpel_A hWj_o hWj_tdom hFWj_o hFj_cd hinvj_cd hleft_j hright_j
      hr0 hr1 hr2 hr3 hr4 hεw0 hεw_whi hwhi_wR hwR4 hKA_sub_W
  have hΦA_out_K : ∀ x ∉ K_AB_supp, Φ_A x = x := fun x hx =>
    hΦA_out x fun ⟨z, ⟨hzInt, hzd, hvl, hvr, _, hφneg⟩, hEq⟩ => hx ⟨z, ⟨by
      rcases hzInt with ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
      exact ⟨⟨q, v⟩, ⟨le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, rfl⟩,
      hzd, by have := ft03c2b_torusDist_ge_of_neg_half hφneg; nlinarith [sq_nonneg ‖torusThickInvTheta z - torusBaseE0‖],
      hvl, hvr⟩, hEq⟩
  have hΦA_fix_of_not_supp : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      torusThickMap θ φ v ∈ W_j →
      (‖v‖ < r_lo ∨ v 0 ≤ 0 ∨ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 < 1 / 16 + 1 / 2) →
      Φ_A (S.torusMap j₀ (torusThickMap θ φ v)) = S.torusMap j₀ (torusThickMap θ φ v) :=
    fun θ φ v hθ hφ hv hzW hcond => by
      apply hΦA_out; rintro ⟨z', ⟨hz'Int, hz'd, hvl, hvr, hv0, hφneg⟩, hEq⟩
      have hz'W : z' ∈ W_j := htor_Wj (by
        rcases hz'Int with ⟨⟨q, w⟩, ⟨hq, -⟩, rfl⟩
        exact ⟨⟨q, w⟩, ⟨le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, rfl⟩)
      have hz_eq : z' = torusThickMap θ φ v := (hleft_j z' hz'W).symm.trans ((congrArg inv_j hEq).trans (hleft_j _ hzW))
      have hi := ft03c2_torusThickInv_leftInverse hθ hφ (show ‖v‖ < 2 by linarith)
      rw [hz_eq, hi.2.2] at hvl hv0
      rw [hz_eq, hi.2.1] at hφneg
      rcases hcond with h1 | h2 | h3
      · linarith
      · linarith
      · have := ft03c2b_torusDist_ge_of_neg_half hφneg; nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
  obtain ⟨C_A, hFrA, hCoA, hCoptA, hGA, hsiA, hgmA⟩ :=
    ft03c2b1b_apply_compact_diffeo orient C hGen hKAB_cpt (hKAB_sub.trans sdiff_subset) hWj_obs hWj_bC Φ_A hΦA_out_K
  have hCA_Ka : Disjoint (range C_A.disc.core) K_avoid := by
    rw [hCoA, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKa
    by_cases hyK : y ∈ K_AB_supp
    · have hΦK : Φ_A y ∈ K_AB_supp := by by_contra hnot; exact hnot ((Φ_A.injective (hΦA_out_K _ hnot)).symm ▸ hyK)
      exact (hKAB_sub hΦK).2 hKa
    · rw [hΦA_out_K y hyK] at hKa; exact disjoint_left.mp hC_disj_Ka hy hKa
  -- Key properties after `Φ_A`: `A`-cone cleared, while `{‖v‖ < r_lo}`, seam collar, and `{v 0 ≤ 0}` are untouched!
  have hCA_coneA : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      φ 0 < 0 → 0 < v 0 →
      ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ≤ w_hi →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C_A.disc.core := fun θ φ v hθ hφ hv1 hφ0 hv0 hw hmem => by
    rw [hCoA] at hmem; obtain ⟨y, hy, hEq⟩ := hmem
    have hβle : |torusUnitAngle φ| ≤ 1 / 4 := by
      have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))) 0
      simpa [mkEuc2] using this.trans (hw.trans hchi4.le)
    have hzW : torusThickMap θ φ v ∈ W_j := hKA_sub_W θ φ v hθ hφ (by linarith) hβle hv1
    by_cases h1 : ‖v‖ ≤ r_lo_in
    · obtain ⟨φ₀, v₀, hφ₀n, hv₀n, hy_eq, hpres⟩ := hΦA_pres y θ φ v hθ hφ hv1 hzW hEq
      obtain ⟨hφ₀neg, _, _⟩ := hpres hφ0 hv0 hw
      have hd₀ : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ₀ - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hφ₀neg; nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
      exact hC_disj_vle θ φ₀ v₀ hθ hφ₀n hd₀ (by rw [hv₀n]; dsimp [r_lo_in] at h1; linarith) (hy_eq ▸ hy)
    · push Not at h1
      by_cases h2 : ‖v‖ ≤ r_hi_in
      · obtain ⟨φ₀, v₀, hφ₀n, hv₀n, hφ₀neg, hv₀0, hw₀_lt, hy_eq⟩ :=
          hΦA_exp y θ φ v hθ hφ h1.le h2 hφ0 hv0 hw hEq
        exact disjoint_left.mp hC_disj_slA (hy_eq ▸ hy)
          (ft03c2b2_coneA_mem_slabA S j₀ hθ hφ₀n (hv₀n.symm ▸ hv1) hφ₀neg hv₀0 (hw₀_lt.le.trans (by dsimp [ε_w]; linarith)))
      · push Not at h2
        obtain ⟨φ₀, v₀, hφ₀n, hv₀n, hy_eq, hpres⟩ := hΦA_pres y θ φ v hθ hφ hv1 hzW hEq
        obtain ⟨hφ₀neg, hv₀0, hw₀le⟩ := hpres hφ0 hv0 hw
        exact hC_disj_shellA θ φ₀ v₀ hθ hφ₀n (by rw [hv₀n]; exact h2.le) (by rw [hv₀n]; exact hv1)
          (by linarith) hv₀0 (hw₀le.trans (hw.trans (by dsimp [w_hi]; linarith))) (hy_eq ▸ hy)
  -- Step T1-B: `coneExpel_B`
  have hKB_sub_W : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 → torusThickMap θ φ v ∈ W_j := fun θ φ v hθ hφ hθ0 hα hv => by
    have hθ_neg := ft03c2_theta0_le_neg_half hθ hθ0 hα
    have hdist : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have := ft03c2b_torusDist_ge_of_neg_half hθ_neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
    exact htor_Wj ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hdist, trivial⟩, rfl⟩
  obtain ⟨Φ_B, hΦB_out, hΦB_exp, hΦB_pres⟩ :=
    p1bStep3_exists_torus_coneExpel_B hWj_o hWj_tdom hFWj_o hFj_cd hinvj_cd hleft_j hright_j
      hr0 hr1 hr2 hr3 hr4 hεw0 hεw_whi hwhi_wR hwR4 hKB_sub_W
  have hΦB_out_K : ∀ x ∉ K_AB_supp, Φ_B x = x := fun x hx =>
    hΦB_out x fun ⟨z, ⟨hzInt, hzd, hvl, hvr, _, hθneg⟩, hEq⟩ => hx ⟨z, ⟨by
      rcases hzInt with ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
      exact ⟨⟨q, v⟩, ⟨le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, rfl⟩,
      hzd, by have := ft03c2b_torusDist_ge_of_neg_half hθneg; nlinarith [sq_nonneg ‖torusThickInvPhi z - torusBaseE0‖],
      hvl, hvr⟩, hEq⟩
  have hΦB_fix_of_not_supp : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      torusThickMap θ φ v ∈ W_j →
      (‖v‖ < r_lo ∨ 0 ≤ v 0 ∨ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 < 1 / 16 + 1 / 2) →
      Φ_B (S.torusMap j₀ (torusThickMap θ φ v)) = S.torusMap j₀ (torusThickMap θ φ v) :=
    fun θ φ v hθ hφ hv hzW hcond => by
      apply hΦB_out; rintro ⟨z', ⟨hz'Int, hz'd, hvl, hvr, hv0, hθneg⟩, hEq⟩
      have hz'W : z' ∈ W_j := htor_Wj (by
        rcases hz'Int with ⟨⟨q, w⟩, ⟨hq, -⟩, rfl⟩
        exact ⟨⟨q, w⟩, ⟨le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, rfl⟩)
      have hz_eq : z' = torusThickMap θ φ v := (hleft_j z' hz'W).symm.trans ((congrArg inv_j hEq).trans (hleft_j _ hzW))
      have hi := ft03c2_torusThickInv_leftInverse hθ hφ (show ‖v‖ < 2 by linarith)
      rw [hz_eq, hi.2.2] at hvl hv0
      rw [hz_eq, hi.1] at hθneg
      rcases hcond with h1 | h2 | h3
      · linarith
      · linarith
      · have := ft03c2b_torusDist_ge_of_neg_half hθneg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
  obtain ⟨C_AB, hFrAB, hCoAB, hCoptAB, hGAB, hsiAB, hgmAB⟩ :=
    ft03c2b1b_apply_compact_diffeo orient C_A hGA hKAB_cpt (hKAB_sub.trans sdiff_subset) hWj_obs hWj_bC Φ_B hΦB_out_K
  have hCAB_Ka : Disjoint (range C_AB.disc.core) K_avoid := by
    rw [hCoAB, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKa
    by_cases hyK : y ∈ K_AB_supp
    · have hΦK : Φ_B y ∈ K_AB_supp := by by_contra hnot; exact hnot ((Φ_B.injective (hΦB_out_K _ hnot)).symm ▸ hyK)
      exact (hKAB_sub hΦK).2 hKa
    · rw [hΦB_out_K y hyK] at hKa; exact disjoint_left.mp hCA_Ka hy hKa
  -- Verify ALL FOUR cleared regions in `C_AB`:
  -- (i) `{1/16 ≤ d, ‖v‖ < r_lo}`:
  have hCAB_vlt : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 → ‖v‖ < r_lo →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C_AB.disc.core := fun θ φ v hθ hφ hd hv hmem => by
    have hzW : torusThickMap θ φ v ∈ W_j :=
      htor_Wj ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨v, mem_closedBall_zero_iff.mpr (by dsimp [r_lo] at hv; linarith)⟩), ⟨hd, trivial⟩, rfl⟩
    rw [hCoAB] at hmem; obtain ⟨y, hy, hEq⟩ := hmem
    have hy_eq : y = S.torusMap j₀ (torusThickMap θ φ v) :=
      Φ_B.injective (hEq.trans (hΦB_fix_of_not_supp θ φ v hθ hφ (by dsimp [r_lo] at hv; linarith) hzW (Or.inl hv)).symm)
    rw [hy_eq, hCoA] at hy; obtain ⟨y₀, hy₀, hEq₀⟩ := hy
    have hy₀_eq : y₀ = S.torusMap j₀ (torusThickMap θ φ v) :=
      Φ_A.injective (hEq₀.trans (hΦA_fix_of_not_supp θ φ v hθ hφ (by dsimp [r_lo] at hv; linarith) hzW (Or.inl hv)).symm)
    exact hC_disj_vle θ φ v hθ hφ hd (by dsimp [r_lo] at hv; linarith) (hy₀_eq ▸ hy₀)
  -- (ii) Seam collar `{1/16 ≤ d ≤ 1/16 + 2 * δ_seam, ‖v‖ ≤ 1}`:
  have hCAB_seam : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * δ_seam →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C_AB.disc.core := fun θ φ v hθ hφ hv hd1 hd2 hmem => by
    have hzW : torusThickMap θ φ v ∈ W_j :=
      htor_Wj ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hd1, trivial⟩, rfl⟩
    have hdlt : ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 < 1 / 16 + 1 / 2 := by linarith
    rw [hCoAB] at hmem; obtain ⟨y, hy, hEq⟩ := hmem
    have hy_eq : y = S.torusMap j₀ (torusThickMap θ φ v) :=
      Φ_B.injective (hEq.trans (hΦB_fix_of_not_supp θ φ v hθ hφ hv hzW (Or.inr (Or.inr hdlt))).symm)
    rw [hy_eq, hCoA] at hy; obtain ⟨y₀, hy₀, hEq₀⟩ := hy
    have hy₀_eq : y₀ = S.torusMap j₀ (torusThickMap θ φ v) :=
      Φ_A.injective (hEq₀.trans (hΦA_fix_of_not_supp θ φ v hθ hφ hv hzW (Or.inr (Or.inr hdlt))).symm)
    exact hC_disj_seamCol θ φ v hθ hφ hv hd1 hd2 (hy₀_eq ▸ hy₀)
  -- (iii) `A`-cone `{‖v‖ ≤ 1, φ 0 < 0, 0 < v 0, ‖w_A‖ ≤ w_hi}`:
  have hCAB_coneA : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      φ 0 < 0 → 0 < v 0 →
      ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ≤ w_hi →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C_AB.disc.core := fun θ φ v hθ hφ hv1 hφ0 hv0 hw hmem => by
    have hβle : |torusUnitAngle φ| ≤ 1 / 4 := by
      have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))) 0
      simpa [mkEuc2] using this.trans (hw.trans hchi4.le)
    have hzW : torusThickMap θ φ v ∈ W_j := hKA_sub_W θ φ v hθ hφ (by linarith) hβle hv1
    rw [hCoAB] at hmem; obtain ⟨y, hy, hEq⟩ := hmem
    have hy_eq : y = S.torusMap j₀ (torusThickMap θ φ v) :=
      Φ_B.injective (hEq.trans (hΦB_fix_of_not_supp θ φ v hθ hφ hv1 hzW (Or.inr (Or.inl hv0.le))).symm)
    exact hCA_coneA θ φ v hθ hφ hv1 hφ0 hv0 hw (hy_eq ▸ hy)
  -- (iv) `B`-cone `{‖v‖ ≤ 1, θ 0 < 0, v 0 < 0, ‖w_B‖ ≤ w_hi}`:
  have hCAB_coneB : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
      θ 0 < 0 → v 0 < 0 →
      ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ ≤ w_hi →
      S.torusMap j₀ (torusThickMap θ φ v) ∉ range C_AB.disc.core := fun θ φ v hθ hφ hv1 hθ0 hv0 hw hmem => by
    rw [hCoAB] at hmem; obtain ⟨y, hy, hEq⟩ := hmem
    have hαle : |torusUnitAngle θ| ≤ 1 / 4 := by
      have := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))) 0
      simpa [mkEuc2] using this.trans (hw.trans hchi4.le)
    have hzW : torusThickMap θ φ v ∈ W_j := hKB_sub_W θ φ v hθ hφ (by linarith) hαle hv1
    have hmemC_of_neg : ∀ θ₀ v₀ : Euc2, ‖θ₀‖ = 1 → ‖v₀‖ ≤ 1 → θ₀ 0 ≤ -(1 / 2) → v₀ 0 < 0 →
        S.torusMap j₀ (torusThickMap θ₀ φ v₀) ∈ range C_A.disc.core →
        S.torusMap j₀ (torusThickMap θ₀ φ v₀) ∈ range C.disc.core := fun θ₀ v₀ hθ₀ hv₀1 hθ₀neg hv₀neg hmA => by
      have hd₀ : (1 / 16 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hθ₀neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
      have hz₀W : torusThickMap θ₀ φ v₀ ∈ W_j :=
        htor_Wj ⟨((⟨θ₀, mem_sphere_zero_iff_norm.mpr hθ₀⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
          ⟨v₀, mem_closedBall_zero_iff.mpr hv₀1⟩), ⟨hd₀, trivial⟩, rfl⟩
      rw [hCoA] at hmA; obtain ⟨y₀, hy₀, hEq₀⟩ := hmA
      have hy₀_eq : y₀ = S.torusMap j₀ (torusThickMap θ₀ φ v₀) :=
        Φ_A.injective (hEq₀.trans (hΦA_fix_of_not_supp θ₀ φ v₀ hθ₀ hφ hv₀1 hz₀W (Or.inr (Or.inl hv₀neg.le))).symm)
      exact hy₀_eq ▸ hy₀
    by_cases h1 : ‖v‖ ≤ r_lo_in
    · obtain ⟨θ₀, v₀, hθ₀n, hv₀n, hy_eq, hpres⟩ := hΦB_pres y θ φ v hθ hφ hv1 hzW hEq
      obtain ⟨hθ₀neg, hv₀neg, _⟩ := hpres hθ0 hv0 hw
      have hd₀ : (1 / 16 : ℝ) ≤ ‖θ₀ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
        have := ft03c2b_torusDist_ge_of_neg_half hθ₀neg; nlinarith [sq_nonneg ‖φ - torusBaseE0‖]
      exact hC_disj_vle θ₀ φ v₀ hθ₀n hφ hd₀ (by rw [hv₀n]; dsimp [r_lo_in] at h1; linarith)
        (hmemC_of_neg θ₀ v₀ hθ₀n (hv₀n.symm ▸ hv1) hθ₀neg hv₀neg (hy_eq ▸ hy))
    · push Not at h1
      by_cases h2 : ‖v‖ ≤ r_hi_in
      · obtain ⟨θ₀, v₀, hθ₀n, hv₀n, hθ₀neg, hv₀neg, hw₀_lt, hy_eq⟩ :=
          hΦB_exp y θ φ v hθ hφ h1.le h2 hθ0 hv0 hw hEq
        exact disjoint_left.mp hC_disj_slB
          (hmemC_of_neg θ₀ v₀ hθ₀n (hv₀n.symm ▸ hv1) hθ₀neg hv₀neg (hy_eq ▸ hy))
          (ft03c2b2_coneB_mem_slabB S j₀ hθ₀n hφ (hv₀n.symm ▸ hv1) hθ₀neg hv₀neg
            (hw₀_lt.le.trans (by dsimp [ε_w]; linarith)))
      · push Not at h2
        obtain ⟨θ₀, v₀, hθ₀n, hv₀n, hy_eq, hpres⟩ := hΦB_pres y θ φ v hθ hφ hv1 hzW hEq
        obtain ⟨hθ₀neg, hv₀neg, hw₀le⟩ := hpres hθ0 hv0 hw
        exact hC_disj_shellB θ₀ φ v₀ hθ₀n hφ (by rw [hv₀n]; exact h2.le) (by rw [hv₀n]; exact hv1)
          (by linarith) hv₀neg (hw₀le.trans (hw.trans (by dsimp [w_hi]; linarith)))
          (hmemC_of_neg θ₀ v₀ hθ₀n (hv₀n.symm ▸ hv1) hθ₀neg hv₀neg (hy_eq ▸ hy))
  -- Step T2: Pick `R_r ∈ (1, 3/2)` so `ft03c2_torusT2Support ε_r R_r δ_seam c_lo ⊆ W_j ∩ S.torusMap j₀ ⁻¹' K_avoidᶜ`!
  let K_T2_one : Set Euc4 := ft03c2_torusT2Support ε_r 1 δ_seam c_lo
  have hKT2one_cpt : IsCompact K_T2_one := ft03c2_torusT2Support_isCompact hεr0 (by norm_num)
  have hUa_tor_o : IsOpen (W_j ∩ S.torusMap j₀ ⁻¹' K_avoidᶜ) :=
    hFj_cd.continuousOn.isOpen_inter_preimage hWj_o hKa_cl.isOpen_compl
  have hKT2one_Ua : K_T2_one ⊆ W_j ∩ S.torusMap j₀ ⁻¹' K_avoidᶜ := fun z hz => by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1
    have hzM : z ∈ modelPuncturedTorus4D :=
      ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
        ⟨_, mem_closedBall_zero_iff.mpr hz.2.2.1⟩),
        ⟨show (1 / 16 : ℝ) ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 by
          linarith [hz.2.2.2.1], trivial⟩, torusThickMap_rightInverse hz.1⟩
    refine ⟨htor_Wj hzM, hKa_disj_tor_open z hzM ?_ ?_ (by linarith [hz.2.2.2.1])⟩
    · rintro ⟨p, hp⟩
      rw [S.basisA_eq j₀ p] at hp
      have hpM : torusBasisAMap p ∈ modelPuncturedTorus4D := by
        have hφp : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hvp : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
        have hφ_neg : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
          simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hle : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp p.1.2.2]
          have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
          linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
        have hdist : (1 / 16 : ℝ) ≤ ‖(p.1.1 : Euc2) - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
          have := ft03c2b_torusDist_ge_of_neg_half hφ_neg; nlinarith [sq_nonneg ‖(p.1.1 : Euc2) - torusBaseE0‖]
        exact ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφp⟩),
          ⟨_, mem_closedBall_zero_iff.mpr hvp.le⟩), ⟨hdist, trivial⟩, rfl⟩
      have hzeq : z = torusBasisAMap p := S.injOn_torus j₀ hzM hpM hp.symm
      have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p.2)
        (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0)
        (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0)
        (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]) (by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]; norm_num)
      have hφeq : torusThickInvPhi z = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 := hzeq ▸ hi.2.1
      have hveq : torusThickInvV z = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0 := hzeq ▸ hi.2.2
      have hvn1 : ‖torusThickInvV z‖ = 1 := by rw [hveq, norm_rotAngle2D, ft03c2_norm_torusBaseE0]
      have hle0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp p.1.2.2]
      have hle1 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 1| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 1, mem_closedBall_zero_iff.mp p.1.2.2]
      have hφneg : (torusThickInvPhi z) 0 < 0 := by
        rw [hφeq]; simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      have hvpos : 0 < (torusThickInvV z) 0 := by
        rw [hveq]; simp only [rotAngle2D, torusBaseE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
      have hang1 : torusUnitAngle (torusThickInvPhi z) = (1 / 8 : ℝ) * (p.1.2 : Euc2) 0 := by
        rw [hφeq]; exact torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
      have hang2 : torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)) = (1 / 8 : ℝ) * (p.1.2 : Euc2) 1 := by
        rw [hvn1, inv_one, one_smul, hveq, ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, neg_neg]
        exact torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
      have hwn : ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
          (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖ ≤ 1 / 8 := by
        rw [hang1, hang2]
        have hsq : ‖mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)‖ ^ 2 =
            (1 / 64 : ℝ) * ‖(p.1.2 : Euc2)‖ ^ 2 := by
          rw [ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]; simp [mkEuc2]; ring
        have hp1 : ‖(p.1.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, norm_nonneg (p.1.2 : Euc2)]
        nlinarith [norm_nonneg (mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1))]
      exact hz.2.2.2.2.1 ⟨hφneg, hvpos, hwn.trans_lt (by dsimp [c_lo]; linarith)⟩
    · rintro ⟨p, hp⟩
      rw [S.basisB_eq j₀ p] at hp
      have hpM : torusBasisBMap p ∈ modelPuncturedTorus4D := by
        have hθp : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hvp : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hθ_neg : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
          simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hle : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp p.1.2.2]
          have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
          linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
        have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
            ‖(p.1.1 : Euc2) - torusBaseE0‖ ^ 2 := by
          have := ft03c2b_torusDist_ge_of_neg_half hθ_neg; nlinarith [sq_nonneg ‖(p.1.1 : Euc2) - torusBaseE0‖]
        exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθp⟩, ⟨p.1.1.1, p.2⟩),
          ⟨_, mem_closedBall_zero_iff.mpr hvp.le⟩), ⟨hdist, trivial⟩, rfl⟩
      have hzeq : z = torusBasisBMap p := S.injOn_torus j₀ hzM hpM hp.symm
      have hi := ft03c2_torusThickInv_leftInverse
        (θ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0)
        (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0)
        (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p.2)
        (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]; norm_num)
      have hθeq : torusThickInvTheta z = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 := hzeq ▸ hi.1
      have hveq : torusThickInvV z = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0 := hzeq ▸ hi.2.2
      have hvn1 : ‖torusThickInvV z‖ = 1 := by rw [hveq, norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have hle0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 0, mem_closedBall_zero_iff.mp p.1.2.2]
      have hle1 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 1| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith [ft03c2_abs_le_norm (p.1.2 : Euc2) 1, mem_closedBall_zero_iff.mp p.1.2.2]
      have hθneg : (torusThickInvTheta z) 0 < 0 := by
        rw [hθeq]; simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      have hvneg : (torusThickInvV z) 0 < 0 := by
        rw [hveq]; simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
      have hang1 : torusUnitAngle (torusThickInvTheta z) = (1 / 8 : ℝ) * (p.1.2 : Euc2) 0 := by
        rw [hθeq]; exact torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
      have hang2 : torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z) = (1 / 8 : ℝ) * (p.1.2 : Euc2) 1 := by
        rw [hvn1, inv_one, one_smul, hveq]; exact torusUnitAngle_rotAngle2D (by linarith [Real.pi_gt_three])
      have hwn : ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
          (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖ ≤ 1 / 8 := by
        rw [hang1, hang2]
        have hsq : ‖mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)‖ ^ 2 =
            (1 / 64 : ℝ) * ‖(p.1.2 : Euc2)‖ ^ 2 := by
          rw [ft03c2b_euc2_norm_sq, ft03c2b_euc2_norm_sq]; simp [mkEuc2]; ring
        have hp1 : ‖(p.1.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, norm_nonneg (p.1.2 : Euc2)]
        nlinarith [norm_nonneg (mkEuc2 ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1))]
      exact hz.2.2.2.2.2 ⟨hθneg, hvneg, hwn.trans_lt (by dsimp [c_lo]; linarith)⟩
  obtain ⟨η_T2, hηT20, hηT2_sub⟩ := hKT2one_cpt.exists_thickening_subset_open hUa_tor_o hKT2one_Ua
  let R_r : ℝ := min (5 / 4) (1 + η_T2 / 2)
  have h1Rr : 1 < R_r := lt_min (by norm_num) (by linarith)
  have hRr32 : R_r < 3 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let K_T2 := ft03c2_torusT2Support ε_r R_r δ_seam c_lo
  have hKT2_cpt : IsCompact K_T2 := ft03c2_torusT2Support_isCompact hεr0 (by linarith)
  have hKT2_Ua : K_T2 ⊆ W_j ∩ S.torusMap j₀ ⁻¹' K_avoidᶜ := fun z hz => by
    by_cases hv1 : ‖torusThickInvV z‖ ≤ 1
    · exact hKT2one_Ua ⟨hz.1, hz.2.1, hv1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩
    · push Not at hv1
      have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1
      let v := torusThickInvV z
      let v' : Euc2 := ‖v‖⁻¹ • v
      have hv'n : ‖v'‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      let z' := torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) v'
      have hz'd := ft03c2_torusThickMap_mem_openDom hθn hφn (by rw [hv'n]; norm_num)
      have hi' := ft03c2_torusThickInv_leftInverse hθn hφn (by rw [hv'n]; norm_num)
      have hz'_in : z' ∈ K_T2_one := by
        refine ⟨hz'd, by rw [hi'.2.2, hv'n]; linarith, by rw [hi'.2.2, hv'n],
          by rw [hi'.1, hi'.2.1]; exact hz.2.2.2.1, ?_, ?_⟩
        · rw [hi'.2.1, hi'.2.2, hv'n, inv_one, one_smul]
          rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.1
          refine ⟨h1, ?_, h3⟩
          have h2' : ‖v‖⁻¹ * v 0 > 0 := by simpa [v', PiLp.smul_apply, smul_eq_mul] using h2
          exact (mul_pos_iff_of_pos_left (inv_pos.mpr (by linarith : 0 < ‖v‖))).mp h2'
        · rw [hi'.1, hi'.2.2, hv'n, inv_one, one_smul]
          rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.2
          refine ⟨h1, ?_, h3⟩
          have h2' : ‖v‖⁻¹ * v 0 < 0 := by simpa [v', PiLp.smul_apply, smul_eq_mul] using h2
          nlinarith [inv_pos.mpr (by linarith : 0 < ‖v‖)]
      apply hηT2_sub
      refine Metric.mem_thickening_iff.mpr ⟨z', hz'_in, ?_⟩
      rw [dist_eq_norm, ← torusThickMap_rightInverse hz.1]
      have hle := ft03c2b2_torusThickMap_dist_le hθn hφn (show ‖v‖ ≤ 2 by linarith [hz.2.2.1])
        (θ := torusThickInvTheta z) (φ := torusThickInvPhi z) (v' := v')
      simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add] at hle
      have hdv : ‖v - v'‖ = ‖v‖ - 1 := by
        have hsub : v - v' = ((‖v‖ - 1) / ‖v‖) • v := by
          dsimp [v']; rw [sub_div, div_self (by linarith : ‖v‖ ≠ 0), sub_smul, one_smul, one_div]
        rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_mul_cancel₀ _ (by linarith : ‖v‖ ≠ 0)]
      have hRr_le : R_r ≤ 1 + η_T2 / 2 := min_le_right _ _
      have hvle : ‖v‖ ≤ R_r := hz.2.2.1
      linarith
  obtain ⟨Φ_rad, hΦrad_out, hΦrad_exp, hΦrad_mono⟩ :=
    p1bStep3_exists_torus_radialExpel_mono hWj_o hWj_tdom hFWj_o hFj_cd hinvj_cd hleft_j hright_j
      hεr0 hεr1 h1Rr hRr32 hδs0 hclo0 hclo_chi hchi4 (hKT2_Ua.trans inter_subset_left)
  let K_rad_supp : Set M := S.torusMap j₀ '' K_T2
  have hKrad_cpt : IsCompact K_rad_supp :=
    hKT2_cpt.image_of_continuousOn (hFj_cd.continuousOn.mono (hKT2_Ua.trans inter_subset_left))
  have hKrad_sub : K_rad_supp ⊆ (S.torusMap j₀ '' W_j) \ K_avoid := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, (hKT2_Ua hz).1, rfl⟩, (hKT2_Ua hz).2⟩
  obtain ⟨C', hFr', hCo', hCopt', hG', hsi', hgm'⟩ :=
    ft03c2b1b_apply_compact_diffeo orient C_AB hGAB hKrad_cpt (hKrad_sub.trans sdiff_subset) hWj_obs hWj_bC Φ_rad hΦrad_out
  let K_tot : Set M := K_AB_supp ∪ K_rad_supp
  let Φ_tot : SmoothDiffeo4D M := Φ_A.trans (Φ_B.trans Φ_rad)
  refine ⟨K_tot, Φ_tot, C', hKAB_cpt.union hKrad_cpt, union_subset hKAB_sub hKrad_sub,
    fun x hx => by
      change Φ_rad (Φ_B (Φ_A x)) = x
      rw [hΦA_out_K x (fun h => hx (Or.inl h)), hΦB_out_K x (fun h => hx (Or.inl h)),
        hΦrad_out x (fun h => hx (Or.inr h))],
    by rw [hFr', hFrAB, hFrA, ← image_comp, ← image_comp]; rfl,
    by rw [hCo', hCoAB, hCoA, ← image_comp, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C'.disc u = Φ_rad (Φ_B (Φ_A (discCoreMap4D C.disc u))); rw [hCopt', hCoptAB, hCoptA],
    hG', (hsi'.trans hsiAB).trans hsiA, (hgm'.trans hgmAB).trans hgmA, ?_, ?_⟩
  · rw [hCo', disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKa
    by_cases hyK : y ∈ K_rad_supp
    · have hΦK : Φ_rad y ∈ K_rad_supp := by by_contra hnot; exact hnot ((Φ_rad.injective (hΦrad_out _ hnot)).symm ▸ hyK)
      exact (hKrad_sub hΦK).2 hKa
    · rw [hΦrad_out y hyK] at hKa; exact disjoint_left.mp hCAB_Ka hy hKa
  · -- Exhaustive 4-case clearance of ALL of `S.torusMap j₀ '' modelPuncturedTorus4D`!
    rw [hCo', disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hd, -⟩, rfl⟩, hEq⟩
    have hθn : ‖(θ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφn : ‖(φ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hvn : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hd' : (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := hd
    have hzW : torusThickMap θ.1 φ.1 v.1 ∈ W_j := htor_Wj ⟨((θ, φ), v), ⟨hd, trivial⟩, rfl⟩
    obtain ⟨t, ht0, ht1, hy_eq⟩ := hΦrad_mono y θ.1 φ.1 v.1 hθn hφn hvn hzW hEq.symm
    have htv_n : ‖t • (v : Euc2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]; nlinarith [norm_nonneg (v : Euc2)]
    by_cases h1 : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 < 1 / 16 + 2 * δ_seam
    · exact hCAB_seam θ.1 φ.1 (t • v.1) hθn hφn htv_n hd' h1.le (hy_eq ▸ hy)
    · push Not at h1
      by_cases h2 : (φ : Euc2) 0 < 0 ∧ 0 < (v : Euc2) 0 ∧
          ‖mkEuc2 (torusUnitAngle φ.1) (torusUnitAngle (-(‖(v : Euc2)‖⁻¹ • (v : Euc2))))‖ < w_hi
      · have hvne : (v : Euc2) ≠ 0 := fun h => by rw [h] at h2; simp at h2
        have hu : ‖t • (v : Euc2)‖⁻¹ • (t • (v : Euc2)) = ‖(v : Euc2)‖⁻¹ • (v : Euc2) := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_inv, smul_smul,
            show t⁻¹ * ‖(v : Euc2)‖⁻¹ * t = ‖(v : Euc2)‖⁻¹ by field_simp [ht0.ne']]
        exact hCAB_coneA θ.1 φ.1 (t • v.1) hθn hφn htv_n h2.1
          (by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos ht0 h2.2.1)
          (by rw [hu]; exact h2.2.2.le) (hy_eq ▸ hy)
      · by_cases h3 : (θ : Euc2) 0 < 0 ∧ (v : Euc2) 0 < 0 ∧
            ‖mkEuc2 (torusUnitAngle θ.1) (torusUnitAngle (‖(v : Euc2)‖⁻¹ • (v : Euc2)))‖ < w_hi
        · have hu : ‖t • (v : Euc2)‖⁻¹ • (t • (v : Euc2)) = ‖(v : Euc2)‖⁻¹ • (v : Euc2) := by
            rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_inv, smul_smul,
              show t⁻¹ * ‖(v : Euc2)‖⁻¹ * t = ‖(v : Euc2)‖⁻¹ by field_simp [ht0.ne']]
          exact hCAB_coneB θ.1 φ.1 (t • v.1) hθn hφn htv_n h3.1
            (by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg ht0 h3.2.1)
            (by rw [hu]; exact h3.2.2.le) (hy_eq ▸ hy)
        · obtain ⟨v₀, hv₀_lt, hy_eq₀⟩ := hΦrad_exp y θ.1 φ.1 v.1 hθn hφn hvn hzW h1 h2 h3 hEq.symm
          exact hCAB_vlt θ.1 φ.1 v₀ hθn hφn hd' (hv₀_lt.trans (by dsimp [ε_r, r_lo]; linarith)) (hy_eq₀ ▸ hy)

/-! ## Section 5 — Full Surface-Stage Thickening Clearing (`p1bStep3_clear_surfaceStage_fullThickening`) -/

set_option maxHeartbeats 1800000 in
/-- **Full Surface-Stage Thickening Clearing (`p1bStep3_clear_surfaceStage_fullThickening`)**:
Clears ANY generic 2-disc core `C : SmoothCap4D b_C` off ALL of `S.toThickened.thickening`
(base punctured disc thickening + all `g` thickened punctured tori) via one compactly supported
ambient diffeomorphism inside `Ω_S`, keeping compact `K_prot` (disjoint from
`S.baseMap '' puncturedDiscBase` and from every `S.torusMap j '' modelPuncturedTorus4D \ (basisA j ∪ basisB j)`)
completely disjoint while preserving `P1BStep2GenericCap`, `discSelfInterSignSum`, and
`𝓝ˢ attachingCircle` germ! -/
theorem p1bStep3_clear_surfaceStage_fullThickening
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    {Ω_S K_prot : Set M} (hΩS_o : IsOpen Ω_S) (hKp_cpt : IsCompact K_prot)
    (hS_sub_Ω : S.toThickened.thickening ⊆ Ω_S)
    {b_C : FramedDiskBoundary M K_obs}
    (hΩ_obs : Disjoint Ω_S K_obs) (hΩ_bC : Disjoint Ω_S (range b_C.map))
    (hKp_disj_base : Disjoint K_prot
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)))
    (hKp_disj_tor_minus_basis : ∀ j : Fin S.toThickened.genus,
      Disjoint K_prot (S.torusMap j '' modelPuncturedTorus4D \
        (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)))
    (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    (hC_disj_Kp : Disjoint (range C.disc.core) K_prot)
    (hC_disj_basis : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_S ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (K_prot ∪ S.toThickened.thickening) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  -- Deduce `hKp_disj_core` and `hKp_disj_int` for Stage 1 (`03C2b1b`):
  have hKp_disj_core : Disjoint K_prot S.toThickened.coreSurface := by
    rw [S.coreSurface_eq]
    refine Disjoint.union_right (hKp_disj_base.mono_right (image_mono (image_mono inter_subset_left))) ?_
    refine disjoint_iUnion_right.mpr fun j => (hKp_disj_tor_minus_basis j).mono_right fun y hy => ?_
    refine ⟨?_, fun hB => disjoint_left.mp (ft03c2b1b_basis_disj_coreSurface S j) hB
      (by rw [S.coreSurface_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩))⟩
    rcases hy with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩
  have hKp_disj_int : ∀ j : Fin g, Disjoint K_prot (S.torusMap j '' modelPuncturedTorus4DInt) := fun j =>
    (hKp_disj_tor_minus_basis j).mono_right fun y hy => by
      refine ⟨?_, fun hB => disjoint_left.mp (ft03c2b1b_basis_disj_torusInt S j j) hB hy⟩
      rcases hy with ⟨_, ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨q, v⟩, ⟨le_of_lt (show (1 / 16 : ℝ) < _ from hq), trivial⟩, rfl⟩, rfl⟩
  -- Stage 1: Clear `S.toThickened.coreSurface` + all `A/B` slabs (`w₀ ∈ (0, 1/16)`):
  obtain ⟨K₁, Φ₁, C₁, w₀, hK1_cpt, hK1_sub, hΦ1_out, hFr1, hCo1, hCopt1, hG1, hsi1, hgm1, hw0, hw016, hC1_disj⟩ :=
    p1bStep3_clear_surfaceStage_core_and_slabs orient S hΩS_o hKp_cpt hS_sub_Ω hΩ_obs hΩ_bC
      hKp_disj_core hKp_disj_int C hGen hC_disj_Kp hC_disj_basis
  -- Stage 2: Expel `S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)` keeping `K_avoid_base` disjoint!
  have hTcore_cpt : ∀ j : Fin g, IsCompact (S.torusMap j '' modelPuncturedTorusCore) := fun j => by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hc : IsCompact modelPuncturedTorusCore := hcl.isCompact.image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const))
    exact hc.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono
      (fun _ ⟨q, hq, hEq⟩ => hEq ▸ S.torus_subset_dom j ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩))
  let K_avoid_base : Set M := K_prot ∪ (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore) ∪
    ⋃ j : Fin g, p1bStep3_torusSlabA S j w₀ ∪ p1bStep3_torusSlabB S j w₀ ∪
      range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map
  have hKab_cl : IsClosed K_avoid_base := by
    refine ((hKp_cpt.isClosed.union (isClosed_iUnion_of_finite fun j => (hTcore_cpt j).isClosed)).union
      (isClosed_iUnion_of_finite fun j => (((p1bStep3_torusSlabA_isCompact_and_sub S j hw0.le (by linarith)).1.isClosed.union
        (p1bStep3_torusSlabB_isCompact_and_sub S j hw0.le (by linarith)).1.isClosed).union
        (isCompact_range (S.toThickened.basisA j).isEmbedding.continuous).isClosed).union
        (isCompact_range (S.toThickened.basisB j).isEmbedding.continuous).isClosed))
  have hKab_disj_base_pos : ∀ p ∈ puncturedDiscBase g hg, (p.2 : Euc2) ≠ 0 →
      S.baseMap (handleToEuc4 p) ∉ K_avoid_base := fun p hp hvne hmem => by
    have hBase : S.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) :=
      ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
    rcases hmem with (hKp | hTc) | hSl
    · exact disjoint_left.mp hKp_disj_base hKp hBase
    · rcases mem_iUnion.mp hTc with ⟨j, _, ⟨q, hq, rfl⟩, hEq⟩
      have hinter : S.baseMap (handleToEuc4 p) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨hBase, ⟨_, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, hEq⟩⟩
      rw [S.base_inter_torus j] at hinter
      obtain ⟨_, ⟨p', hp', rfl⟩, hEq_b⟩ := hinter
      have hpp' : p' = p := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨p', punctureSeam_subset_puncturedDiscBase hg j hp', rfl⟩ ⟨p, hp, rfl⟩ hEq_b)
      rw [hpp'] at hp'
      let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
            show ‖p.1.1 - punctureCenter g j‖ = punctureRadius g from hp',
            inv_mul_cancel₀ (punctureRadius_pos hg).ne'])⟩
      let r : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
      have hp_eq : punctureSeamMap g hg j r = p := by
        ext <;> simp [punctureSeamMap, r, θ_u, smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne']
      have hgl := S.seam_glue j r
      rw [hp_eq] at hgl
      let sp := S.seamParam j ⟨r.1.1.1, r.2⟩
      have hsp_m : torusThickMap sp.1.1.1 sp.1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
        ⟨(sp.1, p.2), ⟨le_of_eq sp.2.symm, trivial⟩, rfl⟩
      have hqm : torusThickMap q.1.1 q.2.1 0 ∈ modelPuncturedTorus4D :=
        ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
      have hzeq : torusThickMap q.1.1 q.2.1 0 = torusThickMap sp.1.1.1 sp.1.2.1 p.2.1 :=
        S.injOn_torus j hqm hsp_m (hEq.trans hgl)
      have hi1 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.1.2)
        (mem_sphere_zero_iff_norm.mp q.2.2) (v := (0 : Euc2)) (by norm_num)
      have hi2 := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2) (v := p.2.1) (by linarith [mem_closedBall_zero_iff.mp p.2.2])
      have hv0 : (p.2 : Euc2) = 0 := by rw [← hi2.2.2, ← hzeq, hi1.2.2]
      exact hvne hv0
    · rcases mem_iUnion.mp hSl with ⟨j, ((hA | hB) | hbA) | hbB⟩
      · exact disjoint_left.mp (p1bStep3_torusSlabA_isCompact_and_sub S j hw0.le (by linarith)).2.2 hA hBase
      · exact disjoint_left.mp (p1bStep3_torusSlabB_isCompact_and_sub S j hw0.le (by linarith)).2.2 hB hBase
      · exact disjoint_left.mp (ft03c2b2_basis_disj_base S j) (Or.inl hbA) hBase
      · exact disjoint_left.mp (ft03c2b2_basis_disj_base S j) (Or.inr hbB) hBase
  have hBase_sub_Ω : S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) ⊆ Ω_S :=
    subset_union_left.trans (S.thickening_eq ▸ hS_sub_Ω)
  have hC1_Kab : Disjoint (range C₁.disc.core) K_avoid_base := by
    refine hC1_disj.mono_right ?_
    rintro y ((hKp | hTc) | hSl)
    · exact Or.inl (Or.inl hKp)
    · exact Or.inl (Or.inr (by rw [S.coreSurface_eq]; exact Or.inr hTc))
    · exact Or.inr hSl
  have hC1_baseCore : Disjoint (range C₁.disc.core)
      (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0}))) :=
    hC1_disj.mono_right fun y hy => Or.inl (Or.inr (by rw [S.coreSurface_eq]; exact Or.inl hy))
  obtain ⟨K₂, Φ₂, C₂, hK2_cpt, hK2_sub, hΦ2_out, hFr2, hCo2, hCopt2, hG2, hsi2, hgm2, hC2_Kab, hC2_base⟩ :=
    ft03c2b2_expel_baseMap_thickening orient S hΩS_o hKab_cl hBase_sub_Ω hKab_disj_base_pos
      hΩ_obs hΩ_bC C₁ hG1 hC1_Kab hC1_baseCore
  -- Stage 3: Pairwise-disjoint open embeddings `(W_big j, S.torusMap j, inv_big j)` + Fin `g` induction!
  have hVamb_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ Ω_S := fun j =>
    (subset_iUnion (fun l : Fin g => S.torusMap l '' modelPuncturedTorus4D) j).trans
      (subset_union_right.trans (S.thickening_eq ▸ hS_sub_Ω))
  obtain ⟨W_big, inv_big, hWb, hWb_pw⟩ := ft03c2b1b_exists_torus_openEmb S Ω_S hΩS_o hVamb_tor
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)
  have hKbase_cpt : IsCompact K_base_M :=
    ((isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)
  have hTorMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hcl.isCompact.prod isCompact_univ).image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have hTorus_cpt : ∀ j : Fin g, IsCompact (S.torusMap j '' modelPuncturedTorus4D) := fun j =>
    hTorMod_cpt.image_of_continuousOn
      ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  have hStep3 : ∀ m : ℕ, m ≤ g →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C_s : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_S ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C_s.disc.framing = Φ '' range C₂.disc.framing ∧
        range C_s.disc.core = Φ '' range C₂.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ (discCoreMap4D C₂.disc u)) ∧
        P1BStep2GenericCap orient C_s ∧
        discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C₂.disc ∧
        ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₂.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_s.disc.core) (K_prot ∪ K_base_M) ∧
        (∀ j : Fin g, j.1 < m → Disjoint (range C_s.disc.core) (S.torusMap j '' modelPuncturedTorus4D)) ∧
        (∀ j : Fin g, m ≤ j.1 →
          Disjoint (range C_s.disc.core)
            (S.torusMap j '' modelPuncturedTorusCore ∪ p1bStep3_torusSlabA S j w₀ ∪
              p1bStep3_torusSlabB S j w₀ ∪ range (S.toThickened.basisA j).map ∪
              range (S.toThickened.basisB j).map)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨∅, SmoothDiffeo4D.refl M, C₂, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hG2, rfl, EventuallyEq.rfl,
        disjoint_union_right.mpr ⟨hC2_Kab.mono_right (subset_union_left.trans subset_union_left), hC2_base⟩,
        fun j hj => absurd hj (Nat.not_lt_zero _),
        fun j _ => hC2_Kab.mono_right ?_⟩
      rintro y ((((h1 | h2) | h3) | h4) | h5)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, h1⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (Or.inl h2))⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (Or.inr h3))⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inr h4)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr h5⟩)
    | succ m ih =>
      obtain ⟨K_a, Φ_a, C_a, hKa_cpt, hKa_sub, hΦa_out, hFra, hCoa, hCopta, hGa, hsia, hgma,
          hCa_KB, hCa_done, hCa_rem⟩ := ih (Nat.le_of_succ_le hm)
      let j₀ : Fin g := ⟨m, hm⟩
      let K_av : Set M := K_prot ∪ K_base_M ∪
        ⋃ l : {l : Fin g // l.1 < m}, S.torusMap l.1 '' modelPuncturedTorus4D
      have hKav_cl : IsClosed K_av :=
        (hKp_cpt.isClosed.union hKbase_cpt.isClosed).union
          (isClosed_iUnion_of_finite fun l => (hTorus_cpt l.1).isClosed)
      have hKav_disj_open : ∀ z ∈ modelPuncturedTorus4D,
          S.torusMap j₀ z ∉ range (S.toThickened.basisA j₀).map →
          S.torusMap j₀ z ∉ range (S.toThickened.basisB j₀).map →
          (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
          S.torusMap j₀ z ∉ K_av := fun z hzM hnA hnB hdlt hmem => by
        rcases hmem with (hKp | hB) | hO
        · exact disjoint_left.mp (hKp_disj_tor_minus_basis j₀) hKp ⟨⟨z, hzM, rfl⟩, fun h => h.elim hnA hnB⟩
        · have hinter : S.torusMap j₀ z ∈ K_base_M ∩ (S.torusMap j₀ '' modelPuncturedTorus4D) := ⟨hB, ⟨z, hzM, rfl⟩⟩
          rw [S.base_inter_torus j₀] at hinter
          obtain ⟨_, ⟨p, hp, rfl⟩, hEq_b⟩ := hinter
          let θ_u : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (p.1.1 - punctureCenter g j₀),
            mem_sphere_zero_iff_norm.mpr (by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
                show ‖p.1.1 - punctureCenter g j₀‖ = punctureRadius g from hp,
                inv_mul_cancel₀ (punctureRadius_pos hg).ne'])⟩
          let r : attachingRegion := ⟨(⟨θ_u.1, sphere_subset_closedBall θ_u.2⟩, p.2), θ_u.2⟩
          have hp_eq : punctureSeamMap g hg j₀ r = p := by
            ext <;> simp [punctureSeamMap, r, θ_u, smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne']
          have hgl := S.seam_glue j₀ r; rw [hp_eq] at hgl
          let sp := S.seamParam j₀ ⟨r.1.1.1, r.2⟩
          have hsp_m : torusThickMap sp.1.1.1 sp.1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
            ⟨(sp.1, p.2), ⟨le_of_eq sp.2.symm, trivial⟩, rfl⟩
          have hzeq : z = torusThickMap sp.1.1.1 sp.1.2.1 p.2.1 :=
            S.injOn_torus j₀ hzM hsp_m (hEq_b.symm.trans hgl)
          have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
            (mem_sphere_zero_iff_norm.mp sp.1.2.2) (v := p.2.1) (by linarith [mem_closedBall_zero_iff.mp p.2.2])
          rw [hzeq, hi.1, hi.2.1] at hdlt
          have hsp2 : ‖(sp.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(sp.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
          linarith
        · rcases mem_iUnion.mp hO with ⟨l, hl⟩
          have hne : l.1 ≠ j₀ := fun h => by have := congrArg Fin.val h; have hl2 := l.2; dsimp [j₀] at this; omega
          exact disjoint_left.mp (S.torus_pw_disjoint hne) hl ⟨z, hzM, rfl⟩
      have hCa_Kav : Disjoint (range C_a.disc.core) K_av :=
        disjoint_union_right.mpr ⟨hCa_KB, disjoint_iUnion_right.mpr fun l => hCa_done l.1 l.2⟩
      have hCa_j0 := hCa_rem j₀ le_rfl
      have hCa_seam : Disjoint (range C_a.disc.core) (S.baseMap '' (handleToEuc4 '' punctureSeam g j₀)) :=
        (hCa_KB.mono_right subset_union_right).mono_right (image_mono (image_mono fun _ hp => punctureSeam_subset_puncturedDiscBase hg j₀ hp))
      obtain ⟨K_b, Φ_b, C_b, hKb_cpt, hKb_sub, hΦb_out, hFrb, hCob, hCoptb, hGb, hsib, hgmb, hCb_Kav, hCb_tor⟩ :=
        ft03c2b2_expel_single_torus_thickening orient S j₀
          (hWb j₀).1 (hWb j₀).2.1 (hWb j₀).2.2.1 (hWb j₀).2.2.2.1 (hWb j₀).2.2.2.2.1
          (hWb j₀).2.2.2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.2.1 (hWb j₀).2.2.2.2.2.2.2.2
          hKav_cl hKav_disj_open
          (hΩ_obs.mono_left (hWb j₀).2.2.2.2.2.1) (hΩ_bC.mono_left (hWb j₀).2.2.2.2.2.1)
          C_a hGa hCa_Kav hw0 hw016
          (hCa_j0.mono_right (((subset_union_left.trans subset_union_left).trans subset_union_left).trans subset_union_left))
          (hCa_j0.mono_right (((subset_union_right.trans subset_union_left).trans subset_union_left).trans subset_union_left))
          (hCa_j0.mono_right ((subset_union_right.trans subset_union_left).trans subset_union_left))
          (hCa_j0.mono_right (subset_union_right.trans subset_union_left))
          (hCa_j0.mono_right subset_union_right)
          hCa_seam
      refine ⟨K_a ∪ K_b, Φ_a.trans Φ_b, C_b, hKa_cpt.union hKb_cpt,
        union_subset hKa_sub ((hKb_sub.trans sdiff_subset).trans (hWb j₀).2.2.2.2.2.1),
        fun x hx => by change Φ_b (Φ_a x) = x; rw [hΦa_out x (fun h => hx (Or.inl h)), hΦb_out x (fun h => hx (Or.inr h))],
        by rw [hFrb, hFra, ← image_comp]; rfl,
        by rw [hCob, hCoa, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_b.disc u = Φ_b (Φ_a (discCoreMap4D C₂.disc u)); rw [hCoptb, hCopta],
        hGb, hsib.trans hsia, hgmb.trans hgma,
        hCb_Kav.mono_right subset_union_left,
        fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hCb_Kav.mono_right ((subset_iUnion (fun l : {l : Fin g // l.1 < m} =>
              S.torusMap l.1 '' modelPuncturedTorus4D) ⟨j, hlt⟩).trans subset_union_right)
          · exact (Fin.ext heq : j = j₀) ▸ hCb_tor,
        fun j hj => by
          have hjne : j ≠ j₀ := fun h => by rw [h] at hj; exact Nat.not_succ_le_self m hj
          have hsub_j : S.torusMap j '' modelPuncturedTorusCore ∪ p1bStep3_torusSlabA S j w₀ ∪
              p1bStep3_torusSlabB S j w₀ ∪ range (S.toThickened.basisA j).map ∪
              range (S.toThickened.basisB j).map ⊆ S.torusMap j '' W_big j := by
            refine (union_subset (union_subset (union_subset (union_subset ?_
              (p1bStep3_torusSlabA_isCompact_and_sub S j hw0.le (by linarith)).2.1)
              (p1bStep3_torusSlabB_isCompact_and_sub S j hw0.le (by linarith)).2.1)
              ((S.basisA_subset_bdry j).trans sdiff_subset))
              ((S.basisB_subset_bdry j).trans sdiff_subset)).trans (image_mono (hWb j).2.1)
            rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            exact ⟨_, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩
          rw [hCob, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hyRem
          by_cases hyK : y ∈ K_b
          · have hΦK : Φ_b y ∈ K_b := by by_contra hnot; exact hnot ((Φ_b.injective (hΦb_out _ hnot)).symm ▸ hyK)
            exact disjoint_left.mp (hWb_pw hjne).symm ((hKb_sub hΦK).1) (hsub_j hyRem)
          · rw [hΦb_out y hyK] at hyRem
            exact disjoint_left.mp (hCa_rem j (Nat.le_of_succ_le hj)) hy hyRem⟩
  obtain ⟨K₃, Φ₃, C₃, hK3_cpt, hK3_sub, hΦ3_out, hFr3, hCo3, hCopt3, hG3, hsi3, hgm3, hC3_KB, hC3_tors, _⟩ :=
    hStep3 g le_rfl
  refine ⟨K₁ ∪ (K₂ ∪ K₃), Φ₁.trans (Φ₂.trans Φ₃), C₃,
    hK1_cpt.union (hK2_cpt.union hK3_cpt),
    union_subset hK1_sub (union_subset (hK2_sub.trans sdiff_subset) hK3_sub),
    fun x hx => by
      change Φ₃ (Φ₂ (Φ₁ x)) = x
      rw [hΦ1_out x (fun h => hx (Or.inl h)), hΦ2_out x (fun h => hx (Or.inr (Or.inl h))),
        hΦ3_out x (fun h => hx (Or.inr (Or.inr h)))],
    by rw [hFr3, hFr2, hFr1, ← image_comp, ← image_comp]; rfl,
    by rw [hCo3, hCo2, hCo1, ← image_comp, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C₃.disc u = Φ₃ (Φ₂ (Φ₁ (discCoreMap4D C.disc u))); rw [hCopt3, hCopt2, hCopt1],
    hG3, (hsi3.trans hsi2).trans hsi1, (hgm3.trans hgm2).trans hgm1, ?_⟩
  rw [S.thickening_eq]
  refine disjoint_union_right.mpr ⟨hC3_KB.mono_right subset_union_left,
    disjoint_union_right.mpr ⟨hC3_KB.mono_right subset_union_right,
      disjoint_iUnion_right.mpr fun j => hC3_tors j j.2⟩⟩

end SurfaceThickClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_exists_torus_radialExpel_mono
#print axioms Poincare4DModern.Core.p1bStep3_clear_surfaceStage_fullThickening
