import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TwoScaleMove4D
import Submission.P4D.Poincare4DModern.Core.BKKPR16_17UnconditionalPipeline4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StripGeometry4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section SpherePatchReplacement

/-- Smooth radial scale `ρ_rad(r2)` equal to `(Real.sqrt r2)⁻¹` for `r2 ∈ [1/2, 3]` and `1`
for `r2 ≤ 1/4` or `r2 ≥ 4`. -/
def sphereRadScale (r2 : ℝ) : ℝ :=
  let rSafe := r2 + (1 - Real.smoothTransition (8 * r2 - 1))
  1 + Real.smoothTransition (4 * r2 - 1) * (1 - Real.smoothTransition (r2 - 3)) * ((Real.sqrt rSafe)⁻¹ - 1)

lemma sphereRadSafe_pos (r2 : ℝ) (hr : 0 ≤ r2) :
    0 < r2 + (1 - Real.smoothTransition (8 * r2 - 1)) := by
  by_cases h : r2 ≤ 1 / 8
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h])]; linarith only [hr]
  · have hle := Real.smoothTransition.le_one (8 * r2 - 1)
    linarith only [h, hle]

lemma sphereRadScale_contDiffOn_nonneg : ContDiffOn ℝ ∞ sphereRadScale {r2 : ℝ | -(1 / 16 : ℝ) < r2} := by
  have hsafe_pos : ∀ r2 ∈ {r2 : ℝ | -(1 / 16 : ℝ) < r2}, 0 < r2 + (1 - Real.smoothTransition (8 * r2 - 1)) := by
    intro r2 hr
    change -(1 / 16 : ℝ) < r2 at hr
    by_cases h : r2 ≤ 1 / 8
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h])]; linarith only [hr]
    · have hle := Real.smoothTransition.le_one (8 * r2 - 1)
      linarith only [h, hle]
  have hsafe_cd : ContDiff ℝ ∞ (fun r2 : ℝ => r2 + (1 - Real.smoothTransition (8 * r2 - 1))) :=
    contDiff_id.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun r2 : ℝ => Real.sqrt (r2 + (1 - Real.smoothTransition (8 * r2 - 1))))
      {r2 : ℝ | -(1 / 16 : ℝ) < r2} :=
    fun r2 hr => (hsafe_cd.contDiffAt.sqrt (hsafe_pos r2 hr).ne').contDiffWithinAt
  have hinv_cd : ContDiffOn ℝ ∞ (fun r2 : ℝ => (Real.sqrt (r2 + (1 - Real.smoothTransition (8 * r2 - 1))))⁻¹)
      {r2 : ℝ | -(1 / 16 : ℝ) < r2} :=
    hsqrt_cd.inv fun r2 hr => (Real.sqrt_pos.mpr (hsafe_pos r2 hr)).ne'
  have hcut1 : ContDiffOn ℝ ∞ (fun r2 : ℝ => Real.smoothTransition (4 * r2 - 1)) {r2 : ℝ | -(1 / 16 : ℝ) < r2} :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffOn
  have hcut2 : ContDiffOn ℝ ∞ (fun r2 : ℝ => 1 - Real.smoothTransition (r2 - 3)) {r2 : ℝ | -(1 / 16 : ℝ) < r2} :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
  exact contDiffOn_const.add ((hcut1.mul hcut2).mul (hinv_cd.sub contDiffOn_const))

lemma sphereRadScale_eq_inv_sqrt {r2 : ℝ} (hlo : 1 / 2 ≤ r2) (hhi : r2 ≤ 3) :
    sphereRadScale r2 = (Real.sqrt r2)⁻¹ := by
  unfold sphereRadScale
  rw [Real.smoothTransition.one_of_one_le (by linarith only [hlo] : (1 : ℝ) ≤ 8 * r2 - 1),
      Real.smoothTransition.one_of_one_le (by linarith only [hlo] : (1 : ℝ) ≤ 4 * r2 - 1),
      Real.smoothTransition.zero_of_nonpos (by linarith only [hhi] : r2 - 3 ≤ 0)]
  ring

/-- Global `C^∞` radial normalization `Euc 3 → Euc 3` agreeing with `‖x‖⁻¹ • x` on `1/2 ≤ ‖x‖² ≤ 3`. -/
def sphereProjRad3D (x : Euc 3) : Euc 3 :=
  sphereRadScale (‖x‖ ^ 2) • x

lemma sphereProjRad3D_contDiff : ContDiff ℝ ∞ sphereProjRad3D := by
  have hsq : ContDiff ℝ ∞ (fun x : Euc 3 => ‖x‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using contDiff_id.inner (𝕜 := ℝ) contDiff_id
  have hsc : ContDiff ℝ ∞ (fun x : Euc 3 => sphereRadScale (‖x‖ ^ 2)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (sphereRadScale_contDiffOn_nonneg.contDiffAt
      ((isOpen_lt continuous_const continuous_id).mem_nhds
        (by change -(1 / 16 : ℝ) < ‖x‖ ^ 2; nlinarith only [sq_nonneg ‖x‖]))).comp x hsq.contDiffAt
  exact hsc.smul contDiff_id

lemma sphereProjRad3D_eq_normalize {x : Euc 3} (hlo : 1 / 2 ≤ ‖x‖ ^ 2) (hhi : ‖x‖ ^ 2 ≤ 3) :
    sphereProjRad3D x = ‖x‖⁻¹ • x := by
  unfold sphereProjRad3D
  rw [sphereRadScale_eq_inv_sqrt hlo hhi, Real.sqrt_sq (norm_nonneg x)]

lemma sphereProjRad3D_on_sphere {x : Euc 3} (hx : x ∈ SphereS2) :
    sphereProjRad3D x = x := by
  have h1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  rw [sphereProjRad3D_eq_normalize (by rw [h1]; norm_num) (by rw [h1]; norm_num), h1, inv_one, one_smul]

lemma sphereProjRad3D_mem_sphere {x : Euc 3} (hlo : 1 / 2 ≤ ‖x‖ ^ 2) (hhi : ‖x‖ ^ 2 ≤ 3) :
    sphereProjRad3D x ∈ SphereS2 := by
  rw [sphereProjRad3D_eq_normalize hlo hhi, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg x)]
  have hpos : 0 < ‖x‖ := by nlinarith only [norm_nonneg x, hlo]
  exact inv_mul_cancel₀ hpos.ne'

/-- Smooth ambient stereographic inverse `y ↦ (y 0 / (1 + y 2), y 1 / (1 + y 2))` on `{1 + y 2 ≠ 0}`. -/
def sphereUPlusVec (y : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]

lemma sphereUPlusVec_contDiffOn :
    ContDiffOn ℝ ∞ sphereUPlusVec {y : Euc 3 | 1 + y 2 ≠ 0} := by
  have hy0 : ContDiffOn ℝ ∞ (fun y : Euc 3 => y 0) {y : Euc 3 | 1 + y 2 ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  have hy1 : ContDiffOn ℝ ∞ (fun y : Euc 3 => y 1) {y : Euc 3 | 1 + y 2 ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hden : ContDiffOn ℝ ∞ (fun y : Euc 3 => 1 + y 2) {y : Euc 3 | 1 + y 2 ≠ 0} :=
    contDiffOn_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k => ?_)
  fin_cases k
  · exact hy0.div hden fun y hy => hy
  · exact hy1.div hden fun y hy => hy

lemma sphereUPlusVec_eq_sphereUPlus (y : SphereS2) :
    sphereUPlusVec y.1 = sphereUPlus y := by
  ext k; fin_cases k <;> rfl

lemma sphereUPlusVec_hemispherePlus (u : Euc 2) :
    sphereUPlusVec (sphereS2HemispherePlus u) = u := by
  rw [sphereUPlusVec_eq_sphereUPlus ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩]
  exact sphereUPlus_sphereS2HemispherePlus u

lemma hemispherePlus_coord2_gt_neg_one (u : Euc 2) :
    -1 < (sphereS2HemispherePlus u) 2 := by
  have hden : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hval : (sphereS2HemispherePlus u) 2 = (1 - ‖u‖ ^ 2) / (1 + ‖u‖ ^ 2) := by
    simp [sphereS2HemispherePlus, stereoDenom, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  rw [hval, lt_div_iff₀ hden]; linarith

set_option maxHeartbeats 1500000 in
/-- **Smooth `CInfFramedSphere` Patch Replacement (`replaceSphereByMovedPatch4D`)**:
Given `G : CInfFramedSphere M K` with `hG_bij`, a global stereographic chart
`Ψ_S : Euc 2 → Euc 3` (`Ψ_S p = sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d p))`)
for a smooth `Euc 2` diffeomorphism `φ_2d`, and the output `(t_0, s_0, η, U_P, U_col, f_moved, H_moved)`
of `whitney_move_twoScale_core_with_homotopy_4d`, builds a genuine `G' : CInfFramedSphere M K`
with `G'_bij` everywhere, unchanged outside `Ψ_S '' P_G`, matching `f_moved` on `Ψ_S '' P_G`,
and `Set.range G'.framing ⊆ Set.range G.framing ∪ S_img`! -/
theorem replaceSphereByMovedPatch4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (p_north : SphereS2)
    (φ_2d : Euc 2 ≃ₜ Euc 2)
    (hφ_cd : ContDiff ℝ ∞ φ_2d)
    (hφ_inv_cd : ContDiff ℝ ∞ φ_2d.symm)
    {t_0 s_0 η : ℝ} (ht0 : 0 < t_0) (hs0 : 1 < s_0) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {U_P U_col : Set (Euc 2)} (hUP_open : IsOpen U_P)
    (hPG_sub_UP : {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P)
    (hUcol_open : IsOpen U_col)
    (hbdy_sub_Ucol : {p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col)
    {f_moved : Euc4 → M} {H_moved : ℝ → Euc4 → M} {S_img : Set M}
    (hSimg_disjK : Disjoint S_img K)
    (hHmv_sm : ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => H_moved p.1 p.2)
      (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}))
    (hHmv_one : ∀ τ : ℝ, 1 ≤ τ → ∀ z : Euc4, H_moved τ z = f_moved z)
    (hHmv_zero : ∀ τ : ℝ, τ ≤ 0 → ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P →
      H_moved τ z = G.extMap (sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d (euc4ToEuc2Prod z).1)),
        η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))
    (hHmv_col : ∀ τ : ℝ, ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      H_moved τ z = G.extMap (sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d (euc4ToEuc2Prod z).1)),
        η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))
    (hfmv_bij : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z))
    (hfmv_img : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ S_img) :
    let Ψ_S : Euc 2 → Euc 3 := fun p => sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d p))
    let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
    ∃ G' : CInfFramedSphere M K,
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      (∀ p ∈ P_G, ∀ v : ClosedD2,
        G'.framing (⟨Ψ_S p, sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩, v) =
          f_moved (euc2ProdToEuc4 (p, v.1))) ∧
      (∀ (x : SphereS2) (v : ClosedD2), x.1 ∉ Ψ_S '' P_G →
        G'.framing (x, v) = G.framing (x, ⟨η • v.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
          have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
          nlinarith only [hη0, hη1, hv]⟩)) ∧
      (∀ x : SphereS2, x.1 ∉ Ψ_S '' P_G → G'.core x = G.core x) ∧
      Set.range G'.framing ⊆ Set.range G.framing ∪ S_img ∧
      (∀ x : SphereS2, x.1 ∉ Ψ_S '' P_G →
        sphereLocalCoreMap4D G' x =ᶠ[𝓝 (sphereLocalCoord4D x)] sphereLocalCoreMap4D G x) ∧
      (∀ p : Euc 2, |p 0| < t_0 → |p 1| < s_0 →
        let x : SphereS2 := ⟨Ψ_S p, sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩
        sphereLocalCoreMap4D G' x =ᶠ[𝓝 (sphereLocalCoord4D x)]
          fun u => f_moved (euc2ProdToEuc4 (φ_2d.symm (sphereUPlusVec (sphereReflectTo p_north (sphereLocalParam4D x u))), 0))) := by
  classical
  let Ψ_S : Euc 2 → Euc 3 := fun p => sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d p))
  let Ψ_S_inv : Euc 3 → Euc 2 := fun y => φ_2d.symm (sphereUPlusVec (sphereReflectTo p_north y))
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  have hΨS_cd : ContDiff ℝ ∞ Ψ_S :=
    (contDiff_sphereReflectTo p_north).comp (contDiff_sphereS2HemispherePlus.comp hφ_cd)
  have hΨS_mem : ∀ p : Euc 2, Ψ_S p ∈ SphereS2 := fun p =>
    sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)
  have hΨS_pos : ∀ p : Euc 2, 0 < 1 + (sphereReflectTo p_north (Ψ_S p)) 2 := fun p => by
    dsimp only [Ψ_S]; rw [sphereReflectTo_involutive]
    linarith only [hemispherePlus_coord2_gt_neg_one (φ_2d p)]
  have hΨS_left : ∀ p : Euc 2, Ψ_S_inv (Ψ_S p) = p := fun p => by
    dsimp only [Ψ_S_inv, Ψ_S]
    rw [sphereReflectTo_involutive, sphereUPlusVec_hemispherePlus, φ_2d.symm_apply_apply]
  have hΨS_right : ∀ y : SphereS2, 0 < 1 + (sphereReflectTo p_north y.1) 2 → Ψ_S (Ψ_S_inv y.1) = y.1 := fun y hy => by
    dsimp only [Ψ_S, Ψ_S_inv]
    rw [φ_2d.apply_symm_apply]
    let z : SphereS2 := ⟨sphereReflectTo p_north y.1, sphereReflectTo_mem_sphere p_north y.2⟩
    have hz : -1 < z.1 2 := by change -1 < (sphereReflectTo p_north y.1) 2; linarith only [hy]
    have h1 := sphereS2HemispherePlus_uPlus hz
    rw [sphereUPlusVec_eq_sphereUPlus z, h1]
    exact sphereReflectTo_involutive p_north y.1
  have hΨS_inj : Function.Injective Ψ_S := Function.LeftInverse.injective hΨS_left
  have hPG_cpt : IsCompact P_G := by
    have hcl : IsClosed P_G :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    have hbd : P_G ⊆ Metric.closedBall (0 : Euc 2) (t_0 + s_0) := by
      intro p ⟨hp0, hp1⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : p 0 ^ 2 ≤ t_0 ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (p 0), ht0]) hp0
      have h1 : p 1 ^ 2 ≤ s_0 ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (p 1), hs0]) hp1
      nlinarith only [norm_nonneg p, hsq, h0, h1, ht0, hs0]
    exact (isCompact_closedBall (0 : Euc 2) (t_0 + s_0)).of_isClosed_subset hcl hbd
  -- Smooth radial homotopy parameter `τ_rad(r2) = 2 - 32 * (r2 - 1)^2`
  let τ_rad : ℝ → ℝ := fun r2 => 2 - 32 * (r2 - 1) ^ 2
  have hτ_cd : ContDiff ℝ ∞ τ_rad :=
    contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
  let V_pos : Set (Euc 3) := {x : Euc 3 | 1 / 2 < ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 < 2 ∧ 0 < 1 + (sphereReflectTo p_north (sphereProjRad3D x)) 2}
  have hVpos_open : IsOpen V_pos := by
    have hnsq : Continuous (fun x : Euc 3 => ‖x‖ ^ 2) := continuous_norm.pow 2
    have hc2 : Continuous (fun x : Euc 3 => 1 + (sphereReflectTo p_north (sphereProjRad3D x)) 2) :=
      continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((continuous_sphereReflectTo p_north).comp sphereProjRad3D_contDiff.continuous))
    exact (isOpen_lt continuous_const hnsq).inter ((isOpen_lt hnsq continuous_const).inter (isOpen_lt continuous_const hc2))
  let p_of_x : Euc 3 → Euc 2 := fun x => Ψ_S_inv (sphereProjRad3D x)
  have hpofx_cd : ContDiffOn ℝ ∞ p_of_x V_pos := by
    have h1 : ContDiffOn ℝ ∞ (fun x : Euc 3 => sphereReflectTo p_north (sphereProjRad3D x)) V_pos :=
      ((contDiff_sphereReflectTo p_north).comp sphereProjRad3D_contDiff).contDiffOn
    exact hφ_inv_cd.comp_contDiffOn (sphereUPlusVec_contDiffOn.comp h1 fun x hx => hx.2.2.ne')
  -- Define `extNew : Euc 3 × Euc 2 → M`
  let extOut : Euc 3 × Euc 2 → M := fun xv =>
    G.extMap (sphereProjRad3D xv.1, η • smoothClamp2DR (3 / 2) xv.2)
  have hextOut_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extOut :=
    G.contMDiff_extMap.comp ((sphereProjRad3D_contDiff.comp contDiff_fst).prodMk
      (((smoothClamp2DR_contDiff (3 / 2)).comp contDiff_snd).const_smul η)).contMDiff
  let extIn : Euc 3 × Euc 2 → M := fun xv =>
    H_moved (τ_rad (‖xv.1‖ ^ 2)) (euc2ProdToEuc4 (p_of_x xv.1, xv.2))
  let extNew : Euc 3 × Euc 2 → M := fun xv =>
    if xv.1 ∈ V_pos ∧ p_of_x xv.1 ∈ P_G then extIn xv else extOut xv
  -- Open cover `O_in ∪ O_out = Set.univ` for global `ContMDiff` of `extNew`!
  let U_open_PG : Set (Euc 2) := {p : Euc 2 | |p 0| < t_0 ∧ |p 1| < s_0} ∪ (U_P ∩ U_col)
  have hUopenPG_open : IsOpen U_open_PG :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)).union
      (hUP_open.inter hUcol_open)
  have hPG_sub_Uopen : P_G ⊆ U_open_PG := by
    intro p ⟨hp0, hp1⟩
    by_cases h0 : |p 0| < t_0
    · by_cases h1 : |p 1| < s_0
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨hPG_sub_UP ⟨hp0, hp1⟩, hbdy_sub_Ucol (Or.inr ⟨hp0, le_antisymm hp1 (not_lt.mp h1)⟩)⟩
    · exact Or.inr ⟨hPG_sub_UP ⟨hp0, hp1⟩, hbdy_sub_Ucol (Or.inl ⟨le_antisymm hp0 (not_lt.mp h0), hp1⟩)⟩
  have hUopen_sub_UP : U_open_PG ⊆ U_P := by
    rintro p (⟨h0, h1⟩ | ⟨hP, _⟩)
    · exact hPG_sub_UP ⟨h0.le, h1.le⟩
    · exact hP
  let O_in : Set (Euc 3 × Euc 2) := (V_pos ∩ p_of_x ⁻¹' U_open_PG) ×ˢ Set.univ
  have hOin_open : IsOpen O_in :=
    (hpofx_cd.continuousOn.isOpen_inter_preimage hVpos_open hUopenPG_open).prod isOpen_univ
  have hextIn_eq_out_on : ∀ xv : Euc 3 × Euc 2, xv.1 ∈ V_pos → p_of_x xv.1 ∈ U_P →
      (τ_rad (‖xv.1‖ ^ 2) ≤ 0 ∨ p_of_x xv.1 ∈ U_col) → extIn xv = extOut xv := by
    intro xv hxV hxP hcond
    have hproj_S2 : sphereProjRad3D xv.1 ∈ SphereS2 :=
      sphereProjRad3D_mem_sphere hxV.1.le (by linarith only [hxV.2.1])
    have hΨ_back : Ψ_S (p_of_x xv.1) = sphereProjRad3D xv.1 :=
      hΨS_right ⟨sphereProjRad3D xv.1, hproj_S2⟩ hxV.2.2
    have hzP : (euc4ToEuc2Prod (euc2ProdToEuc4 (p_of_x xv.1, xv.2))).1 ∈ U_P := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hxP
    rcases hcond with hτ0 | hxC
    · dsimp only [extIn, extOut]
      rw [hHmv_zero _ hτ0 _ hzP, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg (fun a => G.extMap (a, _)) hΨ_back
    · dsimp only [extIn, extOut]
      rw [hHmv_col _ _ ⟨hzP, by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hxC⟩, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg (fun a => G.extMap (a, _)) hΨ_back
  have hextNew_on_Oin : Set.EqOn extNew extIn O_in := by
    intro xv hxv
    have hxV : xv.1 ∈ V_pos := hxv.1.1
    have hxU : p_of_x xv.1 ∈ U_open_PG := hxv.1.2
    dsimp only [extNew]; split_ifs with h
    · rfl
    · have hnotPG : p_of_x xv.1 ∉ P_G := fun hp => h ⟨hxV, hp⟩
      have hxCol : p_of_x xv.1 ∈ U_P ∩ U_col := by
        rcases hxU with ⟨h0, h1⟩ | hUC
        · exact absurd ⟨h0.le, h1.le⟩ hnotPG
        · exact hUC
      exact (hextIn_eq_out_on xv hxV hxCol.1 (Or.inr hxCol.2)).symm
  let K_bad : Set (Euc 3) := (fun rp : ℝ × Euc 2 => rp.1 • Ψ_S rp.2) '' (Set.Icc (Real.sqrt (3 / 4)) (Real.sqrt (5 / 4)) ×ˢ P_G)
  have hKbad_cpt : IsCompact K_bad :=
    (isCompact_Icc.prod hPG_cpt).image (continuous_fst.smul (hΨS_cd.continuous.comp continuous_snd))
  let O_out : Set (Euc 3 × Euc 2) := K_badᶜ ×ˢ Set.univ
  have hOout_open : IsOpen O_out := hKbad_cpt.isClosed.isOpen_compl.prod isOpen_univ
  have hextNew_on_Oout' : Set.EqOn extNew extOut O_out := by
    intro xv hxv
    dsimp only [extNew]; split_ifs with h
    · have hnot_rad : ¬ (3 / 4 ≤ ‖xv.1‖ ^ 2 ∧ ‖xv.1‖ ^ 2 ≤ 5 / 4) := fun hrad => by
        apply hxv.1
        refine ⟨(‖xv.1‖, p_of_x xv.1), ⟨⟨Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hrad.1⟩,
          (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr hrad.2⟩, h.2⟩, ?_⟩
        have hproj_S2 : sphereProjRad3D xv.1 ∈ SphereS2 :=
          sphereProjRad3D_mem_sphere h.1.1.le (by linarith only [h.1.2.1])
        change ‖xv.1‖ • Ψ_S (Ψ_S_inv (sphereProjRad3D xv.1)) = xv.1
        rw [hΨS_right ⟨sphereProjRad3D xv.1, hproj_S2⟩ h.1.2.2]
        change ‖xv.1‖ • sphereProjRad3D xv.1 = xv.1
        rw [sphereProjRad3D_eq_normalize h.1.1.le (by linarith only [h.1.2.1]), smul_smul]
        have hpos : 0 < ‖xv.1‖ := by nlinarith only [norm_nonneg xv.1, h.1.1]
        rw [mul_inv_cancel₀ hpos.ne', one_smul]
      have hτ0 : τ_rad (‖xv.1‖ ^ 2) ≤ 0 := by
        dsimp only [τ_rad]
        rcases not_and_or.mp hnot_rad with hlt | hgt
        · have hlt' := lt_of_not_ge hlt
          nlinarith
        · have hgt' := lt_of_not_ge hgt
          nlinarith
      exact hextIn_eq_out_on xv h.1 (hPG_sub_UP h.2) (Or.inl hτ0)
    · rfl
  have hcov : O_in ∪ O_out = Set.univ := by
    ext xv; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hk : xv.1 ∈ K_bad
    · left
      rcases hk with ⟨⟨r, p⟩, ⟨⟨hrlo, hrhi⟩, hpPG⟩, hrp_eq⟩
      have hr_nn : 0 ≤ r := le_trans (Real.sqrt_nonneg _) hrlo
      have hr2_lo : 3 / 4 ≤ r ^ 2 := by
        have := (Real.sqrt_le_iff.mp hrlo).2; linarith only [this]
      have hr2_hi : r ^ 2 ≤ 5 / 4 := by
        have h1 : Real.sqrt (5 / 4) ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
        nlinarith only [hr_nn, hrhi, h1, Real.sqrt_nonneg (5 / 4)]
      have hnorm : ‖xv.1‖ = r := by
        rw [← hrp_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn,
          mem_sphere_zero_iff_norm.mp (hΨS_mem p), mul_one]
      have hproj : sphereProjRad3D xv.1 = Ψ_S p := by
        rw [sphereProjRad3D_eq_normalize (by rw [hnorm]; linarith only [hr2_lo]) (by rw [hnorm]; linarith only [hr2_hi]),
          hnorm, ← hrp_eq, smul_smul]
        have hrpos : 0 < r := by nlinarith only [hr_nn, hr2_lo]
        rw [inv_mul_cancel₀ hrpos.ne', one_smul]
      have hxV : xv.1 ∈ V_pos := ⟨by rw [hnorm]; linarith only [hr2_lo], by rw [hnorm]; linarith only [hr2_hi],
        by rw [hproj]; exact hΨS_pos p⟩
      have hp_eq : p_of_x xv.1 = p := by dsimp only [p_of_x]; rw [hproj]; exact hΨS_left p
      refine ⟨⟨hxV,?_⟩,trivial⟩
      change p_of_x xv.1 ∈ U_open_PG
      rw [hp_eq]
      exact hPG_sub_Uopen hpPG
    · right; exact ⟨hk, trivial⟩
  have hextIn_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extIn O_in := by
    have hnsq : ContDiff ℝ ∞ (fun xv : Euc 3 × Euc 2 => ‖xv.1‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using contDiff_fst.inner (𝕜 := ℝ) contDiff_fst
    have hpair : ContDiffOn ℝ ∞ (fun xv : Euc 3 × Euc 2 => (τ_rad (‖xv.1‖ ^ 2), euc2ProdToEuc4 (p_of_x xv.1, xv.2))) O_in :=
      (hτ_cd.comp hnsq).contDiffOn.prodMk
        (euc2ProdToEuc4_contDiff_local.comp_contDiffOn
          ((hpofx_cd.comp contDiff_fst.contDiffOn fun xv hxv => (by exact hxv.1.1)).prodMk contDiff_snd.contDiffOn))
    exact hHmv_sm.comp hpair.contMDiffOn fun xv hxv =>
      ⟨trivial, by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hUopen_sub_UP hxv.1.2⟩
  have hextNew_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extNew := by
    intro xv
    have hmem : xv ∈ O_in ∪ O_out := by rw [hcov]; trivial
    rcases hmem with hin | hout
    · exact (hextIn_sm.contMDiffAt (hOin_open.mem_nhds hin)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOin_open.mem_nhds hin) fun w hw => hextNew_on_Oin hw)
    · exact hextOut_sm.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOout_open.mem_nhds hout) fun w hw => hextNew_on_Oout' hw)
  -- Values of `extNew` on `SphereS2 × ClosedD2`!
  have hextNew_on_Uopen : ∀ p ∈ U_open_PG, ∀ v : Euc 2,
      extNew (Ψ_S p, v) = f_moved (euc2ProdToEuc4 (p, v)) := fun p hp v => by
    have h1 : ‖Ψ_S p‖ = 1 := mem_sphere_zero_iff_norm.mp (hΨS_mem p)
    have hpr : sphereProjRad3D (Ψ_S p) = Ψ_S p := sphereProjRad3D_on_sphere (hΨS_mem p)
    have hxV : Ψ_S p ∈ V_pos := ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, by rw [hpr]; exact hΨS_pos p⟩
    have hp_eq : p_of_x (Ψ_S p) = p := by dsimp only [p_of_x]; rw [hpr]; exact hΨS_left p
    have hmem : (Ψ_S p,v) ∈ O_in := by
      refine ⟨⟨hxV,?_⟩,trivial⟩
      change p_of_x (Ψ_S p) ∈ U_open_PG
      rw [hp_eq]
      exact hp
    rw [hextNew_on_Oin hmem]
    dsimp only [extIn]
    rw [hp_eq, hHmv_one (τ_rad (‖Ψ_S p‖ ^ 2)) (by dsimp [τ_rad]; rw [h1]; norm_num)]
  have hextNew_on_PG : ∀ p ∈ P_G, ∀ v : Euc 2,
      extNew (Ψ_S p, v) = f_moved (euc2ProdToEuc4 (p, v)) :=
    fun p hp => hextNew_on_Uopen p (hPG_sub_Uopen hp)
  have hextNew_out_PG : ∀ (x : SphereS2) (v : Euc 2), x.1 ∉ Ψ_S '' P_G →
      extNew (x.1, v) = G.extMap (x.1, η • smoothClamp2DR (3 / 2) v) := fun x v hxout => by
    have hnot : ¬ (x.1 ∈ V_pos ∧ p_of_x x.1 ∈ P_G) := fun ⟨hxV, hpPG⟩ => by
      apply hxout
      refine ⟨p_of_x x.1, hpPG, ?_⟩
      have hpr : sphereProjRad3D x.1 = x.1 := sphereProjRad3D_on_sphere x.2
      have hpos : 0 < 1 + (sphereReflectTo p_north x.1) 2 := by simpa [hpr] using hxV.2.2
      simpa [p_of_x, hpr] using hΨS_right x hpos
    dsimp only [extNew]; rw [if_neg hnot]
    dsimp only [extOut]; rw [sphereProjRad3D_on_sphere x.2]
  have hclamp_v : ∀ v : ClosedD2, smoothClamp2DR (3 / 2) v.1 = v.1 := fun v =>
    smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))
  have hηv_mem : ∀ v : ClosedD2, η • v.1 ∈ ClosedD2 := fun v => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    nlinarith only [hη0, hη1, hv]
  have hdisjK : Disjoint (Set.range fun p : SphereS2 × ClosedD2 => extNew (p.1.1, p.2.1)) K := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨x, v⟩, rfl⟩ hyK
    change extNew (x.1,v.1) ∈ K at hyK
    by_cases hx : x.1 ∈ Ψ_S '' P_G
    · rcases hx with ⟨p, hp, hpeq⟩
      rw [← hpeq, hextNew_on_PG p hp v.1] at hyK
      have hm := hfmv_img (euc2ProdToEuc4 (p, v.1)) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.1)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v.2)
      exact Set.disjoint_left.mp hSimg_disjK hm hyK
    · rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq x ⟨η • v.1, hηv_mem v⟩] at hyK
      exact Set.disjoint_left.mp G.disjoint_K ⟨(x, ⟨η • v.1, hηv_mem v⟩), rfl⟩ hyK
  have paramSM (x : SphereS2) : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
    unfold sphereLocalParam4D
    split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have paramMem (x : SphereS2) (u : Euc 2) : sphereLocalParam4D x u ∈ SphereS2 := by
    unfold sphereLocalParam4D
    split_ifs
    · exact sphereS2HemispherePlus_mem_sphere _
    · exact sphereS2HemisphereMinus_mem_sphere _
  let L (x : SphereS2) (z : Euc4) := extNew
    (sphereLocalParam4D x (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
  have hLsm (x : SphereS2) : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (L x) :=
    hextNew_sm.comp (((paramSM x).comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
  have hOutsideK (x : SphereS2) (hx : x.1 ∉ Ψ_S '' P_G) : x.1 ∉ K_bad := by
    rintro ⟨⟨r,p⟩,⟨⟨hrlo,_⟩,hpPG⟩,hrp_eq⟩
    have hr_nn : 0 ≤ r := (Real.sqrt_nonneg _).trans hrlo
    have hr1 : r = 1 := by
      have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      rw [← hrp_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr_nn,
        mem_sphere_zero_iff_norm.mp (hΨS_mem p),mul_one] at h1
      exact h1
    change r • Ψ_S p = x.1 at hrp_eq
    rw [hr1,one_smul] at hrp_eq
    exact hx ⟨p,hpPG,hrp_eq⟩
  let Gthin := shrinkSphereFraming G hG_bij hη0 hη1
  have hExtReg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extNew (x.1,v.1)) ∘ L x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))) := by
    intro x v
    let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)
    by_cases hx : x.1 ∈ Ψ_S '' P_G
    · obtain ⟨p,hp,hpeq⟩ := hx
      let q := φ_2d p
      let ψ : Euc 2 → Euc 3 := fun u => sphereReflectTo p_north (sphereS2HemispherePlus (flipEuc2 false u))
      let y : SphereS2 := ⟨ψ q,sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
      have hxy : y = x := Subtype.ext (by simpa [y,ψ,q,Ψ_S,flipEuc2] using hpeq)
      let h : Euc 2 → Euc 2 := fun u =>
        if 0 ≤ y.1 2 then WithLp.toLp 2 ![ψ u 0 / (1+ψ u 2), ψ u 1 / (1+ψ u 2)]
        else WithLp.toLp 2 ![ψ u 0 / (1-ψ u 2), -(ψ u 1 / (1-ψ u 2))]
      have hh : h q = sphereLocalCoord4D y ∧ ContDiffAt ℝ ∞ h q ∧
          Function.Bijective (fderiv ℝ h q) ∧
          (∀ᶠ u in 𝓝 q, sphereLocalParam4D y (h u) = ψ u) :=
        sphereHemispherePlus_bijective_coord p_north false q
      let zP := euc2ProdToEuc4 (p,v.1)
      let T : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 (h (φ_2d (euc4ToEuc2Prod z).1),(euc4ToEuc2Prod z).2)
      have hTz : T zP = z₀ := by
        dsimp only [T,zP,z₀]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,hh.1,hxy]
      have hqz : φ_2d (euc4ToEuc2Prod zP).1 = q := by
        dsimp only [zP,q]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hTcd : ContDiffAt ℝ ∞ T zP := by
        have hC : ContDiffAt ℝ ∞ (fun z : Euc4 => φ_2d (euc4ToEuc2Prod z).1) zP :=
          (hφ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).contDiffAt
        have hhc : ContDiffAt ℝ ∞ h (φ_2d (euc4ToEuc2Prod zP).1) := hqz ▸ hh.2.1
        have hH : ContDiffAt ℝ ∞ (fun z : Euc4 => h (φ_2d (euc4ToEuc2Prod z).1)) zP :=
          by
            change ContDiffAt ℝ ∞ (h ∘ (fun z : Euc4 => φ_2d (euc4ToEuc2Prod z).1)) zP
            exact ContDiffAt.comp (g := h) zP hhc hC
        exact euc4ProdCLE.symm.contDiff.contDiffAt.comp zP
          (hH.prodMk (contDiff_snd.comp euc4ProdCLE.contDiff).contDiffAt)
      have hEv : f_moved =ᶠ[𝓝 zP] L x ∘ T := by
        have hC : ContinuousAt (fun z : Euc4 => φ_2d (euc4ToEuc2Prod z).1) zP :=
          (hφ_cd.continuous.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)).continuousAt
        have hhEv : ∀ᶠ u in 𝓝 (φ_2d (euc4ToEuc2Prod zP).1),
            sphereLocalParam4D y (h u) = ψ u := by
          rw [hqz]; exact hh.2.2.2
        have hOpen : IsOpen ((fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' U_open_PG) :=
          hUopenPG_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
        have hzOpen : zP ∈ ((fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' U_open_PG) := by
          change (euc4ToEuc2Prod zP).1 ∈ U_open_PG
          dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hPG_sub_Uopen hp
        filter_upwards [hC.eventually hhEv,hOpen.mem_nhds hzOpen] with z hz hzO
        dsimp only [L,Function.comp_apply,T]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,← hxy,hz]
        have hψ : ψ (φ_2d (euc4ToEuc2Prod z).1) = Ψ_S (euc4ToEuc2Prod z).1 := by
          simp [ψ,Ψ_S,flipEuc2]
        rw [hψ,hextNew_on_Uopen _ hzO,euc2ProdToEuc4_euc4ToEuc2Prod]
      let c := chartAt Euc4 (extNew (x.1,v.1))
      have hval : L x z₀ = extNew (x.1,v.1) := by
        dsimp only [L,z₀]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_sphereLocalCoord4D]
      have hfval : f_moved zP = extNew (x.1,v.1) := by
        change f_moved (euc2ProdToEuc4 (p,v.1)) = _
        rw [←hpeq,hextNew_on_PG p hp]
      have hcdC : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (L x z₀) := by
        rw [hval]
        exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source Euc4 _)
      have hLd : DifferentiableAt ℝ (c ∘ L x) z₀ :=
        (contMDiffAt_iff_contDiffAt.mp (hcdC.comp z₀ (hLsm x).contMDiffAt)).differentiableAt (by simp)
      have hreg := hfmv_bij zP
        (by dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.1)
        (by dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.2)
        (by dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp v.2)
      rw [hfval] at hreg
      change Function.Bijective (fderiv ℝ (c ∘ f_moved) zP) at hreg
      rw [(hEv.fun_comp c).fderiv_eq] at hreg
      change Function.Bijective (fderiv ℝ ((c ∘ L x) ∘ T) zP) at hreg
      rw [fderiv_comp zP (hTz.symm ▸ hLd) (hTcd.differentiableAt (by simp)),hTz] at hreg
      have hsur : Function.Surjective (fderiv ℝ (c ∘ L x) z₀) :=
        fun w => let ⟨a,ha⟩ := hreg.2 w; ⟨fderiv ℝ T zP a,ha⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur,hsur⟩
    · have hOpen : IsOpen {z : Euc4 | sphereLocalParam4D x (euc4ToEuc2Prod z).1 ∉ K_bad} :=
        hKbad_cpt.isClosed.isOpen_compl.preimage
          ((paramSM x).continuous.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))
      have hzOpen : z₀ ∈ {z : Euc4 | sphereLocalParam4D x (euc4ToEuc2Prod z).1 ∉ K_bad} := by
        change sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 ∉ K_bad
        dsimp only [z₀]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_sphereLocalCoord4D]
        exact hOutsideK x hx
      have hEv : L x =ᶠ[𝓝 z₀] sphereLocalFramedMap4D Gthin.1 x := by
        filter_upwards [hOpen.mem_nhds hzOpen] with z hz
        change extNew (sphereLocalParam4D x (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) =
          Gthin.1.extMap (sphereLocalParam4D x (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
        have hm : (sphereLocalParam4D x (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) ∈ O_out :=
          ⟨hz,trivial⟩
        rw [hextNew_on_Oout' hm,Gthin.2.2.2.1]
        dsimp only [extOut]
        rw [sphereProjRad3D_on_sphere (paramMem x _)]
      have hval : extNew (x.1,v.1) = Gthin.1.framing (x,v) := by
        rw [hextNew_out_PG x v.1 hx,← Gthin.2.2.2.1,Gthin.1.extMap_eq]
      rw [hval,(hEv.fun_comp (chartAt Euc4 (Gthin.1.framing (x,v)))).fderiv_eq]
      exact Gthin.2.2.2.2 x v
  let G' : CInfFramedSphere M K :=
    { framing := ⟨fun p => extNew (p.1.1, p.2.1),
        hextNew_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
      disjoint_K := hdisjK
      locally_injective := locally_injective_of_bij_fderiv_sphere hextNew_sm hExtReg
      extMap := extNew
      contMDiff_extMap := hextNew_sm
      extMap_eq := fun _ _ => rfl }
  have hG'_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := hExtReg
  refine ⟨G', hG'_bij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v; exact hextNew_on_PG p hp v.1
  · intro x v hx
    change extNew (x.1, v.1) = _
    rw [hextNew_out_PG x v.1 hx, hclamp_v v]
    exact G.extMap_eq x ⟨η • v.1,hηv_mem v⟩
  · intro x hx
    change extNew (x.1, 0) = G.framing (x, ⟨0, _⟩)
    rw [hextNew_out_PG x 0 hx, smoothClamp2DR_eq_self (by norm_num) (by simp; norm_num), smul_zero]
    exact G.extMap_eq x ⟨0,mem_closedBall_self zero_le_one⟩
  · rintro _ ⟨⟨x, v⟩, rfl⟩
    by_cases hx : x.1 ∈ Ψ_S '' P_G
    · rcases hx with ⟨p, hp, hpeq⟩
      right
      change extNew (x.1, v.1) ∈ S_img
      rw [← hpeq, hextNew_on_PG p hp v.1]
      exact hfmv_img _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.1)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v.2)
    · left
      change extNew (x.1, v.1) ∈ Set.range G.framing
      rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq x ⟨η • v.1, hηv_mem v⟩]
      exact ⟨(x, ⟨η • v.1, hηv_mem v⟩), rfl⟩
  · intro x hx
    have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinus.comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
            fin_cases k; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
    have hparam_S2 : ∀ u : Euc 2, sphereLocalParam4D x u ∈ SphereS2 := fun u => by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinus_mem_sphere _
    have hx_not_Kbad := hOutsideK x hx
    have hopen : IsOpen {u : Euc 2 | sphereLocalParam4D x u ∉ K_bad} :=
      hKbad_cpt.isClosed.isOpen_compl.preimage hparam_cd.continuous
    filter_upwards [hopen.mem_nhds (by change sphereLocalParam4D x (sphereLocalCoord4D x) ∉ K_bad; rw [sphereLocalParam4D_sphereLocalCoord4D x]; exact hx_not_Kbad)] with u hu
    change extNew (sphereLocalParam4D x u, 0) = G.extMap (sphereLocalParam4D x u, 0)
    have hm : (sphereLocalParam4D x u,(0:Euc 2)) ∈ O_out := ⟨hu,trivial⟩
    rw [hextNew_on_Oout' hm]
    dsimp only [extOut]
    rw [sphereProjRad3D_on_sphere (hparam_S2 u), smoothClamp2DR_eq_self (by norm_num) (by simp; norm_num), smul_zero]
  · intro p hp0 hp1 x
    have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinus.comp
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
            fin_cases k; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
    have hparam_S2 : ∀ u : Euc 2, sphereLocalParam4D x u ∈ SphereS2 := fun u => by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinus_mem_sphere _
    have hx_Oin : (x.1, (0 : Euc 2)) ∈ O_in := by
      have hpr : sphereProjRad3D x.1 = x.1 := sphereProjRad3D_on_sphere x.2
      have hxV : x.1 ∈ V_pos := ⟨by rw [mem_sphere_zero_iff_norm.mp x.2]; norm_num,
        by rw [mem_sphere_zero_iff_norm.mp x.2]; norm_num, by rw [hpr]; exact hΨS_pos p⟩
      have hp_eq : p_of_x x.1 = p := by dsimp only [p_of_x]; rw [hpr]; exact hΨS_left p
      refine ⟨⟨hxV,?_⟩,trivial⟩
      change p_of_x x.1 ∈ U_open_PG
      rw [hp_eq]
      exact Or.inl ⟨hp0,hp1⟩
    have hopen : IsOpen {u : Euc 2 | (sphereLocalParam4D x u, (0 : Euc 2)) ∈ O_in} :=
      hOin_open.preimage (hparam_cd.continuous.prodMk continuous_const)
    filter_upwards [hopen.mem_nhds (by change (sphereLocalParam4D x (sphereLocalCoord4D x), 0) ∈ O_in; rw [sphereLocalParam4D_sphereLocalCoord4D x]; exact hx_Oin)] with u hu
    change extNew (sphereLocalParam4D x u, 0) = _
    rw [hextNew_on_Oin hu]
    dsimp only [extIn, p_of_x, Ψ_S_inv]
    have hS2 := hparam_S2 u
    have h1 : ‖sphereLocalParam4D x u‖ = 1 := mem_sphere_zero_iff_norm.mp hS2
    rw [sphereProjRad3D_on_sphere hS2, hHmv_one (τ_rad (‖sphereLocalParam4D x u‖ ^ 2))
      (by dsimp [τ_rad]; rw [h1]; norm_num)]

#print axioms replaceSphereByMovedPatch4D

end SpherePatchReplacement

end Poincare4DModern.Core
