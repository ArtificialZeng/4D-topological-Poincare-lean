import Poincare4DModern.Core.BKKPR15_16Stage3TwoScaleMove4D
import Poincare4DModern.Core.BKKPR16_17UnconditionalPipeline4D

/-!
# Stage 3 Sphere Patch Replacement, Disc-Avoiding Arc Routing & Disjoint Pasting

Provides the three clean geometric wrappers connecting the local Stage 3 moves
(`fig15_9_push_disc_off_whitney_4d`, `whitney_move_twoScale_core_with_homotopy_4d`) to the
global 2-pass Even/Odd Stage 3 geometric-dualization engine:

1. **`replaceSphereByMovedPatch4D`**: wraps `whitney_move_twoScale_core_with_homotopy_4d`
   (using its smooth homotopy `H_moved`) onto ANY `G : CInfFramedSphere M K` via an explicit
   smooth radial sphere normalization `sphereProjRad3D : Euc 3 → Euc 3`, producing a genuine
   `CInfFramedSphere M K` with `bijective fderiv` everywhere, unchanged outside `Ψ_S '' P_G`,
   matching `f_moved` on `Ψ_S '' P_G`, and preserving `range ⊆ range G ∪ img_sub`.
2. **`radialShrink2D` & `exists_arc_avoiding_disjoint_2discs_{openD2,sphereS2}`**: explicit
   radial `C^∞` diffeomorphism `u ↦ α(‖u‖²) • u` shrinking `closedBall 0 1` into `ball 0 ε`
   while fixing `{‖u‖ ≥ 3/2}`, routing smooth guiding arcs in `OpenD2` and `SphereS2` avoiding
   both a finite point set `Z` and any finite pairwise disjoint family of smooth closed 2-discs.
3. **`paste_disc_modifications_disjoint_open_4d`**: pastes finitely many disjoint-open-set
   modifications of a `CInfFramedDisc b` simultaneously (preserving boundary, `bijective fderiv`,
   and exact local core values) for the 2-pass Even/Odd slab assembly.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1 — Smooth Radial Projection & `CInfFramedSphere` Patch Replacement -/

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
    simp [sphereS2HemispherePlus, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hval, lt_div_iff₀ hden]; linarith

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
      (contDiff_const.smul ((smoothClamp2DR_contDiff (3 / 2)).comp contDiff_snd))).contMDiff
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
        rw [hΨS_right ⟨sphereProjRad3D xv.1, hproj_S2⟩ h.1.2.2,
          sphereProjRad3D_eq_normalize h.1.1.le (by linarith only [h.1.2.1]), smul_smul]
        have hpos : 0 < ‖xv.1‖ := by nlinarith only [norm_nonneg xv.1, h.1.1]
        rw [mul_inv_cancel₀ hpos.ne', one_smul]
      have hτ0 : τ_rad (‖xv.1‖ ^ 2) ≤ 0 := by
        dsimp only [τ_rad]
        rcases not_and_or.mp hnot_rad with hlt | hgt <;> push Not at hlt hgt <;> nlinarith only [hlt, hgt]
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
      exact ⟨⟨hxV, hp_eq ▸ hPG_sub_Uopen hpPG⟩, trivial⟩
    · right; exact ⟨hk, trivial⟩
  have hextIn_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extIn O_in := by
    have hnsq : ContDiff ℝ ∞ (fun xv : Euc 3 × Euc 2 => ‖xv.1‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using contDiff_fst.inner (𝕜 := ℝ) contDiff_fst
    have hpair : ContDiffOn ℝ ∞ (fun xv : Euc 3 × Euc 2 => (τ_rad (‖xv.1‖ ^ 2), euc2ProdToEuc4 (p_of_x xv.1, xv.2))) O_in :=
      (hτ_cd.comp hnsq).contDiffOn.prodMk
        (euc2ProdToEuc4_contDiff_local.comp_contDiffOn
          ((hpofx_cd.comp contDiff_fst.contDiffOn fun xv hxv => hxv.1.1).prodMk contDiff_snd.contDiffOn))
    exact hHmv_sm.comp hpair.contMDiffOn fun xv hxv =>
      ⟨trivial, by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hUopen_sub_UP hxv.1.2⟩
  have hextNew_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extNew := by
    rw [contMDiff_iff_contMDiffAt]; intro xv
    have hmem : xv ∈ O_in ∪ O_out := by rw [hcov]; trivial
    rcases hmem with hin | hout
    · exact (hextIn_sm.contMDiffAt (hOin_open.mem_nhds hin)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOin_open.mem_nhds hin) fun w hw => hextNew_on_Oin hw)
    · exact hextOut_sm.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOout_open.mem_nhds hout) fun w hw => hextNew_on_Oout' hw)
  -- Values of `extNew` on `SphereS2 × ClosedD2`!
  have hextNew_on_PG : ∀ p ∈ P_G, ∀ v : Euc 2,
      extNew (Ψ_S p, v) = f_moved (euc2ProdToEuc4 (p, v)) := fun p hp v => by
    have h1 : ‖Ψ_S p‖ = 1 := mem_sphere_zero_iff_norm.mp (hΨS_mem p)
    have hpr : sphereProjRad3D (Ψ_S p) = Ψ_S p := sphereProjRad3D_on_sphere (hΨS_mem p)
    have hxV : Ψ_S p ∈ V_pos := ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, by rw [hpr]; exact hΨS_pos p⟩
    have hp_eq : p_of_x (Ψ_S p) = p := by dsimp only [p_of_x]; rw [hpr]; exact hΨS_left p
    dsimp only [extNew]
    rw [if_pos ⟨hxV, hp_eq ▸ hp⟩]
    dsimp only [extIn]
    rw [hp_eq, hHmv_one (τ_rad (‖Ψ_S p‖ ^ 2)) (by dsimp [τ_rad]; rw [h1]; norm_num)]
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
    by_cases hx : x.1 ∈ Ψ_S '' P_G
    · rcases hx with ⟨p, hp, hpeq⟩
      rw [← hpeq, hextNew_on_PG p hp v.1] at hyK
      have hm := hfmv_img (euc2ProdToEuc4 (p, v.1)) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.1)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v.2)
      exact Set.disjoint_left.mp hSimg_disjK hm hyK
    · rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq x ⟨η • v.1, hηv_mem v⟩] at hyK
      exact Set.disjoint_left.mp G.disjoint_K ⟨(x, ⟨η • v.1, hηv_mem v⟩), rfl⟩ hyK
  let G' : CInfFramedSphere M K :=
    { framing := ⟨fun p => extNew (p.1.1, p.2.1),
        hextNew_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
      disjoint_K := hdisjK
      extMap := extNew
      contMDiff_extMap := hextNew_sm
      extMap_eq := fun _ _ => rfl }
  -- Prove `G'_bij` at every `(x, v) ∈ SphereS2 × ClosedD2`!
  have hG'_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    by_cases hx : x.1 ∈ Ψ_S '' P_G
    · rcases hx with ⟨p, hp, hpeq⟩
      -- Near `z₀`, `sphereLocalFramedMap4D G' x z = f_moved (euc2ProdToEuc4 (Ψ_S_inv (sphereLocalParam4D x u), w))`!
      have hpr : sphereProjRad3D x.1 = x.1 := sphereProjRad3D_on_sphere x.2
      have hxV : x.1 ∈ V_pos := ⟨by rw [mem_sphere_zero_iff_norm.mp x.2]; norm_num,
        by rw [mem_sphere_zero_iff_norm.mp x.2]; norm_num, by rw [hpr, ← hpeq]; exact hΨS_pos p⟩
      have hp_eq : p_of_x x.1 = p := by dsimp only [p_of_x]; rw [hpr, ← hpeq]; exact hΨS_left p
      have hxz0_Oin : (x.1, v.1) ∈ O_in := ⟨⟨hxV, hp_eq ▸ hPG_sub_Uopen hp⟩, trivial⟩
      let T : Euc4 → Euc4 := fun z =>
        euc2ProdToEuc4 (Ψ_S_inv (sphereLocalParam4D x (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)
      have hparam_x : sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := sphereLocalParam4D_sphereLocalCoord4D x
      have hT_z0 : T z₀ = euc2ProdToEuc4 (p, v.1) := by
        dsimp only [T, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam_x, ← hpeq, hΨS_left p]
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
      have hev_loc : sphereLocalFramedMap4D G' x =ᶠ[𝓝 z₀] f_moved ∘ T := by
        have hcont : Continuous (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
          (hparam_cd.continuous.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous).prodMk
            (contDiff_snd.comp euc4ToEuc2Prod_contDiff).continuous
        have hmem_nhds : (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) ⁻¹' O_in ∈ 𝓝 z₀ :=
          (hOin_open.preimage hcont).mem_nhds (by
            simpa [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hparam_x] using hxz0_Oin)
        filter_upwards [hmem_nhds] with z hz
        change extNew (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = f_moved (T z)
        rw [hextNew_on_Oin hz]
        dsimp only [extIn, T, p_of_x]
        have hS2 := hparam_S2 (euc4ToEuc2Prod z).1
        have h1 : ‖sphereLocalParam4D x (euc4ToEuc2Prod z).1‖ = 1 := mem_sphere_zero_iff_norm.mp hS2
        rw [sphereProjRad3D_on_sphere hS2, hHmv_one (τ_rad (‖sphereLocalParam4D x (euc4ToEuc2Prod z).1‖ ^ 2))
          (by dsimp [τ_rad]; rw [h1]; norm_num)]
      have hval_eq : G'.framing (x, v) = f_moved (T z₀) := by
        rw [hT_z0]; change extNew (x.1, v.1) = _; rw [← hpeq]; exact hextNew_on_PG p hp v.1
      have hT_cd : ContDiffAt ℝ ∞ T z₀ := by
        have h1 : ContDiffAt ℝ ∞ (fun z : Euc4 => sphereReflectTo p_north (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) z₀ :=
          ((contDiff_sphereReflectTo p_north).comp (hparam_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff))).contDiffAt
        have hpos0 : 1 + (sphereReflectTo p_north (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1)) 2 ≠ 0 := by
          rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4],
            hparam_x, ← hpeq]
          exact (hΨS_pos p).ne'
        have h2 : ContDiffAt ℝ ∞ (fun z : Euc4 => Ψ_S_inv (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) z₀ :=
          hφ_inv_cd.contDiffAt.comp z₀ ((sphereUPlusVec_contDiffOn.contDiffAt
            ((isOpen_ne (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous) continuous_const).mem_nhds hpos0)).comp z₀ h1)
        exact euc2ProdToEuc4_contDiff_local.contDiffAt.comp z₀ (h2.prodMk (contDiff_snd.comp euc4ToEuc2Prod_contDiff).contDiffAt)
      -- Smooth local inverse `T_inv'` of `T` near `T z₀ = (p, v)` matching `sphereLocalParam4D x`!
      let coordOf : Euc 3 → Euc 2 := fun y =>
        if 0 ≤ x.1 2 then WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]
        else WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]
      have hcoord_cd : ContDiffAt ℝ ∞ coordOf x.1 := by
        unfold coordOf; split_ifs with h0
        · have hne : 1 + x.1 2 ≠ 0 := by linarith only [h0]
          exact sphereUPlusVec_contDiffOn.contDiffAt
            ((isOpen_ne (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous) continuous_const).mem_nhds hne)
        · push Not at h0
          have hne : 1 - x.1 2 ≠ 0 := by linarith only [h0]
          have hopen : IsOpen {y : Euc 3 | 1 - y 2 ≠ 0} :=
            isOpen_ne (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous) continuous_const
          have hcd : ContDiffOn ℝ ∞ (fun y : Euc 3 => WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]) {y : Euc 3 | 1 - y 2 ≠ 0} := by
            have hy0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn (s := {y : Euc 3 | 1 - y 2 ≠ 0})
            have hy1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn (s := {y : Euc 3 | 1 - y 2 ≠ 0})
            have hden := (contDiffOn_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn (s := {y : Euc 3 | 1 - y 2 ≠ 0}))
            refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k => ?_)
            fin_cases k; exact hy0.div hden fun _ hy => hy; exact (hy1.div hden fun _ hy => hy).neg
          exact hcd.contDiffAt (hopen.mem_nhds hne)
      have hcoord_left : ∀ u : Euc 2, coordOf (sphereLocalParam4D x u) = u := fun u => by
        unfold coordOf sphereLocalParam4D; split_ifs
        · exact sphereUPlusVec_hemispherePlus u
        · have hsq : (1 + (u 0 ^ 2 + (-u 1) ^ 2)) ≠ 0 := by positivity
          ext k; fin_cases k <;>
            simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus] <;> field_simp [hsq] <;> ring
      let T_inv' : Euc4 → Euc4 := fun w =>
        euc2ProdToEuc4 (coordOf (Ψ_S (euc4ToEuc2Prod w).1), (euc4ToEuc2Prod w).2)
      have hTinv_cd : ContDiffAt ℝ ∞ T_inv' (T z₀) := by
        have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => Ψ_S (euc4ToEuc2Prod w).1) (T z₀) :=
          (hΨS_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).contDiffAt
        have hval1 : Ψ_S (euc4ToEuc2Prod (T z₀)).1 = x.1 := by
          rw [hT_z0, euc4ToEuc2Prod_euc2ProdToEuc4, hpeq]
        exact euc2ProdToEuc4_contDiff_local.contDiffAt.comp _
          (((hval1 ▸ hcoord_cd).comp (T z₀) h1).prodMk (contDiff_snd.comp euc4ToEuc2Prod_contDiff).contDiffAt)
      have hTinv_T_ev : T_inv' ∘ T =ᶠ[𝓝 z₀] id := by
        have hopen : IsOpen {z : Euc4 | 0 < 1 + (sphereReflectTo p_north (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2} :=
          isOpen_lt continuous_const (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            ((continuous_sphereReflectTo p_north).comp (hparam_cd.continuous.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous))))
        have hmem0 : z₀ ∈ {z : Euc4 | 0 < 1 + (sphereReflectTo p_north (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) 2} := by
          change 0 < 1 + (sphereReflectTo p_north (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1)) 2
          rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4],
            hparam_x, ← hpeq]
          exact hΨS_pos p
        filter_upwards [hopen.mem_nhds hmem0] with z hz
        dsimp only [Function.comp_apply, T_inv', T, id_eq]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,
          hΨS_right ⟨sphereLocalParam4D x (euc4ToEuc2Prod z).1, hparam_S2 _⟩ hz,
          hcoord_left, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hT_bij : Function.Bijective (fderiv ℝ T z₀) := by
        have hcomp := (((hTinv_cd.differentiableAt (by simp)).hasFDerivAt.comp z₀
          (hT_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hTinv_T_ev.symm).fderiv.symm.trans
          (hasFDerivAt_id (𝕜 := ℝ) z₀).fderiv
        have hinj : Function.Injective (fderiv ℝ T z₀) := fun a b hEq => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          rw [← ha, ← hb, hEq]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hfmv_at : DifferentiableAt ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ f_moved) (T z₀) := by
        have hfmv_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved (T z₀) := by
          have hUP_open4 : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} :=
            hUP_open.preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
          have hmem : T z₀ ∈ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} := by
            rw [hT_z0]; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hPG_sub_UP hp
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc4 => H_moved 1 w) (T z₀) :=
            (hHmv_sm.contMDiffAt ((isOpen_univ.prod hUP_open4).mem_nhds ⟨trivial, hmem⟩)).comp _
              (contMDiffAt_const.prodMk contMDiffAt_id)
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (hHmv_one 1 le_rfl w).symm)
        have hc := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G'.framing (x, v)))
          (by rw [← hval_eq]; exact mem_chart_source Euc4 (G'.framing (x, v)))
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hfmv_sm)).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x) z₀ =
          (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ f_moved) (T z₀)).comp (fderiv ℝ T z₀) := by
        have hev' : (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x) =ᶠ[𝓝 z₀]
            (chartAt Euc4 (G'.framing (x, v)) ∘ f_moved) ∘ T := by
          filter_upwards [hev_loc] with z hz; exact congrArg (chartAt Euc4 (G'.framing (x, v))) hz
        rw [hev'.fderiv_eq]
        exact (hfmv_at.hasFDerivAt.comp z₀ (hT_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hfd_eq, hval_eq]
      have hfb := hfmv_bij (T z₀) (by rw [hT_z0]; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.1)
        (by rw [hT_z0]; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2)
        (by rw [hT_z0]; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v.2)
      exact hfb.comp hT_bij
    · -- Outside `Ψ_S '' P_G`: near `z₀`, `sphereLocalFramedMap4D G' x z = sphereLocalFramedMap4D G x (u, η • v)`!
      let sc : Euc4 →L[ℝ] Euc4 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) +
        (η • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))).smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) +
        (η • (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))).smulRight (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
      have hsc_bij : Function.Bijective sc := by
        have hinj : Function.Injective sc := fun a b hEq => by
          have h0 : a 0 = b 0 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 0) hEq
          have h1 : a 1 = b 1 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 1) hEq
          have h2 : η * a 2 = η * b 2 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 2) hEq
          have h3 : η * a 3 = η * b 3 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 3) hEq
          ext k; fin_cases k
          · exact h0
          · exact h1
          · exact mul_left_cancel₀ hη0.ne' h2
          · exact mul_left_cancel₀ hη0.ne' h3
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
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
      have hx_not_Kbad : x.1 ∉ K_bad := by
        rintro ⟨⟨r, p⟩, ⟨⟨hrlo, _⟩, hpPG⟩, hrp_eq⟩
        have hr_nn : 0 ≤ r := le_trans (Real.sqrt_nonneg _) hrlo
        have hr1 : r = 1 := by
          have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
          rw [← hrp_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn,
            mem_sphere_zero_iff_norm.mp (hΨS_mem p), mul_one] at h1
          exact h1
        rw [hr1, one_smul] at hrp_eq
        exact hx ⟨p, hpPG, hrp_eq⟩
      have hev_out : sphereLocalFramedMap4D G' x =ᶠ[𝓝 z₀] sphereLocalFramedMap4D G x ∘ sc := by
        have hopen1 : IsOpen {z : Euc4 | sphereLocalParam4D x (euc4ToEuc2Prod z).1 ∉ K_bad} :=
          hKbad_cpt.isClosed.isOpen_compl.preimage
            (hparam_cd.continuous.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous)
        have hopen2 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
          isOpen_lt (contDiff_snd.comp euc4ToEuc2Prod_contDiff).continuous.norm continuous_const
        have hmem1 : z₀ ∈ {z : Euc4 | sphereLocalParam4D x (euc4ToEuc2Prod z).1 ∉ K_bad} := by
          change sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 ∉ K_bad
          rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4],
            sphereLocalParam4D_sphereLocalCoord4D x]
          exact hx_not_Kbad
        have hmem2 : z₀ ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
          change ‖(euc4ToEuc2Prod z₀).2‖ < 3 / 2
          rw [show (euc4ToEuc2Prod z₀).2 = v.1 by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]]
          exact (mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num)
        filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨hmem1, hmem2⟩] with z ⟨hz1, hz2⟩
        change extNew (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
        rw [hextNew_on_Oout' ⟨hz1, trivial⟩]
        dsimp only [extOut, sphereLocalFramedMap4D]
        rw [sphereProjRad3D_on_sphere (hparam_S2 _), smoothClamp2DR_eq_self (by norm_num) hz2.le]
        have hsc_euc : euc4ToEuc2Prod (sc z) = ((euc4ToEuc2Prod z).1, η • (euc4ToEuc2Prod z).2) := by
          apply Prod.ext <;> (ext k; fin_cases k <;> simp [sc, euc4ToEuc2Prod, EuclideanSpace.single])
        rw [hsc_euc]
      let v' : ClosedD2 := ⟨η • v.1, hηv_mem v⟩
      have hsc_z0 : sc z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1) := by
        ext k; fin_cases k <;> simp [sc, z₀, v', euc2ProdToEuc4, EuclideanSpace.single]
      have hval_eq : G'.framing (x, v) = G.framing (x, v') := by
        change extNew (x.1, v.1) = _
        rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq x v']
      have hG_at : DifferentiableAt ℝ (chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G x) (sc z₀) := by
        have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D G x) :=
          G.contMDiff_extMap.comp ((hparam_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
            (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff
        have hval_sc : sphereLocalFramedMap4D G x (sc z₀) = G.framing (x, v') := by
          rw [hsc_z0]; dsimp only [sphereLocalFramedMap4D]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D x, G.extMap_eq x v']
        have hc := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G.framing (x, v')))
          (by rw [hval_sc]; exact mem_chart_source Euc4 (G.framing (x, v')))
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hsm.contMDiffAt)).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ sphereLocalFramedMap4D G' x) z₀ =
          (fderiv ℝ (chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G x) (sc z₀)).comp sc := by
        rw [hval_eq]
        have hev' : (chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G' x) =ᶠ[𝓝 z₀]
            (chartAt Euc4 (G.framing (x, v')) ∘ sphereLocalFramedMap4D G x) ∘ sc := by
          filter_upwards [hev_out] with z hz; exact congrArg (chartAt Euc4 (G.framing (x, v'))) hz
        rw [hev'.fderiv_eq]
        exact (hG_at.hasFDerivAt.comp z₀ sc.hasFDerivAt).fderiv
      rw [hfd_eq, hsc_z0]
      exact (hG_bij x v').comp hsc_bij
  refine ⟨G', hG'_bij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v; exact hextNew_on_PG p hp v.1
  · intro x v hx
    change extNew (x.1, v.1) = _
    rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq]
  · intro x hx
    change extNew (x.1, 0) = G.framing (x, ⟨0, _⟩)
    rw [hextNew_out_PG x 0 hx, smoothClamp2DR_eq_self (by norm_num) (by simp), smul_zero, G.extMap_eq]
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
    have hx_not_Kbad : x.1 ∉ K_bad := by
      rintro ⟨⟨r, p⟩, ⟨⟨hrlo, _⟩, hpPG⟩, hrp_eq⟩
      have hr_nn : 0 ≤ r := le_trans (Real.sqrt_nonneg _) hrlo
      have hr1 : r = 1 := by
        have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        rw [← hrp_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nn,
          mem_sphere_zero_iff_norm.mp (hΨS_mem p), mul_one] at h1
        exact h1
      rw [hr1, one_smul] at hrp_eq; exact hx ⟨p, hpPG, hrp_eq⟩
    have hopen : IsOpen {u : Euc 2 | sphereLocalParam4D x u ∉ K_bad} :=
      hKbad_cpt.isClosed.isOpen_compl.preimage hparam_cd.continuous
    filter_upwards [hopen.mem_nhds (by change sphereLocalParam4D x (sphereLocalCoord4D x) ∉ K_bad; rw [sphereLocalParam4D_sphereLocalCoord4D x]; exact hx_not_Kbad)] with u hu
    change extNew (sphereLocalParam4D x u, 0) = G.extMap (sphereLocalParam4D x u, 0)
    rw [hextNew_on_Oout' ⟨hu, trivial⟩]
    dsimp only [extOut]
    rw [sphereProjRad3D_on_sphere (hparam_S2 u), smoothClamp2DR_eq_self (by norm_num) (by simp), smul_zero]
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
      exact ⟨⟨hxV, hp_eq ▸ Or.inl ⟨hp0, hp1⟩⟩, trivial⟩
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

end SpherePatchReplacement

/-! ## Section 2 — Radial 2D Disc-Shrinking Diffeomorphism & Disc-Avoiding Arc Routing -/

section RadialShrinkAndDiscAvoidingArcs

lemma monotone_smoothTransition : Monotone Real.smoothTransition := by
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos ha]; exact Real.smoothTransition.nonneg b
  · by_cases hb : 1 ≤ b
    · rw [Real.smoothTransition.one_of_one_le hb]; exact Real.smoothTransition.le_one a
    · push Not at ha hb
      exact strictMonoOn_smoothTransition.monotoneOn ⟨ha.le, by linarith only [hab, hb]⟩ ⟨by linarith only [ha, hab], hb.le⟩ hab

lemma deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  monotone_smoothTransition.deriv_nonneg

/-- Explicit `C^∞` radial diffeomorphism `u ↦ α(‖u‖²) • u` on `Euc 2` shrinking `closedBall 0 1`
onto `closedBall 0 ε` (`0 < ε < 1`) while fixing `{‖u‖ ≥ R_buf}` (`1 < R_buf`) identically! -/
def radialShrink2DScaleR (R_buf ε s : ℝ) : ℝ :=
  ε + (1 - ε) * Real.smoothTransition ((s - 1) / (R_buf ^ 2 - 1))

def radialShrink2DR (R_buf ε : ℝ) (u : Euc 2) : Euc 2 :=
  radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) • u

lemma radialShrink2DR_contDiff (R_buf ε : ℝ) : ContDiff ℝ ∞ (radialShrink2DR R_buf ε) := by
  have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using contDiff_id.inner (𝕜 := ℝ) contDiff_id
  have hsc : ContDiff ℝ ∞ (fun s : ℝ => radialShrink2DScaleR R_buf ε s) :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (R_buf ^ 2 - 1))))
  exact (hsc.comp hsq).smul contDiff_id

lemma radialShrink2DR_on_unit {R_buf ε : ℝ} (hR1 : 1 < R_buf) {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    radialShrink2DR R_buf ε u = ε • u := by
  unfold radialShrink2DR radialShrink2DScaleR
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg u, hu]
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hsq]) hden.le),
    mul_zero, add_zero]

lemma radialShrink2DR_outside {R_buf ε : ℝ} (hR1 : 1 < R_buf) {u : Euc 2} (hu : R_buf ≤ ‖u‖) :
    radialShrink2DR R_buf ε u = u := by
  unfold radialShrink2DR radialShrink2DScaleR
  have hsq : R_buf ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith only [norm_nonneg u, hu, hR1]
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith only [hsq])),
    mul_one, add_sub_cancel, one_smul]

lemma radialShrink2DR_bijective {R_buf ε : ℝ} (hR1 : 1 < R_buf) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Function.Bijective (radialShrink2DR R_buf ε) := by
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  let g : ℝ → ℝ := fun r => r * radialShrink2DScaleR R_buf ε (r ^ 2)
  have hg_cont : Continuous g :=
    continuous_id.mul (continuous_const.add (continuous_const.mul
      (Real.smoothTransition.contDiff.continuous.comp
        (((continuous_pow 2).sub continuous_const).div_const (R_buf ^ 2 - 1)))))
  have hsc_pos : ∀ s : ℝ, ε ≤ radialShrink2DScaleR R_buf ε s := fun s => by
    unfold radialShrink2DScaleR
    have hnn := Real.smoothTransition.nonneg ((s - 1) / (R_buf ^ 2 - 1))
    nlinarith only [hε1, hnn]
  have hsc_mono : Monotone (radialShrink2DScaleR R_buf ε) := fun a b hab => by
    unfold radialShrink2DScaleR
    have hm := monotone_smoothTransition (div_le_div_of_nonneg_right (by linarith only [hab]) hden.le)
    nlinarith only [hε1, hm]
  have hg_strict : StrictMonoOn g (Set.Ici (0 : ℝ)) := fun a ha b hb hab => by
    dsimp only [g]
    have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith only [ha, hb, hab]
    have hm := hsc_mono ha2
    have hpos := hsc_pos (a ^ 2)
    nlinarith only [ha, hb, hab, hm, hpos, hε0]
  have hnorm : ∀ u : Euc 2, ‖radialShrink2DR R_buf ε u‖ = g ‖u‖ := fun u => by
    dsimp only [radialShrink2DR, g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε0 (hsc_pos _)), mul_comm]
  constructor
  · intro u₁ u₂ hEq
    have hn : g ‖u₁‖ = g ‖u₂‖ := by rw [← hnorm u₁, ← hnorm u₂, hEq]
    have hnr : ‖u₁‖ = ‖u₂‖ := hg_strict.injOn (norm_nonneg u₁) (norm_nonneg u₂) hn
    have hpos : radialShrink2DScaleR R_buf ε (‖u₁‖ ^ 2) ≠ 0 := (lt_of_lt_of_le hε0 (hsc_pos _)).ne'
    dsimp only [radialShrink2DR] at hEq
    rw [hnr] at hEq
    exact smul_right_injective (Euc 2) (by rwa [← hnr]) hEq
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by rw [hw]; simp [radialShrink2DR]⟩
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hg0 : g 0 = 0 := by simp [g]
      have hg_big : ‖w‖ ≤ g (‖w‖ / ε) := by
        dsimp only [g]
        have hpos := hsc_pos ((‖w‖ / ε) ^ 2)
        have h1 : (‖w‖ / ε) * ε = ‖w‖ := div_mul_cancel₀ ‖w‖ hε0.ne'
        nlinarith only [hwn, hε0, hpos, h1, div_nonneg hwn.le hε0.le]
      obtain ⟨r, ⟨hr0, _⟩, hgr⟩ := intermediate_value_Icc (div_nonneg hwn.le hε0.le) hg_cont.continuousOn
        ⟨by linarith only [hg0, hwn], hg_big⟩
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr0 with rfl | hpos
        · rw [hg0] at hgr; linarith only [hgr, hwn]
        · exact hpos
      let u : Euc 2 := (r / ‖w‖) • w
      have hu_norm : ‖u‖ = r := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hwn), div_mul_cancel₀ _ hwn.ne']
      refine ⟨u, ?_⟩
      dsimp only [radialShrink2DR, u]
      rw [hu_norm, smul_smul]
      have hmul : radialShrink2DScaleR R_buf ε (r ^ 2) * (r / ‖w‖) = 1 := by
        have h1 : radialShrink2DScaleR R_buf ε (r ^ 2) * r = ‖w‖ := by rw [mul_comm]; exact hgr
        rw [mul_div_assoc', h1, div_self hwn.ne']
      rw [hmul, one_smul]

lemma radialShrink2DR_bijective_fderiv {R_buf ε : ℝ} (hR1 : 1 < R_buf) (hε0 : 0 < ε) (hε1 : ε < 1) (u : Euc 2) :
    Function.Bijective (fderiv ℝ (radialShrink2DR R_buf ε) u) := by
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  have hsc_cd : ContDiff ℝ ∞ (radialShrink2DScaleR R_buf ε) :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (R_buf ^ 2 - 1))))
  have hsq_hd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) u).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) u)
    have hEq : (fun x : Euc 2 => ⟪x, x⟫) = fun x : Euc 2 => ‖x‖ ^ 2 := funext fun x => real_inner_self_eq_norm_sq x
    rw [hEq] at h1
    convert h1 using 1
    ext v; simp [innerSL_apply_apply, two_smul, real_inner_comm]
  have hsc_hd : HasFDerivAt (fun x : Euc 2 => radialShrink2DScaleR R_buf ε (‖x‖ ^ 2))
      (deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)) u :=
    ((hsc_cd.differentiable (by simp) (‖u‖ ^ 2)).hasDerivAt.hasFDerivAt).comp u hsq_hd
  have hfd : HasFDerivAt (radialShrink2DR R_buf ε)
      ((deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)).smulRight u +
        radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2)) u :=
    hsc_hd.smul (hasFDerivAt_id (𝕜 := ℝ) u)
  have hsc_pos : ε ≤ radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) := by
    unfold radialShrink2DScaleR; nlinarith only [hε1, Real.smoothTransition.nonneg ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
  have hsc_deriv_nn : 0 ≤ deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) := by
    have hmono : Monotone (radialShrink2DScaleR R_buf ε) := fun a b hab => by
      unfold radialShrink2DScaleR
      nlinarith only [hε1, monotone_smoothTransition (div_le_div_of_nonneg_right (by linarith only [hab]) hden.le)]
    exact hmono.deriv_nonneg
  have hinj : Function.Injective (fderiv ℝ (radialShrink2DR R_buf ε) u) := by
    rw [hfd.fderiv]
    intro v₁ v₂ hEq
    have h0 : ((deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)).smulRight u +
        radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2)) (v₁ - v₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    let v := v₁ - v₂
    have hip := congrArg (fun w : Euc 2 => ⟪w, v⟫) h0
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left,
      starRingEnd_apply, star_trivial, smul_eq_mul] at hip
    have hterm_nn : 0 ≤ deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) * (2 * ⟪u, v⟫) * ⟪u, v⟫ := by
      have : deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) * (2 * ⟪u, v⟫) * ⟪u, v⟫ =
          2 * deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) * ⟪u, v⟫ ^ 2 := by ring
      rw [this]; nlinarith only [hsc_deriv_nn, sq_nonneg ⟪u, v⟫]
    have hv_zero : ‖v‖ = 0 := by
      have hv2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith only [hip, hterm_nn, hsc_pos, hε0, sq_nonneg ‖v‖]
      nlinarith only [hv2, norm_nonneg v]
    exact sub_eq_zero.mp (norm_eq_zero.mp hv_zero)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Package `radialShrink2DR R_buf ε` as a global `C^∞` diffeomorphism `Euc 2 ≃ₜ Euc 2` with `ContDiff ∞` inverse. -/
theorem exists_radialShrink2DR_diffeo {R_buf ε : ℝ} (hR1 : 1 < R_buf) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      (∀ u, Φ u = radialShrink2DR R_buf ε u) ∧
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ u, R_buf ≤ ‖u‖ → Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, ‖u‖ ≤ 1 → ‖Φ u‖ ≤ ε) := by
  let e : Euc 2 ≃ Euc 2 := Equiv.ofBijective (radialShrink2DR R_buf ε) (radialShrink2DR_bijective hR1 hε0 hε1)
  have he_cd : ContDiff ℝ ∞ e := radialShrink2DR_contDiff R_buf ε
  have hinv_at : ∀ w : Euc 2, ContDiffAt ℝ ∞ e.symm w := fun w => by
    let u := e.symm w
    have hbij := radialShrink2DR_bijective_fderiv hR1 hε0 hε1 u
    let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ (radialShrink2DR R_buf ε) u).toLinearMap hbij).toContinuousLinearEquiv
    have hfd : HasFDerivAt (radialShrink2DR R_buf ε) (L : Euc 2 →L[ℝ] Euc 2) u := by
      have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ (radialShrink2DR R_buf ε) u := ContinuousLinearMap.ext fun _ => rfl
      rw [this]; exact (he_cd.differentiable (by simp) u).hasFDerivAt
    let ph := (he_cd.contDiffAt (x := u)).toOpenPartialHomeomorph (radialShrink2DR R_buf ε) hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (radialShrink2DR R_buf ε u) :=
      (he_cd.contDiffAt (x := u)).to_localInverse hfd (by simp)
    have huw : radialShrink2DR R_buf ε u = w := e.apply_symm_apply w
    have hsrc : w ∈ ph.target := huw ▸ (he_cd.contDiffAt (x := u)).mem_toOpenPartialHomeomorph_target hfd (by simp)
    have hev : e.symm =ᶠ[𝓝 w] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hsrc] with y hy
      have h1 : radialShrink2DR R_buf ε (ph.symm y) = y := ph.right_inv hy
      exact e.injective ((e.apply_symm_apply y).trans h1.symm)
    exact (huw ▸ hph_cd).congr_of_eventuallyEq hev
  have hinv_cd : ContDiff ℝ ∞ e.symm := contDiff_iff_contDiffAt.mpr hinv_at
  let Φ : Euc 2 ≃ₜ Euc 2 :=
    { toEquiv := e
      continuous_toFun := he_cd.continuous
      continuous_invFun := hinv_cd.continuous }
  refine ⟨Φ, fun _ => rfl, he_cd, hinv_cd, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 : Φ u = u := radialShrink2DR_outside hR1 hu
    exact ⟨h1, by rw [← h1, Φ.symm_apply_apply]⟩
  · change ‖radialShrink2DR R_buf ε u‖ ≤ ε
    rw [radialShrink2DR_on_unit hR1 hu, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    nlinarith only [hε0, hu]

def radialShrink2DScale (ε s : ℝ) : ℝ := radialShrink2DScaleR (3 / 2) ε s
def radialShrink2D (ε : ℝ) (u : Euc 2) : Euc 2 := radialShrink2DR (3 / 2) ε u

theorem exists_radialShrink2D_diffeo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      (∀ u, Φ u = radialShrink2D ε u) ∧
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ u, 3 / 2 ≤ ‖u‖ → Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, ‖u‖ ≤ 1 → ‖Φ u‖ ≤ ε) :=
  exists_radialShrink2DR_diffeo (by norm_num) hε0 hε1

/-- **Embedded Closed 2-Disc Chart in `Euc 2`** (used to track unmodified original domains on
`OpenD2` and `SphereS2`): `φ` embeds `ball 0 2` smoothly into `OpenD2` (or `Euc 2`), with the
modified region being `φ '' closedBall 0 1` and its buffer `φ '' closedBall 0 (3/2)`. -/
structure EmbeddedDisc2D where
  φ : Euc 2 → Euc 2
  φ_inv : Euc 2 → Euc 2
  openImg : Set (Euc 2)
  isOpen_img : IsOpen openImg
  cd_φ : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) 2)
  cd_inv : ContDiffOn ℝ ∞ φ_inv openImg
  maps_to : φ '' Metric.ball (0 : Euc 2) 2 = openImg
  left_inv : ∀ u ∈ Metric.ball (0 : Euc 2) 2, φ_inv (φ u) = u
  right_inv : ∀ y ∈ openImg, φ (φ_inv y) = y

def EmbeddedDisc2D.disc (D : EmbeddedDisc2D) : Set (Euc 2) :=
  D.φ '' Metric.closedBall (0 : Euc 2) 1

def EmbeddedDisc2D.bufferR (D : EmbeddedDisc2D) (R_buf : ℝ) : Set (Euc 2) :=
  D.φ '' Metric.closedBall (0 : Euc 2) R_buf

def EmbeddedDisc2D.buffer (D : EmbeddedDisc2D) : Set (Euc 2) :=
  D.bufferR (3 / 2)

def EmbeddedDisc2D.center (D : EmbeddedDisc2D) : Euc 2 :=
  D.φ 0

/-- Construct an `EmbeddedDisc2D` from a round ball `closedBall c rad` (`0 < rad`). -/
def EmbeddedDisc2D.ofRoundBall (c : Euc 2) {rad : ℝ} (hrad : 0 < rad) : EmbeddedDisc2D where
  φ := fun u => c + rad • u
  φ_inv := fun y => rad⁻¹ • (y - c)
  openImg := Metric.ball c (2 * rad)
  isOpen_img := Metric.isOpen_ball
  cd_φ := (contDiff_const.add (contDiff_id.const_smul rad)).contDiffOn
  cd_inv := ((contDiff_id.sub contDiff_const).const_smul rad⁻¹).contDiffOn
  maps_to := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrad]
      rw [mem_ball_zero_iff] at hu; nlinarith only [hrad, hu]
    · intro hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      refine ⟨rad⁻¹ • (y - c), ?_, by rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrad, inv_mul_lt_iff₀ hrad]
      linarith only [hy]
  left_inv := fun u _ => by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrad.ne', one_smul]
  right_inv := fun y _ => by rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]

/-- Construct an `EmbeddedDisc2D` from a global `C^∞` diffeomorphism `Ψ : Euc 2 ≃ₜ Euc 2`
precomposed with an affine ellipse `v ↦ c + (a * v 0, b * v 1)`. -/
def EmbeddedDisc2D.ofGlobalDiffeoEllipse (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm) (c : Euc 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    EmbeddedDisc2D where
  φ := fun u => Ψ (c + WithLp.toLp 2 ![a * u 0, b * u 1])
  φ_inv := fun y => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]
  openImg := (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]) ⁻¹' Metric.ball (0 : Euc 2) 2
  isOpen_img := by
    have hcd : ContDiff ℝ ∞ (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const a
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const b
    exact Metric.isOpen_ball.preimage hcd.continuous
  cd_φ := by
    have hlin : ContDiff ℝ ∞ (fun u : Euc 2 => c + WithLp.toLp 2 ![a * u 0, b * u 1]) := by
      refine contDiff_const.add ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_))
      fin_cases k
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (hΨ_cd.comp hlin).contDiffOn
  cd_inv := by
    have hcd : ContDiff ℝ ∞ (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const a
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const b
    exact hcd.contDiffOn
  maps_to := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Set.mem_preimage]
      have heq : WithLp.toLp 2 ![((Ψ.symm (Ψ (c + WithLp.toLp 2 ![a * u 0, b * u 1])) - c) 0) / a,
          ((Ψ.symm (Ψ (c + WithLp.toLp 2 ![a * u 0, b * u 1])) - c) 1) / b] = u := by
        rw [Ψ.symm_apply_apply, add_sub_cancel_left]
        ext k; fin_cases k
        · change (a * u 0) / a = u 0; exact mul_div_cancel_left₀ _ ha.ne'
        · change (b * u 1) / b = u 1; exact mul_div_cancel_left₀ _ hb.ne'
      rwa [heq]
    · intro hy
      refine ⟨WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b], hy, ?_⟩
      have heq : c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)] = Ψ.symm y := by
        ext k; fin_cases k
        · change c 0 + a * (((Ψ.symm y - c) 0) / a) = (Ψ.symm y) 0
          rw [mul_div_cancel₀ _ ha.ne']; simp [PiLp.sub_apply]
        · change c 1 + b * (((Ψ.symm y - c) 1) / b) = (Ψ.symm y) 1
          rw [mul_div_cancel₀ _ hb.ne']; simp [PiLp.sub_apply]
      change Ψ (c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)]) = y
      rw [heq, Ψ.apply_symm_apply]
  left_inv := fun u _ => by
    rw [Ψ.symm_apply_apply, add_sub_cancel_left]
    ext k; fin_cases k
    · change (a * u 0) / a = u 0; exact mul_div_cancel_left₀ _ ha.ne'
    · change (b * u 1) / b = u 1; exact mul_div_cancel_left₀ _ hb.ne'
  right_inv := fun y _ => by
    have heq : c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)] = Ψ.symm y := by
      ext k; fin_cases k
      · change c 0 + a * (((Ψ.symm y - c) 0) / a) = (Ψ.symm y) 0
        rw [mul_div_cancel₀ _ ha.ne']; simp [PiLp.sub_apply]
      · change c 1 + b * (((Ψ.symm y - c) 1) / b) = (Ψ.symm y) 1
        rw [mul_div_cancel₀ _ hb.ne']; simp [PiLp.sub_apply]
    change Ψ (c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)]) = y
    rw [heq, Ψ.apply_symm_apply]

/-- Shrink a single `EmbeddedDisc2D` into `D.φ '' closedBall 0 ε` via a global `C^∞` diffeomorphism
of `Euc 2` supported inside `D.bufferR R_buf` (`1 < R_buf < 2`)! -/
theorem EmbeddedDisc2D.exists_shrink_diffeo_in (D : EmbeddedDisc2D) {R_buf ε : ℝ}
    (hR1 : 1 < R_buf) (hR2 : R_buf < 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Ψ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ y, y ∉ D.bufferR R_buf → Ψ y = y ∧ Ψ.symm y = y) ∧
      (∀ y ∈ D.disc, Ψ y ∈ D.φ '' Metric.closedBall (0 : Euc 2) ε) := by
  classical
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦinv_cd, hΦ_out, hΦ_in⟩ := exists_radialShrink2DR_diffeo hR1 hε0 hε1
  have hΦ_ball2 : ∀ u ∈ Metric.ball (0 : Euc 2) 2, Φ u ∈ Metric.ball (0 : Euc 2) 2 := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    by_cases h : R_buf ≤ ‖u‖
    · rw [(hΦ_out u h).1]; exact hu
    · push Not at h
      rw [hΦ_eq]; dsimp only [radialShrink2DR]
      rw [norm_smul, Real.norm_eq_abs]
      have hsc_le : radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) ≤ 1 := by
        unfold radialShrink2DScaleR
        nlinarith only [hε1, Real.smoothTransition.le_one ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
      have hsc_pos : 0 < radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) := by
        unfold radialShrink2DScaleR
        nlinarith only [hε0, hε1, Real.smoothTransition.nonneg ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
      rw [abs_of_pos hsc_pos]; nlinarith only [h, hR2, hsc_le, norm_nonneg u]
  have hΦinv_ball2 : ∀ w ∈ Metric.ball (0 : Euc 2) 2, Φ.symm w ∈ Metric.ball (0 : Euc 2) 2 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    by_cases h : R_buf ≤ ‖w‖
    · rw [(hΦ_out w h).2]; exact hw
    · push Not at h
      by_contra hge; push Not at hge
      have h1 := (hΦ_out (Φ.symm w) (by linarith only [hge, hR2])).1
      rw [Φ.apply_symm_apply] at h1
      rw [← h1] at h; linarith only [h, hge, hR2]
  let f : Euc 2 → Euc 2 := fun y => if y ∈ D.openImg then D.φ (Φ (D.φ_inv y)) else y
  let g : Euc 2 → Euc 2 := fun y => if y ∈ D.openImg then D.φ (Φ.symm (D.φ_inv y)) else y
  have hbuf_cpt : IsCompact (D.bufferR R_buf) :=
    (isCompact_closedBall (0 : Euc 2) R_buf).image
      (D.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball hR2))
  have hbuf_sub : D.bufferR R_buf ⊆ D.openImg := by
    rw [← D.maps_to]; exact Set.image_mono (Metric.closedBall_subset_ball hR2)
  have hf_out : ∀ y, y ∉ D.bufferR R_buf → f y = y := fun y hy => by
    dsimp only [f]; split_ifs with h
    · have hu_mem : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hu_ge : R_buf ≤ ‖D.φ_inv y‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨D.φ_inv y, mem_closedBall_zero_iff.mpr hlt.le, D.right_inv y h⟩
      rw [(hΦ_out _ hu_ge).1, D.right_inv y h]
    · rfl
  have hg_out : ∀ y, y ∉ D.bufferR R_buf → g y = y := fun y hy => by
    dsimp only [g]; split_ifs with h
    · have hu_mem : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hu_ge : R_buf ≤ ‖D.φ_inv y‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨D.φ_inv y, mem_closedBall_zero_iff.mpr hlt.le, D.right_inv y h⟩
      rw [(hΦ_out _ hu_ge).2, D.right_inv y h]
    · rfl
  have hgf : ∀ y, g (f y) = y := fun y => by
    by_cases h : y ∈ D.openImg
    · have hu : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hfy_in : f y ∈ D.openImg := by
        dsimp only [f]; rw [if_pos h, ← D.maps_to]; exact ⟨Φ (D.φ_inv y), hΦ_ball2 _ hu, rfl⟩
      dsimp only [f, g]; rw [if_pos h] at hfy_in ⊢; rw [if_pos hfy_in, D.left_inv _ (hΦ_ball2 _ hu),
        Φ.symm_apply_apply, D.right_inv y h]
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      rw [hf_out y hnot, hg_out y hnot]
  have hfg : ∀ y, f (g y) = y := fun y => by
    by_cases h : y ∈ D.openImg
    · have hu : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hgy_in : g y ∈ D.openImg := by
        dsimp only [g]; rw [if_pos h, ← D.maps_to]; exact ⟨Φ.symm (D.φ_inv y), hΦinv_ball2 _ hu, rfl⟩
      dsimp only [f, g]; rw [if_pos h] at hgy_in ⊢; rw [if_pos hgy_in, D.left_inv _ (hΦinv_ball2 _ hu),
        Φ.apply_symm_apply, D.right_inv y h]
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      rw [hg_out y hnot, hf_out y hnot]
  have hf_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases h : y ∈ D.openImg
    · have hcd : ContDiffOn ℝ ∞ (fun z => D.φ (Φ (D.φ_inv z))) D.openImg :=
        D.cd_φ.comp (hΦ_cd.comp_contDiffOn D.cd_inv) fun z hz => by
          rw [← D.maps_to] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hΦ_ball2 u hu
      exact (hcd.contDiffAt (D.isOpen_img.mem_nhds h)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (D.isOpen_img.mem_nhds h) fun z hz => by dsimp only [f]; exact if_pos hz)
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hbuf_cpt.isClosed.isOpen_compl.mem_nhds hnot) fun z hz => hf_out z hz)
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases h : y ∈ D.openImg
    · have hcd : ContDiffOn ℝ ∞ (fun z => D.φ (Φ.symm (D.φ_inv z))) D.openImg :=
        D.cd_φ.comp (hΦinv_cd.comp_contDiffOn D.cd_inv) fun z hz => by
          rw [← D.maps_to] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hΦinv_ball2 u hu
      exact (hcd.contDiffAt (D.isOpen_img.mem_nhds h)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (D.isOpen_img.mem_nhds h) fun z hz => by dsimp only [g]; exact if_pos hz)
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hbuf_cpt.isClosed.isOpen_compl.mem_nhds hnot) fun z hz => hg_out z hz)
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hf_cd.continuous, hg_cd.continuous⟩, hf_cd, hg_cd,
    fun y hy => ⟨hf_out y hy, hg_out y hy⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
  have hmem : D.φ u ∈ D.openImg := by rw [← D.maps_to]; exact ⟨u, hu2, rfl⟩
  change f (D.φ u) ∈ _
  dsimp only [f]; rw [if_pos hmem, D.left_inv u hu2]
  exact ⟨Φ u, mem_closedBall_zero_iff.mpr (hΦ_in u (mem_closedBall_zero_iff.mp hu)), rfl⟩

/-- Shrink a single `EmbeddedDisc2D` into `D.φ '' closedBall 0 ε` with support in `D.buffer`. -/
theorem EmbeddedDisc2D.exists_shrink_diffeo (D : EmbeddedDisc2D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Ψ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ y, y ∉ D.buffer → Ψ y = y ∧ Ψ.symm y = y) ∧
      (∀ y ∈ D.disc, Ψ y ∈ D.φ '' Metric.closedBall (0 : Euc 2) ε) :=
  D.exists_shrink_diffeo_in (by norm_num) (by norm_num) hε0 hε1

/-- **Guiding Arc in `OpenD2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs `D_0, ..., D_{N-1}` (NO Pre-Disjoint Buffer Hypothesis Needed!)**:
Automatically finds a tight buffer radius `R_buf ∈ (1, 2)` around each compact `(D r).disc`! -/
theorem exists_arc_avoiding_disjoint_closedDiscs_openD2 {N : ℕ}
    (a b : Euc 2) (hab : a ≠ b) (ha : a ∈ OpenD2) (hb : b ∈ OpenD2)
    {Z : Set (Euc 2)} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (D : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r, (D r).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).disc (D r₂).disc)
    (hD_ab : ∀ r, a ∉ (D r).disc ∧ b ∉ (D r).disc)
    (hD_Z : ∀ r, Disjoint (D r).disc Z) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]) = a ∧
      Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]) = b ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        Ψ u ∈ OpenD2 ∧ Ψ u ∉ Z ∧ ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  classical
  have hD_cpt : ∀ r : Fin N, IsCompact (D r).disc := fun r =>
    (isCompact_closedBall (0 : Euc 2) 1).image
      ((D r).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  -- Find a single tight buffer radius `R_buf ∈ (1, 2)` whose buffers `(D r).bufferR R_buf` are
  -- pairwise disjoint, inside `OpenD2`, and avoid `a, b, Z`!
  have hRbuf_ex : ∃ R_buf : ℝ, 1 < R_buf ∧ R_buf < 2 ∧
      (∀ r, (D r).bufferR R_buf ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint ((D r₁).bufferR R_buf) ((D r₂).bufferR R_buf)) ∧
      (∀ r, a ∉ (D r).bufferR R_buf ∧ b ∉ (D r).bufferR R_buf) ∧
      (∀ r, Disjoint ((D r).bufferR R_buf) Z) := by
    let U_safe : Set (Euc 2) := OpenD2 \ (Z ∪ {a, b})
    have hUsafe_open : IsOpen U_safe :=
      Metric.isOpen_ball.sdiff ((hZ.union ((Set.finite_singleton a).union (Set.finite_singleton b))).isClosed)
    have hD_in_safe : ∀ r : Fin N, (D r).disc ⊆ U_safe := fun r y hy =>
      ⟨hD_sub r hy, fun hbad => hbad.elim (fun hZ' => Set.disjoint_left.mp (hD_Z r) hy hZ')
        (fun hab' => hab'.elim (fun ha' => (hD_ab r).1 (ha' ▸ hy)) (fun hb' => (hD_ab r).2 (hb' ▸ hy)))⟩
    -- Pairwise separation + open margin via `exists_thickening_subset_open`
    have hW_ex : ∀ r : Fin N, ∃ d : ℝ, 0 < d ∧
        Metric.thickening d (D r).disc ⊆ U_safe ∧
        ∀ r' : Fin N, r' ≠ r → Disjoint (Metric.thickening d (D r).disc) (D r').disc := fun r => by
      let O_r : Set (Euc 2) := U_safe ∩ (⋃ r' : {r' : Fin N // r' ≠ r}, (D r'.1).disc)ᶜ
      have hOr_open : IsOpen O_r :=
        hUsafe_open.inter (isClosed_iUnion_of_finite fun r' : {r' : Fin N // r' ≠ r} => (hD_cpt r'.1).isClosed).isOpen_compl
      have hsub : (D r).disc ⊆ O_r := fun y hy => ⟨hD_in_safe r hy, fun hmem => by
        rcases Set.mem_iUnion.mp hmem with ⟨⟨r', hne⟩, hr'⟩
        exact Set.disjoint_left.mp (hD_pw hne) hr' hy⟩
      obtain ⟨d, hd0, hdsub⟩ := (hD_cpt r).exists_thickening_subset_open hOr_open hsub
      refine ⟨d, hd0, hdsub.trans Set.inter_subset_left, fun r' hne => ?_⟩
      rw [Set.disjoint_left]; intro y hy1 hy2
      exact (hdsub hy1).2 (Set.mem_iUnion.mpr ⟨⟨r', hne⟩, hy2⟩)
    choose d_r hdr0 hdr_safe hdr_disj using hW_ex
    by_cases hN0 : N = 0
    · subst hN0
      exact ⟨3 / 2, by norm_num, by norm_num, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
        fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    · have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
      let d_min : ℝ := (Finset.univ.image d_r).min' (hfin_ne.image _)
      have hdmin_pos : 0 < d_min := by
        rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hdr0 r
      have hW_pw : Pairwise fun r₁ r₂ : Fin N =>
          Disjoint (Metric.thickening (d_min / 3) (D r₁).disc) (Metric.thickening (d_min / 3) (D r₂).disc) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]; intro z hz1 hz2
        rcases Metric.mem_thickening_iff.mp hz1 with ⟨x, hx, hzx⟩
        rcases Metric.mem_thickening_iff.mp hz2 with ⟨y, hy, hzy⟩
        have hle1 : d_min ≤ d_r r₁ := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, rfl⟩)
        have hxy : dist y x < d_r r₁ := (dist_triangle_right y x z).trans_lt (by linarith only [hzx, hzy, hle1, hdmin_pos])
        exact Set.disjoint_left.mp (hdr_disj r₁ r₂ hne.symm)
          (Metric.mem_thickening_iff.mpr ⟨x, hx, hxy⟩) hy
      have hη_ex : ∀ r : Fin N, ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
          ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + η), (D r).φ u ∈ Metric.thickening (d_min / 3) (D r).disc := fun r => by
        have hopen : IsOpen ((D r).φ ⁻¹' Metric.thickening (d_min / 3) (D r).disc ∩ Metric.ball (0 : Euc 2) 2) := by
          have hc := (D r).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_thickening
          rwa [Set.inter_comm] at hc
        have hsub : Metric.closedBall (0 : Euc 2) 1 ⊆
            (D r).φ ⁻¹' Metric.thickening (d_min / 3) (D r).disc ∩ Metric.ball (0 : Euc 2) 2 := fun u hu =>
          ⟨Metric.self_subset_thickening (by positivity) _ ⟨u, hu, rfl⟩, Metric.closedBall_subset_ball (by norm_num) hu⟩
        obtain ⟨ρ, hρ0, hρsub⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_thickening_subset_open hopen hsub
        refine ⟨min (ρ / 2) (1 / 4), lt_min (by positivity) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num), fun u hu => ?_⟩
        rw [mem_closedBall_zero_iff] at hu
        have hu_th : u ∈ Metric.thickening ρ (Metric.closedBall (0 : Euc 2) 1) := by
          by_cases hle1 : ‖u‖ ≤ 1
          · exact Metric.self_subset_thickening hρ0 _ (mem_closedBall_zero_iff.mpr hle1)
          · push Not at hle1
            let u₀ : Euc 2 := (‖u‖⁻¹) • u
            have hu₀_mem : u₀ ∈ Metric.closedBall (0 : Euc 2) 1 := by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hle1]),
                inv_mul_cancel₀ (by linarith only [hle1])]
            refine Metric.mem_thickening_iff.mpr ⟨u₀, hu₀_mem, ?_⟩
            rw [dist_eq_norm]
            have hdiff : u - u₀ = (1 - ‖u‖⁻¹) • u := by dsimp [u₀]; rw [sub_smul, one_smul]
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hle1.le)),
              sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hle1])]
            have hmin : min (ρ / 2) (1 / 4) ≤ ρ / 2 := min_le_left _ _
            linarith only [hu, hmin, hρ0]
        exact (hρsub hu_th).1
      choose η_r hηr0 hηr1 hηr_maps using hη_ex
      let η_min : ℝ := (Finset.univ.image η_r).min' (hfin_ne.image _)
      have hηmin_pos : 0 < η_min := by
        rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hηr0 r
      have hηmin_lt : η_min < 1 / 2 := by
        have hmem := Finset.min'_mem (Finset.univ.image η_r) (hfin_ne.image _)
        rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
        rw [← hr]; exact hηr1 r
      have hbuf_in_W : ∀ r : Fin N, (D r).bufferR (1 + η_min) ⊆ Metric.thickening (d_min / 3) (D r).disc := by
        rintro r _ ⟨u, hu, rfl⟩
        have hle : η_min ≤ η_r r := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        exact hηr_maps r u (Metric.closedBall_subset_closedBall (by linarith only [hle]) hu)
      have hW_in_safe : ∀ r : Fin N, Metric.thickening (d_min / 3) (D r).disc ⊆ U_safe := fun r => by
        have hle : d_min ≤ d_r r := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        exact (Metric.thickening_mono (by linarith only [hle, hdmin_pos]) _).trans (hdr_safe r)
      refine ⟨1 + η_min, by linarith only [hηmin_pos], by linarith only [hηmin_lt],
        fun r => (hbuf_in_W r).trans ((hW_in_safe r).trans Set.diff_subset),
        fun r₁ r₂ hne => (hW_pw hne).mono (hbuf_in_W r₁) (hbuf_in_W r₂),
        fun r => ⟨fun ha' => (hW_in_safe r (hbuf_in_W r ha')).2 (Or.inr (Or.inl rfl)),
                  fun hb' => (hW_in_safe r (hbuf_in_W r hb')).2 (Or.inr (Or.inr rfl))⟩,
        fun r => Set.disjoint_left.mpr fun y hy hZ' => (hW_in_safe r (hbuf_in_W r hy)).2 (Or.inl hZ')⟩
  obtain ⟨R_buf, hR1, hR2, hD_buf_sub, hD_buf_pw, hD_buf_ab, hD_buf_Z⟩ := hRbuf_ex
  let Z_all : Set (Euc 2) := Z ∪ Set.range (fun r : Fin N => (D r).center)
  have hZall_fin : Z_all.Finite := hZ.union (Set.finite_range _)
  have hcenter_in_buf : ∀ r : Fin N, (D r).center ∈ (D r).bufferR R_buf := fun r =>
    ⟨0, Metric.mem_closedBall_self (by linarith only [hR1]), rfl⟩
  have ha_Zall : a ∉ Z_all := fun h => h.elim haZ fun ⟨r, hr⟩ => (hD_buf_ab r).1 (hr ▸ hcenter_in_buf r)
  have hb_Zall : b ∉ Z_all := fun h => h.elim hbZ fun ⟨r, hr⟩ => (hD_buf_ab r).2 (hr ▸ hcenter_in_buf r)
  obtain ⟨Ψ₀, y_arc_f, δ, hδ0, hΨ₀_cd, hΨ₀inv_cd, hΨ₀_out, hΨ₀_a, hΨ₀_b, hΨ₀_strip, _⟩ :=
    exists_pairwiseDisjoint_arcs_in_openD2 (m := 1) (fun _ => a) (fun _ => b) hZall_fin
      (fun _ => ha) (fun _ => hb) (fun _ => ha_Zall) (fun _ => hb_Zall)
      (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
      (fun _ _ => hab)
  let y_arc : ℝ := y_arc_f 0
  let R_box : Set (Euc 2) := {u : Euc 2 | |u 0| ≤ 1 / 4 + δ ∧ |u 1 - y_arc| ≤ δ}
  have hR_cpt : IsCompact R_box := by
    have hcl : IsClosed R_box :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
    have hbd : R_box ⊆ Metric.closedBall (0 : Euc 2) (1 / 4 + δ + |y_arc| + δ) := by
      intro u ⟨h0, h1⟩; rw [mem_closedBall_zero_iff]
      have hu1 : |u 1| ≤ |y_arc| + δ :=
        (by simpa only [add_sub_cancel] using abs_add_le y_arc (u 1 - y_arc) : |u 1| ≤ |y_arc| + |u 1 - y_arc|).trans
          (by linarith only [h1])
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0s : u 0 ^ 2 ≤ (1 / 4 + δ) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (u 0), hδ0]) h0
      have h1s : u 1 ^ 2 ≤ (|y_arc| + δ) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (u 1), abs_nonneg y_arc, hδ0]) hu1
      nlinarith only [norm_nonneg u, hsq, h0s, h1s, hδ0, abs_nonneg y_arc]
    exact (isCompact_closedBall (0 : Euc 2) _).of_isClosed_subset hcl hbd
  let K_arc : Set (Euc 2) := Ψ₀ '' R_box
  have hKarc_cpt : IsCompact K_arc := hR_cpt.image hΨ₀_cd.continuous
  have hε_ex : ∀ r : Fin N, ∃ ε_r : ℝ, 0 < ε_r ∧ ε_r < 1 ∧
      Disjoint ((D r).φ '' Metric.closedBall (0 : Euc 2) ε_r) K_arc := by
    intro r
    have hnot : (D r).center ∉ K_arc := by
      rintro ⟨u, ⟨hu0, hu1⟩, hEq⟩
      exact (hΨ₀_strip 0 u hu0 hu1).2 (Or.inr ⟨r, hEq.symm⟩)
    have hopen : IsOpen ((D r).φ ⁻¹' K_arcᶜ ∩ Metric.ball (0 : Euc 2) 2) := by
      have hc := (D r).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hKarc_cpt.isClosed.isOpen_compl
      rwa [Set.inter_comm] at hc
    obtain ⟨ρ, hρ0, hρsub⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hnot, Metric.mem_ball_self (by norm_num)⟩
    refine ⟨min (ρ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hK
    have hv_ball : v ∈ Metric.ball (0 : Euc 2) ρ := by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hv
      exact hv.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hρ0]))
    exact (hρsub hv_ball).1 hK
  choose ε_r hεr0 hεr1 hεr_disj using hε_ex
  have hshr_ex : ∀ r : Fin N, ∃ Ψ_r : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Ψ_r ∧ ContDiff ℝ ∞ Ψ_r.symm ∧
      (∀ y, y ∉ (D r).bufferR R_buf → Ψ_r y = y ∧ Ψ_r.symm y = y) ∧
      (∀ y ∈ (D r).disc, Ψ_r y ∈ (D r).φ '' Metric.closedBall (0 : Euc 2) (ε_r r)) :=
    fun r => (D r).exists_shrink_diffeo_in hR1 hR2 (hεr0 r) (hεr1 r)
  choose Ψ_r hΨr_cd hΨrinv_cd hΨr_out hΨr_in using hshr_ex
  let compN : ∀ n : ℕ, n ≤ N → {Φ : Euc 2 ≃ₜ Euc 2 //
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ y, (∀ r : Fin N, r.1 < n → y ∉ (D r).bufferR R_buf) → Φ y = y ∧ Φ.symm y = y) ∧
      (∀ r : Fin N, r.1 < n → ∀ y ∈ (D r).bufferR R_buf, Φ y = Ψ_r r y ∧ Φ.symm y = (Ψ_r r).symm y)} := by
    intro n
    induction n with
    | zero =>
      intro _; exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ => ⟨rfl, rfl⟩, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkN
      obtain ⟨Φk, hΦk_cd, hΦkinv_cd, hΦk_out, hΦk_in⟩ := ih (Nat.le_of_succ_le hkN)
      let r₀ : Fin N := ⟨k, hkN⟩
      let Φ' : Euc 2 ≃ₜ Euc 2 := Φk.trans (Ψ_r r₀)
      refine ⟨Φ', (hΨr_cd r₀).comp hΦk_cd, hΦkinv_cd.comp (hΨrinv_cd r₀), ?_, ?_⟩
      · intro y hy
        have hyk := hΦk_out y fun r hr => hy r (Nat.lt_succ_of_lt hr)
        have hyr₀ := hΨr_out r₀ y (hy r₀ (Nat.lt_succ_self k))
        exact ⟨by dsimp [Φ']; rw [hyk.1, hyr₀.1], by dsimp [Φ']; rw [hyr₀.2, hyk.2]⟩
      · intro r hr y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · have hne : r ≠ r₀ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          have hy_not_r₀ : y ∉ (D r₀).bufferR R_buf := Set.disjoint_left.mp (hD_buf_pw hne) hy
          have hΨry_in_buf : Ψ_r r y ∈ (D r).bufferR R_buf := by
            by_contra hnot
            have hfix := (hΨr_out r (Ψ_r r y) hnot).2
            rw [(Ψ_r r).symm_apply_apply] at hfix
            exact hnot (hfix.symm ▸ hy)
          have hΨry_not_r₀ : Ψ_r r y ∉ (D r₀).bufferR R_buf := Set.disjoint_left.mp (hD_buf_pw hne) hΨry_in_buf
          have hfk := hΦk_in r hlt y hy
          exact ⟨by dsimp [Φ']; rw [hfk.1, (hΨr_out r₀ _ hΨry_not_r₀).1],
                 by dsimp [Φ']; rw [(hΨr_out r₀ y hy_not_r₀).2, hfk.2]⟩
        · have hr_eq : r = r₀ := Fin.ext heq; subst hr_eq
          have hy_not_prev : ∀ r' : Fin N, r'.1 < k → y ∉ (D r').bufferR R_buf := fun r' hr' =>
            Set.disjoint_left.mp (hD_buf_pw (fun h => by subst h; exact Nat.lt_irrefl _ hr')) hy
          have hΨinv_in_buf : (Ψ_r r).symm y ∈ (D r).bufferR R_buf := by
            by_contra hnot
            have hfix := (hΨr_out r ((Ψ_r r).symm y) hnot).1
            rw [(Ψ_r r).apply_symm_apply] at hfix
            exact hnot (hfix.symm ▸ hy)
          have hΨinv_not_prev : ∀ r' : Fin N, r'.1 < k → (Ψ_r r).symm y ∉ (D r').bufferR R_buf := fun r' hr' =>
            Set.disjoint_left.mp (hD_buf_pw (fun h => by subst h; exact Nat.lt_irrefl _ hr')) hΨinv_in_buf
          exact ⟨by dsimp [Φ']; rw [(hΦk_out y hy_not_prev).1],
                 by dsimp [Φ']; exact (hΦk_out _ hΨinv_not_prev).2⟩
  obtain ⟨Φ_tot, hΦtot_cd, hΦtotinv_cd, hΦtot_out, hΦtot_in⟩ := compN N le_rfl
  let Ψ : Euc 2 ≃ₜ Euc 2 := Ψ₀.trans Φ_tot.symm
  refine ⟨Ψ, y_arc, δ, hδ0, hΦtotinv_cd.comp hΨ₀_cd, hΨ₀inv_cd.comp hΦtot_cd, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hnot : ∀ r : Fin N, r.1 < N → u ∉ (D r).bufferR R_buf := fun r _ hmem => by
      have := mem_ball_zero_iff.mp (hD_buf_sub r hmem); linarith only [this, hu]
    have h1 := hΨ₀_out u hu
    have h2 := hΦtot_out u hnot
    exact ⟨by dsimp [Ψ]; rw [h1.1, h2.2], by dsimp [Ψ]; rw [h2.1, h1.2]⟩
  · dsimp [Ψ]; rw [hΨ₀_a 0, (hΦtot_out a fun r _ => (hD_buf_ab r).1).2]
  · dsimp [Ψ]; rw [hΨ₀_b 0, (hΦtot_out b fun r _ => (hD_buf_ab r).2).2]
  · intro u hu0 hu1
    have h0 := hΨ₀_strip 0 u hu0 hu1
    refine ⟨?_, ?_, ?_⟩
    · by_cases hbuf : ∃ r : Fin N, Ψ₀ u ∈ (D r).bufferR R_buf
      · rcases hbuf with ⟨r, hr⟩
        have hin : Φ_tot.symm (Ψ₀ u) ∈ (D r).bufferR R_buf := by
          rw [(hΦtot_in r r.2 (Ψ₀ u) hr).2]
          by_contra hnot
          have h1 := (hΨr_out r ((Ψ_r r).symm (Ψ₀ u)) hnot).1
          rw [(Ψ_r r).apply_symm_apply] at h1; exact hnot (h1.symm ▸ hr)
        exact hD_buf_sub r hin
      · push Not at hbuf
        dsimp [Ψ]; rw [(hΦtot_out (Ψ₀ u) fun r _ => hbuf r).2]; exact h0.1
    · intro hZmem
      have hnot : ∀ r : Fin N, r.1 < N → Ψ u ∉ (D r).bufferR R_buf := fun r _ hmem =>
        Set.disjoint_left.mp (hD_buf_Z r) hmem hZmem
      have hEq : Ψ₀ u = Ψ u := by
        have h1 := (hΦtot_out (Ψ u) hnot).1
        dsimp [Ψ] at h1; rw [Φ_tot.apply_symm_apply] at h1; exact h1
      exact h0.2 (Or.inl (hEq ▸ hZmem))
    · intro r hmem
      have hbuf : Ψ u ∈ (D r).bufferR R_buf := by
        rcases hmem with ⟨v, hv, rfl⟩
        exact ⟨v, Metric.closedBall_subset_closedBall hR1.le hv, rfl⟩
      have hval := (hΦtot_in r r.2 (Ψ u) hbuf).1
      dsimp [Ψ] at hval; rw [Φ_tot.apply_symm_apply] at hval
      have hshr := hΨr_in r (Ψ u) hmem
      rw [← hval] at hshr
      exact Set.disjoint_left.mp (hεr_disj r) hshr ⟨u, ⟨hu0, hu1⟩, rfl⟩

/-- **Guiding Arc in `OpenD2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs `D_0, ..., D_{N-1}`** (with buffers inside `OpenD2` avoiding `a, b`). -/
theorem exists_arc_avoiding_disjoint_2discs_openD2 {N : ℕ}
    (a b : Euc 2) (hab : a ≠ b) (ha : a ∈ OpenD2) (hb : b ∈ OpenD2)
    {Z : Set (Euc 2)} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (D : Fin N → EmbeddedDisc2D)
    (hD_buf_sub : ∀ r, (D r).buffer ⊆ OpenD2)
    (hD_buf_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).buffer (D r₂).buffer)
    (hD_buf_ab : ∀ r, a ∉ (D r).buffer ∧ b ∉ (D r).buffer)
    (hD_buf_Z : ∀ r, Disjoint (D r).buffer Z) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]) = a ∧
      Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]) = b ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        Ψ u ∈ OpenD2 ∧ Ψ u ∉ Z ∧ ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  have hsub : ∀ r, (D r).disc ⊆ (D r).buffer := fun r =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num))
  exact exists_arc_avoiding_disjoint_closedDiscs_openD2 a b hab ha hb hZ haZ hbZ D
    (fun r => (hsub r).trans (hD_buf_sub r))
    (fun r₁ r₂ hne => (hD_buf_pw hne).mono (hsub r₁) (hsub r₂))
    (fun r => ⟨fun h => (hD_buf_ab r).1 (hsub r h), fun h => (hD_buf_ab r).2 (hsub r h)⟩)
    (fun r => (hD_buf_Z r).mono_left (hsub r))

/-- **Guiding Arc on `SphereS2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs inside a Stereographic Chart (NO Pre-Disjoint Buffer Needed!)** -/
theorem exists_arc_avoiding_disjoint_closedDiscs_sphereS2 {N : ℕ}
    (a b : SphereS2) (hab : a ≠ b)
    {Z : Set SphereS2} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (p_north : SphereS2) (R : ℝ) (hR : 0 < R)
    (ha_ne : a.1 ≠ -p_north.1) (hb_ne : b.1 ≠ -p_north.1)
    (ha_lt : ‖sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩‖ < R)
    (hb_lt : ‖sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩‖ < R)
    (D : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r, (D r).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).disc (D r₂).disc)
    (hD_ab : ∀ r,
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩ ∉ (D r).disc ∧
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩ ∉ (D r).disc)
    (hD_Z : ∀ r, ∀ z ∈ Z, z.1 ≠ -p_north.1 →
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north z.1, sphereReflectTo_mem_sphere p_north z.2⟩ ∉ (D r).disc) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]))) = a.1 ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]))) = b.1 ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        (⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
          sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉ Z ∧
        ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  classical
  let toU : SphereS2 → Euc 2 := fun y =>
    R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north y.1, sphereReflectTo_mem_sphere p_north y.2⟩
  have htoU_inv : ∀ y : SphereS2, y.1 ≠ -p_north.1 →
      sphereReflectTo p_north (sphereS2HemispherePlus (R • toU y)) = y.1 := fun y hy => by
    dsimp only [toU]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    have hgt := sphereReflectTo_coord2_gt_neg_one hy
    rw [sphereS2HemispherePlus_uPlus hgt, sphereReflectTo_involutive]
  let a2 : Euc 2 := toU a
  let b2 : Euc 2 := toU b
  have hab2 : a2 ≠ b2 := fun h => hab (Subtype.ext ((htoU_inv a ha_ne).symm.trans (by rw [h]; exact htoU_inv b hb_ne)))
  have ha2_open : a2 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp only [a2, toU]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]; exact ha_lt
  have hb2_open : b2 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp only [b2, toU]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]; exact hb_lt
  let Z2 : Set (Euc 2) := toU '' {z ∈ Z | z.1 ≠ -p_north.1}
  have hZ2_fin : Z2.Finite := (hZ.subset fun _ h => h.1).image toU
  have ha2_Z2 : a2 ∉ Z2 := by
    rintro ⟨z, ⟨hzZ, hzne⟩, hEq⟩
    exact haZ ((Subtype.ext ((htoU_inv z hzne).symm.trans (by rw [hEq]; exact htoU_inv a ha_ne))) ▸ hzZ)
  have hb2_Z2 : b2 ∉ Z2 := by
    rintro ⟨z, ⟨hzZ, hzne⟩, hEq⟩
    exact hbZ ((Subtype.ext ((htoU_inv z hzne).symm.trans (by rw [hEq]; exact htoU_inv b hb_ne))) ▸ hzZ)
  have hD_Z2 : ∀ r : Fin N, Disjoint (D r).disc Z2 := fun r => by
    rw [Set.disjoint_right]; rintro _ ⟨z, ⟨hzZ, hzne⟩, rfl⟩; exact hD_Z r z hzZ hzne
  obtain ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, hΨinv_cd, hΨ_out, hΨ_a, hΨ_b, hΨ_strip⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 a2 b2 hab2 ha2_open hb2_open hZ2_fin ha2_Z2 hb2_Z2
      D hD_sub hD_pw hD_ab hD_Z2
  refine ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, hΨinv_cd, hΨ_out,
    by rw [hΨ_a]; exact htoU_inv a ha_ne,
    by rw [hΨ_b]; exact htoU_inv b hb_ne, fun u hu0 hu1 => ?_⟩
  have hs := hΨ_strip u hu0 hu1
  refine ⟨?_, hs.2.2⟩
  intro hZmem
  let y : SphereS2 := ⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
    sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩
  have hy_ne : y.1 ≠ -p_north.1 := fun h => by
    have h1 := congrArg (sphereReflectTo p_north) h
    dsimp only [y] at h1
    rw [sphereReflectTo_involutive, sphereReflectTo_neg_self] at h1
    have hc := congrArg (fun v : Euc 3 => v 2) h1
    have hgt := hemispherePlus_coord2_gt_neg_one (R • Ψ u)
    have hneg : (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3) 2 = -1 := rfl
    linarith only [hc, hgt, hneg]
  have htoU_y : toU y = Ψ u := by
    dsimp only [toU, y]
    have h1 : (⟨sphereReflectTo p_north (sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u))),
        sphereReflectTo_mem_sphere p_north (sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _))⟩ : SphereS2) =
        ⟨sphereS2HemispherePlus (R • Ψ u), sphereS2HemispherePlus_mem_sphere _⟩ :=
      Subtype.ext (sphereReflectTo_involutive _ _)
    rw [h1, sphereUPlus_sphereS2HemispherePlus, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  exact hs.2.1 ⟨y, ⟨hZmem, hy_ne⟩, htoU_y⟩

/-- **Guiding Arc on `SphereS2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs inside a Stereographic Chart**! -/
theorem exists_arc_avoiding_disjoint_2discs_sphereS2 {N : ℕ}
    (a b : SphereS2) (hab : a ≠ b)
    {Z : Set SphereS2} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (p_north : SphereS2) (R : ℝ) (hR : 0 < R)
    (ha_ne : a.1 ≠ -p_north.1) (hb_ne : b.1 ≠ -p_north.1)
    (ha_lt : ‖sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩‖ < R)
    (hb_lt : ‖sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩‖ < R)
    (D : Fin N → EmbeddedDisc2D)
    (hD_buf_sub : ∀ r, (D r).buffer ⊆ OpenD2)
    (hD_buf_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).buffer (D r₂).buffer)
    (hD_buf_ab : ∀ r,
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩ ∉ (D r).buffer ∧
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩ ∉ (D r).buffer)
    (hD_buf_Z : ∀ r, ∀ z ∈ Z, z.1 ≠ -p_north.1 →
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north z.1, sphereReflectTo_mem_sphere p_north z.2⟩ ∉ (D r).buffer) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]))) = a.1 ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]))) = b.1 ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        (⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
          sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉ Z ∧
        ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  have hsub : ∀ r, (D r).disc ⊆ (D r).buffer := fun r =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num))
  exact exists_arc_avoiding_disjoint_closedDiscs_sphereS2 a b hab hZ haZ hbZ p_north R hR
    ha_ne hb_ne ha_lt hb_lt D
    (fun r => (hsub r).trans (hD_buf_sub r))
    (fun r₁ r₂ hne => (hD_buf_pw hne).mono (hsub r₁) (hsub r₂))
    (fun r => ⟨fun h => (hD_buf_ab r).1 (hsub r h), fun h => (hD_buf_ab r).2 (hsub r h)⟩)
    (fun r z hz hzne h => hD_buf_Z r z hz hzne (hsub r h))

end RadialShrinkAndDiscAvoidingArcs

/-! ## Section 3 — Simultaneous Pasting of `CInfFramedDisc` Modifications on Disjoint Open Sets -/

section DisjointOpenDiscPasting

/-- **Simultaneous Pasting of Finitely Many Disjoint-Open-Set `CInfFramedDisc` Modifications**:
Given `D₀ : CInfFramedDisc b` and finitely many modifications `D_k : CInfFramedDisc b` (`k : Fin m`)
supported on compact subsets `K_dom k ⊆ OpenD2` whose images lie in pairwise disjoint open sets
`V k ⊆ M` (with `D_k.extMap = D₀.extMap` outside `K_dom k × Set.univ`), pastes all `D_k` into a
single `CInfFramedDisc b` preserving `bijective fderiv`, exact `core`, and `range ⊆ range D₀ ∪ ⋃ K_supp k`! -/
theorem paste_disc_modifications_disjoint_open_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D₀ : CInfFramedDisc b)
    (hD₀_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) (handleToEuc4 p)))
    {m : ℕ}
    (D_mod : Fin m → CInfFramedDisc b)
    (hDmod_bij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D_mod k).extMap (handleToEuc4 p)) ∘ (D_mod k).extMap) (handleToEuc4 p)))
    (K_dom : Fin m → Set (Euc 2))
    (hKdom_cpt : ∀ k, IsCompact (K_dom k))
    (hKdom_open : ∀ k, K_dom k ⊆ OpenD2)
    (hKdom_pw : Pairwise fun k₁ k₂ => Disjoint (K_dom k₁) (K_dom k₂))
    (hDmod_eq_out : ∀ k (z : Euc4), (euc4ToEuc2Prod z).1 ∉ K_dom k →
      (D_mod k).extMap z = D₀.extMap z)
    (K_supp : Fin m → Set M)
    (hDmod_rng : ∀ k (p : StandardHandle), (p.1 : Euc 2) ∈ K_dom k →
      (D_mod k).framing p ∈ Set.range D₀.framing ∪ K_supp k) :
    ∃ D' : CInfFramedDisc b,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ k (p : StandardHandle), (p.1 : Euc 2) ∈ K_dom k → D'.framing p = (D_mod k).framing p) ∧
      (∀ p : StandardHandle, (∀ k, (p.1 : Euc 2) ∉ K_dom k) → D'.framing p = D₀.framing p) ∧
      (∀ k (u : ClosedD2), u.1 ∈ K_dom k → D'.core u = (D_mod k).core u) ∧
      (∀ u : ClosedD2, (∀ k, u.1 ∉ K_dom k) → D'.core u = D₀.core u) ∧
      Set.range D'.framing ⊆ Set.range D₀.framing ∪ ⋃ k : Fin m, K_supp k ∧
      (∀ k (u : Euc 2), u ∈ K_dom k → discCoreMap4D D' =ᶠ[𝓝 u] discCoreMap4D (D_mod k)) ∧
      (∀ u : Euc 2, (∀ k, u ∉ K_dom k) → discCoreMap4D D' =ᶠ[𝓝 u] discCoreMap4D D₀) := by
  classical
  -- For each `k : Fin m`, build an open neighborhood `U_k ⊃ K_dom k` disjoint from all `K_dom l` (`l ≠ k`)!
  let U_k : Fin m → Set (Euc 2) := fun k => (⋃ l : {l : Fin m // l ≠ k}, K_dom l.1)ᶜ
  have hUk_open : ∀ k, IsOpen (U_k k) := fun k =>
    (isClosed_iUnion_of_finite fun l : {l : Fin m // l ≠ k} => (hKdom_cpt l.1).isClosed).isOpen_compl
  have hKdom_sub_Uk : ∀ k, K_dom k ⊆ U_k k := fun k u hu hmem => by
    rcases Set.mem_iUnion.mp hmem with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (hKdom_pw hne.symm) hu hl
  let U_out : Set (Euc 2) := (⋃ k : Fin m, K_dom k)ᶜ
  have hUout_open : IsOpen U_out := (isClosed_iUnion_of_finite fun k => (hKdom_cpt k).isClosed).isOpen_compl
  let extNew : Euc4 → M := fun z =>
    if h : ∃ k : Fin m, (euc4ToEuc2Prod z).1 ∈ K_dom k then (D_mod h.choose).extMap z else D₀.extMap z
  have hext_on_Uk : ∀ k (z : Euc4), (euc4ToEuc2Prod z).1 ∈ U_k k → extNew z = (D_mod k).extMap z := by
    intro k z hz
    dsimp only [extNew]; split_ifs with h
    · have hk : h.choose = k := by
        by_contra hne
        exact hz (Set.mem_iUnion.mpr ⟨⟨h.choose, hne⟩, h.choose_spec⟩)
      rw [hk]
    · push Not at h; exact (hDmod_eq_out k z (h k)).symm
  have hext_on_Uout : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_out → extNew z = D₀.extMap z := by
    intro z hz
    dsimp only [extNew]; split_ifs with h
    · exact False.elim (hz (Set.mem_iUnion.mpr h))
    · rfl
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extNew := by
    rw [contMDiff_iff_contMDiffAt]; intro z
    by_cases h : ∃ k : Fin m, (euc4ToEuc2Prod z).1 ∈ K_dom k
    · rcases h with ⟨k, hk⟩
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_k k} :=
        (hUk_open k).preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      exact (D_mod k).contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds (hKdom_sub_Uk k hk)) fun w hw => hext_on_Uk k w hw)
    · have hz_out : (euc4ToEuc2Prod z).1 ∈ U_out := fun hm => h (Set.mem_iUnion.mp hm)
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_out} :=
        hUout_open.preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      exact D₀.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hz_out) fun w hw => hext_on_Uout w hw)
  have hext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extNew (handleToEuc4 p)) ∘ extNew) (handleToEuc4 p)) := by
    intro p
    by_cases h : ∃ k : Fin m, (p.1 : Euc 2) ∈ K_dom k
    · rcases h with ⟨k, hk⟩
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_k k} :=
        (hUk_open k).preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      have hmem : handleToEuc4 p ∈ {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_k k} := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hKdom_sub_Uk k hk
      have hval : extNew (handleToEuc4 p) = (D_mod k).extMap (handleToEuc4 p) := hext_on_Uk k _ hmem
      have hev : (chartAt Euc4 (extNew (handleToEuc4 p)) ∘ extNew) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 ((D_mod k).extMap (handleToEuc4 p)) ∘ (D_mod k).extMap) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        simp only [Function.comp_apply, hval, hext_on_Uk k w hw]
      rw [hev.fderiv_eq]; exact hDmod_bij k p
    · have hmem : handleToEuc4 p ∈ {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_out} := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using fun hm => h (Set.mem_iUnion.mp hm)
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_out} :=
        hUout_open.preimage (contDiff_fst.comp euc4ToEuc2Prod_contDiff).continuous
      have hval : extNew (handleToEuc4 p) = D₀.extMap (handleToEuc4 p) := hext_on_Uout _ hmem
      have hev : (chartAt Euc4 (extNew (handleToEuc4 p)) ∘ extNew) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (D₀.extMap (handleToEuc4 p)) ∘ D₀.extMap) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        simp only [Function.comp_apply, hval, hext_on_Uout w hw]
      rw [hev.fderiv_eq]; exact hD₀_bij p
  have hext_bdry : ∀ p : attachingRegion, extNew (handleToEuc4 p.1) = b.map p := fun p => by
    have hnot : ∀ k : Fin m, (p.1.1 : Euc 2) ∉ K_dom k := fun k hk => by
      have hlt := mem_ball_zero_iff.mp (hKdom_open k hk)
      have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      linarith only [hlt, h1]
    have hmem : (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ∈ U_out := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using fun hm => by
        rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hnot k hk
    rw [hext_on_Uout _ hmem, D₀.extMap_eq p.1, D₀.agrees_boundary p]
  have hext_disjK : Disjoint (extNew '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hyK
    by_cases h : ∃ k : Fin m, (p.1 : Euc 2) ∈ K_dom k
    · rcases h with ⟨k, hk⟩
      have hmem : (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_k k := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hKdom_sub_Uk k hk
      rw [hext_on_Uk k _ hmem, (D_mod k).extMap_eq p] at hyK
      exact Set.disjoint_left.mp (D_mod k).disjoint_K ⟨p, rfl⟩ hyK
    · have hmem : (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_out := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using fun hm => h (Set.mem_iUnion.mp hm)
      rw [hext_on_Uout _ hmem, D₀.extMap_eq p] at hyK
      exact Set.disjoint_left.mp D₀.disjoint_K ⟨p, rfl⟩ hyK
  let D' : CInfFramedDisc b := cinfFramedDisc_of_global_immersion_4d b extNew hext_sm hext_bdry hext_disjK
    fun p => ⟨chartAt Euc4 (extNew (handleToEuc4 p)),
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _, mem_chart_source Euc4 _, hext_bij p⟩
  have hD'_ext : D'.extMap = extNew := rfl
  refine ⟨D', hext_bij, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k p hp
    change extNew (handleToEuc4 p) = (D_mod k).framing p
    rw [hext_on_Uk k _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hKdom_sub_Uk k hp),
      (D_mod k).extMap_eq p]
  · intro p hp
    change extNew (handleToEuc4 p) = D₀.framing p
    rw [hext_on_Uout _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hp k hk), D₀.extMap_eq p]
  · intro k u hu
    change extNew (handleToEuc4 (u, ⟨0, _⟩)) = (D_mod k).framing (u, ⟨0, _⟩)
    rw [hext_on_Uk k _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hKdom_sub_Uk k hu),
      (D_mod k).extMap_eq]
  · intro u hu
    change extNew (handleToEuc4 (u, ⟨0, _⟩)) = D₀.framing (u, ⟨0, _⟩)
    rw [hext_on_Uout _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hu k hk), D₀.extMap_eq]
  · rintro _ ⟨p, rfl⟩
    by_cases h : ∃ k : Fin m, (p.1 : Euc 2) ∈ K_dom k
    · rcases h with ⟨k, hk⟩
      have hval : D'.framing p = (D_mod k).framing p := by
        change extNew (handleToEuc4 p) = _
        rw [hext_on_Uk k _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hKdom_sub_Uk k hk),
          (D_mod k).extMap_eq p]
      rw [hval]
      rcases hDmod_rng k p hk with h0 | hs
      · exact Or.inl h0
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hs⟩)
    · left
      have hval : D'.framing p = D₀.framing p := by
        change extNew (handleToEuc4 p) = _
        rw [hext_on_Uout _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using fun hm => h (Set.mem_iUnion.mp hm)),
          D₀.extMap_eq p]
      rw [hval]; exact ⟨p, rfl⟩
  · intro k u hu
    filter_upwards [(hUk_open k).mem_nhds (hKdom_sub_Uk k hu)] with w hw
    change extNew (euc2ProdToEuc4 (w, 0)) = (D_mod k).extMap (euc2ProdToEuc4 (w, 0))
    exact hext_on_Uk k _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hw)
  · intro u hu
    have hu_out : u ∈ U_out := fun hm => by rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hu k hk
    filter_upwards [hUout_open.mem_nhds hu_out] with w hw
    change extNew (euc2ProdToEuc4 (w, 0)) = D₀.extMap (euc2ProdToEuc4 (w, 0))
    exact hext_on_Uout _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hw)

end DisjointOpenDiscPasting

end Poincare4DModern.Core
