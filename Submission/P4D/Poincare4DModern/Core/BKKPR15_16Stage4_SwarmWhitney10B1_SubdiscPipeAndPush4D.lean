import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10A_CoreFillAndShrunkFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07_PieceCliffordAndMeridians4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B_ContractionAndCrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Direct Fast-Path (`SwarmWhitney10B1`): Disc-Avoiding Sub-Disc Pipe Engine, Strip-Ellipse Collar Covers, Inner Thinning, & 2D Diffeomorphism Reparametrization

Clean reusable geometric building blocks shared by `SwarmWhitney10B2` (band-localized Whitney
tubing + `CrossGeneric_v4` + Stage-1 dual-disc sliding) and `SwarmWhitney10C` (pairwise-disjoint
guiding-arc meridian tubing + Stage-2 slice-sliding):
1. **Section 1**: `swarmW10_disc_precomp_diffeo` (2D diffeo precomposition fixing `{R ≤ ‖u‖}`),
   `swarmW10_disc_radial_thin_inner` (inner radial normal thinning fixing `{r₂ ≤ ‖u‖}` verbatim),
   and `swarmW10_disc_framing_injOn_compact_of_core_inj`.
2. **Section 2**: `swarmW10_exists_pipeData_avoiding_discs` — reusable black-box wrapper combining
   `exists_arc_avoiding_disjoint_closedDiscs_openD2` (`DiscAvoidingArcs4D`) + affine ellipse
   sub-disc `F_sub` + `swarmW07_exists_pipeData_along_arc` (`07B`), outputting both `T` on the
   original disc `F` and a fresh `E_arc : EmbeddedDisc2D` enclosing `K_arc` for inductive
   pairwise-disjoint multi-arc piping.
3. **Section 3**: `swarmW10_stripEllipses_of_collarData` — finite pairwise-disjoint `EmbeddedDisc2D`
   cover of ALL outer-collar preimages on any Casson disc `(A.F i).core` from `04H_ThinF`'s
   `swarmW04HStripDiffeo`.
4. **Section 4**: `swarmW10_exists_slideBump2D` (restricting `09B2`'s `exists_slideBump4D_diffeo`
   to `v = 0`) and `swarmW10_reparam_disc_along_path` (compactly supported smooth 2D diffeo moving
   an `EmbeddedDisc2D` into a target open ball along any continuous path inside an open set `U`).
5. **Section 5**: `swarmW10_exists_multi_clear_pipe_avoiding_discs` — simultaneous `n`-hit
   obstacle-clearing regular `PreparedFramedPipeReplacement` chain inside `{‖u‖ < r_lim}`
   preserving `{r_lim ≤ ‖p.1‖}` verbatim and clearing any closed obstacle `Obs`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators Topology RealInnerProductSpace

/-! ## Section 1: 2D Diffeomorphism Precomposition, Inner Thinning, & Compact Framing Injectivity -/

section DiscReparamAndThin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

private lemma swarmW10_bij_fderiv_of_homeo {Ψ : Euc 2 ≃ₜ Euc 2}
    (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm) (u : Euc 2) :
    Function.Bijective (fderiv ℝ Ψ u) := by
  have hcomp : (Ψ.symm : Euc 2 → Euc 2) ∘ (Ψ : Euc 2 → Euc 2) = id := funext Ψ.symm_apply_apply
  have hc := fderiv_comp u (hΨinv_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) _)
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ Ψ u).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
    have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : fderiv ℝ Ψ u v₁ = fderiv ℝ Ψ u v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma swarmW10_bij_fderiv_euc4_of_inv {S4 S4_inv : Euc4 → Euc4}
    (hcd : ContDiff ℝ ∞ S4) (hinv_cd : ContDiff ℝ ∞ S4_inv)
    (hlinv : ∀ z, S4_inv (S4 z) = z) (z : Euc4) :
    Function.Bijective (fderiv ℝ S4 z) := by
  have hc := fderiv_comp z (hinv_cd.differentiable (by simp) _) (hcd.differentiable (by simp) _)
  rw [show S4_inv ∘ S4 = id from funext hlinv, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ S4 z).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₁) hc
    have h2 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : fderiv ℝ S4 z v₁ = fderiv ℝ S4 z v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **2D Diffeomorphism Precomposition of a `CInfFramedDisc`** fixing `{u | R ≤ ‖u‖}` (`R ≤ 1`):
preserves `b_D`, `Set.range D.framing`, `Set.range D.core`, full `bij_fderiv`, and `{R ≤ ‖p.1‖}`
pointwise verbatim! -/
def swarmW10_disc_precomp_diffeo {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ) (_hΨinv_cd : ContDiff ℝ ∞ Ψ.symm)
    {R : ℝ} (hR_le : R ≤ 1)
    (hfix : ∀ u : Euc 2, R ≤ ‖u‖ → Ψ u = u ∧ Ψ.symm u = u) :
    CInfFramedDisc b :=
  let hmaps : ∀ u : ClosedD2, Ψ u.1 ∈ ClosedD2 := fun u => by
    rw [mem_closedBall_zero_iff]
    by_contra hgt; push Not at hgt
    have hge : R ≤ ‖Ψ u.1‖ := le_trans hR_le hgt.le
    have hback := (hfix (Ψ u.1) hge).2
    rw [Ψ.symm_apply_apply] at hback
    have hu := norm_le_one_of_closedD2 u
    rw [hback] at hu; linarith
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Ψ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp
      ((hΨ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff))
  let ψH : StandardHandle → StandardHandle := fun p => (⟨Ψ p.1.1, hmaps p.1⟩, p.2)
  have hψH_cont : Continuous ψH :=
    ((hΨ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  have hψH_inj : Function.Injective ψH := fun p₁ p₂ hEq =>
    Prod.ext (Subtype.ext (Ψ.injective (by simpa [ψH] using congrArg (fun q : StandardHandle => q.1.1) hEq)))
      (by simpa [ψH] using congrArg Prod.snd hEq)
  { framing := D.framing.comp ⟨ψH, hψH_cont⟩
    agrees_boundary := fun p => by
      have h1 : R ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hR_le
      have hψp : ψH p.1 = p.1 := Prod.ext (Subtype.ext (hfix p.1.1 h1).1) rfl
      change D.framing (ψH p.1) = b.map p
      rw [hψp]; exact D.agrees_boundary p
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨ψH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := D.locally_injective (ψH p)
      exact ⟨ψH ⁻¹' U, hψH_cont.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => hψH_inj (hUinj hp₁ hp₂ hEq)⟩
    extMap := D.extMap ∘ S4
    contMDiff_extMap := D.contMDiff_extMap.comp hS4_cd.contMDiff
    extMap_eq := fun p => by
      change D.extMap (S4 (handleToEuc4 p)) = D.framing (ψH p)
      have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (ψH p) := by
        dsimp only [S4, ψH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS4p]; exact D.extMap_eq (ψH p) }

lemma swarmW10_disc_precomp_diffeo_framing_eq {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm)
    {R : ℝ} (hR_le : R ≤ 1) (hfix : ∀ u : Euc 2, R ≤ ‖u‖ → Ψ u = u ∧ Ψ.symm u = u)
    (p : StandardHandle) :
    (swarmW10_disc_precomp_diffeo D Ψ hΨ_cd hΨinv_cd hR_le hfix).framing p =
      D.framing (⟨Ψ p.1.1, by
        rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
        have hback := (hfix (Ψ p.1.1) (le_trans hR_le hgt.le)).2
        rw [Ψ.symm_apply_apply] at hback
        have hp1 := norm_le_one_of_closedD2 p.1; rw [hback] at hp1; linarith⟩, p.2) := rfl

lemma swarmW10_disc_precomp_diffeo_range {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm)
    {R : ℝ} (hR_le : R ≤ 1) (hfix : ∀ u : Euc 2, R ≤ ‖u‖ → Ψ u = u ∧ Ψ.symm u = u) :
    Set.range (swarmW10_disc_precomp_diffeo D Ψ hΨ_cd hΨinv_cd hR_le hfix).framing =
      Set.range D.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, (swarmW10_disc_precomp_diffeo_framing_eq D Ψ hΨ_cd hΨinv_cd hR_le hfix p).symm⟩
  · rintro ⟨⟨u, v⟩, rfl⟩
    have hinv_mem : Ψ.symm u.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
      have hf := (hfix (Ψ.symm u.1) (le_trans hR_le hgt.le)).1
      rw [Ψ.apply_symm_apply] at hf
      have hu1 := norm_le_one_of_closedD2 u; rw [hf] at hu1; linarith
    refine ⟨(⟨Ψ.symm u.1, hinv_mem⟩, v), ?_⟩
    rw [swarmW10_disc_precomp_diffeo_framing_eq]
    congr 1; exact Prod.ext (Subtype.ext (Ψ.apply_symm_apply u.1)) rfl

lemma swarmW10_disc_precomp_diffeo_range_core {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm)
    {R : ℝ} (hR_le : R ≤ 1) (hfix : ∀ u : Euc 2, R ≤ ‖u‖ → Ψ u = u ∧ Ψ.symm u = u) :
    Set.range (swarmW10_disc_precomp_diffeo D Ψ hΨ_cd hΨinv_cd hR_le hfix).core =
      Set.range D.core := by
  ext y; constructor
  · rintro ⟨u, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨u, rfl⟩
    have hinv_mem : Ψ.symm u.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
      have hf := (hfix (Ψ.symm u.1) (le_trans hR_le hgt.le)).1
      rw [Ψ.apply_symm_apply] at hf
      have hu1 := norm_le_one_of_closedD2 u; rw [hf] at hu1; linarith
    refine ⟨⟨Ψ.symm u.1, hinv_mem⟩, ?_⟩
    change D.framing (⟨Ψ (Ψ.symm u.1), _⟩, ⟨0, _⟩) = D.framing (u, ⟨0, _⟩)
    congr 1; exact Prod.ext (Subtype.ext (Ψ.apply_symm_apply u.1)) rfl

lemma swarmW10_disc_precomp_diffeo_bij {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm)
    {R : ℝ} (hR_le : R ≤ 1) (hfix : ∀ u : Euc 2, R ≤ ‖u‖ → Ψ u = u ∧ Ψ.symm u = u)
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW10_disc_precomp_diffeo D Ψ hΨ_cd hΨinv_cd hR_le hfix).extMap
        (handleToEuc4 p)) ∘ (swarmW10_disc_precomp_diffeo D Ψ hΨ_cd hΨinv_cd hR_le hfix).extMap)
        (handleToEuc4 p)) := by
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Ψ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let S4_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Ψ.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp
      ((hΨ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hS4inv_cd : ContDiff ℝ ∞ S4_inv :=
    euc4ProdCLE.symm.contDiff.comp
      ((hΨinv_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hS4_linv : ∀ z, S4_inv (S4 z) = z := fun z => by
    dsimp only [S4, S4_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [Ψ.symm_apply_apply, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hp'_mem : Ψ p.1.1 ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    have hback := (hfix (Ψ p.1.1) (le_trans hR_le hgt.le)).2
    rw [Ψ.symm_apply_apply] at hback
    have hp1 := norm_le_one_of_closedD2 p.1; rw [hback] at hp1; linarith
  let p' : StandardHandle := (⟨Ψ p.1.1, hp'_mem⟩, p.2)
  have hS4p : S4 (handleToEuc4 p) = handleToEuc4 p' := by
    dsimp only [S4, p', handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  change Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap (S4 (handleToEuc4 p))) ∘ (D.extMap ∘ S4))
    (handleToEuc4 p))
  exact swarmW04D_bij_comp (D.contMDiff_extMap.contMDiffAt)
    (by rw [hS4p]; exact hD_bij p')
    (hS4_cd.differentiable (by simp) _)
    (swarmW10_bij_fderiv_euc4_of_inv hS4_cd hS4inv_cd hS4_linv _)

lemma swarmW10_disc_precomp_diffeo_outer {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm)
    {R : ℝ} (hR_le : R ≤ 1) (hfix : ∀ u : Euc 2, R ≤ ‖u‖ → Ψ u = u ∧ Ψ.symm u = u)
    {p : StandardHandle} (hp : R ≤ ‖(p.1 : Euc 2)‖) :
    (swarmW10_disc_precomp_diffeo D Ψ hΨ_cd hΨinv_cd hR_le hfix).framing p = D.framing p := by
  rw [swarmW10_disc_precomp_diffeo_framing_eq]
  congr 1; exact Prod.ext (Subtype.ext (hfix p.1.1 hp).1) rfl

/-- **Inner Radial Normal-Fiber Thinning of a `CInfFramedDisc`**:
Shrinks the normal fiber smoothly to `≤ ε` on `{‖x‖ ≤ r₁}` while fixing `D.extMap (x, w)`
**identically** on `{r₂ ≤ ‖x‖}` (`0 < r₁ < r₂ ≤ 1`), preserving `.core`, `Set.range D.framing`,
and full `bij_fderiv`! -/
theorem swarmW10_disc_radial_thin_inner {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {r₁ r₂ ε : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ D_thin : CInfFramedDisc b,
      D_thin.core = D.core ∧
      Set.range D_thin.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_thin.extMap (handleToEuc4 p)) ∘ D_thin.extMap) (handleToEuc4 p))) ∧
      (∀ x w : Euc 2, r₂ ≤ ‖x‖ →
        D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
      (∀ p : StandardHandle, r₂ ≤ ‖(p.1 : Euc 2)‖ → D_thin.framing p = D.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ r₁ →
        ∃ w' : ClosedD2, ‖(w' : Euc 2)‖ ≤ ε ∧ D_thin.framing p = D.framing (p.1, w')) ∧
      (∀ p : StandardHandle, ∃ w' : ClosedD2, D_thin.framing p = D.framing (p.1, w')) := by
  have hd : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith only [hr₁, h12]
  let lam : Euc 2 → ℝ := fun x =>
    ε + (1 - ε) * Real.smoothTransition ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
  have hnsq_cd : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => x 0 ^ 2 + x 1 ^ 2 := by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hlam_cd : ContDiff ℝ ∞ lam :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hnsq_cd.sub contDiff_const).div_const _)))
  have hlam_bounds : ∀ x : Euc 2, ε ≤ lam x ∧ lam x ≤ 1 := fun x => by
    have h0 := Real.smoothTransition.nonneg ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
    dsimp only [lam]; constructor <;> nlinarith only [hε_le, h0, h1]
  have hlam_pos : ∀ x : Euc 2, 0 < lam x := fun x => lt_of_lt_of_le hε_pos (hlam_bounds x).1
  have hlam_le : ∀ x : Euc 2, ‖x‖ ≤ r₁ → lam x = ε := fun x hx => by
    have h0 : (‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx, hr₁, norm_nonneg x]) hd.le
    dsimp only [lam]; rw [Real.smoothTransition.zero_of_nonpos h0, mul_zero, add_zero]
  have hlam_ge : ∀ x : Euc 2, r₂ ≤ ‖x‖ → lam x = 1 := fun x hx => by
    have h1 : 1 ≤ (‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) := by
      rw [le_div_iff₀ hd]; nlinarith only [hx, hr₁, h12]
    dsimp only [lam]; rw [Real.smoothTransition.one_of_one_le h1, mul_one]; ring
  let S4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, lam (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let S4_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (lam (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hlam_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4inv_cd : ContDiff ℝ ∞ S4_inv :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hlam_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun _ => (hlam_pos _).ne').smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4_linv : ∀ z, S4_inv (S4 z) = z := fun z => by
    dsimp only [S4, S4_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hlam_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hw_mem : ∀ p : StandardHandle, lam p.1.1 • p.2.1 ∈ ClosedD2 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hlam_pos p.1.1).le]
    nlinarith [(hlam_bounds p.1.1).2, norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1]
  let ψH : StandardHandle → StandardHandle := fun p => (p.1, ⟨lam p.1.1 • p.2.1, hw_mem p⟩)
  have hψH_cont : Continuous ψH :=
    continuous_fst.prodMk (((hlam_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hψH_inj : Function.Injective ψH := fun p₁ p₂ hEq => by
    have h1 : p₁.1 = p₂.1 := by simpa [ψH] using congrArg Prod.fst hEq
    have h2 : lam p₁.1.1 • p₁.2.1 = lam p₂.1.1 • p₂.2.1 := by
      simpa [ψH] using congrArg (fun q : StandardHandle => q.2.1) hEq
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (hlam_pos p₂.1.1).ne' h2))
  let D_thin : CInfFramedDisc b := {
    framing := D.framing.comp ⟨ψH, hψH_cont⟩
    agrees_boundary := fun p => by
      have h1 : r₂ ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hr₂
      change D.framing (ψH p.1) = b.map p
      have hψp : ψH p.1 = p.1 := Prod.ext rfl (Subtype.ext (by change lam p.1.1.1 • p.1.2.1 = _; rw [hlam_ge _ h1, one_smul]))
      rw [hψp]; exact D.agrees_boundary p
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨ψH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := D.locally_injective (ψH p)
      exact ⟨ψH ⁻¹' U, hψH_cont.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => hψH_inj (hUinj hp₁ hp₂ hEq)⟩
    extMap := D.extMap ∘ S4
    contMDiff_extMap := D.contMDiff_extMap.comp hS4_cd.contMDiff
    extMap_eq := fun p => by
      change D.extMap (S4 (handleToEuc4 p)) = D.framing (ψH p)
      have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (ψH p) := by
        dsimp only [S4, ψH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS4p]; exact D.extMap_eq (ψH p) }
  refine ⟨D_thin, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext u; change D.framing (u, ⟨lam u.1 • (0 : Euc 2), _⟩) = D.framing (u, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
  · rintro _ ⟨p, rfl⟩; exact ⟨ψH p, rfl⟩
  · intro p
    have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (ψH p) := by
      dsimp only [S4, ψH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact swarmW04D_bij_comp D.contMDiff_extMap.contMDiffAt
      (by rw [hS4p]; exact hD_bij (ψH p))
      (hS4_cd.differentiable (by simp) _)
      (swarmW10_bij_fderiv_euc4_of_inv hS4_cd hS4inv_cd hS4_linv _)
  · intro x w hx
    change D.extMap (S4 (euc2ProdToEuc4 (x, w))) = D.extMap (euc2ProdToEuc4 (x, w))
    dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [hlam_ge x hx, one_smul]
  · intro p hp
    change D.framing (ψH p) = D.framing p
    congr 1; exact Prod.ext rfl (Subtype.ext (by change lam p.1.1 • p.2.1 = _; rw [hlam_ge _ hp, one_smul]))
  · intro p hp
    refine ⟨⟨lam p.1.1 • p.2.1, hw_mem p⟩, ?_, rfl⟩
    change ‖lam p.1.1 • p.2.1‖ ≤ ε
    rw [hlam_le _ hp, norm_smul, Real.norm_of_nonneg hε_pos.le]
    nlinarith [norm_le_one_of_closedD2 p.2]
  · intro p; exact ⟨⟨lam p.1.1 • p.2.1, hw_mem p⟩, rfl⟩

/-- If `F.core` is injective on a compact set `C ⊆ ClosedD2`, then `F.framing` is globally injective
on `C × closedBall 0 ε` for some sufficiently small `ε ∈ (0, 1]`. -/
lemma swarmW10_disc_framing_injOn_compact_of_core_inj {b : FramedDiskBoundary M K}
    (F : CInfFramedDisc b) {C : Set ClosedD2} (hC : IsCompact C)
    (hinj : Set.InjOn F.core C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ p q : StandardHandle, p.1 ∈ C → q.1 ∈ C →
        ‖(p.2 : Euc 2)‖ ≤ ε → ‖(q.2 : Euc 2)‖ ≤ ε →
        F.framing p = F.framing q → p = q := by
  classical
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hloc : ∀ x ∈ C, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ p q : StandardHandle, dist p.1 x < ρ → dist q.1 x < ρ →
        ‖(p.2 : Euc 2)‖ < ρ → ‖(q.2 : Euc 2)‖ < ρ → F.framing p = F.framing q → p = q := by
    intro x _
    obtain ⟨U, hU, hUinj⟩ := F.locally_injective (x, z0)
    obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨min ρ₀ 1, lt_min hρ₀ zero_lt_one, min_le_right _ _, fun p q hp1 hq1 hp2 hq2 hEq => ?_⟩
    have hpU : p ∈ U := hsub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hp1 (min_le_left _ _), by simpa [z0, Subtype.dist_eq, dist_zero_right] using lt_of_lt_of_le hp2 (min_le_left _ _)⟩)
    have hqU : q ∈ U := hsub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hq1 (min_le_left _ _), by simpa [z0, Subtype.dist_eq, dist_zero_right] using lt_of_lt_of_le hq2 (min_le_left _ _)⟩)
    exact hUinj hpU hqU hEq
  choose ρ hρ_pos hρ_le hρ_spec using fun x : C => hloc x.1 x.2
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => Metric.ball x.1 (ρ x / 2))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hρ_pos ⟨x, hx⟩])⟩)
  by_cases ht_ne : t.Nonempty
  · let δ_diag : ℝ := t.inf' ht_ne (fun x => ρ x / 2)
    have hδ_pos : 0 < δ_diag := (Finset.lt_inf'_iff ht_ne).mpr fun x _ => by linarith [hρ_pos x]
    have hδ_le1 : δ_diag ≤ 1 := by
      obtain ⟨x, hx⟩ := ht_ne; exact (Finset.inf'_le _ hx).trans (by linarith [hρ_le x])
    let K_off : Set (ClosedD2 × ClosedD2) := {pq | pq.1 ∈ C ∧ pq.2 ∈ C ∧ δ_diag ≤ dist pq.1 pq.2}
    have hK_cpt : IsCompact K_off :=
      (hC.prod hC).of_isClosed_subset
        ((hC.isClosed.preimage continuous_fst).inter
          ((hC.isClosed.preimage continuous_snd).inter (isClosed_le continuous_const (continuous_fst.dist continuous_snd))))
        (fun _ h => ⟨h.1, h.2.1⟩)
    have hK_ne : ∀ pq ∈ K_off, F.core pq.1 ≠ F.core pq.2 := fun pq hpq hEq => by
      have heq := hinj hpq.1 hpq.2.1 hEq
      have hge := hpq.2.2; rw [heq, dist_self] at hge; linarith
    have hε_off : ∃ ε_o : ℝ, 0 < ε_o ∧ ∀ pq ∈ K_off, ∀ v₁ v₂ : ClosedD2,
        ‖v₁.1‖ ≤ ε_o → ‖v₂.1‖ ≤ ε_o → F.framing (pq.1, v₁) ≠ F.framing (pq.2, v₂) := by
      by_cases hneK : K_off.Nonempty
      · let d₀ : ClosedD2 × ClosedD2 → ℝ := fun pq => dist (F.core pq.1) (F.core pq.2)
        have hd₀_cont : Continuous d₀ :=
          (F.core.continuous.comp continuous_fst).dist (F.core.continuous.comp continuous_snd)
        obtain ⟨pq₀, hpq₀, hmin⟩ := hK_cpt.exists_isMinOn hneK hd₀_cont.continuousOn
        let m : ℝ := d₀ pq₀
        have hm : 0 < m := dist_pos.mpr (hK_ne pq₀ hpq₀)
        have huc : ∀ x : ClosedD2, ∃ s > 0, ∀ y : ClosedD2, dist y x < s →
            ∀ v : ClosedD2, ‖v.1‖ < s → dist (F.framing (y, v)) (F.core y) < m / 3 := fun x => by
          have hc : ContinuousAt (fun p : StandardHandle => dist (F.framing p) (F.core p.1)) (x, z0) :=
            (F.framing.continuous.dist (F.core.continuous.comp continuous_fst)).continuousAt
          have hmem := hc.preimage_mem_nhds (Iio_mem_nhds (by
            change dist (F.framing (x, z0)) (F.core x) < m / 3
            rw [show F.framing (x, z0) = F.core x from rfl, dist_self]; positivity))
          obtain ⟨s, hs, hss⟩ := Metric.mem_nhds_iff.mp hmem
          exact ⟨s, hs, fun y hy v hv => hss (by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨hy, by simpa [z0, Subtype.dist_eq, dist_zero_right] using hv⟩)⟩
        choose s hs_pos hs_spec using huc
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        obtain ⟨u, hu⟩ := (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).elim_finite_subcover
          (fun x : ClosedD2 => Metric.ball x (s x)) (fun _ => Metric.isOpen_ball)
          (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hs_pos x)⟩)
        have hu_ne : u.Nonempty := by
          obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (hu (mem_univ z0)); exact ⟨x, hx⟩
        let ε_o := (u.inf' hu_ne s) / 2
        refine ⟨ε_o, by have := (Finset.lt_inf'_iff hu_ne).mpr fun x _ => hs_pos x; positivity,
          fun pq hpq v₁ v₂ hv₁ hv₂ hEq => ?_⟩
        obtain ⟨a₁, ha₁, hba₁⟩ := mem_iUnion₂.mp (hu (mem_univ pq.1))
        obtain ⟨a₂, ha₂, hba₂⟩ := mem_iUnion₂.mp (hu (mem_univ pq.2))
        have hle : u.inf' hu_ne s ≤ s a₁ := Finset.inf'_le s ha₁
        have hle2 : u.inf' hu_ne s ≤ s a₂ := Finset.inf'_le s ha₂
        have hd1 := hs_spec a₁ pq.1 hba₁ v₁ (lt_of_le_of_lt hv₁ (by dsimp only [ε_o]; linarith [hs_pos a₁]))
        have hd2 := hs_spec a₂ pq.2 hba₂ v₂ (lt_of_le_of_lt hv₂ (by dsimp only [ε_o]; linarith [hs_pos a₂]))
        have htri : dist (F.core pq.1) (F.core pq.2) ≤
            dist (F.framing (pq.1, v₁)) (F.core pq.1) + dist (F.framing (pq.2, v₂)) (F.core pq.2) := by
          calc dist (F.core pq.1) (F.core pq.2)
              ≤ dist (F.core pq.1) (F.framing (pq.1, v₁)) + dist (F.framing (pq.1, v₁)) (F.core pq.2) :=
                dist_triangle _ _ _
            _ = dist (F.framing (pq.1, v₁)) (F.core pq.1) + dist (F.framing (pq.2, v₂)) (F.core pq.2) := by
                rw [dist_comm (F.core pq.1), hEq]
        have hmin' : m ≤ dist (F.core pq.1) (F.core pq.2) := hmin hpq
        linarith
      · exact ⟨1, zero_lt_one, fun pq hpq => False.elim (hneK ⟨pq, hpq⟩)⟩
    obtain ⟨ε_o, hεo_pos, hεo_spec⟩ := hε_off
    let ε := min (δ_diag / 2) (min ε_o 1)
    refine ⟨ε, lt_min (by positivity) (lt_min hεo_pos zero_lt_one),
      (min_le_right _ _).trans (min_le_right _ _), fun p q hpC hqC hp2 hq2 hEq => ?_⟩
    by_cases hnear : dist p.1 q.1 < δ_diag
    · obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.mp (ht hpC)
      have hδx : δ_diag ≤ ρ x / 2 := Finset.inf'_le _ hxt
      have hpx' : dist p.1 x < ρ x := lt_trans (Metric.mem_ball.mp hpx) (by linarith [hρ_pos x])
      have hqx' : dist q.1 x < ρ x := lt_of_le_of_lt (dist_triangle q.1 p.1 x) (by
        rw [dist_comm q.1 p.1]; linarith [Metric.mem_ball.mp hpx])
      have hp2' : ‖p.2.1‖ < ρ x := lt_of_le_of_lt hp2 (lt_of_le_of_lt (min_le_left _ _) (by linarith [hρ_pos x]))
      have hq2' : ‖q.2.1‖ < ρ x := lt_of_le_of_lt hq2 (lt_of_le_of_lt (min_le_left _ _) (by linarith [hρ_pos x]))
      exact hρ_spec x p q hpx' hqx' hp2' hq2' hEq
    · exfalso
      exact hεo_spec (p.1, q.1) ⟨hpC, hqC, not_lt.mp hnear⟩ p.2 q.2
        (hp2.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hq2.trans ((min_le_right _ _).trans (min_le_left _ _))) hEq
  · refine ⟨1, zero_lt_one, le_rfl, fun p _ hpC => ?_⟩
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (ht hpC)
    exact False.elim (ht_ne ⟨x, hx⟩)

/-- Uniform compact avoidance of a closed set `Z` by a `CInfFramedDisc` normal thickening. -/
lemma swarmW10_disc_exists_thin_avoid {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    {C : Set ClosedD2} (hC : IsCompact C) {Z : Set M} (hZ : IsClosed Z)
    (hdisj : ∀ x ∈ C, D.core x ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ C, ∀ w : ClosedD2, ‖(w : Euc 2)‖ ≤ ε → D.framing (x, w) ∉ Z := by
  classical
  have hopen : IsOpen (D.framing ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage D.framing.continuous
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hpt : ∀ x ∈ C, ∃ s > 0, ∀ y : ClosedD2, dist y x < s →
      ∀ w : ClosedD2, ‖(w : Euc 2)‖ < s → D.framing (y, w) ∉ Z := fun x hx => by
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hopen (x, z0) (hdisj x hx)
    exact ⟨s, hs, fun y hy w hw => hsub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hy, by simpa [z0, Subtype.dist_eq, dist_zero_right] using hw⟩)⟩
  choose s hs_pos hs_spec using fun x : C => hpt x.1 x.2
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => Metric.ball x.1 (s x))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hs_pos ⟨x, hx⟩)⟩)
  by_cases ht_ne : t.Nonempty
  · let ε := min 1 ((t.inf' ht_ne s) / 2)
    refine ⟨ε, lt_min zero_lt_one (by have := (Finset.lt_inf'_iff ht_ne).mpr fun x _ => hs_pos x; positivity),
      min_le_left _ _, fun x hx w hw => ?_⟩
    obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht hx)
    exact hs_spec a x hxa w (lt_of_le_of_lt (hw.trans (min_le_right _ _))
      (by have := Finset.inf'_le s hat; linarith [hs_pos a]))
  · refine ⟨1, zero_lt_one, le_rfl, fun x hx => ?_⟩
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (ht hx)
    exact False.elim (ht_ne ⟨a, ha⟩)

/-- Uniform compact avoidance of a closed set `Z` by a `CInfFramedSphere` normal thickening. -/
lemma swarmW10_sphere_exists_thin_avoid (g : CInfFramedSphere M K)
    {C : Set SphereS2} (hC : IsCompact C) {Z : Set M} (hZ : IsClosed Z)
    (hdisj : ∀ y ∈ C, g.core y ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ y ∈ C, ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ ε → g.framing (y, v) ∉ Z := by
  classical
  have hopen : IsOpen (g.framing ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage g.framing.continuous
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hpt : ∀ y ∈ C, ∃ s > 0, ∀ y' : SphereS2, dist y' y < s →
      ∀ v : ClosedD2, ‖(v : Euc 2)‖ < s → g.framing (y', v) ∉ Z := fun y hy => by
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hopen (y, z0) (hdisj y hy)
    exact ⟨s, hs, fun y' hy' v hv => hsub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hy', by simpa [z0, Subtype.dist_eq, dist_zero_right] using hv⟩)⟩
  choose s hs_pos hs_spec using fun y : C => hpt y.1 y.2
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun y : C => Metric.ball y.1 (s y))
    (fun _ => Metric.isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hs_pos ⟨y, hy⟩)⟩)
  by_cases ht_ne : t.Nonempty
  · let ε := min 1 ((t.inf' ht_ne s) / 2)
    refine ⟨ε, lt_min zero_lt_one (by have := (Finset.lt_inf'_iff ht_ne).mpr fun y _ => hs_pos y; positivity),
      min_le_left _ _, fun y hy v hv => ?_⟩
    obtain ⟨a, hat, hya⟩ := mem_iUnion₂.mp (ht hy)
    exact hs_spec a y hya v (lt_of_le_of_lt (hv.trans (min_le_right _ _))
      (by have := Finset.inf'_le s hat; linarith [hs_pos a]))
  · refine ⟨1, zero_lt_one, le_rfl, fun y hy => ?_⟩
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (ht hy)
    exact False.elim (ht_ne ⟨a, ha⟩)

end DiscReparamAndThin

/-! ## Section 2: Reusable Disc-Avoiding Sub-Disc Pipe Engine (`07B` Black-Box Wrapper) -/

section DiscAvoidingPipeEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology M] in
/-- **Turnkey Disc-Avoiding Guiding-Arc `SmoothPipeTubingData` Builder**:
Combines `exists_arc_avoiding_disjoint_closedDiscs_openD2` (`DiscAvoidingArcs4D`) + affine ellipse
sub-disc `F_sub` + `swarmW07_exists_pipeData_along_arc` (`07B`) as a pure black box!
Produces:
- all outputs of `swarmW07_exists_pipeData_along_arc` on the ORIGINAL disc `F`,
- a fresh `E_arc : EmbeddedDisc2D` with `K_arc ⊆ E_arc.disc ⊆ OpenD2 \ (Z ∪ P_extra ∪ ⋃ r, (D_obs r).disc)`
  ready to be appended to `D_obs` for inductive pairwise-disjoint multi-arc selection!
- `C_avoid` only needs to be disjoint from `discCoreMap4D F '' (OpenD2 \ (Z ∪ ⋃ r, (D_obs r).disc))`
  (so `C_avoid` CAN contain ALL outer collars `⋃ l, outerCollar l` and ALL previous pipe tubes!). -/
theorem swarmW10_exists_pipeData_avoiding_discs
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z P_extra : Set (Euc 2)} (hZ_fin : Z.Finite) (hP_fin : P_extra.Finite)
    (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    (hx_start_P : x_start ∉ P_extra) (hx_end_P : x_end ∉ P_extra)
    {N : ℕ} (D_obs : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r, (D_obs r).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D_obs r₁).disc (D_obs r₂).disc)
    (hD_ends : ∀ r, x_start ∉ (D_obs r).disc ∧ x_end ∉ (D_obs r).disc)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D x_start ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F x_end)
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) ≠ 0)
    (hF_no_dp : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ (Z ∪ ⋃ r : Fin N, (D_obs r).disc))) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D_m : CInfFramedDisc b_D) (g_m : CInfFramedSphere M K) (T : SmoothPipeTubingData D_m g_m)
      (r_supp r_out : ℝ) (K_arc : Set (Euc 2)) (E_arc : EmbeddedDisc2D),
      T.x₀ = y_D ∧ T.ρ₀ < r_supp ∧ r_supp < ρ_cap ∧ T.u₀ = u_g ∧ T.latR = T.ρ₀ / 4 ∧
      T.η ≤ swarmW04CEtaTube ∧
      D_m.core = D.core ∧
      Set.range D_m.framing ⊆ Set.range D.framing ∧
      D_m.framing '' handleInterior ⊆ D.framing '' handleInterior ∧
      (∀ x w : Euc 2, r_supp ≤ ‖x - y_D‖ →
        D_m.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_m.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
      Set.range g_m.core = Set.range g.core ∧
      (∀ y : SphereS2, ∃ y' : SphereS2, (y' = u_g ↔ y = u_g) ∧ g_m.core y = g.core y') ∧
      Set.range g_m.framing ⊆ Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      IsCompact K_arc ∧ K_arc ⊆ E_arc.disc ∧
      E_arc.disc ⊆ OpenD2 ∧ Disjoint E_arc.disc Z ∧ Disjoint E_arc.disc P_extra ∧
      (∀ r : Fin N, Disjoint E_arc.disc (D_obs r).disc) ∧
      x_start ∈ K_arc ∧ x_end ∈ K_arc ∧
      0 < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid ∧
      Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
        T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
  classical
  let Z_eff : Set (Euc 2) := (Z ∪ P_extra) \ ⋃ r : Fin N, (D_obs r).disc
  have hZeff_fin : Z_eff.Finite := (hZ_fin.union hP_fin).subset sdiff_subset
  have hZeff_disj : ∀ r, Disjoint (D_obs r).disc Z_eff := fun r =>
    Set.disjoint_left.mpr fun _ hx hz => hz.2 (mem_iUnion.mpr ⟨r, hx⟩)
  obtain ⟨Ψ, y_arc, δ, hδ_pos, hΨ_cd, hΨinv_cd, _, hΨ_a, hΨ_b, hΨ_rect⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 x_start x_end hx_ne hx_start hx_end
      hZeff_fin (fun h => h.1.elim hx_start_Z hx_start_P) (fun h => h.1.elim hx_end_Z hx_end_P)
      D_obs hD_sub hD_pw hD_ends hZeff_disj
  let a_ell : ℝ := 1 / 4 + δ / 2
  let b_ell : ℝ := δ / 2
  have ha_pos : 0 < a_ell := by positivity
  have hb_pos : 0 < b_ell := by positivity
  let c_ell : Euc 2 := WithLp.toLp 2 ![0, y_arc]
  let E_arc : EmbeddedDisc2D := EmbeddedDisc2D.ofGlobalDiffeoEllipse Ψ hΨ_cd hΨinv_cd c_ell ha_pos hb_pos
  have hE_safe : ∀ u : Euc 2, u ∈ ClosedD2 →
      E_arc.φ u ∈ OpenD2 ∧ E_arc.φ u ∉ Z ∧ E_arc.φ u ∉ P_extra ∧ ∀ r : Fin N, E_arc.φ u ∉ (D_obs r).disc := by
    intro u hu
    have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.mp hu)
    have hu1 : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans (mem_closedBall_zero_iff.mp hu)
    let v : Euc 2 := c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1]
    have hv0 : |v 0| ≤ 1 / 4 + δ := by
      have : v 0 = a_ell * u 0 := by simp [v, c_ell]
      rw [this, abs_mul, abs_of_pos ha_pos]; dsimp only [a_ell]; nlinarith
    have hv1 : |v 1 - y_arc| ≤ δ := by
      have : v 1 - y_arc = b_ell * u 1 := by simp [v, c_ell]
      rw [this, abs_mul, abs_of_pos hb_pos]; dsimp only [b_ell]; nlinarith
    obtain ⟨hO, hZeff, hD⟩ := hΨ_rect v hv0 hv1
    refine ⟨hO, ?_, ?_, hD⟩
    · intro hZ'; exact hZeff ⟨Or.inl hZ', fun huD => by rcases mem_iUnion.mp huD with ⟨r, hr⟩; exact hD r hr⟩
    · intro hP'; exact hZeff ⟨Or.inr hP', fun huD => by rcases mem_iUnion.mp huD with ⟨r, hr⟩; exact hD r hr⟩
  have hE_open : E_arc.disc ⊆ OpenD2 := by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).1
  have hE_disj_Z : Disjoint E_arc.disc Z := Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).2.1)
  have hE_disj_P : Disjoint E_arc.disc P_extra := Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).2.2.1)
  have hE_disj_D : ∀ r, Disjoint E_arc.disc (D_obs r).disc := fun r =>
    Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hE_safe u hu).2.2.2 r)
  -- Global smooth diffeomorphism `Φ_sub := E_arc.φ`
  let L_fwd : Euc 2 → Euc 2 := fun u => c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1]
  let L_inv : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![(v - c_ell) 0 / a_ell, (v - c_ell) 1 / b_ell]
  have hLf_cd : ContDiff ℝ ∞ L_fwd :=
    contDiff_const.add ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
      fin_cases j
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
  have hLi_cd : ContDiff ℝ ∞ L_inv :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
      fin_cases j
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)).div_const a_ell
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)).div_const b_ell)
  have hL_linv : ∀ u, L_inv (L_fwd u) = u := fun u => by
    ext j; fin_cases j
    · change ((c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1] - c_ell) 0) / a_ell = u 0
      rw [add_sub_cancel_left]; exact mul_div_cancel_left₀ _ ha_pos.ne'
    · change ((c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1] - c_ell) 1) / b_ell = u 1
      rw [add_sub_cancel_left]; exact mul_div_cancel_left₀ _ hb_pos.ne'
  have hL_rinv : ∀ v, L_fwd (L_inv v) = v := fun v => by
    ext j; fin_cases j
    · change c_ell 0 + a_ell * ((v - c_ell) 0 / a_ell) = v 0
      rw [mul_div_cancel₀ _ ha_pos.ne']; simp [PiLp.sub_apply]
    · change c_ell 1 + b_ell * ((v - c_ell) 1 / b_ell) = v 1
      rw [mul_div_cancel₀ _ hb_pos.ne']; simp [PiLp.sub_apply]
  let Φ_sub : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun u => Ψ (L_fwd u)
      invFun := fun y => L_inv (Ψ.symm y)
      left_inv := fun u => by dsimp only; rw [Ψ.symm_apply_apply, hL_linv]
      right_inv := fun y => by dsimp only; rw [hL_rinv, Ψ.apply_symm_apply]
      continuous_toFun := hΨ_cd.continuous.comp hLf_cd.continuous
      continuous_invFun := hLi_cd.continuous.comp hΨinv_cd.continuous }
  have hΦ_cd : ContDiff ℝ ∞ Φ_sub := hΨ_cd.comp hLf_cd
  have hΦinv_cd : ContDiff ℝ ∞ Φ_sub.symm := hLi_cd.comp hΨinv_cd
  have hΦ_eq_E : ∀ u, Φ_sub u = E_arc.φ u := fun _ => rfl
  -- Choose `ε_emb ∈ (0, 1]` so `F.framing` is globally injective on `E_arc.disc × closedBall 0 ε_emb`
  let C_sub : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ E_arc.disc}
  have hC_cpt' : IsCompact C_sub := by
    have hE_cpt : IsCompact E_arc.disc := (isCompact_closedBall _ _).image hΦ_cd.continuous
    have : C_sub = Subtype.val ⁻¹' E_arc.disc := rfl
    exact Topology.IsClosedEmbedding.subtypeVal (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))
      |>.isCompact_preimage hE_cpt
  have hC_inj : Set.InjOn F.core C_sub := fun x₁ hx₁ x₂ hx₂ hEq => by
    apply Subtype.ext
    have h1 : x₁.1 ∈ OpenD2 \ Z := ⟨hE_open hx₁, Set.disjoint_left.mp hE_disj_Z hx₁⟩
    exact (hF_no_dp x₁.1 h1 x₂ (hEq.symm.trans (discCoreMap4D_eq_core F x₁).symm)).symm
  obtain ⟨ε_emb, hεe_pos, hεe_le1, hεe_inj⟩ :=
    swarmW10_disc_framing_injOn_compact_of_core_inj F hC_cpt' hC_inj
  -- Build smooth framed sub-disc `F_sub` on `ClosedD2` via `(u, w) ↦ F.extMap (Φ_sub u, ε_emb • w)`
  let hΦ_D2 : ∀ u : ClosedD2, Φ_sub u.1 ∈ ClosedD2 := fun u =>
    Metric.ball_subset_closedBall (hE_open ⟨u.1, u.2, rfl⟩)
  let hw_D2 : ∀ w : ClosedD2, ε_emb • w.1 ∈ ClosedD2 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
    nlinarith [norm_le_one_of_closedD2 w]
  let liftH : StandardHandle → StandardHandle := fun p => (⟨Φ_sub p.1.1, hΦ_D2 p.1⟩, ⟨ε_emb • p.2.1, hw_D2 p.2⟩)
  have hliftH_cont : Continuous liftH :=
    ((hΦ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul ε_emb).subtype_mk _)
  have hliftH_inj : Function.Injective liftH := fun p₁ p₂ hEq =>
    Prod.ext (Subtype.ext (Φ_sub.injective (congrArg (fun q : StandardHandle => q.1.1) hEq)))
      (Subtype.ext (smul_right_injective (Euc 2) hεe_pos.ne' (congrArg (fun q : StandardHandle => q.2.1) hEq)))
  have hF_lift_inj : Function.Injective (fun p : StandardHandle => F.framing (liftH p)) := fun p₁ p₂ hEq =>
    hliftH_inj (hεe_inj (liftH p₁) (liftH p₂) ⟨p₁.1.1, p₁.1.2, rfl⟩ ⟨p₂.1.1, p₂.1.2, rfl⟩
      (by change ‖ε_emb • p₁.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₁.2])
      (by change ‖ε_emb • p₂.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₂.2])
      hEq)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_sub : FramedDiskBoundary M K := {
    map := fun p => F.framing (liftH p.1)
    isEmbedding :=
      ((F.framing.continuous.comp (hliftH_cont.comp continuous_subtype_val)).isClosedEmbedding
        fun p₁ p₂ h => Subtype.ext (hF_lift_inj h)).isEmbedding
    disjoint_obstacle := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftH p.1, rfl⟩) }
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub (euc4ToEuc2Prod z).1, ε_emb • (euc4ToEuc2Prod z).2)
  let S4_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub.symm (euc4ToEuc2Prod z).1, ε_emb⁻¹ • (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp ((hΦ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4inv_cd : ContDiff ℝ ∞ S4_inv :=
    euc4ProdCLE.symm.contDiff.comp ((hΦinv_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb⁻¹)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4_linv : ∀ z, S4_inv (S4 z) = z := fun z => by
    dsimp only [S4, S4_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [Φ_sub.symm_apply_apply, smul_smul, inv_mul_cancel₀ hεe_pos.ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  let F_sub : CInfFramedDisc b_sub := {
    framing := F.framing.comp ⟨liftH, hliftH_cont⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftH p, rfl⟩)
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hF_lift_inj h⟩
    extMap := F.extMap ∘ S4
    contMDiff_extMap := F.contMDiff_extMap.comp hS4_cd.contMDiff
    extMap_eq := fun p => by
      change F.extMap (S4 (handleToEuc4 p)) = F.framing (liftH p)
      have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (liftH p) := by
        dsimp only [S4, liftH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS4p]; exact F.extMap_eq (liftH p) }
  have hFsub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p)) := fun p => by
    have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (liftH p) := by
      dsimp only [S4, liftH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact swarmW04D_bij_comp F.contMDiff_extMap.contMDiffAt
      (by rw [hS4p]; exact hF_bij (liftH p))
      (hS4_cd.differentiable (by simp) _)
      (swarmW10_bij_fderiv_euc4_of_inv hS4_cd hS4inv_cd hS4_linv _)
  have hFsub_core_eq : discCoreMap4D F_sub = discCoreMap4D F ∘ Φ_sub := by
    funext u; change F.extMap (S4 (euc2ProdToEuc4 (u, 0))) = F.extMap (euc2ProdToEuc4 (Φ_sub u, 0))
    dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp
  let xs' : Euc 2 := WithLp.toLp 2 ![-(1 / 4 : ℝ) / a_ell, 0]
  let xe' : Euc 2 := WithLp.toLp 2 ![(1 / 4 : ℝ) / a_ell, 0]
  have hxs'_open : xs' ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    have hsq : ‖xs'‖ ^ 2 = ((1 / 4 : ℝ) / a_ell) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖-(1 / 4 : ℝ) / a_ell‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, add_zero, neg_div, norm_neg, Real.norm_eq_abs, sq_abs]
    have hlt : (1 / 4 : ℝ) / a_ell < 1 := by rw [div_lt_one ha_pos]; dsimp only [a_ell]; linarith
    have hnn : 0 ≤ (1 / 4 : ℝ) / a_ell := by positivity
    nlinarith [norm_nonneg xs']
  have hxe'_open : xe' ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]
    have hsq : ‖xe'‖ ^ 2 = ((1 / 4 : ℝ) / a_ell) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(1 / 4 : ℝ) / a_ell‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
    have hlt : (1 / 4 : ℝ) / a_ell < 1 := by rw [div_lt_one ha_pos]; dsimp only [a_ell]; linarith
    have hnn : 0 ≤ (1 / 4 : ℝ) / a_ell := by positivity
    nlinarith [norm_nonneg xe']
  have hxse'_ne : xs' ≠ xe' := fun h => by
    have h0 : -(1 / 4 : ℝ) / a_ell = (1 / 4 : ℝ) / a_ell := congrArg (fun v : Euc 2 => v 0) h
    have : -(1 / 4 : ℝ) = 1 / 4 := by field_simp [ha_pos.ne'] at h0; linarith
    norm_num at this
  have hΦ_xs' : Φ_sub xs' = x_start := by
    change Ψ (L_fwd xs') = x_start
    have : L_fwd xs' = WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc] := by
      ext j; fin_cases j
      · change 0 + a_ell * (-(1 / 4 : ℝ) / a_ell) = -(1 / 4 : ℝ); rw [zero_add, mul_div_cancel₀ _ ha_pos.ne']
      · change y_arc + b_ell * 0 = y_arc; ring
    rw [this, hΨ_a]
  have hΦ_xe' : Φ_sub xe' = x_end := by
    change Ψ (L_fwd xe') = x_end
    have : L_fwd xe' = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
      ext j; fin_cases j
      · change 0 + a_ell * ((1 / 4 : ℝ) / a_ell) = 1 / 4; rw [zero_add, mul_div_cancel₀ _ ha_pos.ne']
      · change y_arc + b_ell * 0 = y_arc; ring
    rw [this, hΨ_b]
  have hDF'_eq : discCoreMap4D D y_D = discCoreMap4D F_sub xs' := by
    rw [hFsub_core_eq, Function.comp_apply, hΦ_xs']; exact hDF_eq
  have hgF'_eq : g.core u_g = discCoreMap4D F_sub xe' := by
    rw [hFsub_core_eq, Function.comp_apply, hΦ_xe']; exact hgF_eq
  have hF_diff : ∀ x, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x => by
    have hcmd := (contMDiffAt_iff.mp ((swarmW03_contMDiff_discCoreMap4D F).contMDiffAt (x := x))).2
    have hmem : (discCoreMap4D F) ⁻¹' (chartAt Euc4 (discCoreMap4D F x)).source ∈ 𝓝 x :=
      (swarmW03_contMDiff_discCoreMap4D F).continuous.continuousAt.preimage_mem_nhds
        ((chartAt Euc4 (discCoreMap4D F x)).open_source.mem_nhds (mem_chart_source _ _))
    exact (hcmd.contDiffAt (by simpa [extChartAt] using hmem)).differentiableAt (by simp)
  have hDF'_tr : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F_sub) y_D xs' ≠ 0 := by
    rw [← manifoldTransverseSign4D_swap orient hDF'_eq, hFsub_core_eq,
      manifoldTransverseSign4D_comp_diffeo_left orient
        (by rw [hΦ_xs']; exact hF_diff x_start) (hΦ_cd.differentiable (by simp) xs')
        (det_ne_zero_of_bijective_euc2 (swarmW10_bij_fderiv_of_homeo hΦ_cd hΦinv_cd xs')),
      hΦ_xs', manifoldTransverseSign4D_swap orient hDF_eq]
    exact mul_ne_zero (by split_ifs <;> norm_num) hDF_transv
  have hgF'_tr : manifoldTransverseSign4D orient (discCoreMap4D F_sub) (sphereLocalCoreMap4D g u_g)
      xe' (sphereLocalCoord4D u_g) ≠ 0 := by
    rw [hFsub_core_eq,
      manifoldTransverseSign4D_comp_diffeo_left orient
        (by rw [hΦ_xe']; exact hF_diff x_end) (hΦ_cd.differentiable (by simp) xe')
        (det_ne_zero_of_bijective_euc2 (swarmW10_bij_fderiv_of_homeo hΦ_cd hΦinv_cd xe')),
      hΦ_xe']
    exact mul_ne_zero (by split_ifs <;> norm_num) hgF_transv
  -- Add `F.core '' (ClosedD2 \ Φ_sub '' OpenD2)` to `C_avoid` so `F.core` meets the pipe chart ONLY in `F_sub.core`!
  let F_out : Set M := F.core '' {x : ClosedD2 | x.1 ∉ Φ_sub '' OpenD2}
  have hFout_cpt : IsCompact F_out :=
    (((Φ_sub.isOpenMap OpenD2 Metric.isOpen_ball).isClosed_compl.preimage continuous_subtype_val).isCompact).image
      F.core.continuous
  let C_ext : Set M := C_avoid ∪ F_out
  have hCext_cpt : IsCompact C_ext := hC_cpt.union hFout_cpt
  have hCext_disj : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ (∅ : Set (Euc 2)))) C_ext := by
    rw [sdiff_empty, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · refine hC_disj.mono_left ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [hFsub_core_eq, Function.comp_apply]
      have hs := hE_safe u (Metric.ball_subset_closedBall hu)
      refine ⟨Φ_sub u, ⟨hs.1, fun hbad => hbad.elim hs.2.1 (fun hU => by
        rcases mem_iUnion.mp hU with ⟨r, hr⟩; exact hs.2.2.2 r hr)⟩, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨x, hx_out, hxEq⟩
      rw [hFsub_core_eq, Function.comp_apply] at hxEq
      have hs := hE_safe u (Metric.ball_subset_closedBall hu)
      have hxeq := hF_no_dp (Φ_sub u) ⟨hs.1, hs.2.1⟩ x hxEq
      exact hx_out (hxeq ▸ ⟨u, hu, rfl⟩)
  have hFsub_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ (∅ : Set (Euc 2)) → x₂ ∈ OpenD2 \ (∅ : Set (Euc 2)) →
      discCoreMap4D F_sub x₁ = discCoreMap4D F_sub x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ hEq => by
    rw [hFsub_core_eq, Function.comp_apply, Function.comp_apply] at hEq
    have hs₁ := hE_safe x₁ (Metric.ball_subset_closedBall hx₁.1)
    have h2_cl : Φ_sub x₂ ∈ ClosedD2 := Metric.ball_subset_closedBall (hE_safe x₂ (Metric.ball_subset_closedBall hx₂.1)).1
    have h2 := hF_no_dp (Φ_sub x₁) ⟨hs₁.1, hs₁.2.1⟩ ⟨Φ_sub x₂, h2_cl⟩
      ((discCoreMap4D_eq_core F ⟨Φ_sub x₂, h2_cl⟩).symm.trans hEq.symm)
    exact Φ_sub.injective h2.symm
  have hFsub_no_dp : ∀ x₁ ∈ OpenD2 \ (∅ : Set (Euc 2)), ∀ x₂ : ClosedD2,
      F_sub.core x₂ = discCoreMap4D F_sub x₁ → x₂.1 = x₁ := fun x₁ hx₁ x₂ hEq => by
    rw [hFsub_core_eq, Function.comp_apply] at hEq
    have hs₁ := hE_safe x₁ (Metric.ball_subset_closedBall hx₁.1)
    have hx₂_eq : F.core ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ = F_sub.core x₂ := by
      change F.framing (⟨Φ_sub x₂.1, _⟩, ⟨0, _⟩) = F.framing (⟨Φ_sub x₂.1, _⟩, ⟨ε_emb • (0 : Euc 2), _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _).symm)
    exact Φ_sub.injective (hF_no_dp (Φ_sub x₁) ⟨hs₁.1, hs₁.2.1⟩ ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ (hx₂_eq.trans hEq))
  have hrmax_pos : 0 < r_tube_max / ε_emb := div_pos hr_tube_max hεe_pos
  obtain ⟨D_m, g_m, T, r_supp, r_out', K_arc', hTx, hTρ, hr_cap, hTu, hTlat, hTη,
    hDm_core, hDm_rng, hDm_int, hDm_ext, hDm_out, hDm_bij,
    hgm_core, hgm_pole, hgm_rng, hgm_bij,
    hK'_cpt, hK'_sub, hxs'_K, hxe'_K, hro'_pos, hro'_le, hImg_sub', hCext_disj', hPA'⟩ :=
    swarmW07_exists_pipeData_along_arc orient F_sub hFsub_bij D hD_bij g hg_bij
      hxs'_open hxe'_open hxse'_ne Set.finite_empty (notMem_empty _) (notMem_empty _)
      hy_D hDF'_eq hDF'_tr u_g hgF'_eq hgF'_tr hFsub_inj hCext_cpt hCext_disj hrmax_pos hρ_cap
  let K_arc : Set (Euc 2) := Φ_sub '' K_arc'
  let r_out : ℝ := ε_emb * r_out'
  have hro_pos : 0 < r_out := mul_pos hεe_pos hro'_pos
  have hro_le : r_out ≤ min 1 r_tube_max := le_min
    ((mul_le_mul hεe_le1 (hro'_le.trans (min_le_left _ _)) hro'_pos.le zero_le_one).trans_eq (one_mul 1))
    ((mul_le_mul_of_nonneg_left (hro'_le.trans (min_le_right _ _)) hεe_pos.le).trans
      (by rw [mul_div_cancel₀ _ hεe_pos.ne']))
  have hTube_eq : F_sub.extMap '' (euc2ProdToEuc4 '' (K_arc' ×ˢ Metric.ball (0 : Euc 2) r_out')) =
      F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    ext y; constructor
    · rintro ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
      refine ⟨euc2ProdToEuc4 (Φ_sub u, ε_emb • w), ⟨(Φ_sub u, ε_emb • w), ⟨⟨u, hu, rfl⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hεe_pos
      · change _ = F.extMap (S4 (euc2ProdToEuc4 (u, w)))
        dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rintro ⟨_, ⟨⟨_, w⟩, ⟨⟨u, hu, rfl⟩, hw⟩, rfl⟩, rfl⟩
      refine ⟨euc2ProdToEuc4 (u, ε_emb⁻¹ • w), ⟨(u, ε_emb⁻¹ • w), ⟨hu, ?_⟩, rfl⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hεe_pos.le)]
        have hw' := mem_ball_zero_iff.mp hw
        calc ε_emb⁻¹ * ‖w‖ < ε_emb⁻¹ * (ε_emb * r_out') := mul_lt_mul_of_pos_left hw' (inv_pos.mpr hεe_pos)
          _ = r_out' := by rw [← mul_assoc, inv_mul_cancel₀ hεe_pos.ne', one_mul]
      · change F.extMap (S4 (euc2ProdToEuc4 (u, ε_emb⁻¹ • w))) = _
        dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [smul_smul, mul_inv_cancel₀ hεe_pos.ne', one_smul]
  have hImg_sub : T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rw [← hTube_eq]; exact hImg_sub'
  have hC_disj'' : Disjoint (F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))) C_avoid := by
    rw [← hTube_eq]; exact hCext_disj'.mono_right Set.subset_union_left
  have hPA : Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
    rintro y ⟨⟨x, rfl⟩, hy_ball⟩
    have hx_in : x.1 ∈ Φ_sub '' OpenD2 := by
      by_contra hnot
      have hy_img : F.core x ∈ T.pipeChart.imgBall :=
        T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le hy_ball
      exact Set.disjoint_left.mp (hCext_disj'.mono_right Set.subset_union_right)
        (hImg_sub' hy_img) ⟨x, hnot, rfl⟩
    obtain ⟨u, hu, hux⟩ := hx_in
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    have hcore_eq : F_sub.core ⟨u, hu_cl⟩ = F.core x := by
      change F.framing (⟨Φ_sub u, _⟩, ⟨ε_emb • (0 : Euc 2), _⟩) = F.framing (x, ⟨0, _⟩)
      congr 1; exact Prod.ext (Subtype.ext hux) (Subtype.ext (smul_zero _))
    exact hPA' hFsub_no_dp ⟨⟨⟨u, hu_cl⟩, hcore_eq⟩, hy_ball⟩
  exact ⟨D_m, g_m, T, r_supp, r_out, K_arc, E_arc,
    hTx, hTρ, hr_cap, hTu, hTlat, hTη,
    hDm_core, hDm_rng, hDm_int, hDm_ext, hDm_out, hDm_bij,
    hgm_core, hgm_pole, hgm_rng, hgm_bij,
    hK'_cpt.image hΦ_cd.continuous,
    Set.image_mono (fun u hu => Metric.ball_subset_closedBall (hK'_sub hu).1),
    hE_open, hE_disj_Z, hE_disj_P, hE_disj_D,
    ⟨xs', hxs'_K, hΦ_xs'⟩, ⟨xe', hxe'_K, hΦ_xe'⟩,
    hro_pos, hro_le, hImg_sub, hC_disj'', hPA⟩

end DiscAvoidingPipeEngine

/-! ## Section 3: Strip-Ellipse Outer-Collar Covers from `04H_ThinF` -/

section StripEllipseCovers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW10_rect_subset_ellipse {δ re : ℝ} (hδ : 0 < δ) (hre0 : 0 < re)
    (hre1 : re ≤ δ / 2) (hre2 : re ^ 2 ≤ δ ^ 3 / (2 * (1 / 4 + δ)))
    {w : Euc 2} (hw0 : |w 0| ≤ 1 / 4 + re) (hw1 : |w 1| ≤ re) :
    (w 0 / (1 / 4 + δ)) ^ 2 + (w 1 / δ) ^ 2 ≤ 1 := by
  set a : ℝ := 1 / 4 + δ
  have ha : 0 < a := by positivity
  have h1 : (w 0 / a) ^ 2 ≤ ((1 / 4 + δ / 2) / a) ^ 2 := by
    rw [div_pow, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos ha)]
    rw [← sq_abs (w 0)]
    have hle : |w 0| ≤ 1 / 4 + δ / 2 := by linarith
    nlinarith [abs_nonneg (w 0)]
  have h2 : ((1 / 4 + δ / 2) / a) ^ 2 ≤ 1 - δ / (2 * a) := by
    have hsub : (1 / 4 + δ / 2) / a = 1 - δ / (2 * a) := by
      dsimp only [a]; field_simp [ha.ne']; ring
    rw [hsub]
    have ht_nonneg : 0 ≤ δ / (2 * a) := by positivity
    have ht_le : δ / (2 * a) ≤ 1 := by rw [div_le_one (by positivity)]; dsimp only [a]; linarith
    nlinarith
  have h3 : (w 1 / δ) ^ 2 ≤ δ / (2 * a) := by
    rw [div_pow, ← sq_abs (w 1)]
    have hsq : |w 1| ^ 2 ≤ re ^ 2 := by nlinarith [abs_nonneg (w 1)]
    calc |w 1| ^ 2 / δ ^ 2 ≤ re ^ 2 / δ ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg δ)
      _ ≤ (δ ^ 3 / (2 * a)) / δ ^ 2 := div_le_div_of_nonneg_right hre2 (sq_nonneg δ)
      _ = δ / (2 * a) := by field_simp [hδ.ne', ha.ne']
  linarith

/-- **Tight Strip-Ellipse Preimage bound**: If `col.r_e k` satisfies the tiny `δ`-ellipse margin,
every `u : ClosedD2` with `(A.F i).core u ∈ Set.range (col.outerCollar k).collarMap` lies in the
explicit `EmbeddedDisc2D.ofGlobalDiffeoEllipse` of half-axes `(1/4 + δ, δ)` around `swarmW04HStripDiffeo`. -/
lemma swarmW10_core_in_collar_mem_stripEllipse (col : SwarmW04HCollarData A)
    (δ_s : col.D.κ → Bool → ℝ)
    (hδ_pos : ∀ k s, 0 < δ_s k s)
    (hδ_lt : ∀ k s, δ_s k s < col.D.stripMargin k s / 2)
    (hr_1 : ∀ k s, col.r_e k ≤ δ_s k s / 2)
    (hr_2 : ∀ k s, (col.r_e k) ^ 2 ≤ (δ_s k s) ^ 3 / (2 * (1 / 4 + δ_s k s)))
    (i : ι) (u : ClosedD2) (k : col.D.κ)
    (hmem : (A.F i).core u ∈ Set.range (col.outerCollar k).collarMap) :
    ∃ side : Bool, pairArcIndex A col.D.pair (k, side) = i ∧
      u.1 ∈ (EmbeddedDisc2D.ofGlobalDiffeoEllipse (swarmW04HStripDiffeo col k side)
        (contDiff_swarmW04HStripDiffeo col k side) (contDiff_swarmW04HStripDiffeo_symm col k side)
        0 (by linarith [hδ_pos k side] : 0 < 1 / 4 + δ_s k side) (hδ_pos k side)).disc := by
  -- From `swarmW04H_core_in_collar_iff`, we get the exact `(k, side)` box, and tighten `|w 0|, |w 1|` using `col.r_e k`!
  rcases hmem with ⟨p, hp⟩
  set x : Euc4 := handleToEuc4 p.1
  have hx_dom : x ∈ close2CollarDomain := outerCollarAnnulus_mem_close2CollarDomain p
  have hcol_eq : col.collarExt k x = (A.F i).core u := (col.collarExt_eq k p).trans hp
  have hobs : col.collarExt k x ∈ stage3WhitneyObstacle P A.F := by
    rw [hcol_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨i, u, rfl⟩)
  have hsh := (col.collarExt_obstacle_iff k x hx_dom).mp hobs
  obtain ⟨hy0, hy1, hy3⟩ := swarmW04H_thickening_parabLensBdry4D_coord_bounds
    (close2CollarEmbed_mem_thickening (col.hr_e_pos k) (col.hr_e_le k) hx_dom)
  have hmem_ell : ∀ (side : Bool) (w : Euc 2), |w 0| ≤ 1 / 4 + col.r_e k → |w 1| ≤ col.r_e k →
      swarmW04HStripDiffeo col k side w ∈
        (EmbeddedDisc2D.ofGlobalDiffeoEllipse (swarmW04HStripDiffeo col k side)
          (contDiff_swarmW04HStripDiffeo col k side) (contDiff_swarmW04HStripDiffeo_symm col k side)
          0 (by linarith [hδ_pos k side] : 0 < 1 / 4 + δ_s k side) (hδ_pos k side)).disc := fun side w hw0 hw1 => by
    let a := 1 / 4 + δ_s k side
    let b := δ_s k side
    have ha : 0 < a := by dsimp only [a]; linarith [hδ_pos k side]
    have hb : 0 < b := hδ_pos k side
    let q : Euc 2 := WithLp.toLp 2 ![w 0 / a, w 1 / b]
    refine ⟨q, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖q‖ ^ 2 = (w 0 / a) ^ 2 + (w 1 / b) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q, Real.norm_eq_abs, div_pow, sq_abs]
      have hle := swarmW10_rect_subset_ellipse (hδ_pos k side) (col.hr_e_pos k) (hr_1 k side) (hr_2 k side) hw0 hw1
      have hle' : (w 0 / a) ^ 2 + (w 1 / b) ^ 2 ≤ 1 := hle
      nlinarith [norm_nonneg q]
    · change swarmW04HStripDiffeo col k side (0 + WithLp.toLp 2 ![a * q 0, b * q 1]) = _
      congr 1; rw [zero_add]; ext j; fin_cases j
      · change a * (w 0 / a) = w 0; exact mul_div_cancel₀ _ ha.ne'
      · change b * (w 1 / b) = w 1; exact mul_div_cancel₀ _ hb.ne'
  -- Reuse `swarmW04H_core_in_collar_iff`'s exact double-point endpoint resolution:
  have hresolve : ∀ (side₀ : Bool) (u' : ClosedD2) (w' : Euc 2),
      u'.1 = swarmW04HStripDiffeo col k side₀ w' →
      |w' 0| ≤ 1 / 4 + col.r_e k → |w' 1| ≤ col.r_e k →
      (A.F i).core u = (A.F (pairArcIndex A col.D.pair (k, side₀))).core u' →
      ∃ side : Bool, pairArcIndex A col.D.pair (k, side) = i ∧
        u.1 ∈ (EmbeddedDisc2D.ofGlobalDiffeoEllipse (swarmW04HStripDiffeo col k side)
          (contDiff_swarmW04HStripDiffeo col k side) (contDiff_swarmW04HStripDiffeo_symm col k side)
          0 (by linarith [hδ_pos k side] : 0 < 1 / 4 + δ_s k side) (hδ_pos k side)).disc := fun side₀ u' w' hu' hw0 hw1 hEq => by
    by_cases hsame : (i, u) = (pairArcIndex A col.D.pair (k, side₀), u')
    · have hi : pairArcIndex A col.D.pair (k, side₀) = i := (Prod.mk.inj hsame).1.symm
      have hu : u.1 = u'.1 := congrArg Subtype.val (Prod.mk.inj hsame).2
      exact ⟨side₀, hi, hu ▸ hu' ▸ hmem_ell side₀ w' hw0 hw1⟩
    · obtain ⟨l, s, hcas⟩ := col.D.covers i (pairArcIndex A col.D.pair (k, side₀)) u u' hsame hEq
      have hbox : u'.1 ∈ swarmW04HStripOpenBox col k side₀ := ⟨w',
        ⟨by linarith [hr_1 k side₀, hδ_lt k side₀, hδ_pos k side₀],
         by linarith [hr_1 k side₀, hδ_lt k side₀, hδ_pos k side₀]⟩, hu'.symm⟩
      have hloc : ∀ b' : Bool, (col.D.pair l).endpoint b' s = (pairArcIndex A col.D.pair (k, side₀), u') →
          (l, b') = (k, side₀) := fun b' hpt => by
        by_contra hne
        have hidx : pairArcIndex A col.D.pair (l, b') = pairArcIndex A col.D.pair (k, side₀) := by
          have := congrArg Prod.fst hpt; cases b' <;> exact this
        have hu'_end : u'.1 = col.D.stripMap l b' (WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), col.D.stripY l b']) := by
          rw [← congrArg (fun q : ι × ClosedD2 => q.2.1) hpt]
          cases s; exact (col.D.stripLo l b').symm; exact (col.D.stripHi l b').symm
        rw [hu', swarmW04HStripDiffeo_apply, col.D.stripMap_same k l side₀ b' hidx.symm] at hu'_end
        have hy := congrArg (fun q : Euc 2 => q 1) ((col.D.stripMap l b').injective hu'_end)
        change col.D.stripY k side₀ + w' 1 = col.D.stripY l b' at hy
        have hsep := col.D.stripSep k l side₀ b' (Ne.symm hne) hidx.symm
        have hdiff : |col.D.stripY k side₀ - col.D.stripY l b'| = |w' 1| := by
          rw [show col.D.stripY k side₀ - col.D.stripY l b' = -(w' 1) by linarith, abs_neg]
        linarith [hr_1 k side₀, hδ_lt k side₀, hδ_pos k side₀]
      have hend_ell : ∀ b₁ : Bool, ((col.D.pair k).endpoint b₁ s).2.1 ∈
          (EmbeddedDisc2D.ofGlobalDiffeoEllipse (swarmW04HStripDiffeo col k b₁)
            (contDiff_swarmW04HStripDiffeo col k b₁) (contDiff_swarmW04HStripDiffeo_symm col k b₁)
            0 (by linarith [hδ_pos k b₁] : 0 < 1 / 4 + δ_s k b₁) (hδ_pos k b₁)).disc := fun b₁ => by
        let w_end : Euc 2 := mkEuc2 (if s then 1 / 4 else -(1 / 4)) 0
        have heq_end : swarmW04HStripDiffeo col k b₁ w_end = ((col.D.pair k).endpoint b₁ s).2.1 := by
          rw [swarmW04HStripDiffeo_apply]
          have : mkEuc2 (w_end 0) (col.D.stripY k b₁ + w_end 1) =
              WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), col.D.stripY k b₁] := by
            ext j; fin_cases j <;> simp [w_end, mkEuc2]
          rw [this]; cases s; exact col.D.stripLo k b₁; exact col.D.stripHi k b₁
        rw [← heq_end]
        exact hmem_ell b₁ w_end
          (by cases s <;> simp [w_end, mkEuc2] <;> linarith [col.hr_e_pos k])
          (by simp [w_end, mkEuc2]; exact (col.hr_e_pos k).le)
      rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlk : l = k := (Prod.mk.inj (hloc false h2)).1; subst hlk
        exact ⟨true, (Prod.mk.inj h1).1, by rw [← (Prod.mk.inj h1).2]; exact hend_ell true⟩
      · have hlk : l = k := (Prod.mk.inj (hloc true h1)).1; subst hlk
        exact ⟨false, (Prod.mk.inj h2).1, by rw [← (Prod.mk.inj h2).2]; exact hend_ell false⟩
  rcases hsh with ⟨qF, hqF⟩ | ⟨qG, hqG⟩
  · set s := close2CollarEmbed (col.r_e k) x 1
    set t := close2CollarEmbed (col.r_e k) x 3
    let w : Euc 2 := mkEuc2 (s / 4) (if col.orient k then -t else t)
    have hw0 : |w 0| ≤ 1 / 4 + col.r_e k := by
      change |s / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [col.hr_e_pos k]
    have hw1 : |w 1| ≤ col.r_e k := by
      change |if col.orient k then -t else t| ≤ _
      have : |if col.orient k then -t else t| = |t| := by cases col.orient k <;> simp
      rw [this]; linarith
    have hbox : swarmW04HStripDiffeo col k true w ∈ swarmW04HStripOpenBox col k true := ⟨w,
      ⟨by linarith [hr_1 k true, hδ_lt k true, hδ_pos k true],
       by linarith [hr_1 k true, hδ_lt k true, hδ_pos k true]⟩, rfl⟩
    let u' : ClosedD2 := ⟨swarmW04HStripDiffeo col k true w,
      ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 col k true hbox)⟩
    have hcol_u' : col.collarExt k x = (A.F (pairArcIndex A col.D.pair (k, true))).core u' := by
      have hce_eq : close2CollarEmbed (col.r_e k) x = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        rw [← hqF]; congr 1; ext j; fin_cases j
        · have := congrArg (fun p : Euc4 => p 1) hqF; simpa [s, parabSheetF] using this
        · have := congrArg (fun p : Euc4 => p 3) hqF; simpa [t, parabSheetF] using this
      rw [col.collarExt_def k x, hce_eq, topTwistDiffeo_fixes_parabSheetF]
      have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
      have hw1_fl : (if col.orient k then -w 1 else w 1) = t := by
        change (if col.orient k then -(if col.orient k then -t else t) else (if col.orient k then -t else t)) = t
        cases col.orient k <;> simp
      have hEq := swarmW04H_strip_sheet_eq col k true (w := w)
        (by rw [h4w0]; linarith [col.hr_e_ρ k])
        (by have : |w 1| = |t| := by change |if col.orient k then -t else t| = |t|; cases col.orient k <;> simp
            rw [this]; linarith [col.hr_e_ρ k])
      simp only [↓reduceIte] at hEq; rw [h4w0, hw1_fl] at hEq; rw [hEq]
      exact (A.F (pairArcIndex A col.D.pair (k, true))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
    exact hresolve true u' w rfl hw0 hw1 (hcol_eq.symm.trans hcol_u')
  · set t := close2CollarEmbed (col.r_e k) x 0
    set s := close2CollarEmbed (col.r_e k) x 1
    let w : Euc 2 := mkEuc2 (s / 4) t
    have hw0 : |w 0| ≤ 1 / 4 + col.r_e k := by
      change |s / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [col.hr_e_pos k]
    have hw1 : |w 1| ≤ col.r_e k := by change |t| ≤ _; linarith
    have hbox : swarmW04HStripDiffeo col k false w ∈ swarmW04HStripOpenBox col k false := ⟨w,
      ⟨by linarith [hr_1 k false, hδ_lt k false, hδ_pos k false],
       by linarith [hr_1 k false, hδ_lt k false, hδ_pos k false]⟩, rfl⟩
    let u' : ClosedD2 := ⟨swarmW04HStripDiffeo col k false w,
      ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 col k false hbox)⟩
    have hcol_u' : col.collarExt k x = (A.F (pairArcIndex A col.D.pair (k, false))).core u' := by
      have hce_eq : close2CollarEmbed (col.r_e k) x = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        rw [← hqG]; congr 1; ext j; fin_cases j
        · have := congrArg (fun p : Euc4 => p 0) hqG; simpa [t, parabSheetG] using this
        · have := congrArg (fun p : Euc4 => p 1) hqG; simpa [s, parabSheetG] using this
      rw [col.collarExt_def k x, hce_eq, topTwistDiffeo_fixes_parabSheetG]
      have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
      have hw1_eq : w 1 = t := rfl
      have hEq := swarmW04H_strip_sheet_eq col k false (w := w)
        (by rw [h4w0]; linarith [col.hr_e_ρ k])
        (by rw [hw1_eq]; linarith [col.hr_e_ρ k])
      simp only [Bool.false_eq_true, ↓reduceIte] at hEq; rw [h4w0, hw1_eq] at hEq; rw [hEq]
      exact (A.F (pairArcIndex A col.D.pair (k, false))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
    exact hresolve false u' w rfl hw0 hw1 (hcol_eq.symm.trans hcol_u')

/-- **Finite Pairwise-Disjoint Strip-Ellipse Cover of ALL Outer Collars on Disc `i`**. -/
theorem swarmW10_stripEllipses_of_collarData (col : SwarmW04HCollarData A)
    (δ_s : col.D.κ → Bool → ℝ)
    (hδ_pos : ∀ k s, 0 < δ_s k s)
    (hδ_lt : ∀ k s, δ_s k s < col.D.stripMargin k s / 2)
    (hr_1 : ∀ k s, col.r_e k ≤ δ_s k s / 2)
    (hr_2 : ∀ k s, (col.r_e k) ^ 2 ≤ (δ_s k s) ^ 3 / (2 * (1 / 4 + δ_s k s)))
    (i : ι) :
    ∃ (N : ℕ) (E : Fin N → EmbeddedDisc2D),
      (∀ r : Fin N, (E r).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ : Fin N => Disjoint (E r₁).disc (E r₂).disc) ∧
      (∀ r : Fin N, ∃ k s, pairArcIndex A col.D.pair (k, s) = i ∧
        (E r).disc ⊆ swarmW04HStripDiffeo col k s ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + δ_s k s ∧ |w 1| ≤ δ_s k s}) ∧
      (∀ u : ClosedD2, (A.F i).core u ∈ (⋃ k, Set.range (col.outerCollar k).collarMap) →
        ∃ r : Fin N, u.1 ∈ (E r).disc) := by
  classical
  let S_arcs : Set (col.D.κ × Bool) := {a | pairArcIndex A col.D.pair a = i}
  have hfin := swarmW04H_finite_arcs_on_disc col i
  let : Fintype S_arcs := hfin.fintype
  let e : Fin (Fintype.card S_arcs) ≃ S_arcs := (Fintype.equivFin S_arcs).symm
  let E : Fin (Fintype.card S_arcs) → EmbeddedDisc2D := fun r =>
    let a := (e r).1
    EmbeddedDisc2D.ofGlobalDiffeoEllipse (swarmW04HStripDiffeo col a.1 a.2)
      (contDiff_swarmW04HStripDiffeo col a.1 a.2) (contDiff_swarmW04HStripDiffeo_symm col a.1 a.2)
      0 (by linarith [hδ_pos a.1 a.2] : 0 < 1 / 4 + δ_s a.1 a.2) (hδ_pos a.1 a.2)
  have hE_rect : ∀ r, (E r).disc ⊆ swarmW04HStripDiffeo col (e r).1.1 (e r).1.2 ''
      {w : Euc 2 | |w 0| ≤ 1 / 4 + δ_s (e r).1.1 (e r).1.2 ∧ |w 1| ≤ δ_s (e r).1.1 (e r).1.2} := by
    rintro r y ⟨u, hu, rfl⟩
    have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.mp hu)
    have hu1 : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans (mem_closedBall_zero_iff.mp hu)
    let w := 0 + WithLp.toLp 2 ![(1 / 4 + δ_s (e r).1.1 (e r).1.2) * u 0, δ_s (e r).1.1 (e r).1.2 * u 1]
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · change |0 + (1 / 4 + δ_s _ _) * u 0| ≤ _
      rw [zero_add, abs_mul, abs_of_pos (by linarith [hδ_pos (e r).1.1 (e r).1.2])]; nlinarith [hδ_pos (e r).1.1 (e r).1.2]
    · change |0 + δ_s _ _ * u 1| ≤ _
      rw [zero_add, abs_mul, abs_of_pos (hδ_pos (e r).1.1 (e r).1.2)]; nlinarith [hδ_pos (e r).1.1 (e r).1.2]
  have hE_box : ∀ r, (E r).disc ⊆ swarmW04HStripOpenBox col (e r).1.1 (e r).1.2 := fun r =>
    (hE_rect r).trans (Set.image_mono fun w hw =>
      ⟨lt_of_le_of_lt hw.1 (by linarith [hδ_lt (e r).1.1 (e r).1.2]),
       lt_of_le_of_lt hw.2 (hδ_lt (e r).1.1 (e r).1.2)⟩)
  refine ⟨Fintype.card S_arcs, E,
    fun r => (hE_box r).trans (swarmW04HStripOpenBox_subset_openD2 col _ _),
    fun r₁ r₂ hne => (swarmW04HStripOpenBox_disjoint col
      (fun h => hne (e.injective (Subtype.ext h)))
      ((e r₁).2.trans (e r₂).2.symm)).mono (hE_box r₁) (hE_box r₂),
    fun r => ⟨(e r).1.1, (e r).1.2, (e r).2, hE_rect r⟩,
    fun u hu => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hu
  obtain ⟨side, hside, huE⟩ :=
    swarmW10_core_in_collar_mem_stripEllipse col δ_s hδ_pos hδ_lt hr_1 hr_2 i u k hk
  refine ⟨e.symm ⟨(k, side), hside⟩, ?_⟩
  dsimp only [E]; rw [e.apply_symm_apply]; exact huE

/-- Given any finite set `P ⊂ Euc 2` disjoint from the closed Whitney arc segment
`[-1/4, 1/4] × {0}` in `swarmW04HStripDiffeo` coordinates, finds `0 < δ < margin / 2` such that
the closed box `{|w 0| ≤ 1/4 + δ ∧ |w 1| ≤ δ}` avoids `P`. -/
lemma swarmW10_exists_strip_delta_avoid_finite (Ψ : Euc 2 ≃ₜ Euc 2) {margin : ℝ} (hm : 0 < margin)
    {P : Set (Euc 2)} (hP : P.Finite)
    (hdisj : ∀ p ∈ P, ¬(|(Ψ.symm p) 0| ≤ 1 / 4 ∧ (Ψ.symm p) 1 = 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < margin / 2 ∧
      ∀ p ∈ P, p ∉ Ψ '' {w : Euc 2 | |w 0| ≤ 1 / 4 + δ ∧ |w 1| ≤ δ} := by
  classical
  let seg : Set (Euc 2) := {w : Euc 2 | |w 0| ≤ 1 / 4 ∧ w 1 = 0}
  have hseg_cpt : IsCompact seg := by
    have hsub : seg ⊆ Metric.closedBall (0 : Euc 2) 1 := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖w‖ ^ 2 = w 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hw.2]; simp [Real.norm_eq_abs]
      have h0 : w 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hw.1, abs_nonneg (w 0)]
      nlinarith [norm_nonneg w]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)) hsub
  have hQ_closed : IsClosed (Ψ.symm '' P) := (hP.image Ψ.symm).isClosed
  have hsub : seg ⊆ (Ψ.symm '' P)ᶜ := by
    rintro w hw ⟨p, hp, hpw⟩; exact hdisj p hp (hpw ▸ hw)
  obtain ⟨d, hd0, hdsub⟩ := hseg_cpt.exists_thickening_subset_open hQ_closed.isOpen_compl hsub
  let δ := min (margin / 4) (d / 4)
  refine ⟨δ, lt_min (by positivity) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), fun p hp ⟨w, ⟨hw0, hw1⟩, hwp⟩ => ?_⟩
  let q : Euc 2 := WithLp.toLp 2 ![max (-(1 / 4 : ℝ)) (min (1 / 4) (w 0)), 0]
  have hq_seg : q ∈ seg := ⟨by
    change |max (-(1 / 4 : ℝ)) (min (1 / 4) (w 0))| ≤ 1 / 4
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩
  have hdw0 : |w 0 - q 0| ≤ δ := by
    change |w 0 - max (-(1 / 4 : ℝ)) (min (1 / 4) (w 0))| ≤ δ
    rw [abs_le] at hw0 ⊢
    have hδ_pos' : 0 < δ := lt_min (by positivity) (by positivity)
    by_cases hhi : w 0 ≤ 1 / 4
    · rw [min_eq_right hhi]
      by_cases hlo : -(1 / 4 : ℝ) ≤ w 0
      · rw [max_eq_right hlo, sub_self]; constructor <;> linarith
      · rw [max_eq_left (not_le.mp hlo).le]; constructor <;> linarith
    · rw [min_eq_left (not_le.mp hhi).le, max_eq_right (by norm_num)]; constructor <;> linarith
  have hdw : dist w q < d := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖(w - q) 0‖ ^ 2 + ‖(w - q) 1‖ ^ 2 ≤ 2 * δ ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hq1 : q 1 = 0 := rfl
      rw [hq1, sub_zero]
      have h0 : (w 0 - q 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [hdw0, abs_nonneg (w 0 - q 0)]
      have h1 : w 1 ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [hw1, abs_nonneg (w 1)]
      linarith
    have hδ_le : δ ≤ d / 4 := min_le_right _ _
    have hδ_nn : 0 ≤ δ := le_of_lt (lt_min (by positivity) (by positivity))
    have hlt : 2 * δ ^ 2 < d ^ 2 := by nlinarith
    exact (Real.sqrt_lt' hd0).mpr (lt_of_le_of_lt hsq hlt)
  have hw_th : w ∈ Metric.thickening d seg := Metric.mem_thickening_iff.mpr ⟨q, hq_seg, hdw⟩
  exact hdsub hw_th ⟨p, hp, by rw [← hwp, Ψ.symm_apply_apply]⟩

end StripEllipseCovers

/-! ## Section 4: Elementary 2D Bump-Slide & Moving an `EmbeddedDisc2D` Along a Path -/

section SlideBump2D

/-- 1-step compactly supported `C^∞` 2D diffeomorphism obtained by slicing `09B2`'s
`exists_slideBump4D_diffeo` at `v = 0`! Fixes `{3/4 * r ≤ ‖u - x₀‖}` verbatim and maps
`x₀ ↦ x₀ + w` for all `‖w‖ ≤ η`. -/
theorem swarmW10_exists_slideBump2D (x₀ : Euc 2) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ w : Euc 2, ‖w‖ ≤ η →
      ∃ ψ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
        ψ x₀ = x₀ + w ∧
        ∀ u : Euc 2, 3 / 4 * r ≤ ‖u - x₀‖ → ψ u = u ∧ ψ.symm u = u := by
  obtain ⟨η, hη_pos, hspec⟩ := exists_slideBump4D_diffeo x₀ hr
  refine ⟨η, hη_pos, fun w hw => ?_⟩
  obtain ⟨Φ, _, hΦ_cd, hΦinv_cd, hΦ_snd, hΦ_sl, hΦ_out⟩ := hspec zero_lt_one w hw
  let i0 : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
  have hi0_cd : ContDiff ℝ ∞ i0 := euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  let fwd : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ (i0 u))
  let bwd : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.symm (i0 u))
  have hΦ_i0 : ∀ u, Φ (i0 u) = i0 (fwd u) := fun u => by
    have hs : (euc4ToEuc2Prod (Φ (i0 u))).2 = 0 := by
      change euc4SndCLM (Φ (i0 u)) = 0
      rw [(hΦ_snd (i0 u)).1]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    calc Φ (i0 u) = euc2ProdToEuc4 (euc4ToEuc2Prod (Φ (i0 u))) := (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
      _ = euc2ProdToEuc4 (fwd u, 0) := by congr 1; exact Prod.ext rfl hs
  have hΦinv_i0 : ∀ u, Φ.symm (i0 u) = i0 (bwd u) := fun u => by
    have hs : (euc4ToEuc2Prod (Φ.symm (i0 u))).2 = 0 := by
      change euc4SndCLM (Φ.symm (i0 u)) = 0
      rw [(hΦ_snd (i0 u)).2]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    calc Φ.symm (i0 u) = euc2ProdToEuc4 (euc4ToEuc2Prod (Φ.symm (i0 u))) := (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
      _ = euc2ProdToEuc4 (bwd u, 0) := by congr 1; exact Prod.ext rfl hs
  have hfwd_cd : ContDiff ℝ ∞ fwd := euc4FstCLM.contDiff.comp (hΦ_cd.comp hi0_cd)
  have hbwd_cd : ContDiff ℝ ∞ bwd := euc4FstCLM.contDiff.comp (hΦinv_cd.comp hi0_cd)
  let ψ : Euc 2 ≃ₜ Euc 2 := {
    toFun := fwd
    invFun := bwd
    left_inv := fun u => by
      dsimp only [bwd]; rw [← hΦ_i0 u, Φ.symm_apply_apply]
      exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    right_inv := fun u => by
      dsimp only [fwd]; rw [← hΦinv_i0 u, Φ.apply_symm_apply]
      exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    continuous_toFun := hfwd_cd.continuous
    continuous_invFun := hbwd_cd.continuous }
  refine ⟨ψ, hfwd_cd, hbwd_cd, ?_, ?_⟩
  · change euc4FstCLM (Φ (euc2ProdToEuc4 (x₀, 0))) = x₀ + w
    rw [hΦ_sl x₀ 0 (by norm_num)]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (bumpShift2D x₀ w r x₀, 0)) = bumpShift2D x₀ w r x₀ :=
      congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    rw [h1]; unfold bumpShift2D
    rw [radialBump2D_one_of_le hr (by simp; linarith), one_smul]
  · intro u hu
    have ho := hΦ_out u 0 (Or.inl hu)
    constructor
    · change euc4FstCLM (Φ (euc2ProdToEuc4 (u, 0))) = u
      rw [ho.1]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    · change euc4FstCLM (Φ.symm (euc2ProdToEuc4 (u, 0))) = u
      rw [ho.2]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)

/-- Move a single point `p` to `q` inside a fixed open ball `Metric.ball c r` by a finite chain of
compactly supported `C^∞` 2D diffeomorphisms fixing `(Metric.ball c r)ᶜ` identically. -/
theorem swarmW10_slide2D_in_ball {c p q : Euc 2} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ Metric.ball c (r / 4)) (hq : q ∈ Metric.ball c (r / 4)) :
    ∃ ψ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      ψ p = q ∧ ∀ u : Euc 2, r ≤ ‖u - c‖ → ψ u = u ∧ ψ.symm u = u := by
  obtain ⟨η, hη_pos, hspec⟩ := swarmW10_exists_slideBump2D (0 : Euc 2) (show 0 < r / 2 by positivity)
  have hstep : ∀ (a b : Euc 2), a ∈ Metric.ball c (r / 4) → ‖b - a‖ ≤ η →
      ∃ ψ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
        ψ a = b ∧ ∀ u, r ≤ ‖u - c‖ → ψ u = u ∧ ψ.symm u = u := fun a b ha hba => by
    obtain ⟨ψ₀, hcd, hinv_cd, h0, hout⟩ := hspec (b - a) hba
    let ψ : Euc 2 ≃ₜ Euc 2 := {
      toFun := fun u => a + ψ₀ (u - a)
      invFun := fun u => a + ψ₀.symm (u - a)
      left_inv := fun u => by simp
      right_inv := fun u => by simp
      continuous_toFun := continuous_const.add (hcd.continuous.comp (continuous_id.sub continuous_const))
      continuous_invFun := continuous_const.add (hinv_cd.continuous.comp (continuous_id.sub continuous_const)) }
    refine ⟨ψ, contDiff_const.add (hcd.comp (contDiff_id.sub contDiff_const)),
      contDiff_const.add (hinv_cd.comp (contDiff_id.sub contDiff_const)),
      by change a + ψ₀ (a - a) = b; rw [sub_self, h0, zero_add, add_sub_cancel],
      fun u hu => ?_⟩
    have hua : 3 / 4 * (r / 2) ≤ ‖(u - a) - 0‖ := by
      rw [sub_zero]
      have htri : ‖u - c‖ ≤ ‖u - a‖ + ‖a - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u - a) (a - c)
      have hac : ‖a - c‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
      linarith
    have ho := hout (u - a) hua
    exact ⟨by change a + ψ₀ (u - a) = u; rw [ho.1, add_sub_cancel],
           by change a + ψ₀.symm (u - a) = u; rw [ho.2, add_sub_cancel]⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (‖q - p‖ / η)
  let n : ℕ := max N 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hstep_len : ‖q - p‖ / n ≤ η := by
    rw [div_le_iff₀ hn_pos]
    have hN' : (N : ℝ) ≤ n := by exact_mod_cast le_max_left N 1
    have hlt := (div_lt_iff₀ hη_pos).mp hN
    nlinarith
  let pt : ℕ → Euc 2 := fun k => p + ((k : ℝ) / n) • (q - p)
  have hpt_ball : ∀ k ≤ n, pt k ∈ Metric.ball c (r / 4) := fun k hk => by
    rw [Metric.mem_ball, dist_eq_norm]
    have ht0 : 0 ≤ (k : ℝ) / n := by positivity
    have ht1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
    have hconv : pt k - c = (1 - (k : ℝ) / n) • (p - c) + ((k : ℝ) / n) • (q - c) := by
      dsimp only [pt]; module
    rw [hconv]
    have hp' : ‖p - c‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hq' : ‖q - c‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    calc ‖(1 - (k : ℝ) / n) • (p - c) + ((k : ℝ) / n) • (q - c)‖
        ≤ ‖(1 - (k : ℝ) / n) • (p - c)‖ + ‖((k : ℝ) / n) • (q - c)‖ := norm_add_le _ _
      _ = (1 - (k : ℝ) / n) * ‖p - c‖ + ((k : ℝ) / n) * ‖q - c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ < (1 - (k : ℝ) / n) * (r / 4) + ((k : ℝ) / n) * (r / 4) := by
          by_cases h0 : (k : ℝ) / n = 0
          · rw [h0]; linarith
          · have hgt : 0 < (k : ℝ) / n := lt_of_le_of_ne ht0 (Ne.symm h0)
            nlinarith
      _ = r / 4 := by ring
  have hind : ∀ k ≤ n, ∃ ψ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      ψ p = pt k ∧ ∀ u, r ≤ ‖u - c‖ → ψ u = u ∧ ψ.symm u = u := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, by simp [pt], fun _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨ψ₁, h1, h1i, hp1, ho1⟩ := ih (Nat.le_of_succ_le hk)
      have hdiff : pt (k + 1) - pt k = (1 / (n : ℝ)) • (q - p) := by
        dsimp only [pt]; push_cast; rw [add_div]; module
      have hdn : ‖pt (k + 1) - pt k‖ ≤ η := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        exact hstep_len
      obtain ⟨ψ₂, h2, h2i, hp2, ho2⟩ := hstep (pt k) (pt (k + 1)) (hpt_ball k (Nat.le_of_succ_le hk)) hdn
      refine ⟨ψ₁.trans ψ₂, h2.comp h1, h1i.comp h2i,
        by change ψ₂ (ψ₁ p) = pt (k + 1); rw [hp1, hp2],
        fun u hu => ⟨by change ψ₂ (ψ₁ u) = u; rw [(ho1 u hu).1, (ho2 u hu).1],
                     by change ψ₁.symm (ψ₂.symm u) = u; rw [(ho2 u hu).2, (ho1 u hu).2]⟩⟩
  obtain ⟨ψ, hcd, hinv_cd, hp_eq, hout⟩ := hind n le_rfl
  refine ⟨ψ, hcd, hinv_cd, ?_, hout⟩
  rw [hp_eq]; dsimp only [pt]; rw [div_self hn_pos.ne', one_smul, add_sub_cancel]

/-- Move a single point `p` to `q` along ANY continuous path `γ : Icc (0 : ℝ) 1 → Euc 2` inside an
open set `U ⊆ Euc 2` via a global `C^∞` 2D diffeomorphism fixing `Uᶜ` identically! -/
theorem swarmW10_slide2D_along_path {U : Set (Euc 2)} (hU : IsOpen U)
    (γ : C(Set.Icc (0 : ℝ) 1, Euc 2)) (hγ : ∀ t, γ t ∈ U) :
    ∃ ψ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      ψ (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) = γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ ∧
      ∀ u : Euc 2, u ∉ U → ψ u = u ∧ ψ.symm u = u := by
  classical
  have hK_cpt : IsCompact (Set.range γ) := isCompact_range γ.continuous
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_cpt.exists_thickening_subset_open hU (by rintro _ ⟨t, rfl⟩; exact hγ t)
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuous_iff.mp huc (r / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let n : ℕ := max N 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdt : (1 : ℝ) / n < δ := by
    rw [div_lt_iff₀ hn_pos]
    have hN' : (N : ℝ) ≤ n := by exact_mod_cast le_max_left N 1
    have hlt := (div_lt_iff₀ hδ_pos).mp hN
    nlinarith
  let tpt : ∀ k ≤ n, Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨(k : ℝ) / n, by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk)⟩
  have hind : ∀ k (hk : k ≤ n), ∃ ψ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      ψ (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) = γ (tpt k hk) ∧
      ∀ u, u ∉ U → ψ u = u ∧ ψ.symm u = u := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨Homeomorph.refl _, contDiff_id, contDiff_id, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
      exact congrArg γ (Subtype.ext (by change (0 : ℝ) = (0 : ℕ) / (n : ℝ); simp))
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨ψ₁, h1, h1i, hp1, ho1⟩ := ih hk'
      have hd_t : dist (tpt (k + 1) hk) (tpt k hk') < δ := by
        change |((k + 1 : ℕ) : ℝ) / n - (k : ℝ) / n| < δ
        push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]; exact hdt
      have hq_ball : γ (tpt (k + 1) hk) ∈ Metric.ball (γ (tpt k hk')) (r / 4) :=
        Metric.mem_ball.mpr (hδ_spec hd_t)
      obtain ⟨ψ₂, h2, h2i, hp2, ho2⟩ :=
        swarmW10_slide2D_in_ball hr_pos (Metric.mem_ball_self (by positivity)) hq_ball
      refine ⟨ψ₁.trans ψ₂, h2.comp h1, h1i.comp h2i,
        by change ψ₂ (ψ₁ _) = _; rw [hp1, hp2],
        fun u hu => ?_⟩
      have hur : r ≤ ‖u - γ (tpt k hk')‖ := by
        by_contra hlt; push Not at hlt
        exact hu (hr_sub (Metric.mem_thickening_iff.mpr ⟨γ (tpt k hk'), ⟨tpt k hk', rfl⟩, by rwa [dist_eq_norm]⟩))
      exact ⟨by change ψ₂ (ψ₁ u) = u; rw [(ho1 u hu).1, (ho2 u hur).1],
             by change ψ₁.symm (ψ₂.symm u) = u; rw [(ho2 u hur).2, (ho1 u hu).2]⟩
  obtain ⟨ψ, hcd, hinv_cd, hp_eq, hout⟩ := hind n le_rfl
  refine ⟨ψ, hcd, hinv_cd, ?_, hout⟩
  rw [hp_eq]; congr 1; apply Subtype.ext; change (n : ℝ) / n = 1; exact div_self hn_pos.ne'

/-- **Move an `EmbeddedDisc2D` into a Target Open Ball Along a Path Inside `U`**:
Shrinks `E.disc` via `EmbeddedDisc2D.exists_shrink_diffeo_in` (`DiscAvoidingArcs4D`) and slides it
along `γ` via `swarmW10_slide2D_along_path`, producing a global `C^∞` diffeo `ψ : Euc 2 ≃ₜ Euc 2`
fixing `Uᶜ` identically such that `ψ '' E.disc ⊆ Metric.ball (γ 1) r_tgt`!
(For precomposition `D ∘ ψ.symm`, `(ψ.symm)⁻¹ '' E.disc = ψ '' E.disc ⊆ ball (γ 1) r_tgt`!) -/
theorem swarmW10_move_embeddedDisc_along_path {U : Set (Euc 2)} (hU : IsOpen U)
    (E : EmbeddedDisc2D) (hE_sub : E.disc ⊆ U)
    (γ : C(Set.Icc (0 : ℝ) 1, Euc 2)) (hγ : ∀ t, γ t ∈ U)
    (hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = E.center)
    {r_tgt : ℝ} (hr_tgt : 0 < r_tgt) :
    ∃ ψ : Euc 2 ≃ₜ Euc 2, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      ψ '' E.disc ⊆ Metric.ball (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) r_tgt ∧
      ∀ u : Euc 2, u ∉ U → ψ u = u ∧ ψ.symm u = u := by
  -- Step 1: Slide `E.center` to `γ 1` inside `U`
  obtain ⟨ψ_sl, hsl_cd, hsl_inv_cd, hsl_eq, hsl_out⟩ := swarmW10_slide2D_along_path hU γ hγ
  rw [hγ0] at hsl_eq
  -- Step 2: By continuity of `ψ_sl ∘ E.φ` at `0`, find `ε ∈ (0, 1)` with `ψ_sl '' (E.φ '' closedBall 0 ε) ⊆ ball (γ 1) r_tgt`
  have hcont0 : ContinuousAt (fun u : Euc 2 => ψ_sl (E.φ u)) 0 :=
    hsl_cd.continuous.continuousAt.comp ((E.cd_φ.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2)))))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.continuousAt_iff.mp hcont0 r_tgt hr_tgt
  let ε : ℝ := min (1 / 2) (ρ₀ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  -- Step 3: Find tight buffer radius `R_buf ∈ (1, 2)` with `E.bufferR R_buf ⊆ U`
  have hE_cpt : IsCompact E.disc :=
    (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (E.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  obtain ⟨d, hd_pos, hd_sub⟩ := hE_cpt.exists_thickening_subset_open hU hE_sub
  have huc_φ : UniformContinuousOn E.φ (Metric.closedBall (0 : Euc 2) (3 / 2)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (E.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  obtain ⟨η_b, hηb_pos, hηb_spec⟩ := Metric.uniformContinuousOn_iff.mp huc_φ d hd_pos
  let R_buf : ℝ := 1 + min (1 / 4) (η_b / 2)
  have hR1 : 1 < R_buf := by dsimp only [R_buf]; linarith [lt_min (show (0 : ℝ) < 1 / 4 by norm_num) (show 0 < η_b / 2 by positivity)]
  have hR2 : R_buf < 2 := by dsimp only [R_buf]; linarith [min_le_left (1 / 4 : ℝ) (η_b / 2)]
  have hbuf_sub : E.bufferR R_buf ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu
    by_cases hu1 : ‖u‖ ≤ 1
    · exact hE_sub ⟨u, mem_closedBall_zero_iff.mpr hu1, rfl⟩
    · push Not at hu1
      let u₁ : Euc 2 := ‖u‖⁻¹ • u
      have hu₁_norm : ‖u₁‖ = 1 := by
        dsimp only [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hdu : dist u u₁ < η_b := by
        rw [dist_eq_norm]
        have hsub' : u - u₁ = (1 - ‖u‖⁻¹) • u := by dsimp only [u₁]; module
        rw [hsub', norm_smul, Real.norm_of_nonneg (by
          have : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have : R_buf - 1 ≤ η_b / 2 := by dsimp only [R_buf]; linarith [min_le_right (1 / 4 : ℝ) (η_b / 2)]
        linarith
      have hφ_d := hηb_spec u (mem_closedBall_zero_iff.mpr (hu.trans (by dsimp only [R_buf]; linarith [min_le_left (1 / 4 : ℝ) (η_b / 2)])))
        u₁ (mem_closedBall_zero_iff.mpr (by linarith)) hdu
      exact hd_sub (Metric.mem_thickening_iff.mpr ⟨E.φ u₁, ⟨u₁, mem_closedBall_zero_iff.mpr hu₁_norm.le, rfl⟩, hφ_d⟩)
  obtain ⟨ψ_sh, hsh_cd, hsh_inv_cd, hsh_out, hsh_in⟩ := E.exists_shrink_diffeo_in hR1 hR2 hε0 hε1
  refine ⟨ψ_sh.trans ψ_sl, hsl_cd.comp hsh_cd, hsh_inv_cd.comp hsl_inv_cd, ?_, ?_⟩
  · rintro _ ⟨y, hyE, rfl⟩
    obtain ⟨u, hu, huEq⟩ := hsh_in y hyE
    change ψ_sl (ψ_sh y) ∈ Metric.ball _ r_tgt
    rw [← huEq, Metric.mem_ball, ← hsl_eq]
    refine hρ₀_sub ?_
    rw [dist_zero_right]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · intro u hu
    have hub : u ∉ E.bufferR R_buf := fun hb => hu (hbuf_sub hb)
    exact ⟨by change ψ_sl (ψ_sh u) = u; rw [(hsh_out u hub).1, (hsl_out u hu).1],
           by change ψ_sh.symm (ψ_sl.symm u) = u; rw [(hsl_out u hu).2, (hsh_out u hub).2]⟩

end SlideBump2D

end Poincare4DModern.Core
