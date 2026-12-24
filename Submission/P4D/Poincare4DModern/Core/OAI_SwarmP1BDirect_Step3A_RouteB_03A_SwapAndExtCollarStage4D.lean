import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_02_ZeroImCollarAndLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_OAIStageToSmoothModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A (Route B) — Part 3A: `swapAB` Involution & `extPolarCollarMap` Stage Lift
(`OAI_SwarmP1BDirect_Step3A_RouteB_03A_SwapAndExtCollarStage4D`)

Provides the two foundational geometric adapters needed to build Stage-3 balanced dual 2-spheres on
`(+)`-side Stage-3 surfaces `dec.r₃ i₁ (p, .first)` from `(-)`-side height-3 children `dec.h₂ i₁ (p, .second)`:
1. **`p1bStep3A_torusSwapInv`** & **`SmoothModelSurfaceStage4D.swapAB`**:
   Explicit `C^∞` involution on `p1bStep3A_torusSwapDom ⊇ torusThickOpenDom` sending
   `torusThickMap θ φ v ↦ torusThickMap φ θ (-v)` identically, hence swapping
   `basisA j ↔ basisB j` and `extBasisModel4D false ↔ extBasisModel4D true` identically while
   preserving `thickening`, `intSet`, and `coreSurface`!
2. **`p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`**:
   Exact upgrade of `p1bStep3_oaiStage_to_smoothModelSurface` using `RouteB_02`'s
   `p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn`, producing a `SmoothModelSurfaceStage4D` whose
   outer collar matches `S_par.torusMap j (extBasisModel4D side (collarLinMap Λ _))` verbatim and
   simultaneously satisfies the hypotheses of `p1bStep3A_subStage_disj_zeroImSlice` and
   `p1bStep3A_rotSubStage_disj_oaiImage`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `negV4D`, `p1bStep3A_torusSwapInv`, and `SmoothModelSurfaceStage4D.swapAB` -/

section TorusSwapAndSwapAB

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Linear involution `(u, v) ↦ (u, -v)` on `Euc4`. -/
def p1bStep3A_negV4D : Euc4 →L[ℝ] Euc4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, -(euc4ToEuc2Prod z).2)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] }

lemma p1bStep3A_negV4D_apply (z : Euc4) :
    p1bStep3A_negV4D z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, -(euc4ToEuc2Prod z).2) := rfl

lemma p1bStep3A_negV4D_handle (p : StandardHandle) :
    p1bStep3A_negV4D (handleToEuc4 p) =
      handleToEuc4 (p.1, ⟨-(p.2 : Euc2), by
        rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp p.2.2⟩) := by
  simp [p1bStep3A_negV4D_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma p1bStep3A_negV4D_invol (z : Euc4) : p1bStep3A_negV4D (p1bStep3A_negV4D z) = z := by
  rw [p1bStep3A_negV4D_apply, p1bStep3A_negV4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4, neg_neg,
    euc2ProdToEuc4_euc4ToEuc2Prod]

lemma p1bStep3A_negV4D_bijective : Function.Bijective p1bStep3A_negV4D :=
  Function.Involutive.bijective p1bStep3A_negV4D_invol

/-- Negate the normal `D²` coordinate of a `StandardHandle`: `(u, v) ↦ (u, -v)`. -/
def p1bStep3A_negVHandle (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨-(p.2 : Euc2), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp p.2.2⟩)

lemma p1bStep3A_negVHandle_invol (p : StandardHandle) :
    p1bStep3A_negVHandle (p1bStep3A_negVHandle p) = p := by
  apply Prod.ext; · rfl
  apply Subtype.ext; exact neg_neg _

lemma p1bStep3A_negV4D_handle_eq (p : StandardHandle) :
    p1bStep3A_negV4D (handleToEuc4 p) = handleToEuc4 (p1bStep3A_negVHandle p) :=
  p1bStep3A_negV4D_handle p

/-- Negate the normal `D²` coordinate of an `attachingRegion` point: `(u, v) ↦ (u, -v)`. -/
def p1bStep3A_negVAttaching (p : attachingRegion) : attachingRegion :=
  ⟨p1bStep3A_negVHandle p.1, p.2⟩

lemma p1bStep3A_negVAttaching_invol (p : attachingRegion) :
    p1bStep3A_negVAttaching (p1bStep3A_negVAttaching p) = p :=
  Subtype.ext (p1bStep3A_negVHandle_invol p.1)

lemma p1bStep3A_negVAttaching_continuous : Continuous p1bStep3A_negVAttaching := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_fst.comp continuous_subtype_val
  · exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).neg).subtype_mk _

/-- Normal-negated `FramedDiskBoundary`: `b.p1bStep3A_negV.map (u, v) = b.map (u, -v)`. -/
def FramedDiskBoundary.p1bStep3A_negV {K : Set M} (b : FramedDiskBoundary M K) :
    FramedDiskBoundary M K where
  map := fun p => b.map (p1bStep3A_negVAttaching p)
  isEmbedding :=
    b.isEmbedding.comp
      ({ toFun := p1bStep3A_negVAttaching
         invFun := p1bStep3A_negVAttaching
         left_inv := p1bStep3A_negVAttaching_invol
         right_inv := p1bStep3A_negVAttaching_invol
         continuous_toFun := p1bStep3A_negVAttaching_continuous
         continuous_invFun := p1bStep3A_negVAttaching_continuous } : attachingRegion ≃ₜ attachingRegion).isEmbedding
  disjoint_obstacle := b.disjoint_obstacle.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma FramedDiskBoundary.p1bStep3A_negV_range {K : Set M} (b : FramedDiskBoundary M K) :
    Set.range b.p1bStep3A_negV.map = Set.range b.map := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨p1bStep3A_negVAttaching p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p1bStep3A_negVAttaching p, by simp [FramedDiskBoundary.p1bStep3A_negV, p1bStep3A_negVAttaching_invol]⟩

/-- Open wide domain `{0 < ‖x‖ < 2, 0 < ‖y‖ < 2}` containing `torusThickOpenDom` on which
`p1bStep3A_torusSwapInv` is a `C^∞` involution. -/
def p1bStep3A_torusSwapDom : Set Euc4 :=
  {z : Euc4 |
    0 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 2 ∧
    0 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 2}

lemma isOpen_p1bStep3A_torusSwapDom : IsOpen p1bStep3A_torusSwapDom := by
  have h1 : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) := euc4FstCLM.continuous.norm
  have h2 : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) := euc4SndCLM.continuous.norm
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))

lemma torusThickOpenDom_subset_p1bStep3A_torusSwapDom :
    torusThickOpenDom ⊆ p1bStep3A_torusSwapDom := fun _ hz =>
  ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

lemma torusThickMap_mem_p1bStep3A_torusSwapDom {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 4) :
    torusThickMap θ φ v ∈ p1bStep3A_torusSwapDom := by
  have hv0 : |v 0| < 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0) hv
  have hv1 : |v 1| < 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1) hv
  have h0_pos : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have h0_lt2 : 1 + (1 / 4 : ℝ) * v 0 < 2 := by linarith [(abs_lt.mp hv0).2]
  have h1_pos : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have h1_lt2 : 1 + (1 / 4 : ℝ) * v 1 < 2 := by linarith [(abs_lt.mp hv1).2]
  simp only [p1bStep3A_torusSwapDom, torusThickMap, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4,
    norm_smul, Real.norm_of_nonneg h0_pos.le, Real.norm_of_nonneg h1_pos.le, hθ, hφ, mul_one]
  exact ⟨h0_pos, h0_lt2, h1_pos, h1_lt2⟩

/-- Explicit `C^∞` involution on `p1bStep3A_torusSwapDom` sending
`torusThickMap θ φ v ↦ torusThickMap φ θ (-v)` identically! -/
def p1bStep3A_torusSwapInv (z : Euc4) : Euc4 :=
  let x := (euc4ToEuc2Prod z).1
  let y := (euc4ToEuc2Prod z).2
  euc2ProdToEuc4 (((2 - ‖x‖) / ‖y‖) • y, ((2 - ‖y‖) / ‖x‖) • x)

lemma p1bStep3A_torusSwapInv_maps_dom {z : Euc4} (hz : z ∈ p1bStep3A_torusSwapDom) :
    p1bStep3A_torusSwapInv z ∈ p1bStep3A_torusSwapDom := by
  obtain ⟨hx0, hx2, hy0, hy2⟩ := hz
  have hn1 : ‖(euc4ToEuc2Prod (p1bStep3A_torusSwapInv z)).1‖ = 2 - ‖(euc4ToEuc2Prod z).1‖ := by
    simp only [p1bStep3A_torusSwapInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul]
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hy0.le), div_mul_cancel₀ _ hy0.ne']
  have hn2 : ‖(euc4ToEuc2Prod (p1bStep3A_torusSwapInv z)).2‖ = 2 - ‖(euc4ToEuc2Prod z).2‖ := by
    simp only [p1bStep3A_torusSwapInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul]
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hx0.le), div_mul_cancel₀ _ hx0.ne']
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma p1bStep3A_torusSwapInv_invol {z : Euc4} (hz : z ∈ p1bStep3A_torusSwapDom) :
    p1bStep3A_torusSwapInv (p1bStep3A_torusSwapInv z) = z := by
  obtain ⟨hx0, hx2, hy0, hy2⟩ := hz
  set x := (euc4ToEuc2Prod z).1
  set y := (euc4ToEuc2Prod z).2
  have hn1 : ‖((2 - ‖x‖) / ‖y‖) • y‖ = 2 - ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hy0.le), div_mul_cancel₀ _ hy0.ne']
  have hn2 : ‖((2 - ‖y‖) / ‖x‖) • x‖ = 2 - ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hx0.le), div_mul_cancel₀ _ hx0.ne']
  have h1 : ((2 - ‖((2 - ‖x‖) / ‖y‖) • y‖) / ‖((2 - ‖y‖) / ‖x‖) • x‖) • (((2 - ‖y‖) / ‖x‖) • x) = x := by
    rw [hn1, hn2, smul_smul, show ((2 - (2 - ‖x‖)) / (2 - ‖y‖)) * ((2 - ‖y‖) / ‖x‖) = 1 by
      field_simp [hx0.ne', (show (2 : ℝ) - ‖y‖ ≠ 0 by linarith)]; ring, one_smul]
  have h2 : ((2 - ‖((2 - ‖y‖) / ‖x‖) • x‖) / ‖((2 - ‖x‖) / ‖y‖) • y‖) • (((2 - ‖x‖) / ‖y‖) • y) = y := by
    rw [hn1, hn2, smul_smul, show ((2 - (2 - ‖y‖)) / (2 - ‖x‖)) * ((2 - ‖x‖) / ‖y‖) = 1 by
      field_simp [hy0.ne', (show (2 : ℝ) - ‖x‖ ≠ 0 by linarith)]; ring, one_smul]
  simp only [p1bStep3A_torusSwapInv, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, h2]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma p1bStep3A_torusSwapInv_contDiffOn :
    ContDiffOn ℝ ∞ p1bStep3A_torusSwapInv p1bStep3A_torusSwapDom := by
  intro z hz
  obtain ⟨hx0, _, hy0, _⟩ := hz
  have hx_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hx0.ne'
  have hy_ne : (euc4ToEuc2Prod z).2 ≠ 0 := norm_ne_zero_iff.mp hy0.ne'
  have hnx : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
    (contDiffAt_norm ℝ hx_ne).comp z euc4FstCLM.contDiff.contDiffAt
  have hny : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).2‖) z :=
    (contDiffAt_norm ℝ hy_ne).comp z euc4SndCLM.contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun q : Euc4 => ((2 - ‖(euc4ToEuc2Prod q).1‖) / ‖(euc4ToEuc2Prod q).2‖) • (euc4ToEuc2Prod q).2) z :=
    ((contDiffAt_const.sub hnx).div hny hy0.ne').smul euc4SndCLM.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 => ((2 - ‖(euc4ToEuc2Prod q).2‖) / ‖(euc4ToEuc2Prod q).1‖) • (euc4ToEuc2Prod q).1) z :=
    ((contDiffAt_const.sub hny).div hnx hx0.ne').smul euc4FstCLM.contDiff.contDiffAt
  exact (contDiff_euc2ProdToEuc4.contDiffAt.comp z (h1.prodMk h2)).contDiffWithinAt

lemma p1bStep3A_torusSwapInv_bij_fderiv {z : Euc4} (hz : z ∈ p1bStep3A_torusSwapDom) :
    Function.Bijective (fderiv ℝ p1bStep3A_torusSwapInv z) := by
  have hz' : p1bStep3A_torusSwapInv z ∈ p1bStep3A_torusSwapDom := p1bStep3A_torusSwapInv_maps_dom hz
  have hd1 : DifferentiableAt ℝ p1bStep3A_torusSwapInv z :=
    (p1bStep3A_torusSwapInv_contDiffOn.contDiffAt (isOpen_p1bStep3A_torusSwapDom.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ p1bStep3A_torusSwapInv (p1bStep3A_torusSwapInv z) :=
    (p1bStep3A_torusSwapInv_contDiffOn.contDiffAt (isOpen_p1bStep3A_torusSwapDom.mem_nhds hz')).differentiableAt (by simp)
  have hev : (p1bStep3A_torusSwapInv ∘ p1bStep3A_torusSwapInv) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (isOpen_p1bStep3A_torusSwapDom.mem_nhds hz) fun q hq => p1bStep3A_torusSwapInv_invol hq
  have hcomp : (fderiv ℝ p1bStep3A_torusSwapInv (p1bStep3A_torusSwapInv z)).comp (fderiv ℝ p1bStep3A_torusSwapInv z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hd2 hd1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ p1bStep3A_torusSwapInv z) := fun v₁ v₂ hEq => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hEq, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma p1bStep3A_torusSwapInv_torusThickMap {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 4) :
    p1bStep3A_torusSwapInv (torusThickMap θ φ v) = torusThickMap φ θ (-v) := by
  have hv0 : |v 0| < 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0) hv
  have hv1 : |v 1| < 4 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1) hv
  have h0_pos : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have h1_pos : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn0 : ‖(1 + (1 / 4 : ℝ) * v 0) • θ‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    rw [norm_smul, Real.norm_of_nonneg h0_pos.le, hθ, mul_one]
  have hn1 : ‖(1 + (1 / 4 : ℝ) * v 1) • φ‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    rw [norm_smul, Real.norm_of_nonneg h1_pos.le, hφ, mul_one]
  simp only [p1bStep3A_torusSwapInv, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hn0, hn1, smul_smul, smul_smul, div_mul_cancel₀ _ h1_pos.ne', div_mul_cancel₀ _ h0_pos.ne']
  congr 1; refine Prod.ext (congrArg (· • φ) ?_) (congrArg (· • θ) ?_)
  · change 2 - (1 + 1 / 4 * v 0) = 1 + 1 / 4 * (-v 0); ring
  · change 2 - (1 + 1 / 4 * v 1) = 1 + 1 / 4 * (-v 1); ring

private lemma p1bStep3A_rotAngle2D_anti_eq_neg_base (t : ℝ) :
    rotAngle2D t torusAntiE0 = -rotAngle2D t torusBaseE0 := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0]

lemma p1bStep3A_torusSwapInv_basisA (p : attachingRegion) :
    p1bStep3A_torusSwapInv (torusBasisAMap p) = torusBasisBMap p := by
  unfold torusBasisAMap torusBasisBMap
  have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ < 4 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num
  rw [p1bStep3A_torusSwapInv_torusThickMap hθ hφ hv]
  congr 1; rw [p1bStep3A_rotAngle2D_anti_eq_neg_base]

lemma p1bStep3A_torusSwapInv_basisB (p : attachingRegion) :
    p1bStep3A_torusSwapInv (torusBasisBMap p) = torusBasisAMap p := by
  have hdom : torusBasisAMap p ∈ p1bStep3A_torusSwapDom :=
    torusThickMap_mem_p1bStep3A_torusSwapDom (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num)
  rw [← p1bStep3A_torusSwapInv_basisA p, p1bStep3A_torusSwapInv_invol hdom]

lemma p1bStep3A_torusSwapInv_extBasisModel4D (side : Bool) {z : Euc4}
    (hlo : 0 < ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ < 2) :
    p1bStep3A_torusSwapInv (extBasisModel4D side z) = extBasisModel4D (!side) z := by
  unfold extBasisModel4D
  set u := (euc4ToEuc2Prod z).1
  set w := (euc4ToEuc2Prod z).2
  set r := 2 - ‖u‖
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt2 : r < 2 := by dsimp [r]; linarith
  have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlo.le), inv_mul_cancel₀ hlo.ne']
  have hcr : ‖rotAngle2D (w 0 / 8) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hv : ‖r • rotAngle2D (w 1 / 8) torusBaseE0‖ < 4 := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]; linarith
    rw [p1bStep3A_torusSwapInv_torusThickMap hdir hcr hv]
    congr 1; rw [p1bStep3A_rotAngle2D_anti_eq_neg_base, smul_neg]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    have hv : ‖r • rotAngle2D (w 1 / 8) torusAntiE0‖ < 4 := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]; linarith
    rw [p1bStep3A_torusSwapInv_torusThickMap hcr hdir hv]
    congr 1; rw [p1bStep3A_rotAngle2D_anti_eq_neg_base, smul_neg, neg_neg]

lemma p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D :
    p1bStep3A_torusSwapInv '' modelPuncturedTorus4D = modelPuncturedTorus4D := by
  have hmaps : ∀ z ∈ modelPuncturedTorus4D, p1bStep3A_torusSwapInv z ∈ modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, -⟩, rfl⟩
    have hv4 : ‖(v : Euc2)‖ < 4 := (mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num)
    rw [p1bStep3A_torusSwapInv_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) hv4]
    refine ⟨((φ, θ), ⟨-(v : Euc2), by rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp v.2⟩),
      ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2
    linarith [show (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 from hpt]
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact hmaps z hz
  · intro hy
    have hdom : y ∈ p1bStep3A_torusSwapDom :=
      torusThickOpenDom_subset_p1bStep3A_torusSwapDom (modelPuncturedTorus4D_subset_openDom hy)
    exact ⟨p1bStep3A_torusSwapInv y, hmaps y hy, p1bStep3A_torusSwapInv_invol hdom⟩

lemma p1bStep3A_torusSwapInv_image_modelPuncturedTorus4DInt :
    p1bStep3A_torusSwapInv '' modelPuncturedTorus4DInt = modelPuncturedTorus4DInt := by
  have hmaps : ∀ z ∈ modelPuncturedTorus4DInt, p1bStep3A_torusSwapInv z ∈ modelPuncturedTorus4DInt := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, hv_o⟩, rfl⟩
    have hv4 : ‖(v : Euc2)‖ < 4 := (mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num)
    rw [p1bStep3A_torusSwapInv_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) hv4]
    refine ⟨((φ, θ), ⟨-(v : Euc2), by rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp v.2⟩),
      ⟨?_, ?_⟩, rfl⟩
    · change (1 / 16 : ℝ) < ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2
      linarith [show (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 from hpt]
    · change -(v : Euc2) ∈ OpenD2
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hv_o
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact hmaps z hz
  · intro hy
    have hsub : modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
      exact ⟨(q, v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hq, trivial⟩, rfl⟩
    have hdom : y ∈ p1bStep3A_torusSwapDom :=
      torusThickOpenDom_subset_p1bStep3A_torusSwapDom (modelPuncturedTorus4D_subset_openDom (hsub hy))
    exact ⟨p1bStep3A_torusSwapInv y, hmaps y hy, p1bStep3A_torusSwapInv_invol hdom⟩

lemma p1bStep3A_torusSwapInv_image_modelPuncturedTorusCore :
    p1bStep3A_torusSwapInv '' modelPuncturedTorusCore = modelPuncturedTorusCore := by
  have hmaps : ∀ z ∈ modelPuncturedTorusCore, p1bStep3A_torusSwapInv z ∈ modelPuncturedTorusCore := by
    rintro _ ⟨⟨θ, φ⟩, hpt, rfl⟩
    rw [p1bStep3A_torusSwapInv_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by norm_num), neg_zero]
    refine ⟨(φ, θ), ?_, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖(φ : Euc2) - torusBaseE0‖ ^ 2 + ‖(θ : Euc2) - torusBaseE0‖ ^ 2
    linarith [show (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 from hpt]
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact hmaps z hz
  · intro hy
    have hsub : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
      rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
    have hdom : y ∈ p1bStep3A_torusSwapDom :=
      torusThickOpenDom_subset_p1bStep3A_torusSwapDom (modelPuncturedTorus4D_subset_openDom (hsub hy))
    exact ⟨p1bStep3A_torusSwapInv y, hmaps y hy, p1bStep3A_torusSwapInv_invol hdom⟩

/-- Homeomorphism swapping the two `S¹` factors on `torusPuncturedBdry`. -/
def p1bStep3A_swapPuncturedBdry : torusPuncturedBdry ≃ₜ torusPuncturedBdry where
  toFun q := ⟨(q.1.2, q.1.1), by
    change ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16
    linarith [show ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 from q.2]⟩
  invFun q := ⟨(q.1.2, q.1.1), by
    change ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16
    linarith [show ‖(q.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 from q.2]⟩
  left_inv q := by apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; rfl
  continuous_toFun :=
    continuous_induced_rng.mpr
      ((continuous_snd.comp continuous_subtype_val).prodMk (continuous_fst.comp continuous_subtype_val))
  continuous_invFun :=
    continuous_induced_rng.mpr
      ((continuous_snd.comp continuous_subtype_val).prodMk (continuous_fst.comp continuous_subtype_val))

/-- **Exact `A ↔ B` Swap on Any `SmoothModelSurfaceStage4D`**:
Swaps `basisA j ↔ basisB j` and `extBasisModel4D false ↔ extBasisModel4D true` identically while
preserving `thickening`, `intSet`, and `coreSurface`! -/
def SmoothModelSurfaceStage4D.p1bStep3A_swapAB {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) : SmoothModelSurfaceStage4D b.p1bStep3A_negV := by
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hneg_pdb : p1bStep3A_negV4D '' (handleToEuc4 '' puncturedDiscBase g hg) =
      handleToEuc4 '' puncturedDiscBase g hg := by
    ext z; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p1bStep3A_negVHandle p, hp, (p1bStep3A_negV4D_handle_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨handleToEuc4 (p1bStep3A_negVHandle p), ⟨p1bStep3A_negVHandle p, hp, rfl⟩,
        by rw [p1bStep3A_negV4D_handle_eq, p1bStep3A_negVHandle_invol]⟩
  have hneg_seam : ∀ j : Fin g,
      p1bStep3A_negV4D '' (handleToEuc4 '' punctureSeam g j) = handleToEuc4 '' punctureSeam g j := by
    intro j; ext z; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p1bStep3A_negVHandle p, hp, (p1bStep3A_negV4D_handle_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨handleToEuc4 (p1bStep3A_negVHandle p), ⟨p1bStep3A_negVHandle p, hp, rfl⟩,
        by rw [p1bStep3A_negV4D_handle_eq, p1bStep3A_negVHandle_invol]⟩
  let toTh : ThickenedSurface4D b.p1bStep3A_negV :=
    { genus := g
      thickening := S.toThickened.thickening
      isCompact_thickening := S.toThickened.isCompact_thickening
      disjoint_K := S.toThickened.disjoint_K
      bdry_subset := b.p1bStep3A_negV_range ▸ S.toThickened.bdry_subset
      intSet := S.toThickened.intSet
      isOpen_intSet := S.toThickened.isOpen_intSet
      intSet_subset := S.toThickened.intSet_subset
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := S.toThickened.coreSurface_subset
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, -, rfl⟩
        have hEq : b.p1bStep3A_negV.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ =
            b.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ := by
          change b.map (p1bStep3A_negVAttaching _) = b.map _
          congr 1; apply Subtype.ext; apply Prod.ext; · rfl
          apply Subtype.ext; exact neg_zero
        dsimp only; rw [hEq]; exact S.toThickened.core_bdry_subset ⟨z, trivial, rfl⟩
      basisA := S.toThickened.basisB
      basisB := S.toThickened.basisA
      basisA_subset := S.toThickened.basisB_subset
      basisB_subset := S.toThickened.basisA_subset
      basis_pairwiseDisjoint := by
        intro x y hne
        let sw : Fin g ⊕ Fin g → Fin g ⊕ Fin g := Sum.swap
        have hne' : sw x ≠ sw y := fun h => hne (by cases x <;> cases y <;> simp [sw] at h ⊢ <;> exact h)
        have h := S.toThickened.basis_pairwiseDisjoint hne'
        cases x <;> cases y <;> simpa [sw] using h }
  refine
    { toThickened := toTh
      genus_pos := hg
      baseMap := S.baseMap ∘ p1bStep3A_negV4D
      baseOpenDom := p1bStep3A_negV4D ⁻¹' S.baseOpenDom
      isOpen_baseOpenDom := S.isOpen_baseOpenDom.preimage p1bStep3A_negV4D.continuous
      contMDiffOn_baseMap := S.contMDiffOn_baseMap.comp p1bStep3A_negV4D.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
      bij_fderiv_baseMap := fun x hx => by
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (p1bStep3A_negV4D x)) ∘ S.baseMap) (p1bStep3A_negV4D x) :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.baseMap (p1bStep3A_negV4D x))).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx)))).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (p1bStep3A_negV4D x)) ∘ S.baseMap) ∘ p1bStep3A_negV4D) x)
        rw [fderiv_comp x h1 p1bStep3A_negV4D.differentiableAt, p1bStep3A_negV4D.fderiv]
        exact (S.bij_fderiv_baseMap _ hx).comp p1bStep3A_negV4D_bijective
      base_subset_dom := by
        intro z hz; change p1bStep3A_negV4D z ∈ S.baseOpenDom
        exact S.base_subset_dom (hneg_pdb ▸ mem_image_of_mem _ hz)
      injOn_base := fun x hx y hy hEq =>
        p1bStep3A_negV4D_bijective.1 (S.injOn_base (hneg_pdb ▸ mem_image_of_mem _ hx)
          (hneg_pdb ▸ mem_image_of_mem _ hy) hEq)
      agrees_b := fun p => by
        change S.baseMap (p1bStep3A_negV4D (handleToEuc4 p.1)) = b.map (p1bStep3A_negVAttaching p)
        rw [p1bStep3A_negV4D_handle_eq, ← S.agrees_b (p1bStep3A_negVAttaching p)]; rfl
      torusMap := fun j => S.torusMap j ∘ p1bStep3A_torusSwapInv
      torusOpenDom := fun j => p1bStep3A_torusSwapDom ∩ p1bStep3A_torusSwapInv ⁻¹' S.torusOpenDom j
      isOpen_torusOpenDom := fun j =>
        p1bStep3A_torusSwapInv_contDiffOn.continuousOn.isOpen_inter_preimage
          isOpen_p1bStep3A_torusSwapDom (S.isOpen_torusOpenDom j)
      contMDiffOn_torusMap := fun j =>
        (S.contMDiffOn_torusMap j).comp
          (p1bStep3A_torusSwapInv_contDiffOn.contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2)
      bij_fderiv_torusMap := fun j x hx => by
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (p1bStep3A_torusSwapInv x)) ∘ S.torusMap j)
            (p1bStep3A_torusSwapInv x) :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.torusMap j (p1bStep3A_torusSwapInv x))).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hx.2)))).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ p1bStep3A_torusSwapInv x :=
          (p1bStep3A_torusSwapInv_contDiffOn.contDiffAt (isOpen_p1bStep3A_torusSwapDom.mem_nhds hx.1)).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (p1bStep3A_torusSwapInv x)) ∘ S.torusMap j) ∘ p1bStep3A_torusSwapInv) x)
        rw [fderiv_comp x h1 h2]
        exact (S.bij_fderiv_torusMap j _ hx.2).comp (p1bStep3A_torusSwapInv_bij_fderiv hx.1)
      torus_subset_dom := fun j z hz =>
        ⟨torusThickOpenDom_subset_p1bStep3A_torusSwapDom (modelPuncturedTorus4D_subset_openDom hz),
         S.torus_subset_dom j (p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D ▸ mem_image_of_mem _ hz)⟩
      injOn_torus := fun j x hx y hy hEq => by
        have h1 := S.injOn_torus j (p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D ▸ mem_image_of_mem _ hx)
          (p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D ▸ mem_image_of_mem _ hy) hEq
        have hdx := torusThickOpenDom_subset_p1bStep3A_torusSwapDom (modelPuncturedTorus4D_subset_openDom hx)
        have hdy := torusThickOpenDom_subset_p1bStep3A_torusSwapDom (modelPuncturedTorus4D_subset_openDom hy)
        rw [← p1bStep3A_torusSwapInv_invol hdx, ← p1bStep3A_torusSwapInv_invol hdy, h1]
      torus_pw_disjoint := fun j₁ j₂ hne => by
        simpa only [image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D] using S.torus_pw_disjoint hne
      seamParam := fun j => (S.seamParam j).trans p1bStep3A_swapPuncturedBdry
      seam_glue := fun j p => by
        have hp_eq : p1bStep3A_negV4D (handleToEuc4 (punctureSeamMap g hg j p)) =
            handleToEuc4 (punctureSeamMap g hg j (p1bStep3A_negVAttaching p)) := by
          rw [p1bStep3A_negV4D_handle_eq]; rfl
        have hv4 : ‖(p.1.2 : Euc2)‖ < 4 := (mem_closedBall_zero_iff.mp p.1.2.2).trans_lt (by norm_num)
        have h1 : (S.baseMap ∘ p1bStep3A_negV4D) (handleToEuc4 (punctureSeamMap g hg j p)) =
            S.torusMap j (torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
              (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 (-(p.1.2 : Euc2))) := by
          change S.baseMap (p1bStep3A_negV4D (handleToEuc4 (punctureSeamMap g hg j p))) = _
          rw [hp_eq, S.seam_glue j (p1bStep3A_negVAttaching p)]; rfl
        have h2 : (S.torusMap j ∘ p1bStep3A_torusSwapInv) (torusThickMap
            (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1 p.1.2.1) =
            S.torusMap j (torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
              (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 (-(p.1.2 : Euc2))) := by
          change S.torusMap j (p1bStep3A_torusSwapInv _) = _
          rw [p1bStep3A_torusSwapInv_torusThickMap
            (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.2)
            (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.2) hv4]
        exact h1.trans h2.symm
      base_inter_torus := fun j => by
        dsimp only [toTh]
        simp only [image_comp, hneg_pdb, hneg_seam j, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
        exact S.base_inter_torus j
      thickening_eq := by
        simp only [toTh, image_comp, hneg_pdb, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
        exact S.thickening_eq
      intSet_eq := by
        have hneg_int : p1bStep3A_negV4D '' (handleToEuc4 '' (handleInterior ∩
            {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) =
            handleToEuc4 '' (handleInterior ∩
            {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}) := by
          ext z; constructor
          · rintro ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩, rfl⟩
            refine ⟨p1bStep3A_negVHandle p, ⟨⟨hp1, ?_⟩, hp3⟩, (p1bStep3A_negV4D_handle_eq p).symm⟩
            change -(p.2 : Euc2) ∈ OpenD2; rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hp2
          · rintro ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩
            refine ⟨handleToEuc4 (p1bStep3A_negVHandle p), ⟨p1bStep3A_negVHandle p, ⟨⟨hp1, ?_⟩, hp3⟩, rfl⟩,
              by rw [p1bStep3A_negV4D_handle_eq, p1bStep3A_negVHandle_invol]⟩
            change -(p.2 : Euc2) ∈ OpenD2; rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hp2
        have hneg_so : ∀ j : Fin g,
            p1bStep3A_negV4D '' (handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})) =
            handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2}) := by
          intro j; ext z; constructor
          · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
            refine ⟨p1bStep3A_negVHandle p, ⟨hp1, ?_⟩, (p1bStep3A_negV4D_handle_eq p).symm⟩
            change -(p.2 : Euc2) ∈ OpenD2; rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hp2
          · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
            refine ⟨handleToEuc4 (p1bStep3A_negVHandle p), ⟨p1bStep3A_negVHandle p, ⟨hp1, ?_⟩, rfl⟩,
              by rw [p1bStep3A_negV4D_handle_eq, p1bStep3A_negVHandle_invol]⟩
            change -(p.2 : Euc2) ∈ OpenD2; rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hp2
        simp only [toTh, image_comp, hneg_int, hneg_so, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4DInt]
        exact S.intSet_eq
      coreSurface_eq := by
        have hneg_core : p1bStep3A_negV4D '' (handleToEuc4 '' (puncturedDiscBase g hg ∩
            {p : StandardHandle | (p.2 : Euc2) = 0})) =
            handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0}) := by
          ext z; constructor
          · rintro ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
            refine ⟨p1bStep3A_negVHandle p, ⟨hp1, ?_⟩, (p1bStep3A_negV4D_handle_eq p).symm⟩
            change -(p.2 : Euc2) = 0; rw [hp2, neg_zero]
          · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
            refine ⟨handleToEuc4 (p1bStep3A_negVHandle p), ⟨p1bStep3A_negVHandle p, ⟨hp1, ?_⟩, rfl⟩,
              by rw [p1bStep3A_negV4D_handle_eq, p1bStep3A_negVHandle_invol]⟩
            change -(p.2 : Euc2) = 0; rw [hp2, neg_zero]
        simp only [toTh, image_comp, hneg_core, p1bStep3A_torusSwapInv_image_modelPuncturedTorusCore]
        exact S.coreSurface_eq
      basisA_subset_bdry := fun j => by
        simp only [toTh, image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
        exact S.basisB_subset_bdry j
      basisB_subset_bdry := fun j => by
        simp only [toTh, image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
        exact S.basisA_subset_bdry j
      basisA_eq := fun j p => by
        change (S.toThickened.basisB j).map p = S.torusMap j (p1bStep3A_torusSwapInv (torusBasisAMap p))
        rw [p1bStep3A_torusSwapInv_basisA, S.basisB_eq]
      basisB_eq := fun j p => by
        change (S.toThickened.basisA j).map p = S.torusMap j (p1bStep3A_torusSwapInv (torusBasisBMap p))
        rw [p1bStep3A_torusSwapInv_basisB, S.basisA_eq] }

lemma SmoothModelSurfaceStage4D.p1bStep3A_swapAB_torusMap_extBasis {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool) {z : Euc4}
    (hlo : 0 < ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ < 2) :
    S.p1bStep3A_swapAB.torusMap j (extBasisModel4D side z) =
      S.torusMap j (extBasisModel4D (!side) z) := by
  change S.torusMap j (p1bStep3A_torusSwapInv (extBasisModel4D side z)) = _
  rw [p1bStep3A_torusSwapInv_extBasisModel4D side hlo hhi]

end TorusSwapAndSwapAB

/-! ## Section 2 — `extPolarCollarMap` Upgrade of `p1bStep3_oaiStage_to_smoothModelSurface` -/

section ExtCollarStageLift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p1bStep3A_complex_norm_le_two_mul {a b c : ℝ} (hc : 0 < c)
    (ha : |a| ≤ c / 8) (hb : |b| ≤ c / 4) : ‖(⟨a, b⟩ : ℂ)‖ ≤ 2 * c := by
  have ha2 : a * a ≤ (c / 8) ^ 2 := by
    have h1 : a ^ 2 ≤ (c / 8) ^ 2 := by rw [← sq_abs]; nlinarith only [ha, abs_nonneg a]
    nlinarith only [h1]
  have hb2 : b * b ≤ (c / 4) ^ 2 := by
    have h1 : b ^ 2 ≤ (c / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [hb, abs_nonneg b]
    nlinarith only [h1]
  have hsq : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 ≤ (2 * c) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change a * a + b * b ≤ (2 * c) ^ 2
    nlinarith only [ha2, hb2, sq_nonneg c]
  exact le_of_sq_le_sq hsq (by positivity)

set_option maxHeartbeats 600000 in
private lemma p1bStep3A_extPolarCollarMap_handle_bounds {η δ ρ Λ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hρ0 : 0 < ρ) (hρ_δ : ρ < δ / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    {u v : Euc2} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    let q := p1bStep3A_extPolarCollarMap η δ ρ Λ sgn (euc2ProdToEuc4 (u, v))
    ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 2 * ρ ∧
    (1 - η / 2 < ‖u‖ → 1 - η < ‖q.1‖) ∧
    (‖u‖ ≤ 1 - η / 8 → ‖q.1‖ ≤ 1 - η / 8) := by
  intro q
  have hδ8 : δ ≤ 1 / 8 := by linarith
  have hρ_rad : ρ < (1 - η / 2) / 2 := by linarith
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  by_cases hle : ‖u‖ ≤ 1 - δ / 2
  · have hq_eq : q = p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u, v)) :=
      p1bStep3A_extPolarCollarMap_eq_polar (by simpa using hle)
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu hv
    rw [hq_eq]
    refine ⟨hbd.1.trans hu, hbd.2.1, fun hgt => ?_, fun hle8 => hbd.1.trans hle8⟩
    rw [p1bStep3_polarCollarMap_eq_outer (by simpa using hgt)]
    have hch := p1bStep3_collarChi_mem_Icc η ‖u‖
    have hcos := Real.cos_le_one (v 1 / 8)
    have h1 : p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos]
    have hpos_r : 0 < ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) := by nlinarith
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
    nlinarith
  · have hgt : 1 - δ / 2 < ‖u‖ := lt_of_not_ge hle
    have hq_eq := p1bStep3A_extPolarCollarMap_eq_outer (ρ := ρ) (Λ := Λ) (sgn := sgn)
      hη0 hδ0 hδ_η hδ8 (z := euc2ProdToEuc4 (u, v))
      (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    dsimp only at hq_eq
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hq_eq
    have hc := p1bStep3A_extChi_mem_Icc δ ‖u‖
    have hχΛ_nn : 0 ≤ p1bStep3A_extChi δ ‖u‖ * Λ := mul_nonneg hc.1 hΛ0.le
    have hχΛ_le : p1bStep3A_extChi δ ‖u‖ * Λ ≤ 1 / 2 := by nlinarith [hc.1, hc.2, hΛ0, hΛ2]
    set amp := p1bStep3A_extAmp δ Λ ‖u‖
    have hamp_ge1 : 1 ≤ amp := by
      change 1 ≤ 1 + p1bStep3A_extChi δ ‖u‖ * Λ * (1 - ‖u‖); nlinarith [hχΛ_nn, hu]
    have hamp_le2 : amp ≤ 2 := by
      change 1 + p1bStep3A_extChi δ ‖u‖ * Λ * (1 - ‖u‖) ≤ 2; nlinarith [hχΛ_nn, hχΛ_le, hgt, hu, hδ8]
    have hcos_pos : (1 / 2 : ℝ) ≤ Real.cos (v 1 / 8) := by
      have hab : |v 1 / 8| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hsub := Real.one_sub_sq_div_two_le_cos (x := v 1 / 8)
      have hsq : (v 1 / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hab, abs_nonneg (v 1 / 8)]
      linarith
    have hcos_le1 : Real.cos (v 1 / 8) ≤ 1 := Real.cos_le_one _
    have hbase_le1 : (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ ≤ 1 := by
      nlinarith [hc.1, hc.2, hu]
    have hbase_ge : 1 - δ / 2 ≤ (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ := by
      nlinarith [hc.1, hc.2, hgt]
    set rn1 := (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ (v 1)).1
    have hrn1_eq : rn1 = (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ -
        ρ * amp * Real.cos (v 1 / 8) := rfl
    have hrn1_pos : 0 < rn1 := by
      have hmul : ρ * amp * Real.cos (v 1 / 8) ≤ ρ * amp :=
        mul_le_of_le_one_right (mul_nonneg hρ0.le (by linarith)) hcos_le1
      nlinarith [hρ0, hρ_δ, hamp_le2, hδ8]
    have hrn1_le1 : rn1 ≤ 1 := by
      have hmul : 0 ≤ ρ * amp * Real.cos (v 1 / 8) :=
        mul_nonneg (mul_nonneg hρ0.le (by linarith)) (by linarith)
      linarith
    have hq1_norm : ‖q.1‖ = rn1 := by
      change ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn (euc2ProdToEuc4 (u, v))).1‖ = rn1
      rw [hq_eq]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn1_pos.le (by linarith)),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
    have hq2_norm : ‖q.2‖ ≤ 2 * ρ := by
      change ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn (euc2ProdToEuc4 (u, v))).2‖ ≤ 2 * ρ
      rw [hq_eq]
      set re_v : ℝ := ρ / 8 * v 0
      set im_v : ℝ := sgn * (ρ * amp * Real.sin (v 1 / 8))
      have hre : |re_v| ≤ ρ / 8 := by
        dsimp only [re_v]; rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith
      have hsin : |Real.sin (v 1 / 8)| ≤ 1 / 8 := by
        calc |Real.sin (v 1 / 8)| ≤ |v 1 / 8| := Real.abs_sin_le_abs
          _ = |v 1| / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          _ ≤ 1 / 8 := by linarith
      have him : |im_v| ≤ ρ / 4 := by
        dsimp only [im_v]
        rw [abs_mul, hsgn, one_mul, abs_mul, abs_mul, abs_of_pos hρ0, abs_of_pos (by linarith)]
        have h1 : ρ * amp ≤ 2 * ρ := by nlinarith
        nlinarith [abs_nonneg (Real.sin (v 1 / 8))]
      exact p1bStep3A_complex_norm_le_two_mul hρ0 hre him
    refine ⟨hq1_norm.le.trans hrn1_le1, hq2_norm, fun _ => ?_, fun hle8 => by linarith⟩
    rw [hq1_norm, hrn1_eq]
    have hmul : ρ * amp * Real.cos (v 1 / 8) ≤ 2 * ρ := by
      have h1 : ρ * amp * Real.cos (v 1 / 8) ≤ ρ * amp :=
        mul_le_of_le_one_right (mul_nonneg hρ0.le (by linarith)) hcos_le1
      nlinarith
    linarith

set_option maxHeartbeats 2000000 in
/-- **`extPolarCollarMap` Upgrade of `p1bStep3_oaiStage_to_smoothModelSurface`**:
Given any positive-genus embedded OAI `FramedSurface r` inside `W` with `η, δ, Λ` satisfying
`0 < δ ≤ η / 8`, `0 < Λ ≤ 1 / 2`, produces `ρ_max > 0` and `ρ_tube > 0` such that for any
`0 < ρ_base < ρ_max`, any boundary `b` matching `p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn ∘ TW`,
builds a `SmoothModelSurfaceStage4D b` whose outer collar uses `p1bStep3A_extPolarCollarMap` verbatim
and whose `baseMap` & `torusMap` satisfy BOTH `p1bStep3A_rotSubStage_disj_oaiImage` and the exact
`extBasisModel4D` matching theorem `p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq`! -/
theorem p1bStep3A_oaiStage_to_smoothModelSurface_extCollar
    {K : Set M}
    (r : FramedSurface) (hne : r.sites.sites.Nonempty)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr_W : r.image ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace)
      (U_surf : Set r.sites.ambientSurface) (ρ_max ρ_tube : ℝ),
      ⇑e_r = r.chart ∧ r.sites.surface ⊆ U_surf ∧
      U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W ∧
      0 < ρ_max ∧ 0 < ρ_tube ∧ 2 * ρ_max ≤ ρ_tube ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (g : ℕ) (e : Fin g ≃ r.sites.sites)
            (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g),
            let ρ_tor := ρ_base / 8
            let lam_tor := 2 * Real.pi * ρ_tor
            S.toThickened.thickening ⊆ Φ '' W ∧
            S.toThickened.thickening ⊆ Φ '' (r.chart '' (r.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∧
            (∀ y ∈ S.toThickened.thickening,
              y ∈ Φ '' (r.chart '' ((r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
                ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.attachingBoundary.chart (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            (∀ (j : Fin g) (t : twoTorus) (w : ℂ),
              t ∈ puncturedTorus →
              Φ (r.chart (r.sites.torusInclusion (e j).1 t, w)) ∈ S.toThickened.thickening →
              ‖w‖ < ρ_tube → ‖w‖ ≤ ρ_tor) ∧
            (∀ (j : Fin g) (η_next : ℝ), 0 < η_next →
              ∀ p : attachingRegion,
                let u' : Euc 2 := (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam_tor
                  (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1
                (S.toThickened.basisA (j.cast hG.symm)).map p =
                  Φ (r.chart (r.sites.outletChart (e j).1 .first 1
                    (p1bStep3_polarCollarMap η_next ρ_tor sgn (euc2ProdToEuc4 (u', p.1.2.1))))) ∧
                (S.toThickened.basisB (j.cast hG.symm)).map p =
                  Φ (r.chart (r.sites.outletChart (e j).1 .second 1
                    (p1bStep3_polarCollarMap η_next ρ_tor (-sgn) (euc2ProdToEuc4 (u', p.1.2.1)))))) ∧
            (∀ (j : Fin g) (z : Euc4),
              S.torusMap (j.cast hG.symm) z =
                Φ (r.chart (Prod.map (r.sites.torusInclusion (e j).1) id
                  (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn z)))) ∧
            (∃ η_col : ℝ, 0 < η_col ∧ η_col ≤ δ / 4 ∧
              ∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
                S.baseMap (handleToEuc4 p) =
                  Φ (r.attachingBoundary.chart (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            (∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
              ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.sites.planeChartSource ∧
                let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
                q.1 ∈ r.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
                S.baseMap (handleToEuc4 p) = Φ (r.chart (r.sites.thickenedBase q))) ∧
            (∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
              ∃ (s_t : r.sites.sites) (t : twoTorus),
                t ∈ puncturedTorus ∧
                let v := torusThickInvV z
                let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
                ‖w‖ ≤ ρ_base / 4 ∧
                S.torusMap j z = Φ (r.chart (r.sites.torusInclusion s_t.1 t, w))) := by
  classical
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let C := r.sites
  let _instF : Fintype C.sites := C.finite.fintype
  let g := Fintype.card C.sites
  have hg : 1 ≤ g := by
    have : Nonempty C.sites := hne.to_subtype
    exact Fintype.card_pos
  let e : Fin g ≃ C.sites := (Fintype.equivFin C.sites).symm
  obtain ⟨e_r, U_surf, O_base, O_tor, ρ_tube, _hzero_src, he_dif, he_eq,
    _hU_open, hU_sub, hρ_tube_pos, htube_sub,
    hOb_open, hOb_pd, hOb_chart, hOb_surf,
    hOt_open, hOt_pt, hOt_chart, hOt_surf⟩ := p1bStep3_oai_stage_openTube r hWo hr_W
  let ρ_max : ℝ := min (δ / 8) (min (1 / (4 * C_η)) (min ((1 - η / 2) / 2) (min (ρ_tube / 4) (1 / (2 * Real.pi)))))
  have hρ_max_pos : 0 < ρ_max := by
    dsimp only [ρ_max]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity) (by positivity))))
  have h2ρ_le : 2 * ρ_max ≤ ρ_tube := by
    have : ρ_max ≤ ρ_tube / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  refine ⟨e_r, U_surf, ρ_max, ρ_tube, he_eq, hU_sub, htube_sub, hρ_max_pos, hρ_tube_pos, h2ρ_le,
    fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
  have hρ_δ : ρ_base < δ / 8 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρC : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base ≤ 1 / (4 * C_η) := le_of_lt (lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : ρ_base * C_η ≤ (1 / (4 * C_η)) * C_η := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : (1 / (4 * C_η)) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    linarith
  have hρ_rad : ρ_base < (1 - η / 2) / 2 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_tube4 : ρ_base < ρ_tube / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let ρ_tor : ℝ := ρ_base / 8
  have hρ_tor_eq : ρ_tor = ρ_base / 8 := rfl
  have hρ_tor_pos : 0 < ρ_tor := by dsimp [ρ_tor]; positivity
  have hρ_tor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    rw [hρ_tor_eq]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam_tor := by dsimp [lam_tor]; positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_tor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Site centers & radii in `Euc2`:
  let u_s : Fin g → Euc2 := fun j => euc2ToComplex_A9.symm (e j).1.center
  let δ_s : Fin g → ℝ := fun j => (e j).1.radius
  have hδ0_s : ∀ j, 0 < δ_s j := fun j => (e j).1.radius_pos
  have hu_in : ∀ j, ‖u_s j‖ + δ_s j < 1 := fun j => by
    have h1 := hη_sites (e j).1 (e j).2
    have h2 : ‖u_s j‖ = ‖(e j).1.center‖ := LinearIsometryEquiv.norm_map _ _
    linarith [hδ0_s j]
  have hu_disj : Pairwise fun j₁ j₂ : Fin g => δ_s j₁ + δ_s j₂ < ‖u_s j₁ - u_s j₂‖ := by
    intro j₁ j₂ hne_j
    have hne_p : (e j₁).1 ≠ (e j₂).1 := fun h => hne_j (e.injective (Subtype.ext h))
    have hdisj := C.disjoint (e j₁).2 (e j₂).2 hne_p
    by_contra hle; push Not at hle
    have hdist : ‖(e j₁).1.center - (e j₂).1.center‖ ≤ δ_s j₁ + δ_s j₂ := by
      have : ‖u_s j₁ - u_s j₂‖ = ‖(e j₁).1.center - (e j₂).1.center‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      linarith
    have hδ1 := hδ0_s j₁; have hδ2 := hδ0_s j₂
    let t : ℝ := δ_s j₁ / (δ_s j₁ + δ_s j₂)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    let z_mid : ℂ := ((1 - t : ℝ) : ℂ) * (e j₁).1.center + (t : ℂ) * (e j₂).1.center
    have hinv_norm : ∀ (q : ScaledDisk) (z : ℂ), ‖q.inverse.parametrize z‖ = ‖z - q.center‖ / q.radius := fun q z => by
      have h1 : q.inverse.parametrize z = (q.radius⁻¹ : ℝ) • (z - q.center) := by
        change (-q.radius⁻¹) • q.center + q.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr q.radius_pos.le), div_eq_inv_mul]
    have hz1 : z_mid ∈ (e j₁).1.doubleDisk := by
      rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem, hinv_norm, div_le_iff₀ hδ1]
      have hdiff : z_mid - (e j₁).1.center = (t : ℂ) * ((e j₂).1.center - (e j₁).1.center) := by
        dsimp only [z_mid]; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_sub_rev]
      have h1 : t * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ δ_s j₁ := by
        calc t * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ t * (δ_s j₁ + δ_s j₂) := mul_le_mul_of_nonneg_left hdist ht0
          _ = δ_s j₁ := by dsimp [t]; field_simp [(by linarith : δ_s j₁ + δ_s j₂ ≠ 0)]
      linarith
    have hz2 : z_mid ∈ (e j₂).1.doubleDisk := by
      rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem, hinv_norm, div_le_iff₀ hδ2]
      have hdiff : z_mid - (e j₂).1.center = ((1 - t : ℝ) : ℂ) * ((e j₁).1.center - (e j₂).1.center) := by
        dsimp only [z_mid]; push_cast; ring
      have ht1 : 0 ≤ 1 - t := by dsimp only [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1]
      have h1 : (1 - t) * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ δ_s j₂ := by
        calc (1 - t) * ‖(e j₁).1.center - (e j₂).1.center‖ ≤ (1 - t) * (δ_s j₁ + δ_s j₂) :=
              mul_le_mul_of_nonneg_left hdist ht1
          _ = δ_s j₂ := by dsimp [t]; field_simp [(by linarith : δ_s j₁ + δ_s j₂ ≠ 0)]; ring
      linarith
    exact Set.disjoint_left.mp hdisj hz1 hz2
  -- Base map using `p1bStep3A_extPolarCollarMap`:
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW z)
  let F : Euc4 → M := fun z => Φ (r.chart (C.thickenedBase (baseCoord z)))
  let torusMap : Fin g → Euc4 → M := fun j z =>
    Φ (r.chart (Prod.map (C.torusInclusion (e j).1) id (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn z)))
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3A_extPolarCollarMap_contDiff_bij_inj hη0 hη1 hδ0 hδ_η hρ0 hρ_δ hΛ0 hΛ2 hsgn hC_pos hC_bd hρC
  let U_pol : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + 1 / 4 ∧ |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hbc_cd : ContDiffOn ℝ ∞ baseCoord U_pol :=
    hpol_cd.comp hTW_cd.contDiffOn fun z hz => by
      exact ⟨by rw [hTW_norm]; exact hz.1, by rw [hTW_snd]; exact hz.2⟩
  have hbc_bij : ∀ z ∈ U_pol, Function.Bijective (fderiv ℝ baseCoord z) := fun z hz => by
    have hTW_in : TW z ∈ U_pol := ⟨by rw [hTW_norm]; exact hz.1, by rw [hTW_snd]; exact hz.2⟩
    have h1 := (hpol_cd.contDiffAt (hU_pol_open.mem_nhds hTW_in)).differentiableAt (by simp)
    have h2 := hTW_cd.differentiable (by simp) z
    change Function.Bijective (fderiv ℝ (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn ∘ TW) z)
    rw [fderiv_comp z h1 h2]
    exact (hpol_bij (TW z) hTW_in).comp (hTW_bij z)
  let UF : Set Euc4 := U_pol ∩ baseCoord ⁻¹' (O_base ×ˢ ball (0 : ℂ) ρ_tube)
  have hUF_open : IsOpen UF :=
    hbc_cd.continuousOn.isOpen_inter_preimage hU_pol_open (hOb_open.prod isOpen_ball)
  -- Inner agreement: on `‖u‖ ≤ 1 - η / 2`, `extPolarCollarMap` equals inner `polarCollarMap`!
  have hbc_inner : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 →
      baseCoord z = (euc2ToComplex_A9 (euc4ToEuc2Prod z).1,
        ⟨(ρ_base / 8) * (euc4ToEuc2Prod z).2 0, sgn * ((ρ_base / 8) * (euc4ToEuc2Prod z).2 1)⟩) := fun z hle => by
    dsimp only [baseCoord]
    rw [hTW_id z hle, p1bStep3A_extPolarCollarMap_eq_polar (by linarith), p1bStep3_polarCollarMap_eq_inner hle]
  let baseDomSet : Set StandardHandle := {p : StandardHandle | ∀ j : Fin g, δ_s j ≤ ‖(p.1 : Euc2) - u_s j‖}
  have hbase_to_pd : ∀ p ∈ baseDomSet, (baseCoord (handleToEuc4 p)).1 ∈ C.puncturedDisk ∧
      ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by
    intro p hp
    have hu_le : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have htw_u : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ = ‖(p.1 : Euc2)‖ := by
      rw [hTW_norm]; simp [handleToEuc4]
    have htw_v : (euc4ToEuc2Prod (TW (handleToEuc4 p))).2 = (p.2 : Euc2) := by
      rw [hTW_snd]; simp [handleToEuc4]
    have hbd := p1bStep3A_extPolarCollarMap_handle_bounds hη0 hη1 hδ0 hδ_η hρ0 hρ_δ hΛ0 hΛ2 hsgn
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by linarith) (by rw [htw_v]; exact hv_le)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
    refine ⟨⟨mem_closedUnitDisk_iff.mpr hbd.1, ?_⟩, hbd.2.1⟩
    intro hmem_u
    rcases mem_iUnion₂.mp hmem_u with ⟨q, hq, hmem_open⟩
    let j := e.symm ⟨q, hq⟩
    have hqj : (e j).1 = q := by simp [j]
    have hdist_lt : ‖(baseCoord (handleToEuc4 p)).1 - (e j).1.center‖ < δ_s j := by
      rw [← hqj] at hmem_open
      rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hmem_open
      have hinv : (e j).1.inverse.parametrize (baseCoord (handleToEuc4 p)).1 =
          ((e j).1.radius⁻¹ : ℝ) • ((baseCoord (handleToEuc4 p)).1 - (e j).1.center) := by
        change (-(e j).1.radius⁻¹) • (e j).1.center + (e j).1.radius⁻¹ • (baseCoord (handleToEuc4 p)).1 = _
        rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0_s j).le)] at hmem_open
      have := mul_lt_mul_of_pos_left hmem_open (hδ0_s j)
      rwa [← mul_assoc, mul_inv_cancel₀ (hδ0_s j).ne', one_mul, mul_one] at this
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2
    · have hbc : (baseCoord (handleToEuc4 p)).1 = euc2ToComplex_A9 (p.1 : Euc2) := by
        rw [hbc_inner (handleToEuc4 p) (by simp [handleToEuc4, hle])]; simp [handleToEuc4]
      rw [hbc] at hdist_lt
      have h2 : ‖euc2ToComplex_A9 (p.1 : Euc2) - (e j).1.center‖ = ‖(p.1 : Euc2) - u_s j‖ := by
        rw [← LinearIsometryEquiv.norm_map euc2ToComplex_A9, map_sub]
        dsimp only [u_s]; rw [LinearIsometryEquiv.apply_symm_apply]
      linarith [hp j]
    · have hgt : 1 - η < ‖(baseCoord (handleToEuc4 p)).1‖ := hbd.2.2.1 (by rw [htw_u]; exact lt_of_not_ge hle)
      have htri : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ ‖(e j).1.center‖ + ‖(baseCoord (handleToEuc4 p)).1 - (e j).1.center‖ := by
        calc ‖(baseCoord (handleToEuc4 p)).1‖ = ‖(e j).1.center + ((baseCoord (handleToEuc4 p)).1 - (e j).1.center)‖ := by ring_nf
          _ ≤ ‖(e j).1.center‖ + ‖(baseCoord (handleToEuc4 p)).1 - (e j).1.center‖ := norm_add_le _ _
      linarith [hη_sites (e j).1 (e j).2, hδ0_s j]
  have hbase_src : ∀ p ∈ baseDomSet, C.thickenedBase (baseCoord (handleToEuc4 p)) ∈ e_r.source ∩ r.chart ⁻¹' W := by
    intro p hp
    have hpd := hbase_to_pd p hp
    exact htube_sub ⟨hOb_surf (mem_image_of_mem C.planeInclusion (hOb_pd hpd.1)),
      mem_ball_zero_iff.mpr (by change ‖(baseCoord (handleToEuc4 p)).2‖ < ρ_tube; linarith [hpd.2, hρ_tube4])⟩
  have hF_reg : ∀ z ∈ UF, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z ⟨hz_pol, hz_ob, hz_ball⟩
    have htb_mem : C.thickenedBase (baseCoord z) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hOb_surf (mem_image_of_mem C.planeInclusion hz_ob), hz_ball⟩
    have hld_tb : LocalDiffeoAt (r.chart ∘ C.thickenedBase) (baseCoord z) := by
      have h1 : LocalDiffeoAt C.thickenedBase (baseCoord z) :=
        (C.diffeoOn_planeInclusion.localDiffeoAt _ (hOb_chart hz_ob)).prodMap (LocalDiffeoAt.id _)
      have h2 : LocalDiffeoAt r.chart (C.thickenedBase (baseCoord z)) := by
        rw [← he_eq]; exact he_dif.localDiffeoAt _ htb_mem.1
      exact h1.join h2
    obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hld_tb
    have hcomp_cd : ContDiffAt ℝ ∞ ((r.chart ∘ C.thickenedBase) ∘ baseCoord) z :=
      hmid_cd.comp z (hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz_pol))
    have hcomp_bij : Function.Bijective (fderiv ℝ ((r.chart ∘ C.thickenedBase) ∘ baseCoord) z) := by
      rw [fderiv_comp z (hmid_cd.differentiableAt (by simp))
        ((hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz_pol)).differentiableAt (by simp))]
      exact hmid_bij.comp (hbc_bij z hz_pol)
    exact p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij htb_mem.2
  have hF_dom : handleToEuc4 '' baseDomSet ⊆ UF := by
    rintro _ ⟨p, hp, rfl⟩
    have hu1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hv1 : |(p.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hpd := hbase_to_pd p hp
    refine ⟨⟨by simp [handleToEuc4]; linarith, by simp [handleToEuc4]; linarith⟩,
      hOb_pd hpd.1, mem_ball_zero_iff.mpr (by linarith [hpd.2, hρ_tube4])⟩
  have hF_inj : Set.InjOn F (handleToEuc4 '' baseDomSet) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hm1 := hbase_src p₁ hp₁; have hm2 := hbase_src p₂ hp₂
    have h1 := hΦ_inj hm1.2 hm2.2 hEq
    have h2 : C.thickenedBase (baseCoord (handleToEuc4 p₁)) = C.thickenedBase (baseCoord (handleToEuc4 p₂)) :=
      e_r.injOn hm1.1 hm2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h2_snd := congrArg Prod.snd h2
    have h3 : baseCoord (handleToEuc4 p₁) = baseCoord (handleToEuc4 p₂) :=
      Prod.ext (C.diffeoOn_planeInclusion.injOn (C.puncturedDisk_subset_chart (hbase_to_pd p₁ hp₁).1)
        (C.puncturedDisk_subset_chart (hbase_to_pd p₂ hp₂).1) (congrArg Prod.fst h2)) h2_snd
    have hdom_tw : ∀ p : StandardHandle,
        TW (handleToEuc4 p) ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := fun p => by
      refine ⟨by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2, ?_⟩
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)]
    exact hTW_inj (hpol_inj (hdom_tw p₁) (hdom_tw p₂) h3)
  have hF_K : Disjoint (F '' (handleToEuc4 '' baseDomSet)) K :=
    hW_K.mono_left (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact mem_image_of_mem Φ (hbase_src p hp).2)
  have hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p := fun p => by
    rw [hb_eq p, r.attachingBoundary_eq]; rfl
  -- Torus open domains, regularity, injectivity, seam gluing (identical to `p1bStep3_oaiStage_to_smoothModelSurface`):
  let pinched := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn
  have hpinched_cont : ContinuousOn pinched torusThickOpenDom := by
    intro z₀ hz₀
    obtain ⟨L, hL_cd, _, hL_eq⟩ := p1bStep3_oaiTorusPinchedMapSigned_localLift hlam0 hlam1 hρ_tor_pos hsgn hz₀
    exact ((continuous_torusParam.prodMap continuous_id).continuousAt.comp hL_cd.continuousAt
      |>.congr (hL_eq.mono fun _ h => h)).continuousWithinAt
  let torusOpenDom : Fin g → Set Euc4 := fun _ => torusThickOpenDom ∩ pinched ⁻¹' (O_tor ×ˢ ball (0 : ℂ) ρ_tube)
  have htor_open : ∀ j, IsOpen (torusOpenDom j) := fun _ =>
    hpinched_cont.isOpen_inter_preimage isOpen_torusThickOpenDom (hOt_open.prod isOpen_ball)
  have htor_reg : ∀ j, ∀ z ∈ torusOpenDom j,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z) := by
    intro j z₀ ⟨hz_dom, hz_ot, hz_ball⟩
    obtain ⟨L, hL_cd, hL_bij, hL_eq⟩ := p1bStep3_oaiTorusPinchedMapSigned_localLift hlam0 hlam1 hρ_tor_pos hsgn hz_dom
    have hL0 : Prod.map torusParam id (L z₀) = pinched z₀ := hL_eq.self_of_nhds
    have hmem_src : Prod.map (C.torusInclusion (e j).1) id (pinched z₀) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hOt_surf (e j).1 (e j).2 (mem_image_of_mem _ hz_ot), hz_ball⟩
    let Tmid : complexTwoSpace → complexTwoSpace := r.chart ∘ Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id
    have hTmid_ld : LocalDiffeoAt Tmid (L z₀) := by
      have h1 : LocalDiffeoAt (C.torusInclusion (e j).1 ∘ torusParam) (L z₀).1 :=
        (localDiffeoAt_torusParam (L z₀).1).join
          ((C.diffeoOn_torusInclusion (e j).2).localDiffeoAt _ (by
            have : torusParam (L z₀).1 = (pinched z₀).1 := congrArg Prod.fst hL0
            rw [this]; exact hOt_chart hz_ot))
      have h3 : LocalDiffeoAt r.chart (Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id (L z₀)) := by
        have hEq_pt : Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id (L z₀) =
            Prod.map (C.torusInclusion (e j).1) id (pinched z₀) := by rw [← hL0]; rfl
        rw [← he_eq, hEq_pt]; exact he_dif.localDiffeoAt _ hmem_src.1
      exact (h1.prodMap (LocalDiffeoAt.id _)).join h3
    obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hTmid_ld
    have hcomp_cd : ContDiffAt ℝ ∞ (Tmid ∘ L) z₀ := hmid_cd.comp z₀ hL_cd
    have hcomp_bij : Function.Bijective (fderiv ℝ (Tmid ∘ L) z₀) := by
      rw [fderiv_comp z₀ (hmid_cd.differentiableAt (by simp)) (hL_cd.differentiableAt (by simp))]
      exact hmid_bij.comp hL_bij
    have hTmid_W : Tmid (L z₀) ∈ W := by
      have : Tmid (L z₀) = r.chart (Prod.map (C.torusInclusion (e j).1) id (pinched z₀)) := by
        dsimp only [Tmid]; rw [← hL0]; rfl
      rw [this]; exact hmem_src.2
    have hres := p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij hTmid_W
    have hev : torusMap j =ᶠ[𝓝 z₀] Φ ∘ (Tmid ∘ L) := hL_eq.mono fun z hz => by
      change Φ (r.chart (Prod.map (C.torusInclusion (e j).1) id (pinched z))) =
        Φ (r.chart (Prod.map (C.torusInclusion (e j).1 ∘ torusParam) id (L z)))
      dsimp only [pinched]; rw [← hz]; rfl
    refine ⟨hres.1.congr_of_eventuallyEq hev, ?_⟩
    have hev_c : (chartAt Euc4 (torusMap j z₀) ∘ torusMap j) =ᶠ[𝓝 z₀]
        (chartAt Euc4 ((Φ ∘ (Tmid ∘ L)) z₀) ∘ (Φ ∘ (Tmid ∘ L))) := by
      rw [hev.self_of_nhds]; exact hev.mono fun z hz => congrArg _ hz
    rw [hev_c.fderiv_eq]; exact hres.2
  have htor_norm_le : ∀ z ∈ modelPuncturedTorus4D, ‖(pinched z).2‖ ≤ ρ_tor := by
    rintro _ ⟨⟨q, v⟩, ⟨_, -⟩, rfl⟩
    dsimp only [pinched, p1bStep3_oaiTorusPinchedMapSigned]
    rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp q.1.2)
      (mem_sphere_zero_iff_norm.mp q.2.2) (mem_closedBall_zero_iff.mp v.2),
      p1bStep3_normalSign_norm hsgn, norm_smul, Real.norm_of_nonneg hρ_tor_pos.le,
      LinearIsometryEquiv.norm_map]
    nlinarith [mem_closedBall_zero_iff.mp v.2, hρ_tor_pos]
  have htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j := by
    rintro j z hz
    have hz_pt : (pinched z).1 ∈ puncturedTorus := by
      rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
      exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
    refine ⟨modelPuncturedTorus4D_subset_openDom hz, hOt_pt hz_pt, mem_ball_zero_iff.mpr ?_⟩
    linarith [htor_norm_le z hz, hρ_tor_eq, hρ_tube4]
  have htor_src : ∀ j, ∀ z ∈ modelPuncturedTorus4D,
      Prod.map (C.torusInclusion (e j).1) id (pinched z) ∈ e_r.source ∩ r.chart ⁻¹' W := fun j z hz =>
    htube_sub ⟨hOt_surf (e j).1 (e j).2 (mem_image_of_mem _ (htor_dom j hz).2.1), (htor_dom j hz).2.2⟩
  have htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D := by
    intro j z₁ hz₁ z₂ hz₂ hEq
    have h1 := hΦ_inj (htor_src j z₁ hz₁).2 (htor_src j z₂ hz₂).2 hEq
    have h2 : Prod.map (C.torusInclusion (e j).1) id (pinched z₁) =
        Prod.map (C.torusInclusion (e j).1) id (pinched z₂) :=
      e_r.injOn (htor_src j z₁ hz₁).1 (htor_src j z₂ hz₂).1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h2_snd := congrArg Prod.snd h2
    have h3 : pinched z₁ = pinched z₂ := Prod.ext
      ((C.torusInclusion_eq (e j).2 (e j).2 (hOt_chart (htor_dom j hz₁).2.1)
        (hOt_chart (htor_dom j hz₂).2.1) (congrArg Prod.fst h2)).2) h2_snd
    exact p1bStep3_oaiTorusPinchedMapSigned_injOn hlam0 hlam1 hρ_tor_pos hsgn hz₁ hz₂ h3
  have htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D) := by
    intro j₁ j₂ hne_j; rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := hΦ_inj (htor_src j₂ z₂ hz₂).2 (htor_src j₁ z₁ hz₁).2 hEq
    have h2 : Prod.map (C.torusInclusion (e j₂).1) id (pinched z₂) =
        Prod.map (C.torusInclusion (e j₁).1) id (pinched z₁) :=
      e_r.injOn (htor_src j₂ z₂ hz₂).1 (htor_src j₁ z₁ hz₁).1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hp := (C.torusInclusion_eq (e j₂).2 (e j₁).2 (hOt_chart (htor_dom j₂ hz₂).2.1)
      (hOt_chart (htor_dom j₁ hz₁).2.1) (congrArg Prod.fst h2)).1
    exact hne_j (e.injective (Subtype.ext hp.symm))
  have htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K := fun j =>
    hW_K.mono_left (by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem Φ (htor_src j z hz).2)
  let seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry) := fun _ => modelPuncturedTorusSeamHomeo
  have hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u_s j + δ_s j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u_s j + δ_s j • (p.1.1 : Euc2)‖ ≤ ‖u_s j‖ + ‖δ_s j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u_s j‖ + δ_s j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0_s j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1 (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro j p
    let u_pt : Euc 2 := u_s j + δ_s j • (p.1.1 : Euc2)
    have hu_lt : ‖u_pt‖ ≤ 1 - η / 2 := by
      have h1 : ‖u_pt‖ ≤ ‖u_s j‖ + δ_s j := by
        calc ‖u_pt‖ ≤ ‖u_s j‖ + ‖δ_s j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u_s j‖ + δ_s j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0_s j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have h2 := hη_sites (e j).1 (e j).2
      have h3 : ‖u_s j‖ = ‖(e j).1.center‖ := LinearIsometryEquiv.norm_map _ _
      linarith [hδ0_s j]
    have hbc_pt : baseCoord (euc2ProdToEuc4 (u_pt, p.1.2.1)) =
        (euc2ToComplex_A9 u_pt, ⟨ρ_tor * p.1.2.1 0, sgn * (ρ_tor * p.1.2.1 1)⟩) := by
      rw [hbc_inner _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_lt)]; simp [ρ_tor]
    have heuc_par : euc2ToComplex_A9 u_pt = (e j).1.parametrize (euc2ToComplex_A9 p.1.1.1) := by
      dsimp only [u_pt, u_s, δ_s, ScaledDisk.parametrize]
      rw [map_add, LinearIsometryEquiv.apply_symm_apply, map_smul]
    have hunit : euc2ToComplex_A9 p.1.1.1 ∈ unitCircleSet :=
      mem_unitCircleSet.mpr (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp p.2)
    have hseam_eq := p1bStep3_oaiTorusPinchedMapSigned_seam lam_tor ρ_tor sgn
      (mem_sphere_zero_iff_norm.mp p.2) (mem_closedBall_zero_iff.mp p.1.2.2)
    have hsp_eq : (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1 = chordS1 ((1 / 4 : ℝ) * p.1.1.1 0) ∧
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 = chordS1 ((1 / 4 : ℝ) * p.1.1.1 1) :=
      Prod.mk.inj (modelPuncturedTorusSeamHomeo_apply ⟨p.1.1.1, p.2⟩)
    dsimp only [F, torusMap, handleToEuc4]
    rw [hbc_pt, hsp_eq.1, hsp_eq.2]
    change Φ (r.chart (C.planeInclusion (euc2ToComplex_A9 u_pt), _)) =
      Φ (r.chart (Prod.map (C.torusInclusion (e j).1) id
        (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn (torusThickMap _ _ p.1.2.1))))
    have hq_norm : ‖(1 / 4 : ℝ) • p.1.1.1‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have hsp_match : torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1 =
        torusThickMap (chordPairA3 ((1 / 4 : ℝ) • p.1.1.1) hq_norm).1.1
          (chordPairA3 ((1 / 4 : ℝ) • p.1.1.1) hq_norm).2.1 p.1.2.1 := rfl
    rw [hsp_match, hseam_eq, heuc_par, C.circle_identification (e j).2 hunit]; rfl
  have hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' baseDomSet)) ∩ (torusMap j '' modelPuncturedTorus4D) =
        F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u_s j‖ = δ_s j}) := by
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨z, hz, hEq⟩⟩
      have hm1 := hbase_src p hp; have hm2 := htor_src j z hz
      have h1 := hΦ_inj hm2.2 hm1.2 hEq
      have h2 : Prod.map (C.torusInclusion (e j).1) id (pinched z) = C.thickenedBase (baseCoord (handleToEuc4 p)) :=
        e_r.injOn hm2.1 hm1.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have hz_pt : (pinched z).1 ∈ puncturedTorus := by
        rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
        exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
      obtain ⟨x, hx_u, hx_base, _⟩ := C.exists_circle_coordinates (e j).2
        (hbase_to_pd p hp).1.2 hz_pt (congrArg Prod.fst h2).symm
      have hnorm_lt : ‖(baseCoord (handleToEuc4 p)).1‖ < 1 - η := by
        rw [hx_base, ScaledDisk.parametrize]
        calc ‖(e j).1.center + (e j).1.radius • x‖ ≤ ‖(e j).1.center‖ + ‖(e j).1.radius • x‖ := norm_add_le _ _
          _ = ‖(e j).1.center‖ + (e j).1.radius := by rw [norm_smul, Real.norm_of_nonneg (hδ0_s j).le,
              mem_unitCircleSet.mp hx_u, mul_one]
          _ < 1 - η := by linarith [hη_sites (e j).1 (e j).2, hδ0_s j]
      have hp_le : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2 := by
        by_contra hgt; push Not at hgt
        have hbd := p1bStep3A_extPolarCollarMap_handle_bounds hη0 hη1 hδ0 hδ_η hρ0 hρ_δ hΛ0 hΛ2 hsgn
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        linarith [hbd.2.2.1 (by rw [hTW_norm]; simpa [handleToEuc4] using hgt)]
      have hbc1 : (baseCoord (handleToEuc4 p)).1 = euc2ToComplex_A9 (p.1 : Euc2) := by
        rw [hbc_inner (handleToEuc4 p) (by simp [handleToEuc4, hp_le])]; simp [handleToEuc4]
      refine ⟨handleToEuc4 p, ⟨p, ?_, rfl⟩, rfl⟩
      show ‖(p.1 : Euc2) - u_s j‖ = δ_s j
      rw [← LinearIsometryEquiv.norm_map euc2ToComplex_A9, map_sub, ← hbc1, hx_base]
      dsimp only [u_s, ScaledDisk.parametrize]
      rw [LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hδ0_s j).le, mem_unitCircleSet.mp hx_u, mul_one]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp_dom : p ∈ baseDomSet := fun l => by
        by_cases hlj : l = j
        · subst hlj; exact le_of_eq hp.symm
        · have hsep := hu_disj hlj
          have htri : ‖u_s l - u_s j‖ ≤ ‖(p.1 : Euc2) - u_s l‖ + ‖(p.1 : Euc2) - u_s j‖ := by
            calc ‖u_s l - u_s j‖ = ‖(u_s l - (p.1 : Euc2)) + ((p.1 : Euc2) - u_s j)‖ := by abel_nf
              _ ≤ ‖u_s l - (p.1 : Euc2)‖ + ‖(p.1 : Euc2) - u_s j‖ := norm_add_le _ _
              _ = ‖(p.1 : Euc2) - u_s l‖ + ‖(p.1 : Euc2) - u_s j‖ := by rw [norm_sub_rev]
          have hp_eq : ‖(p.1 : Euc2) - u_s j‖ = δ_s j := hp
          linarith
      refine ⟨⟨handleToEuc4 p, ⟨p, hp_dom, rfl⟩, rfl⟩, ?_⟩
      let w_u : Euc 2 := (δ_s j)⁻¹ • ((p.1 : Euc2) - u_s j)
      have hw_norm : ‖w_u‖ = 1 := by
        dsimp only [w_u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0_s j).le), hp,
          inv_mul_cancel₀ (hδ0_s j).ne']
      let p_att : attachingRegion := ⟨(⟨w_u, mem_closedBall_zero_iff.mpr hw_norm.le⟩, p.2),
        mem_sphere_zero_iff_norm.mpr hw_norm⟩
      have hp_eq : (⟨u_s j + δ_s j • (p_att.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u_s j + δ_s j • (p_att.1.1 : Euc2)‖ ≤ ‖u_s j‖ + ‖δ_s j • (p_att.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u_s j‖ + δ_s j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0_s j),
                mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p_att.1.2) = p := by
        apply Prod.ext
        · apply Subtype.ext; change u_s j + δ_s j • ((δ_s j)⁻¹ • ((p.1 : Euc2) - u_s j)) = p.1
          rw [smul_smul, mul_inv_cancel₀ (hδ0_s j).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp_eq, hseam_glue j p_att]
      exact ⟨_, ⟨((seamParam j ⟨p_att.1.1.1, p_att.2⟩).1, p_att.1.2),
        ⟨(seamParam j ⟨p_att.1.1.1, p_att.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
  have hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u_s j‖ = δ_s j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W_m : Set M, IsOpen W_m ∧ F (handleToEuc4 p) ∈ W_m ∧
        W_m ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ_s l < ‖(q.1 : Euc2) - u_s l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u_s j‖ = δ_s j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    intro j p hp_seam hp_v
    have hp_lt : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2 := by
      have h1 : ‖(p.1 : Euc2)‖ ≤ ‖u_s j‖ + δ_s j := by
        calc ‖(p.1 : Euc2)‖ = ‖u_s j + ((p.1 : Euc2) - u_s j)‖ := by abel_nf
          _ ≤ ‖u_s j‖ + ‖(p.1 : Euc2) - u_s j‖ := norm_add_le _ _
          _ = ‖u_s j‖ + δ_s j := by rw [hp_seam]
      have h2 : ‖u_s j‖ = ‖(e j).1.center‖ := LinearIsometryEquiv.norm_map _ _
      linarith [hη_sites (e j).1 (e j).2, hδ0_s j]
    let x₀ : ℂ := (e j).1.inverse.parametrize (euc2ToComplex_A9 p.1.1)
    have hx₀_norm : ‖x₀‖ = 1 := by
      dsimp only [x₀]
      have h1 : (e j).1.inverse.parametrize (euc2ToComplex_A9 p.1.1) =
          ((e j).1.radius⁻¹ : ℝ) • (euc2ToComplex_A9 p.1.1 - (e j).1.center) := by
        change (-(e j).1.radius⁻¹) • (e j).1.center + (e j).1.radius⁻¹ • euc2ToComplex_A9 p.1.1 = _
        rw [neg_smul, smul_sub]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0_s j).le)]
      have h2 : ‖euc2ToComplex_A9 p.1.1 - (e j).1.center‖ = δ_s j := by
        dsimp only [u_s] at hp_seam
        rw [← euc2ToComplex_A9.apply_symm_apply (e j).1.center, ← map_sub, LinearIsometryEquiv.norm_map]; exact hp_seam
      rw [h2, inv_mul_cancel₀ (hδ0_s j).ne']
    have hx₀_par : (e j).1.parametrize x₀ = euc2ToComplex_A9 p.1.1 := ScaledDisk.parametrize_op _ _
    have hx₀_mem_Ob : (e j).1.parametrize x₀ ∈ O_base := by
      rw [hx₀_par]; exact hOb_pd (by
        have hmem_c : euc2ToComplex_A9 p.1.1 ∈ (e j).1.parametrize '' unitCircleSet :=
          ⟨x₀, mem_unitCircleSet.mpr hx₀_norm, hx₀_par⟩
        rcases hmem_c with ⟨x', hx', hEq'⟩
        rw [← hEq']; exact C.circle_mem_puncturedDisk (e j).2 hx')
    have hpar_cont : Continuous (e j).1.parametrize :=
      continuous_const.add (continuous_id.const_smul (e j).1.radius)
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp (hOb_open.preimage hpar_cont) x₀ hx₀_mem_Ob
    let ε_s : ℝ := min (1 / 4) ε₁
    have hε_pos : 0 < ε_s := lt_min (by norm_num) hε₁_pos
    let V_x : Set ℂ := ball x₀ ε_s
    let V_pl : Set ℂ := (e j).1.parametrize '' V_x
    have hVpl_open : IsOpen V_pl := by
      have heq : V_pl = (e j).1.inverse.parametrize ⁻¹' V_x := by
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩; rw [mem_preimage, ScaledDisk.op_parametrize]; exact hx
        · intro hz; exact ⟨(e j).1.inverse.parametrize z, hz, ScaledDisk.parametrize_op _ _⟩
      have hinv_cont : Continuous (e j).1.inverse.parametrize :=
        continuous_const.add (continuous_id.const_smul (e j).1.inverse.radius)
      rw [heq]; exact isOpen_ball.preimage hinv_cont
    have hVpl_Ob : V_pl ⊆ O_base := by
      rintro _ ⟨x, hx, rfl⟩; exact hε₁_sub (Metric.ball_subset_ball (min_le_right _ _) hx)
    let V_s : Set C.ambientSurface := C.planeInclusion '' V_pl
    have hVs_open : IsOpen V_s := (C.diffeoOn_planeInclusion.mono (hVpl_Ob.trans hOb_chart)).image hVpl_open
    let B_v : Set ℂ := p1bStep3_normalSignCLE hsgn '' ball (0 : ℂ) ρ_tor
    have hBv_open : IsOpen B_v := (p1bStep3_normalSignCLE hsgn).toHomeomorph.isOpenMap _ isOpen_ball
    have hVB_sub : V_s ×ˢ B_v ⊆ e_r.source ∩ r.chart ⁻¹' W := by
      rintro ⟨a, w⟩ ⟨ha, hw⟩
      refine htube_sub ⟨hOb_surf (by rcases ha with ⟨z, hz, rfl⟩; exact mem_image_of_mem C.planeInclusion (hVpl_Ob hz)), ?_⟩
      rcases hw with ⟨w₀, hw₀, rfl⟩
      rw [mem_ball_zero_iff] at hw₀ ⊢
      change ‖p1bStep3_normalSign sgn w₀‖ < ρ_tube
      rw [p1bStep3_normalSign_norm hsgn]; linarith [hρ_tor_eq, hρ_tube4]
    have hImg_open : IsOpen (e_r '' (V_s ×ˢ B_v)) :=
      (he_dif.mono (hVB_sub.trans inter_subset_left)).image (hVs_open.prod hBv_open)
    have hImg_W : e_r '' (V_s ×ˢ B_v) ⊆ W := by
      rintro _ ⟨q, hq, rfl⟩; rw [congrFun he_eq q]; exact (hVB_sub hq).2
    let W_m : Set M := Φ '' (e_r '' (V_s ×ˢ B_v))
    refine ⟨W_m, p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hImg_open hImg_W, ?_, ?_⟩
    · have hbc : baseCoord (handleToEuc4 p) =
          (euc2ToComplex_A9 p.1.1, p1bStep3_normalSignCLE hsgn (ρ_tor • euc2ToComplex_A9 p.2.1)) := by
        rw [hbc_inner (handleToEuc4 p) (by simp [handleToEuc4, hp_lt])]
        refine Prod.ext (by simp [handleToEuc4]) (Complex.ext ?_ ?_)
        · simp [p1bStep3_normalSignCLE, p1bStep3_normalSign, euc2ToComplex_A9, ρ_tor, handleToEuc4]
        · simp [p1bStep3_normalSignCLE, p1bStep3_normalSign, euc2ToComplex_A9, ρ_tor, handleToEuc4]
      refine ⟨r.chart (C.thickenedBase (baseCoord (handleToEuc4 p))), ?_, rfl⟩
      rw [← congrFun he_eq]
      refine ⟨C.thickenedBase (baseCoord (handleToEuc4 p)), ⟨?_, ?_⟩, rfl⟩
      · rw [hbc]; exact ⟨euc2ToComplex_A9 p.1.1, ⟨x₀, Metric.mem_ball_self hε_pos, hx₀_par⟩, rfl⟩
      · rw [hbc]; refine ⟨ρ_tor • euc2ToComplex_A9 p.2.1, ?_, rfl⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ_tor_pos.le, LinearIsometryEquiv.norm_map]
        nlinarith [mem_ball_zero_iff.mp hp_v, hρ_tor_pos]
    · rintro _ ⟨_, ⟨⟨a, w⟩, ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨w₀, hw₀, rfl⟩⟩, rfl⟩, rfl⟩
      rw [congrFun he_eq]
      have hx_dist : ‖x - x₀‖ < 1 / 4 := (mem_ball_iff_norm.mp hx).trans_le (min_le_left _ _)
      have hx_lo : 3 / 4 < ‖x‖ := by
        have := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at this; linarith [hx₀_norm]
      have hx_hi : ‖x‖ < 5 / 4 := by
        have := norm_add_le x₀ (x - x₀); rw [add_sub_cancel] at this; linarith [hx₀_norm]
      let v' : Euc 2 := ρ_tor⁻¹ • euc2ToComplex_A9.symm w₀
      have hv'_lt : ‖v'‖ < 1 := by
        dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_tor_pos.le),
          LinearIsometryEquiv.norm_map]
        have := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw₀) (inv_pos.mpr hρ_tor_pos)
        rwa [inv_mul_cancel₀ hρ_tor_pos.ne'] at this
      have hw_eq : (p1bStep3_normalSignCLE hsgn) w₀ = ⟨ρ_tor * v' 0, sgn * (ρ_tor * v' 1)⟩ := by
        have hw0_eq : w₀ = ρ_tor • euc2ToComplex_A9 v' := by
          dsimp only [v']; rw [map_smul, smul_smul, mul_inv_cancel₀ hρ_tor_pos.ne', one_smul,
            LinearIsometryEquiv.apply_symm_apply]
        rw [hw0_eq]; apply Complex.ext <;> simp [p1bStep3_normalSignCLE, p1bStep3_normalSign, euc2ToComplex_A9]
      let u' : Euc 2 := euc2ToComplex_A9.symm ((e j).1.parametrize x)
      have hu'_lt : ‖u'‖ < 1 - η / 2 := by
        dsimp only [u']; rw [LinearIsometryEquiv.norm_map, ScaledDisk.parametrize]
        have h1 : ‖(e j).1.center + (e j).1.radius • x‖ ≤ ‖(e j).1.center‖ + ‖(e j).1.radius • x‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg (hδ0_s j).le] at h1
        nlinarith [hη_sites (e j).1 (e j).2, hδ0_s j]
      have hu'_dist_j : ‖u' - u_s j‖ = δ_s j * ‖x‖ := by
        dsimp only [u', u_s, δ_s]; rw [← map_sub, LinearIsometryEquiv.norm_map, ScaledDisk.parametrize,
          add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0_s j).le]
      let q_h : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨v', mem_closedBall_zero_iff.mpr hv'_lt.le⟩)
      have hF_u'v' : F (handleToEuc4 q_h) =
          Φ (r.chart (C.planeInclusion ((e j).1.parametrize x), (p1bStep3_normalSignCLE hsgn) w₀)) := by
        dsimp only [F, handleToEuc4, q_h]
        rw [hbc_inner _ (by simp [hu'_lt.le])]
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, u', LinearIsometryEquiv.apply_symm_apply]
        rw [hw_eq]; rfl
      rcases lt_trichotomy ‖x‖ 1 with hx_lt1 | hx_eq1 | hx_gt1
      · have hx_ann : x ∈ openSeamAnnulus := ⟨by linarith, by linarith⟩
        rw [C.seam_identification (e j).2 hx_ann, hw_eq]
        have hinv_gt1 : 1 < ‖sphereInversion x‖ := by
          rw [norm_inversion, one_lt_inv₀ (by linarith)]; exact hx_lt1
        have hinv_lt2 : ‖sphereInversion x‖ < 2 := by
          rw [norm_inversion, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
        obtain ⟨z_t, hz_int, hz_eq⟩ := p1bStep3_pinched_hits_seamInt (lam := lam_tor) (ρ := ρ_tor) (sgn := sgn)
          hinv_gt1 hinv_lt2 hv'_lt
        exact Or.inl (Or.inr ⟨z_t, hz_int, by dsimp only [torusMap]; rw [hz_eq]; rfl⟩)
      · refine Or.inr ⟨handleToEuc4 q_h, ⟨q_h, ⟨?_, mem_ball_zero_iff.mpr hv'_lt⟩, rfl⟩, hF_u'v'⟩
        change ‖u' - u_s j‖ = δ_s j; rw [hu'_dist_j, hx_eq1, mul_one]
      · refine Or.inl (Or.inl ⟨handleToEuc4 q_h, ⟨q_h, ⟨⟨mem_ball_zero_iff.mpr (by linarith),
            mem_ball_zero_iff.mpr hv'_lt⟩, fun l => ?_⟩, rfl⟩, hF_u'v'⟩)
        by_cases hlj : l = j
        · rw [hlj]; change δ_s j < ‖u' - u_s j‖; rw [hu'_dist_j]; nlinarith [hδ0_s j]
        · have hx_in_dd : (e j).1.parametrize x ∈ (e j).1.doubleDisk :=
            (e j).1.parametrize_mem_doubleDisk (by linarith)
          have hne_p : (e j).1 ≠ (e l).1 := fun h => hlj (e.injective (Subtype.ext h)).symm
          have hnot_dd : (e j).1.parametrize x ∉ (e l).1.doubleDisk :=
            Set.disjoint_left.mp (C.disjoint (e j).2 (e l).2 hne_p) hx_in_dd
          by_contra hle; push Not at hle; apply hnot_dd
          rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem]
          have h1 : (e l).1.inverse.parametrize ((e j).1.parametrize x) =
              ((e l).1.radius⁻¹ : ℝ) • ((e j).1.parametrize x - (e l).1.center) := by
            change (-(e l).1.radius⁻¹) • (e l).1.center + (e l).1.radius⁻¹ • (e j).1.parametrize x = _
            rw [neg_smul, smul_sub]; abel
          rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0_s l).le)]
          have h2 : ‖(e j).1.parametrize x - (e l).1.center‖ = ‖u' - u_s l‖ := by
            dsimp only [u', u_s]; rw [← map_sub, LinearIsometryEquiv.norm_map]
          rw [h2]
          have h3 : (δ_s l)⁻¹ * ‖u' - u_s l‖ ≤ 1 := by
            calc (δ_s l)⁻¹ * ‖u' - u_s l‖ ≤ (δ_s l)⁻¹ * δ_s l := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hδ0_s l).le)
              _ = 1 := inv_mul_cancel₀ (hδ0_s l).ne'
          linarith
  -- Assemble `SmoothModelSurfaceStage4D b`:
  let res := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u_s δ_s hδ0_s hu_in hu_disj
    F UF hUF_open (fun z hz => (hF_reg z hz).1.contMDiffWithinAt) (fun z hz => (hF_reg z hz).2)
    hF_dom hF_inj hF_K hF_b torusMap torusOpenDom htor_open
    (fun j z hz => (htor_reg j z hz).1.contMDiffWithinAt) (fun j z hz => (htor_reg j z hz).2)
    htor_dom htor_inj htor_pw htor_K seamParam hseam_glue hbase_inter_torus hseam_open
  obtain ⟨hG, hthick_eq, hbasisA_eq, hbasisB_eq⟩ := res.property
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g => 1 - (‖u_s j‖ + δ_s j))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η_g : ℝ := (gaps.min' hgne) / 2
  have hηg_pos : 0 < η_g := by
    dsimp only [η_g]; apply half_pos; rw [Finset.lt_min'_iff]
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩; linarith [hu_in j]
  have hηg_le_quarter : η_g ≤ 1 / 4 := by
    have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
    dsimp only [η_g]; linarith
  have hu_in_ηg : ∀ j, ‖u_s j‖ + δ_s j < 1 - η_g := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖u_s j‖ + δ_s j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    dsimp only [η_g] at hηg_pos ⊢; linarith
  have hv_in_ηg : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 - η_g := fun j => by
    linarith [punctureCenter_norm_add_radius_lt_quarter hg j, hηg_le_quarter]
  have hv_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep ⊢; linarith
  have hψ_ex := exists_2d_disc_moving_diffeo hηg_pos (by linarith)
    u_s (punctureCenter g) δ_s (fun _ => punctureRadius g) hδ0_s (fun _ => punctureRadius_pos hg)
    hu_in_ηg hv_in_ηg hu_disj hv_disj
  let ψ : SmoothEucDiffeo 2 := hψ_ex.choose
  have hψ_fix := hψ_ex.choose_spec.1
  have hψ_map := hψ_ex.choose_spec.2
  have hbaseM_eq : ∀ z : Euc4, res.val.baseMap z =
      F (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := fun _ => rfl
  refine ⟨g, e, res.val, hG, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · rw [hthick_eq]; refine union_subset ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact mem_image_of_mem Φ (hbase_src p hp).2
    · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem Φ (htor_src j z hz).2
  · rw [hthick_eq]; refine union_subset ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact mem_image_of_mem Φ (mem_image_of_mem r.chart ⟨C.plane_mem_surface (hbase_to_pd p hp).1,
        mem_closedBall_zero_iff.mpr (hbase_to_pd p hp).2⟩)
    · rintro _ ⟨z, hz, rfl⟩
      have hz_pt : (pinched z).1 ∈ puncturedTorus := by
        rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
        exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
      exact mem_image_of_mem Φ (mem_image_of_mem r.chart ⟨C.torus_mem_surface (e j).2 _ hz_pt,
        mem_closedBall_zero_iff.mpr (by change ‖(pinched z).2‖ ≤ 2 * ρ_base; linarith [htor_norm_le z hz, hρ_tor_eq, hρ0])⟩)
  · intro y hy; rw [hthick_eq] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | htor_mem
    · by_cases hge : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖
      · exact Or.inr ⟨p, hge, by dsimp only [F]; rw [r.attachingBoundary_eq]; rfl⟩
      · push Not at hge
        have hbd := p1bStep3A_extPolarCollarMap_handle_bounds hη0 hη1 hδ0 hδ_η hρ0 hρ_δ hΛ0 hΛ2 hsgn
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        have hw1_le : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ 1 - η / 8 :=
          hbd.2.2.2 (by rw [hTW_norm]; simpa [handleToEuc4] using hge.le)
        exact Or.inl (mem_image_of_mem Φ (mem_image_of_mem r.chart
          ⟨Or.inl (mem_image_of_mem C.planeInclusion ⟨(hbase_to_pd p hp).1, mem_closedBall_zero_iff.mpr hw1_le⟩),
            mem_closedBall_zero_iff.mpr (hbase_to_pd p hp).2⟩))
    · rcases mem_iUnion.mp htor_mem with ⟨j, z, hz, rfl⟩
      have hz_pt : (pinched z).1 ∈ puncturedTorus := by
        rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
        exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
      exact Or.inl (mem_image_of_mem Φ (mem_image_of_mem r.chart
        ⟨Or.inr (mem_biUnion (e j).2 (mem_image_of_mem _ hz_pt)),
          mem_closedBall_zero_iff.mpr (by change ‖(pinched z).2‖ ≤ 2 * ρ_base; linarith [htor_norm_le z hz, hρ_tor_eq, hρ0])⟩))
  · intro j t w ht hmem hw_lt
    have hm0 : (C.torusInclusion (e j).1 t, w) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub ⟨hU_sub (C.torus_mem_surface (e j).2 t ht), mem_ball_zero_iff.mpr hw_lt⟩
    rw [hthick_eq] at hmem
    rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | htor_mem
    · have h1 := hΦ_inj (hbase_src p hp).2 hm0.2 hEq
      have h2 : C.thickenedBase (baseCoord (handleToEuc4 p)) = (C.torusInclusion (e j).1 t, w) :=
        e_r.injOn (hbase_src p hp).1 hm0.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      obtain ⟨x, hx_u, hx_base, _⟩ := C.exists_circle_coordinates (e j).2 (hbase_to_pd p hp).1.2 ht (congrArg Prod.fst h2)
      have hnorm_lt : ‖(baseCoord (handleToEuc4 p)).1‖ < 1 - η := by
        rw [hx_base, ScaledDisk.parametrize]
        calc ‖(e j).1.center + (e j).1.radius • x‖ ≤ ‖(e j).1.center‖ + ‖(e j).1.radius • x‖ := norm_add_le _ _
          _ = ‖(e j).1.center‖ + (e j).1.radius := by rw [norm_smul, Real.norm_of_nonneg (hδ0_s j).le,
              mem_unitCircleSet.mp hx_u, mul_one]
          _ < 1 - η := by linarith [hη_sites (e j).1 (e j).2, hδ0_s j]
      have hp_le : ‖(p.1 : Euc2)‖ ≤ 1 - η / 2 := by
        by_contra hgt; push Not at hgt
        have hbd := p1bStep3A_extPolarCollarMap_handle_bounds hη0 hη1 hδ0 hδ_η hρ0 hρ_δ hΛ0 hΛ2 hsgn
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        linarith [hbd.2.2.1 (by rw [hTW_norm]; simpa [handleToEuc4] using hgt)]
      have hw_eq : w = (baseCoord (handleToEuc4 p)).2 := (congrArg Prod.snd h2).symm
      rw [hw_eq, hbc_inner (handleToEuc4 p) (by simp [handleToEuc4, hp_le])]
      have hsq : ‖(⟨(ρ_base / 8) * (p.2 : Euc2) 0, sgn * ((ρ_base / 8) * (p.2 : Euc2) 1)⟩ : ℂ)‖ ^ 2 ≤ ρ_tor ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        have hv_sq : ((p.2 : Euc2) 0) ^ 2 + ((p.2 : Euc2) 1) ^ 2 ≤ 1 := by
          rw [← euc2_norm_sq_expand]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
        calc (ρ_base / 8 * p.2.1 0) * (ρ_base / 8 * p.2.1 0) +
              (sgn * (ρ_base / 8 * p.2.1 1)) * (sgn * (ρ_base / 8 * p.2.1 1))
            = ρ_tor ^ 2 * ((p.2.1 0) ^ 2 + sgn ^ 2 * (p.2.1 1) ^ 2) := by dsimp [ρ_tor]; ring
          _ = ρ_tor ^ 2 * ((p.2.1 0) ^ 2 + (p.2.1 1) ^ 2) := by rw [hsq_sgn, one_mul]
          _ ≤ ρ_tor ^ 2 * 1 := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
          _ = ρ_tor ^ 2 := mul_one _
      simpa [handleToEuc4] using le_of_sq_le_sq hsq hρ_tor_pos.le
    · rcases mem_iUnion.mp htor_mem with ⟨l, z, hz, hEq⟩
      have h1 := hΦ_inj (htor_src l z hz).2 hm0.2 hEq
      have h2 : Prod.map (C.torusInclusion (e l).1) id (pinched z) = (C.torusInclusion (e j).1 t, w) :=
        e_r.injOn (htor_src l z hz).1 hm0.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have hw_eq : (pinched z).2 = w := congrArg Prod.snd h2
      rw [← hw_eq]; exact htor_norm_le z hz
  · intro j η_next hη_next p
    constructor
    · rw [hbasisA_eq j p]; dsimp only [torusMap]
      rw [p1bStep3_oaiTorusPinchedMapSigned_basisA hη_next hρ_tor_pos hρ_tor_le p]
      simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]; rfl
    · rw [hbasisB_eq j p]; dsimp only [torusMap]
      rw [p1bStep3_oaiTorusPinchedMapSigned_basisB hη_next hρ_tor_pos hρ_tor_le p]
      simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq]; rfl
  · refine ⟨min (η_g / 4) (δ / 4), lt_min (by positivity) (by positivity), min_le_right _ _, fun p hp => ?_⟩
    rw [hbaseM_eq (handleToEuc4 p)]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hψ_fix p.1.1 (by linarith [min_le_left (η_g / 4) (δ / 4)])]
    dsimp only [F, baseCoord]; rw [r.attachingBoundary_eq]; rfl
  · intro p hp
    have hnorm_le : ‖ψ.toEquiv p.1.1‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hfix := hψ_fix (ψ.toEquiv p.1.1) (by linarith)
      have hzEq : ψ.toEquiv p.1.1 = p.1.1 := ψ.toEquiv.injective hfix
      rw [hzEq] at hgt; linarith [mem_closedBall_zero_iff.mp p.1.2]
    let u' : ClosedD2 := ⟨ψ.toEquiv p.1.1, mem_closedBall_zero_iff.mpr hnorm_le⟩
    have hu'_dom : (u', p.2) ∈ baseDomSet := fun j => by
      by_contra hlt; push Not at hlt
      let w : Euc2 := (δ_s j)⁻¹ • (ψ.toEquiv p.1.1 - u_s j)
      have hw1 : ‖w‖ < 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0_s j),
          inv_mul_eq_div, div_lt_one (hδ0_s j)]; exact hlt
      have hmap := hψ_map j w hw1.le
      have hEq : u_s j + δ_s j • w = ψ.toEquiv p.1.1 := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0_s j).ne', one_smul, add_sub_cancel]
      rw [hEq] at hmap
      have hzEq : punctureCenter g j + punctureRadius g • w = p.1.1 := ψ.toEquiv.injective hmap
      have hlt2 : ‖p.1.1 - punctureCenter g j‖ < punctureRadius g := by
        rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
        nlinarith [punctureRadius_pos hg]
      exact not_le_of_gt hlt2 (hp (j.cast hG.symm))
    have hpd := hbase_to_pd (u', p.2) hu'_dom
    have hu'_src : euc2ToComplex_A9 u'.1 ∈ C.planeChartSource := by
      refine C.puncturedDisk_subset_chart ⟨mem_closedUnitDisk_iff.mpr (by rw [LinearIsometryEquiv.norm_map]; exact hnorm_le), ?_⟩
      intro hmem; rcases mem_iUnion₂.mp hmem with ⟨q, hq, hmem_o⟩
      let j := e.symm ⟨q, hq⟩
      have hqj : (e j).1 = q := by simp [j]
      rw [← hqj, ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hmem_o
      have hinv : (e j).1.inverse.parametrize (euc2ToComplex_A9 u'.1) =
          ((e j).1.radius⁻¹ : ℝ) • (euc2ToComplex_A9 u'.1 - (e j).1.center) := by
        change (-(e j).1.radius⁻¹) • (e j).1.center + (e j).1.radius⁻¹ • euc2ToComplex_A9 u'.1 = _
        rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0_s j).le)] at hmem_o
      have hlt := mul_lt_mul_of_pos_left hmem_o (hδ0_s j)
      rw [← mul_assoc, mul_inv_cancel₀ (hδ0_s j).ne', one_mul, mul_one] at hlt
      have h2 : ‖euc2ToComplex_A9 u'.1 - (e j).1.center‖ = ‖u'.1 - u_s j‖ := by
        rw [← LinearIsometryEquiv.norm_map euc2ToComplex_A9, map_sub]; dsimp [u_s]; rw [LinearIsometryEquiv.apply_symm_apply]
      linarith [hu'_dom j]
    refine ⟨u', hu'_src, hpd.1, hpd.2, ?_⟩
    rw [hbaseM_eq (handleToEuc4 p)]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  · intro j z hz
    refine ⟨e (j.cast hG), (pinched z).1, ?_, ?_, ?_⟩
    · rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
      exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
    · have hv1 : ‖torusThickInvV z‖ ≤ 1 := by
        rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        rw [hinv.2.2]; exact mem_closedBall_zero_iff.mp v.2
      have hsq : ‖(⟨(ρ_base / 8) * torusThickInvV z 0, sgn * ((ρ_base / 8) * torusThickInvV z 1)⟩ : ℂ)‖ ^ 2 ≤
          (ρ_base / 4) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        have hv_sq : (torusThickInvV z 0) ^ 2 + (torusThickInvV z 1) ^ 2 ≤ 1 := by
          rw [← euc2_norm_sq_expand]; nlinarith [hv1, norm_nonneg (torusThickInvV z)]
        dsimp only
        calc (ρ_base / 8 * torusThickInvV z 0) * (ρ_base / 8 * torusThickInvV z 0) +
              (sgn * (ρ_base / 8 * torusThickInvV z 1)) * (sgn * (ρ_base / 8 * torusThickInvV z 1))
            = (ρ_base / 8) ^ 2 * ((torusThickInvV z 0) ^ 2 + sgn ^ 2 * (torusThickInvV z 1) ^ 2) := by ring
          _ = (ρ_base / 8) ^ 2 * ((torusThickInvV z 0) ^ 2 + (torusThickInvV z 1) ^ 2) := by rw [hsq_sgn, one_mul]
          _ ≤ (ρ_base / 8) ^ 2 * 1 := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
          _ ≤ (ρ_base / 4) ^ 2 := by nlinarith [sq_nonneg ρ_base]
      exact le_of_sq_le_sq hsq (by positivity)
    · have hpin_snd : (pinched z).2 = ⟨(ρ_base / 8) * torusThickInvV z 0, sgn * ((ρ_base / 8) * torusThickInvV z 1)⟩ := by
        rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        dsimp only [pinched, p1bStep3_oaiTorusPinchedMapSigned]
        rw [hinv.2.2, p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
        apply Complex.ext <;> simp [p1bStep3_normalSign, euc2ToComplex_A9, ρ_tor]
      change torusMap (j.cast hG) z = _
      dsimp only [torusMap]
      rw [show Prod.map (C.torusInclusion (e (j.cast hG)).1) id (pinched z) =
        (C.torusInclusion (e (j.cast hG)).1 (pinched z).1, (pinched z).2) from rfl, hpin_snd]

end ExtCollarStageLift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelSurfaceStage4D.p1bStep3A_swapAB
#print axioms Poincare4DModern.Core.p1bStep3A_oaiStage_to_smoothModelSurface_extCollar
