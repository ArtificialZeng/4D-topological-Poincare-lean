import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerHandles5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 (Part F) — Pure 3-Handle Smooth Morse Layer Package via Exact `-F` Duality

Given a smooth metrizable second-countable 5-manifold `X`, a smooth function `F : X → ℝ`, a
smooth proper slab control function `r_sm : X → ℝ`, alternating wall collars `(slabCut, δ_wall)`,
a wall-trapped gradient-like vector field `X_vf`, and wall-free same-level index-3 Morse critical
points in `[a, b]` (`a < v < b`), this module constructs `Morse3LayerPackage5D` unconditionally
by exact `(-F, -X_vf, fun k => slabCut (k + 1), fun k => δ_wall (k + 1))` duality applied to
`exists_lower2HandleLayer_of_morse2Trajectories_5d`!

Specifically:
1. Coordinate swap `swapEuc23 : Euc5 ≃L[ℝ] Euc5` (`morseQuad 2 5 (swapEuc23 y) = -morseQuad 3 5 y`)
   converts every smooth index-3 Morse chart of `F` into a smooth index-2 Morse chart of `-F`.
2. Shifting `(slabCut, δ_wall)` by `k ↦ k + 1` flips wall parity, converting
   `HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf` into
   `HasAlternatingWallSignsOn r_sm slabCut' δ_wall' true X_vf.neg`.
3. `modelH2EquivModelH3 : ModelH2 ≃ₜ ModelH3` swaps `ModelA2 ↔ ModelBelt3` and
   `ModelBelt2 ↔ ModelAttach3`, while `t ↦ 1 - 3 * t` rescales `Icc 0 (1/3)` onto `unitInterval`
   (`t = 1/3 ↔ s = 0` at the seam, `t = 0 ↔ s = 1` at the top `M_b`), discharging ALL SIX upper
   intersection/collar axioms of `Regular23HandleCobordism5D` verbatim.
4. `AnnularCInfFramedSphere.compDiffeo` transports `T'.beltAnn` across the canonical `C^∞` level
   diffeomorphism `{x // -F x = -a} ≃ {x // F x = a}`, yielding genuine annular attaching 2-spheres
   `attAnn` with bijective `fderiv` and exact identity `hiTube p (θ, w) = (attAnn p).extMap (θ.1, (1/2) • w.1)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Coordinate Swap, `-F` Differential Calculus, and Model 2/3-Handle Duality -/

section Upper3DualityHelpers5D

/-- Index permutation `Fin 5 ≃ Fin 5` moving coordinates `(3, 4)` to `(0, 1)` and `(0, 1, 2)` to
`(2, 3, 4)`. -/
private def perm23Fin5 : Fin 5 ≃ Fin 5 where
  toFun := ![3, 4, 0, 1, 2]
  invFun := ![2, 3, 4, 0, 1]
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

/-- Orthogonal coordinate-permutation linear equivalence `Euc 5 ≃L[ℝ] Euc 5` satisfying
`morseQuad 2 5 (swapEuc23 y) = -morseQuad 3 5 y`. -/
private def swapEuc23 : Euc5 ≃L[ℝ] Euc5 :=
  ({ toFun := fun y => WithLp.toLp 2 (fun i : Fin 5 => y (perm23Fin5 i))
     invFun := fun z => WithLp.toLp 2 (fun i : Fin 5 => z (perm23Fin5.symm i))
     left_inv := fun y => by
       ext i
       change y (perm23Fin5 (perm23Fin5.symm i)) = y i
       rw [perm23Fin5.apply_symm_apply]
     right_inv := fun z => by
       ext i
       change z (perm23Fin5.symm (perm23Fin5 i)) = z i
       rw [perm23Fin5.symm_apply_apply]
     map_add' := fun _ _ => by ext i; rfl
     map_smul' := fun _ _ => by ext i; rfl } : Euc5 ≃ₗ[ℝ] Euc5).toContinuousLinearEquiv

private lemma morseQuad_2_swapEuc23 (y : Euc5) :
    morseQuad 2 5 (swapEuc23 y) = -morseQuad 3 5 y := by
  unfold morseQuad
  have h1 : ∑ i : Fin 5 with i.1 < 2, (swapEuc23 y i) ^ 2 = (y 3) ^ 2 + (y 4) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [swapEuc23, perm23Fin5]
  have h2 : ∑ i : Fin 5 with 2 ≤ i.1, (swapEuc23 y i) ^ 2 =
      (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp [swapEuc23, perm23Fin5]
  have h3 : ∑ i : Fin 5 with i.1 < 3, (y i) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp
  have h4 : ∑ i : Fin 5 with 3 ≤ i.1, (y i) ^ 2 = (y 3) ^ 2 + (y 4) ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp
  rw [h1, h2, h3, h4]
  ring

private lemma mfderivReal_neg_5d
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (x : X) (v : TangentSpace (𝓘(ℝ, Euc5)) x) :
    mfderivReal 5 (fun y => -F y) x v = -mfderivReal 5 F x v := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := F) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hF_sm x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) =
      fderiv ℝ (fun t : ℝ => -t) (F x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  have h1 : mfderivReal 5 ((fun t : ℝ => -t) ∘ F) x v =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) : ℝ) :=
    congrArg (fun L => (L v : ℝ)) hcomp
  have hstep : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) : ℝ) =
      fderiv ℝ (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) :=
    congrArg (fun L => (L (mfderivReal 5 F x v) : ℝ)) hneg_d
  have h2 : fderiv ℝ (fun t : ℝ => -t) (F x) (mfderivReal 5 F x v) = -mfderivReal 5 F x v := by
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) (F x) := (hasDerivAt_id (F x)).neg
    rw [hd.hasFDerivAt.fderiv]; simp
  exact h1.trans (hstep.trans h2)

private lemma isCriticalPt_neg_iff_5d
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    IsCriticalPt 5 (fun y => -F y) x ↔ IsCriticalPt 5 F x := by
  rw [← mfderivReal_eq_zero_iff 5, ← mfderivReal_eq_zero_iff 5]
  constructor <;> intro h <;> ext v
  · have hv := congrArg (fun L => L v) h
    simp only [ContinuousLinearMap.zero_apply] at hv ⊢
    have := mfderivReal_neg_5d hF_sm x v
    linarith
  · have hv := congrArg (fun L => L v) h
    simp only [ContinuousLinearMap.zero_apply] at hv ⊢
    rw [mfderivReal_neg_5d hF_sm x v, hv, neg_zero]

private lemma neg_vf_lieDeriv_neg_5d
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (X_vf : SmoothVectorField 5 X) {F : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (x : X) :
    X_vf.neg.lieDeriv (fun y => -F y) x = X_vf.lieDeriv F x := by
  have h1 : X_vf.neg.lieDeriv (fun y => -F y) x = -(X_vf.lieDeriv (fun y => -F y) x) := by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  rw [h1]
  change -(mfderivReal 5 (fun y => -F y) x (X_vf.toFun x)) = mfderivReal 5 F x (X_vf.toFun x)
  rw [mfderivReal_neg_5d hF_sm x (X_vf.toFun x), neg_neg]

private lemma hasAlternatingWallSignsOn_shift_neg
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {X_vf : SmoothVectorField 5 X}
    (hX_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf) :
    HasAlternatingWallSignsOn r_sm (fun k => slabCut (k + 1)) (fun k => δ_wall (k + 1)) true X_vf.neg := by
  have hneg := hX_walls.neg
  constructor
  · intro k x hx
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hneg.2 k x hx
  · intro k x hx
    dsimp only at hx
    have hEq : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
    rw [hEq] at hx
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hneg.1 (k + 1) x hx

/-- Canonical cap-aligned duality homeomorphism `ModelH2 ≃ₜ ModelH3` swapping
`ModelA2 ↔ ModelBelt3` and `ModelBelt2 ↔ ModelAttach3`. -/
def modelH2EquivModelH3 : ModelH2 ≃ₜ ModelH3 :=
  ((modelH2ToDiskCap one_pos).trans (Homeomorph.prodComm (unitDisk 2) (unitDisk 3))).trans
    (modelH3ToDiskCap one_pos).symm

lemma modelH3ToDiskCap_modelH2EquivModelH3 (q : ModelH2) :
    modelH3ToDiskCap one_pos (modelH2EquivModelH3 q) = (modelH2ToDiskCap one_pos q).swap := by
  simp [modelH2EquivModelH3]

lemma modelH2ToDiskCap_modelH2EquivModelH3_symm (q : ModelH3) :
    modelH2ToDiskCap one_pos (modelH2EquivModelH3.symm q) = (modelH3ToDiskCap one_pos q).swap := by
  simp [modelH2EquivModelH3]

lemma modelH2EquivModelH3_mem_ModelBelt3 (q : ModelH2) :
    (modelH2EquivModelH3 q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelA2 := by
  rw [← modelH3ToDiskCap_mem_ModelBelt3 one_pos, modelH3ToDiskCap_modelH2EquivModelH3,
    Prod.snd_swap, modelH2ToDiskCap_mem_ModelA2 one_pos]

lemma modelH2EquivModelH3_mem_ModelAttach3 (q : ModelH2) :
    (modelH2EquivModelH3 q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelBelt2 := by
  rw [← modelH3ToDiskCap_mem_ModelAttach3 one_pos, modelH3ToDiskCap_modelH2EquivModelH3,
    Prod.fst_swap, modelH2ToDiskCap_mem_ModelBelt2 one_pos]

lemma modelH2EquivModelH3_symm_mem_ModelA2 (q : ModelH3) :
    (modelH2EquivModelH3.symm q).1 ∈ ModelA2 ↔ q.1 ∈ ModelBelt3 := by
  simpa using (modelH2EquivModelH3_mem_ModelBelt3 (modelH2EquivModelH3.symm q)).symm

lemma modelH2EquivModelH3_symm_mem_ModelBelt2 (q : ModelH3) :
    (modelH2EquivModelH3.symm q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelAttach3 := by
  simpa using (modelH2EquivModelH3_mem_ModelAttach3 (modelH2EquivModelH3.symm q)).symm

/-- Induced homeomorphism `ModelA2 ≃ₜ ModelBelt3` from `modelH2EquivModelH3`. -/
def modelA2EquivModelBelt3 : ModelA2 ≃ₜ ModelBelt3 where
  toFun q := ⟨(modelH2EquivModelH3 ⟨q.1, q.2.1⟩).1,
    (modelH2EquivModelH3_mem_ModelBelt3 ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨(modelH2EquivModelH3.symm ⟨q.1, q.2.1⟩).1,
    (modelH2EquivModelH3_symm_mem_ModelA2 ⟨q.1, q.2.1⟩).mpr q.2⟩
  left_inv q := Subtype.ext (by
    change (modelH2EquivModelH3.symm (modelH2EquivModelH3 ⟨q.1, q.2.1⟩)).1 = q.1
    rw [modelH2EquivModelH3.symm_apply_apply])
  right_inv q := Subtype.ext (by
    change (modelH2EquivModelH3 (modelH2EquivModelH3.symm ⟨q.1, q.2.1⟩)).1 = q.1
    rw [modelH2EquivModelH3.apply_symm_apply])
  continuous_toFun :=
    (continuous_subtype_val.comp (modelH2EquivModelH3.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (modelH2EquivModelH3.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- Induced homeomorphism `ModelBelt2 ≃ₜ ModelAttach3` from `modelH2EquivModelH3`. -/
def modelBelt2EquivModelAttach3 : ModelBelt2 ≃ₜ ModelAttach3 where
  toFun q := ⟨(modelH2EquivModelH3 ⟨q.1, q.2.1⟩).1,
    (modelH2EquivModelH3_mem_ModelAttach3 ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨(modelH2EquivModelH3.symm ⟨q.1, q.2.1⟩).1,
    (modelH2EquivModelH3_symm_mem_ModelBelt2 ⟨q.1, q.2.1⟩).mpr q.2⟩
  left_inv q := Subtype.ext (by
    change (modelH2EquivModelH3.symm (modelH2EquivModelH3 ⟨q.1, q.2.1⟩)).1 = q.1
    rw [modelH2EquivModelH3.symm_apply_apply])
  right_inv q := Subtype.ext (by
    change (modelH2EquivModelH3 (modelH2EquivModelH3.symm ⟨q.1, q.2.1⟩)).1 = q.1
    rw [modelH2EquivModelH3.apply_symm_apply])
  continuous_toFun :=
    (continuous_subtype_val.comp (modelH2EquivModelH3.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (modelH2EquivModelH3.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- Orientation-reversing affine homeomorphism `Icc (0 : ℝ) (1 / 3) ≃ₜ unitInterval`
mapping `t = 1/3 ↦ s = 0` (seam) and `t = 0 ↦ s = 1` (top boundary). -/
def collarLoToUnitInterval : Set.Icc (0 : ℝ) (1 / 3) ≃ₜ unitInterval where
  toFun t := ⟨1 - 3 * t.1, by linarith [t.2.2], by linarith [t.2.1]⟩
  invFun s := ⟨(1 - s.1) / 3, by linarith [s.2.2], by linarith [s.2.1]⟩
  left_inv t := Subtype.ext (by dsimp only; ring)
  right_inv s := Subtype.ext (by dsimp only; ring)
  continuous_toFun :=
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_const.sub continuous_subtype_val).div_const 3).subtype_mk _

lemma collarLoToUnitInterval_symm_zero :
    collarLoToUnitInterval.symm 0 = ⟨1 / 3, by norm_num, le_rfl⟩ := by
  apply Subtype.ext; change (1 - (0 : ℝ)) / 3 = 1 / 3; ring

lemma collarLoToUnitInterval_symm_one :
    collarLoToUnitInterval.symm 1 = ⟨0, le_rfl, by norm_num⟩ := by
  apply Subtype.ext; change (1 - (1 : ℝ)) / 3 = 0; ring

lemma collarLoToUnitInterval_eq_zero_iff (t : Set.Icc (0 : ℝ) (1 / 3)) :
    collarLoToUnitInterval t = 0 ↔ t.1 = 1 / 3 := by
  rw [Subtype.ext_iff]
  change 1 - 3 * t.1 = 0 ↔ t.1 = 1 / 3
  constructor <;> intro h <;> linarith

end Upper3DualityHelpers5D

/-! ## Part 2 — Pure 3-Handle Layer Package & Unconditional Construction -/

section Pure3HandleLayer5D

/-- **Complete Pure 3-Handle Layer Package (`Morse3LayerPackage5D`)**:
Constructs `Upper3HandleCobordism5D` on `{x : X // a ≤ F x ∧ F x ≤ b}` together with:
- Upper belt embeddings `hiBelt3`, exterior gradient flow `hiFlow`, and ALL SIX upper axioms of
  `Regular23HandleCobordism5D`,
- Radius-2 attaching tubes `hiTube` on `M_a` matching `hi.attach3` via `modelH3ToDiskCap one_pos`,
- Genuine `AnnularCInfFramedSphere M_a ∅` attaching 2-spheres `attAnn` with bijective `fderiv` and
  exact identity `hiTube p (θ, w) = (attAnn p).extMap (θ.1, (1 / 2) • w.1)`,
- Uniform odd/even wall-trapping bounds on `collarHi` and `H3 p`! -/
structure Morse3LayerPackage5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (slabCut : ℕ → ℝ) (a b : ℝ)
    (hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x) where
  hi : Upper3HandleCobordism5D {x : X // a ≤ F x ∧ F x ≤ b}
    {x : X // F x = a} {x : X // F x = b} (CritInStrip5D F a b)
  botEmb_val : ∀ y : {x : X // F x = a}, (hi.botEmb y).1 = y.1
  collarHi_top_val : ∀ x : {x : X // F x = b},
    (hi.collarHiHomeo.symm (x, 1)).1.1 = x.1
  hiBelt3 : CritInStrip5D F a b → ModelBelt3 → {x : X // F x = b}
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : CritInStrip5D F a b) (q : ModelBelt3),
    (hi.collarHiHomeo.symm (hiBelt3 j q, 0)).1 = ((hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
  hiFlow :
    ((⋃ j, (fun q : ModelAttach3 => (hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set {x : X // F x = a}) ≃ₜ
    ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set {x : X // F x = b})
  hiFlow_collar : ∀ m, (hi.collarHiHomeo.symm ((hiFlow m).1, 0)).1 = hi.botEmb m.1
  hiFlow_corner : ∀ (j : CritInStrip5D F a b) (q : ModelAttach3) (hB : q.1 ∈ ModelBelt3)
    (hm : (hi.attach3 j q).1 ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ),
    (hiFlow ⟨(hi.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_collar_H3 : ∀ (j : CritInStrip5D F a b) (m₁ : {x : X // F x = b}) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1 = ((hi.h3Chart j).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_bot_collar : ∀ (m : {x : X // F x = a}) (m₁ : {x : X // F x = b}) (s : unitInterval),
    hi.botEmb m = (hi.collarHiHomeo.symm (m₁, s)).1 →
      s = 0 ∧ ∃ hm : m ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ,
        m₁ = (hiFlow ⟨m, hm⟩).1
  hi_inter_bot_H3 : ∀ (j : CritInStrip5D F a b) (m : {x : X // F x = a}) (q : ModelH3),
    hi.botEmb m = ((hi.h3Chart j).symm q).1 →
      ∃ hA : q.1 ∈ ModelAttach3, m = (hi.attach3 j ⟨q.1, hA⟩).1
  hiTube : CritInStrip5D F a b → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → {x : X // F x = a}
  continuous_hiTube : ∀ j, Continuous (hiTube j)
  injective_hiTube : ∀ j, Function.Injective (hiTube j)
  disjoint_hiTube : Pairwise (Disjoint on fun j => Set.range (hiTube j))
  locallyFinite_hiTube : LocallyFinite (fun j => Set.range (hiTube j))
  hiAtt_eq_hiTube : ∀ (j : CritInStrip5D F a b) (q : ModelAttach3),
    (hi.attach3 j q).1 = hiTube j
      (⟨(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩,
       ⟨(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1, by
        have h1 : ‖(modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.2
        rw [mem_closedBall_zero_iff]; linarith⟩)
  attAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    CritInStrip5D F a b → AnnularCInfFramedSphere {x : X // F x = a} ∅
  hiTube_eq_attAnn :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    ∀ (j : CritInStrip5D F a b) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      hiTube j (θ, w) = (attAnn j).extMap (θ.1, (1 / 2 : ℝ) • w.1)
  attAnn_bijective_fderiv :
    let _ := regularLevelChartedSpace hF_sm hreg_a
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
    ∀ (j : CritInStrip5D F a b) (θ : SphereS2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((attAnn j).core θ) ∘ annularLocalFramedMap4D (attAnn j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))
  collarHi_slab_upper : ∀ (x : {x : X // F x = b}) (s : unitInterval) (m : ℕ),
    r_sm x.1 < slabCut (2 * m + 2) → r_sm (hi.collarHiHomeo.symm (x, s)).1.1 < slabCut (2 * m + 2)
  collarHi_slab_lower : ∀ (x : {x : X // F x = b}) (s : unitInterval) (m : ℕ),
    slabCut (2 * m + 1) < r_sm x.1 → slabCut (2 * m + 1) < r_sm (hi.collarHiHomeo.symm (x, s)).1.1
  h3_slab_upper : ∀ (j : CritInStrip5D F a b) (q : ModelH3) (m : ℕ),
    r_sm j.1 < slabCut (2 * m + 2) → r_sm ((hi.h3Chart j).symm q).1.1 < slabCut (2 * m + 2)
  h3_slab_lower : ∀ (j : CritInStrip5D F a b) (q : ModelH3) (m : ℕ),
    slabCut (2 * m + 1) < r_sm j.1 → slabCut (2 * m + 1) < r_sm ((hi.h3Chart j).symm q).1.1

set_option maxHeartbeats 600000 in
/-- **Main Pure 3-Handle Layer Theorem (`exists_upper3HandleLayer_of_morse3Strip_5d`)**:
Unconditionally constructs `Morse3LayerPackage5D` on any smooth metrizable second-countable
5-manifold `X` over a Morse-3 strip `[a, b]` (`a < v < b`) by exact `-F` duality! -/
theorem exists_upper3HandleLayer_of_morse3Strip_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    (hδ_sep : ∀ k, slabCut k + δ_wall k < slabCut (k + 1) - δ_wall (k + 1))
    {X_vf : SmoothVectorField 5 X}
    (hX_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hK_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut k ∧ a ≤ F x ∧ F x ≤ b})
    (hX_nn : ∀ w, a ≤ F w → F w ≤ b → 0 ≤ X_vf.lieDeriv F w)
    (hX_pos : ∀ w, a ≤ F w → F w ≤ b → (0 < X_vf.lieDeriv F w ↔ ¬ IsCriticalPt 5 F w))
    (hcrit_val : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p → F p = v)
    (hcrit_wallFree : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∀ k : ℕ, δ_wall k < |r_sm p - slabCut k|)
    (hcrit_fin : ∀ k : ℕ, {p : X | r_sm p ≤ slabCut k ∧ a ≤ F p ∧ F p ≤ b ∧ IsCriticalPt 5 F p}.Finite)
    (hcrit_morse3 : ∀ p : X, a ≤ F p → F p ≤ b → IsCriticalPt 5 F p →
      ∃ φ : OpenPartialHomeomorph X Euc5,
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, F (φ.symm y) = F p + morseQuad 3 5 y) :
    let hreg_a : ∀ x : X, F x = a → ¬ IsCriticalPt 5 F x := fun x hx hc => by
      have hv := hcrit_val x (le_of_eq hx.symm) (hx.symm ▸ hav.le.trans hvb.le) hc
      linarith
    Nonempty (Morse3LayerPackage5D (r_sm := r_sm) hF_sm slabCut a b hreg_a) := by
  classical
  intro hreg_a
  -- Step 1: Dualize `(F, X_vf, slabCut, δ_wall, a, v, b)` to `(-F, -X_vf, slabCut', δ_wall', -b, -v, -a)`.
  let F' : X → ℝ := fun x => -F x
  let slabCut' : ℕ → ℝ := fun k => slabCut (k + 1)
  let δ_wall' : ℕ → ℝ := fun k => δ_wall (k + 1)
  have hF'_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F' := hF_sm.neg
  have hslab'_mono : StrictMono slabCut' := fun m n hmn => hslab_mono (by omega)
  have hslab'_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut' (2 * N + 2) := fun x => by
    obtain ⟨N, hN⟩ := hslab_unbdd x
    exact ⟨N, lt_trans hN (hslab_mono (by omega))⟩
  have hδ'_pos : ∀ k, 0 < δ_wall' k := fun k => hδ_pos (k + 1)
  have hδ'_sep : ∀ k, slabCut' k + δ_wall' k < slabCut' (k + 1) - δ_wall' (k + 1) :=
    fun k => hδ_sep (k + 1)
  have hX'_walls : HasAlternatingWallSignsOn r_sm slabCut' δ_wall' true X_vf.neg :=
    hasAlternatingWallSignsOn_shift_neg hX_walls
  have hK'_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut' k ∧ -b ≤ F' x ∧ F' x ≤ -a} := fun k => by
    have hEq : {x : X | r_sm x ≤ slabCut' k ∧ -b ≤ F' x ∧ F' x ≤ -a} =
        {x : X | r_sm x ≤ slabCut (k + 1) ∧ a ≤ F x ∧ F x ≤ b} := by
      ext x; dsimp only [F', slabCut']; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hEq]; exact hK_cpt (k + 1)
  have hreg_a' : ∀ x : X, F' x = -a → ¬ IsCriticalPt 5 F' x := fun x hx hc =>
    hreg_a x (by dsimp only [F'] at hx; linarith) ((isCriticalPt_neg_iff_5d hF_sm x).mp hc)
  -- Step 2: Run the unconditional Part 1 index-2 pipeline on `(-F, -X_vf)`!
  obtain ⟨D'⟩ := exists_adapted_morse2_strip_data_5d hF'_sm hr_sm hslab'_mono hslab'_unbdd
    hδ'_pos hδ'_sep hX'_walls (a := -b) (v := -v) (b := -a) (by linarith) (by linarith)
    (fun w h1 h2 => by rw [neg_vf_lieDeriv_neg_5d X_vf hF_sm w]; exact hX_nn w (by linarith) (by linarith))
    (fun w h1 h2 => by
      rw [neg_vf_lieDeriv_neg_5d X_vf hF_sm w, isCriticalPt_neg_iff_5d hF_sm w]
      exact hX_pos w (by linarith) (by linarith))
    (fun p h1 h2 hc => by
      dsimp only [F']
      have := hcrit_val p (by linarith) (by linarith) ((isCriticalPt_neg_iff_5d hF_sm p).mp hc)
      linarith)
    (fun p h1 h2 hc k =>
      hcrit_wallFree p (by linarith) (by linarith) ((isCriticalPt_neg_iff_5d hF_sm p).mp hc) (k + 1))
    (fun k => (hcrit_fin (k + 1)).subset fun p hp =>
      ⟨hp.1, by linarith [hp.2.2.1], by linarith [hp.2.1], (isCriticalPt_neg_iff_5d hF_sm p).mp hp.2.2.2⟩)
    (fun p h1 h2 hc => by
      obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hφ_quad⟩ :=
        hcrit_morse3 p (by linarith) (by linarith) ((isCriticalPt_neg_iff_5d hF_sm p).mp hc)
      refine ⟨φ.transHomeomorph swapEuc23.toHomeomorph, hp_src, ?_, ?_, ?_, ?_⟩
      · change swapEuc23 (φ p) = 0; rw [hφp, map_zero]
      · exact swapEuc23.contDiff.contMDiff.comp_contMDiffOn hφ_sm
      · exact hφs_sm.comp swapEuc23.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
      · intro y hy
        dsimp only [F']
        change -(F (φ.symm (swapEuc23.symm y))) = -F p + morseQuad 2 5 y
        rw [hφ_quad (swapEuc23.symm y) hy]
        have hmq := morseQuad_2_swapEuc23 (swapEuc23.symm y)
        rw [swapEuc23.apply_symm_apply] at hmq
        linarith)
  obtain ⟨O'⟩ := exists_obstacle_avoiding_flow_5d hF'_sm hr_sm hslab'_mono hslab'_unbdd hδ'_pos hK'_cpt D'
  obtain ⟨T'⟩ := exists_morse2_trajectories_data_5d hF'_sm hr_sm hslab'_mono hslab'_unbdd hδ'_pos
    (by linarith) (by linarith) hreg_a' D' O'
  obtain ⟨P'⟩ := exists_lower2HandleLayer_of_morse2Trajectories_5d hF'_sm hr_sm hslab'_mono hslab'_unbdd
    hδ'_pos (by linarith) (by linarith) hK'_cpt D' O' T'
  -- Step 3: Canonical identifications between `F`-spaces and `F'`-spaces!
  let W_ab := {x : X // a ≤ F x ∧ F x ≤ b}
  let W_ab' := {x : X // -b ≤ F' x ∧ F' x ≤ -a}
  let M_a := {x : X // F x = a}
  let M_b := {x : X // F x = b}
  let M_a' := {x : X // F' x = -a}
  let M_b' := {x : X // F' x = -b}
  let eW : W_ab' ≃ₜ W_ab :=
    { toFun := fun x => ⟨x.1, by have h := x.2.2; dsimp only [F'] at h; linarith,
        by have h := x.2.1; dsimp only [F'] at h; linarith⟩
      invFun := fun x => ⟨x.1, by dsimp only [F']; linarith [x.2.2], by dsimp only [F']; linarith [x.2.1]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x => ⟨by have h := x.2.2; dsimp only [F'] at h; linarith,
        by have h := x.2.1; dsimp only [F'] at h; linarith⟩)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun x => ⟨by dsimp only [F']; linarith [x.2.2],
        by dsimp only [F']; linarith [x.2.1]⟩) }
  let eA : M_a' ≃ₜ M_a :=
    { toFun := fun x => ⟨x.1, by have h := x.2; dsimp only [F'] at h; linarith⟩
      invFun := fun x => ⟨x.1, by dsimp only [F']; linarith [x.2]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x => by have h := x.2; dsimp only [F'] at h; linarith)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun x => by dsimp only [F']; linarith [x.2]) }
  let eB : M_b' ≃ₜ M_b :=
    { toFun := fun x => ⟨x.1, by have h := x.2; dsimp only [F'] at h; linarith⟩
      invFun := fun x => ⟨x.1, by dsimp only [F']; linarith [x.2]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x => by have h := x.2; dsimp only [F'] at h; linarith)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun x => by dsimp only [F']; linarith [x.2]) }
  let eCrit : CritInStrip5D F a b ≃ CritInStrip5D F' (-b) (-a) :=
    { toFun := fun p => ⟨p.1, by dsimp only [F']; linarith [p.2.2.1], by dsimp only [F']; linarith [p.2.1],
        (isCriticalPt_neg_iff_5d hF_sm p.1).mpr p.2.2.2⟩
      invFun := fun p => ⟨p.1, by have h := p.2.2.1; dsimp only [F'] at h; linarith,
        by have h := p.2.1; dsimp only [F'] at h; linarith,
        (isCriticalPt_neg_iff_5d hF_sm p.1).mp p.2.2.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  -- Step 4: Construct `Upper3HandleCobordism5D` and verify ALL fields!
  let collarHi : Set W_ab := eW '' P'.lo.collarLo
  let eColSet : collarHi ≃ₜ P'.lo.collarLo :=
    { toFun := fun x => ⟨eW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply]⟩
      invFun := fun y => ⟨eW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eW.symm_apply_apply y.1)
      continuous_toFun := (eW.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => by dsimp only [Function.comp_apply]; rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply])
      continuous_invFun := (eW.continuous.comp continuous_subtype_val).subtype_mk (fun y => ⟨y.1, y.2, rfl⟩) }
  let collarHiHomeo : collarHi ≃ₜ (M_b × unitInterval) :=
    (eColSet.trans P'.lo.collarLoHomeo).trans (eB.prodCongr collarLoToUnitInterval)
  let H3 : CritInStrip5D F a b → Set W_ab := fun j => eW '' P'.lo.H2 (eCrit j)
  let eH3Set : ∀ j, H3 j ≃ₜ P'.lo.H2 (eCrit j) := fun j =>
    { toFun := fun x => ⟨eW.symm x.1, by rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply]⟩
      invFun := fun y => ⟨eW y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext (eW.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eW.symm_apply_apply y.1)
      continuous_toFun := (eW.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun x => by dsimp only [Function.comp_apply]; rcases x.2 with ⟨y, hy, hEq⟩; rwa [← hEq, eW.symm_apply_apply])
      continuous_invFun := (eW.continuous.comp continuous_subtype_val).subtype_mk (fun y => ⟨y.1, y.2, rfl⟩) }
  let h3Chart : ∀ j, H3 j ≃ₜ ModelH3 := fun j =>
    ((eH3Set j).trans (P'.lo.h2Chart (eCrit j))).trans modelH2EquivModelH3
  -- Attaching tubes `C j ⊆ M_a` via `eA ∘ T'.belt2Map (eCrit j) ∘ modelBelt2EquivModelAttach3.symm`!
  let attach3Map : CritInStrip5D F a b → ModelAttach3 → M_a := fun j q =>
    eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q))
  have hattach3_cont : ∀ j, Continuous (attach3Map j) := fun j => by
    have hbelt_cont : Continuous (T'.belt2Map (eCrit j)) := by
      rw [← P'.belt2_eq]; exact P'.lo.continuous_belt2 (eCrit j)
    exact eA.continuous.comp (hbelt_cont.comp modelBelt2EquivModelAttach3.symm.continuous)
  have hattach3_inj : ∀ j, Function.Injective (attach3Map j) := fun j q₁ q₂ hEq => by
    have h1 := eA.injective hEq
    rw [T'.belt2Map_eq_loTube, T'.belt2Map_eq_loTube] at h1
    have h2 := T'.injective_loTube (eCrit j) h1
    have hfst : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₁).1,
        (modelBelt2EquivModelAttach3.symm q₁).2.1⟩).1.1 =
        (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₂).1,
        (modelBelt2EquivModelAttach3.symm q₂).2.1⟩).1.1 := congrArg (fun p => p.1.1) h2
    have hsnd : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₁).1,
        (modelBelt2EquivModelAttach3.symm q₁).2.1⟩).2.1 =
        (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₂).1,
        (modelBelt2EquivModelAttach3.symm q₂).2.1⟩).2.1 := congrArg (fun p => p.2.1) h2
    have hcap : modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₁).1,
        (modelBelt2EquivModelAttach3.symm q₁).2.1⟩ =
        modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q₂).1,
        (modelBelt2EquivModelAttach3.symm q₂).2.1⟩ :=
      Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd)
    have hH2 := (modelH2ToDiskCap one_pos).injective hcap
    exact modelBelt2EquivModelAttach3.symm.injective (Subtype.ext (congrArg (Subtype.val : ModelH2 → _) hH2))
  have hModelAttach3_cpt : CompactSpace ModelAttach3 := by
    have hcl : IsClosed {q : ModelH3 | q.1 ∈ ModelAttach3} := by
      have hEq : {q : ModelH3 | q.1 ∈ ModelAttach3} =
          (fun q : ModelH3 => (modelH3ToDiskCap one_pos q).1.1) ⁻¹' unitSphere 3 := by
        ext q; exact (modelH3ToDiskCap_mem_ModelAttach3 one_pos q).symm
      rw [hEq]
      exact Metric.isClosed_sphere.preimage
        (continuous_subtype_val.comp (continuous_fst.comp (modelH3ToDiskCap one_pos).continuous))
    have : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    have : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace ModelH3 := (modelH3ToDiskCap one_pos).symm.compactSpace
    have : CompactSpace {q : ModelH3 | q.1 ∈ ModelAttach3} := isCompact_iff_compactSpace.mp hcl.isCompact
    let eSub : ModelAttach3 ≃ₜ {q : ModelH3 | q.1 ∈ ModelAttach3} :=
      { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2⟩
        invFun := fun q => ⟨q.1.1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact eSub.symm.compactSpace
  have hattach3_emb : ∀ j, Topology.IsClosedEmbedding (attach3Map j) := fun j =>
    (hattach3_cont j).isClosedEmbedding (hattach3_inj j)
  let C_set : CritInStrip5D F a b → Set M_a := fun j => Set.range (attach3Map j)
  let attach3 : ∀ j, ModelAttach3 ≃ₜ C_set j := fun j => (hattach3_emb j).isEmbedding.toHomeomorph
  have hC_disj : Pairwise (Disjoint on C_set) := fun j₁ j₂ hne => by
    change Disjoint (C_set j₁) (C_set j₂)
    rw [Set.disjoint_left]
    rintro m ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
    have h1 := eA.injective hEq
    rw [T'.belt2Map_eq_loTube, T'.belt2Map_eq_loTube] at h1
    exact Set.disjoint_left.mp (T'.disjoint_loTube (eCrit.injective.ne hne)) ⟨_, rfl⟩ ⟨_, h1⟩
  have hC_lf : LocallyFinite C_set := fun m => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := T'.locallyFinite_loTube (eA.symm m)
    refine ⟨eA.symm ⁻¹' U, eA.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
      (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
    rcases hj with ⟨x, ⟨q, rfl⟩, hxU⟩
    refine ⟨T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q), ?_, ?_⟩
    · rw [T'.belt2Map_eq_loTube]; exact ⟨_, rfl⟩
    · simpa [attach3Map] using hxU
  let botEmb : M_a → W_ab := fun y => eW (P'.lo.topEmb (eA.symm y))
  let hhi : Upper3HandleCobordism5D W_ab M_a M_b (CritInStrip5D F a b) :=
    { collarHi := collarHi
      isClosed_collarHi := eW.isClosedMap _ P'.lo.isClosed_collarLo
      collarHiHomeo := collarHiHomeo
      H3 := H3
      isClosed_H3 := fun j => eW.isClosedMap _ (P'.lo.isClosed_H2 (eCrit j))
      disjoint_H3 := fun j₁ j₂ hne =>
        Set.disjoint_image_of_injective eW.injective (P'.lo.disjoint_H2 (eCrit.injective.ne hne))
      locallyFinite_H3 := fun w => by
        obtain ⟨U, hU_nhds, hU_fin⟩ := P'.lo.locallyFinite_H2 (eW.symm w)
        refine ⟨eW.symm ⁻¹' U, eW.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
          (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
        rcases hj with ⟨z, ⟨z', hz', rfl⟩, hzU⟩
        exact ⟨z', hz', by simpa using hzU⟩
      h3Chart := h3Chart
      cover_hi := by
        ext w; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
        have hmem : eW.symm w ∈ P'.lo.collarLo ∪ ⋃ p, P'.lo.H2 p := P'.lo.cover_lo.symm ▸ Set.mem_univ _
        rcases hmem with hcol | hH
        · exact Or.inl ⟨eW.symm w, hcol, eW.apply_symm_apply w⟩
        · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hH
          exact Or.inr ⟨eCrit.symm p, eW.symm w, by rwa [eCrit.apply_symm_apply], eW.apply_symm_apply w⟩
      C := C_set
      isClosed_C := fun j => (hattach3_emb j).isClosed_range
      disjoint_C := hC_disj
      locallyFinite_C := hC_lf
      attach3 := attach3
      botEmb := botEmb
      continuous_botEmb := eW.continuous.comp (P'.lo.continuous_topEmb.comp eA.symm.continuous)
      botEmb_attach3 := fun j q => by
        change eW (P'.lo.topEmb (eA.symm (eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q))))) =
          eW ((P'.lo.h2Chart (eCrit j)).symm (modelH2EquivModelH3.symm ⟨q.1, q.2.1⟩)).1
        rw [eA.symm_apply_apply, ← P'.belt2_eq]
        exact congrArg eW (P'.lo.topEmb_belt2 (eCrit j) (modelBelt2EquivModelAttach3.symm q)) }
  -- Step 5: Upper belt embeddings `hiBelt3`, exterior flow `hiFlow`, radius-2 tubes `hiTube`, and `attAnn`!
  let hiBelt3 : CritInStrip5D F a b → ModelBelt3 → M_b := fun j q =>
    eB (T'.attach2Map (eCrit j) (modelA2EquivModelBelt3.symm q))
  have hhiBelt3_cont : ∀ j, Continuous (hiBelt3 j) := fun j =>
    eB.continuous.comp ((T'.continuous_attach2Map (eCrit j)).comp modelA2EquivModelBelt3.symm.continuous)
  have hhiBelt3_inj : ∀ j, Function.Injective (hiBelt3 j) := fun j q₁ q₂ hEq =>
    modelA2EquivModelBelt3.symm.injective (T'.injective_attach2Map (eCrit j) (eB.injective hEq))
  have hhiBelt3_disj : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j)) := fun j₁ j₂ hne => by
    change Disjoint (Set.range (hiBelt3 j₁)) (Set.range (hiBelt3 j₂))
    rw [Set.disjoint_left]
    rintro m ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
    exact Set.disjoint_left.mp (T'.disjoint_attach2Map (eCrit.injective.ne hne)) ⟨_, rfl⟩ ⟨_, eB.injective hEq⟩
  have hhiBelt3_lf : LocallyFinite (fun j => Set.range (hiBelt3 j)) := fun m => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := T'.locallyFinite_attach2Map (eB.symm m)
    refine ⟨eB.symm ⁻¹' U, eB.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
      (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
    rcases hj with ⟨x, ⟨q, rfl⟩, hxU⟩
    exact ⟨T'.attach2Map (eCrit j) (modelA2EquivModelBelt3.symm q), ⟨_, rfl⟩, by simpa [hiBelt3] using hxU⟩
  -- Equivalence of exterior domains for `hiFlow`:
  have hDomAtt3_iff : ∀ m : M_a,
      m ∈ ((⋃ j, (fun q : ModelAttach3 => (hhi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_a) ↔
      eA.symm m ∈ ((⋃ p, T'.belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_a') := fun m => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnotB3, hEq⟩
      refine ⟨eCrit j, modelBelt2EquivModelAttach3.symm q, ?_, ?_⟩
      · intro hA2
        exact hnotB3 ((modelH2EquivModelH3_symm_mem_ModelA2 ⟨q.1, q.2.1⟩).mp hA2)
      · change T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q) = eA.symm m
        rw [← hEq]; exact (eA.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotA2, hEq⟩
      refine ⟨eCrit.symm p, modelBelt2EquivModelAttach3 q, ?_, ?_⟩
      · intro hB3
        exact hnotA2 ((modelH2EquivModelH3_mem_ModelBelt3 ⟨q.1, q.2.1⟩).mp hB3)
      · change eA (T'.belt2Map (eCrit (eCrit.symm p))
          (modelBelt2EquivModelAttach3.symm (modelBelt2EquivModelAttach3 q))) = m
        rw [eCrit.apply_symm_apply, modelBelt2EquivModelAttach3.symm_apply_apply, hEq, eA.apply_symm_apply]
  have hDomBelt3_iff : ∀ m : M_b,
      m ∈ ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M_b) ↔
      eB.symm m ∈ ((⋃ p, T'.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M_b') := fun m => by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnotA3, hEq⟩
      refine ⟨eCrit j, modelA2EquivModelBelt3.symm q, ?_, ?_⟩
      · intro hB2
        exact hnotA3 ((modelH2EquivModelH3_symm_mem_ModelBelt2 ⟨q.1, q.2.1⟩).mp hB2)
      · change T'.attach2Map (eCrit j) (modelA2EquivModelBelt3.symm q) = eB.symm m
        rw [← hEq]; exact (eB.symm_apply_apply _).symm
    · rintro ⟨p, q, hnotB2, hEq⟩
      refine ⟨eCrit.symm p, modelA2EquivModelBelt3 q, ?_, ?_⟩
      · intro hA3
        exact hnotB2 ((modelH2EquivModelH3_mem_ModelAttach3 ⟨q.1, q.2.1⟩).mp hA3)
      · change eB (T'.attach2Map (eCrit (eCrit.symm p))
          (modelA2EquivModelBelt3.symm (modelA2EquivModelBelt3 q))) = m
        rw [eCrit.apply_symm_apply, modelA2EquivModelBelt3.symm_apply_apply, hEq, eB.apply_symm_apply]
  let eDomA : ((⋃ j, (fun q : ModelAttach3 => (hhi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_a) ≃ₜ
      ((⋃ p, T'.belt2Map p '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_a') :=
    { toFun := fun m => ⟨eA.symm m.1, (hDomAtt3_iff m.1).mp m.2⟩
      invFun := fun m => ⟨eA m.1, (hDomAtt3_iff (eA m.1)).mpr (by rw [eA.symm_apply_apply]; exact m.2)⟩
      left_inv := fun m => Subtype.ext (eA.apply_symm_apply m.1)
      right_inv := fun m => Subtype.ext (eA.symm_apply_apply m.1)
      continuous_toFun := (eA.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eA.continuous.comp continuous_subtype_val).subtype_mk _ }
  let eDomB : ((⋃ p, T'.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M_b') ≃ₜ
      ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M_b) :=
    { toFun := fun m => ⟨eB m.1, (hDomBelt3_iff (eB m.1)).mpr (by rw [eB.symm_apply_apply]; exact m.2)⟩
      invFun := fun m => ⟨eB.symm m.1, (hDomBelt3_iff m.1).mp m.2⟩
      left_inv := fun m => Subtype.ext (eB.symm_apply_apply m.1)
      right_inv := fun m => Subtype.ext (eB.apply_symm_apply m.1)
      continuous_toFun := (eB.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eB.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let hiFlow := (eDomA.trans T'.loFlow.symm).trans eDomB
  -- Radius-2 attaching tubes `hiTube` on `M_a`:
  let hiTube : CritInStrip5D F a b → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_a :=
    fun j p => eA (T'.loTube (eCrit j) (p.2, p.1))
  -- Smooth `C^∞` diffeomorphism `eA : M_a' ≃ M_a` for transporting `T'.beltAnn` → `attAnn`!
  let _ : ChartedSpace Euc4 M_a := regularLevelChartedSpace hF_sm hreg_a
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M_a := (regular_level_is_smooth_4manifold hF_sm hreg_a).1
  let _ : ChartedSpace Euc4 M_a' := regularLevelChartedSpace hF'_sm hreg_a'
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M_a' := (regular_level_is_smooth_4manifold hF'_sm hreg_a').1
  have heA_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eA := fun x =>
    contMDiffAt_regularLevel_subtype_mk hF_sm hreg_a
      ((regular_level_is_smooth_4manifold hF'_sm hreg_a').2 x)
  have heA_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eA.symm := fun x =>
    contMDiffAt_regularLevel_subtype_mk hF'_sm hreg_a'
      ((regular_level_is_smooth_4manifold hF_sm hreg_a).2 x)
  let attAnn : CritInStrip5D F a b → AnnularCInfFramedSphere M_a ∅ := fun j =>
    (T'.beltAnn (eCrit j)).compDiffeo eA heA_sm
  -- Helper for evaluating `hhi.collarHiHomeo.symm`:
  have hcolHi_symm_val : ∀ (m₁ : M_b) (s : unitInterval),
      (hhi.collarHiHomeo.symm (m₁, s)).1 =
        eW (P'.lo.collarLoHomeo.symm (eB.symm m₁, collarLoToUnitInterval.symm s)).1 := fun _ _ => rfl
  have hh3Chart_symm_val : ∀ (j : CritInStrip5D F a b) (q : ModelH3),
      ((hhi.h3Chart j).symm q).1 =
        eW ((P'.lo.h2Chart (eCrit j)).symm (modelH2EquivModelH3.symm q)).1 := fun _ _ => rfl
  -- Step 6: Assemble `Morse3LayerPackage5D`!
  refine ⟨{
    hi := hhi
    botEmb_val := fun y => P'.topEmb_val (eA.symm y)
    collarHi_top_val := fun x => by
      change (P'.lo.collarLoHomeo.symm (eB.symm x, collarLoToUnitInterval.symm 1)).1.1 = x.1
      rw [collarLoToUnitInterval_symm_one]
      exact P'.collarLo_bot_val (eB.symm x)
    hiBelt3 := hiBelt3
    continuous_hiBelt3 := hhiBelt3_cont
    injective_hiBelt3 := hhiBelt3_inj
    disjoint_hiBelt3 := hhiBelt3_disj
    locallyFinite_hiBelt3 := hhiBelt3_lf
    hiBelt3_collar := fun j q => by
      rw [hcolHi_symm_val, hh3Chart_symm_val, collarLoToUnitInterval_symm_zero]
      apply congrArg eW
      have h1 : eB.symm (hiBelt3 j q) = (P'.lo.attach2 (eCrit j) (modelA2EquivModelBelt3.symm q)).1 := by
        rw [P'.attach2_val]; exact eB.symm_apply_apply _
      rw [h1]
      exact (P'.lo.h2_attach_eq (eCrit j) (modelA2EquivModelBelt3.symm q)).symm
    hiFlow := hiFlow
    hiFlow_collar := fun m => by
      rw [hcolHi_symm_val, collarLoToUnitInterval_symm_zero]
      apply congrArg eW
      have h1 : eB.symm (hiFlow m).1 = (T'.loFlow.symm (eDomA m)).1 := eB.symm_apply_apply _
      rw [h1]
      have h2 := P'.loFlow_collar (T'.loFlow.symm (eDomA m))
      rw [T'.loFlow.apply_symm_apply] at h2
      exact h2.symm
    hiFlow_corner := fun j q hB hm => by
      change eB (T'.loFlow.symm (eDomA ⟨attach3Map j q, hm⟩)).1 = hiBelt3 j ⟨q.1, hB⟩
      apply congrArg eB
      let q' : ModelA2 := modelA2EquivModelBelt3.symm ⟨q.1, hB⟩
      have hq'_B2 : q'.1 ∈ ModelBelt2 := (modelH2EquivModelH3_symm_mem_ModelBelt2 ⟨q.1, q.2.1⟩).mpr q.2
      have hAtt_dom : T'.attach2Map (eCrit j) q' ∈
          ((⋃ p, T'.attach2Map p '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M_b') := by
        rintro hmem
        obtain ⟨p', r', hnotB2, hEq'⟩ := Set.mem_iUnion.mp hmem
        have hp' : p' = eCrit j := by
          by_contra hne
          exact Set.disjoint_left.mp (T'.disjoint_attach2Map hne) ⟨r', rfl⟩ ⟨q', hEq'.symm⟩
        subst hp'
        have hrr' : r' = q' := T'.injective_attach2Map (eCrit j) hEq'
        exact hnotB2 (hrr' ▸ hq'_B2)
      have hcor := T'.loFlow_corner (eCrit j) q' hq'_B2 hAtt_dom
      have heq_dom : eDomA ⟨attach3Map j q, hm⟩ = T'.loFlow ⟨T'.attach2Map (eCrit j) q', hAtt_dom⟩ := by
        apply Subtype.ext
        rw [hcor]
        change eA.symm (eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q))) =
          T'.belt2Map (eCrit j) ⟨q'.1, hq'_B2⟩
        rw [eA.symm_apply_apply]
        rfl
      rw [heq_dom, T'.loFlow.symm_apply_apply]
    hi_inter_collar_H3 := fun j m₁ s q hEq => by
      rw [hcolHi_symm_val, hh3Chart_symm_val] at hEq
      have hEq' := eW.injective hEq
      obtain ⟨hA2, ht_eq, hm_eq⟩ :=
        P'.lo_inter_collar_H2 (eCrit j) (eB.symm m₁) (collarLoToUnitInterval.symm s)
          (modelH2EquivModelH3.symm q) hEq'
      have hB3 : q.1 ∈ ModelBelt3 := (modelH2EquivModelH3_symm_mem_ModelA2 q).mp hA2
      have hs0 : s = 0 := by
        have h1 := (collarLoToUnitInterval_eq_zero_iff (collarLoToUnitInterval.symm s)).mpr ht_eq
        rwa [collarLoToUnitInterval.apply_symm_apply] at h1
      refine ⟨hB3, hs0, ?_⟩
      rw [P'.attach2_val] at hm_eq
      have hm_eq' : m₁ = eB (T'.attach2Map (eCrit j) ⟨(modelH2EquivModelH3.symm q).1, hA2⟩) := by
        rw [← hm_eq, eB.apply_symm_apply]
      exact hm_eq'
    hi_inter_bot_collar := fun m m₁ s hEq => by
      rw [hcolHi_symm_val] at hEq
      have hEq' := (eW.injective hEq).symm
      obtain ⟨ht_eq, hm₁_dom, hm_eq⟩ :=
        P'.lo_inter_top_collar (eB.symm m₁) (collarLoToUnitInterval.symm s) (eA.symm m) hEq'
      have hs0 : s = 0 := by
        have h1 := (collarLoToUnitInterval_eq_zero_iff (collarLoToUnitInterval.symm s)).mpr ht_eq
        rwa [collarLoToUnitInterval.apply_symm_apply] at h1
      have hm_dom : m ∈ ((⋃ k, (fun r : ModelAttach3 => (hhi.attach3 k r).1) ''
          {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ : Set M_a) :=
        (hDomAtt3_iff m).mpr (hm_eq ▸ (T'.loFlow ⟨eB.symm m₁, hm₁_dom⟩).2)
      refine ⟨hs0, hm_dom, ?_⟩
      change m₁ = eB (T'.loFlow.symm (eDomA ⟨m, hm_dom⟩)).1
      have heq_sub : eDomA ⟨m, hm_dom⟩ = T'.loFlow ⟨eB.symm m₁, hm₁_dom⟩ := Subtype.ext hm_eq
      rw [heq_sub, T'.loFlow.symm_apply_apply, eB.apply_symm_apply]
    hi_inter_bot_H3 := fun j m q hEq => by
      rw [hh3Chart_symm_val] at hEq
      have hEq' := eW.injective hEq
      obtain ⟨hB2, hm_eq⟩ := P'.lo_inter_top_H2 (eCrit j) (eA.symm m) (modelH2EquivModelH3.symm q) hEq'
      have hA3 : q.1 ∈ ModelAttach3 := (modelH2EquivModelH3_symm_mem_ModelBelt2 q).mp hB2
      refine ⟨hA3, ?_⟩
      rw [P'.belt2_eq] at hm_eq
      change m = eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm ⟨q.1, hA3⟩))
      rw [← eA.apply_symm_apply m]
      exact congrArg eA hm_eq
    hiTube := hiTube
    continuous_hiTube := fun j =>
      eA.continuous.comp ((T'.continuous_loTube (eCrit j)).comp continuous_swap)
    injective_hiTube := fun j p₁ p₂ hEq => by
      have h1 := T'.injective_loTube (eCrit j) (eA.injective hEq)
      exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
    disjoint_hiTube := fun j₁ j₂ hne => by
      change Disjoint (Set.range (hiTube j₁)) (Set.range (hiTube j₂))
      rw [Set.disjoint_left]
      rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      exact Set.disjoint_left.mp (T'.disjoint_loTube (eCrit.injective.ne hne))
        ⟨(p₁.2, p₁.1), rfl⟩ ⟨(p₂.2, p₂.1), eA.injective hEq⟩
    locallyFinite_hiTube := fun m => by
      obtain ⟨U, hU_nhds, hU_fin⟩ := T'.locallyFinite_loTube (eA.symm m)
      refine ⟨eA.symm ⁻¹' U, eA.symm.continuous.continuousAt.preimage_mem_nhds hU_nhds,
        (hU_fin.preimage eCrit.injective.injOn).subset fun j hj => ?_⟩
      rcases hj with ⟨x, ⟨p, rfl⟩, hxU⟩
      exact ⟨T'.loTube (eCrit j) (p.2, p.1), ⟨(p.2, p.1), rfl⟩, by simpa [hiTube] using hxU⟩
    hiAtt_eq_hiTube := fun j q => by
      change eA (T'.belt2Map (eCrit j) (modelBelt2EquivModelAttach3.symm q)) = _
      rw [T'.belt2Map_eq_loTube]
      dsimp only [hiTube]
      apply congrArg (fun p => eA (T'.loTube (eCrit j) p))
      have hswap := modelH2ToDiskCap_modelH2EquivModelH3_symm ⟨q.1, q.2.1⟩
      have h1 : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q).1,
          (modelBelt2EquivModelAttach3.symm q).2.1⟩).1.1 =
          (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 :=
        congrArg (fun z => z.1.1) hswap
      have h2 : (modelH2ToDiskCap one_pos ⟨(modelBelt2EquivModelAttach3.symm q).1,
          (modelBelt2EquivModelAttach3.symm q).2.1⟩).2.1 =
          (modelH3ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1 :=
        congrArg (fun z => z.2.1) hswap
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    attAnn := attAnn
    hiTube_eq_attAnn := fun j θ w => by
      change eA (T'.loTube (eCrit j) (w, θ)) = eA ((T'.beltAnn (eCrit j)).extMap (θ.1, (1 / 2 : ℝ) • w.1))
      exact congrArg eA (T'.loTube_eq_beltAnn (eCrit j) w θ)
    attAnn_bijective_fderiv := fun j θ =>
      (T'.beltAnn (eCrit j)).compDiffeo_bijective_fderiv eA heA_sm heA_symm_sm θ
        (T'.beltAnn_bijective_fderiv (eCrit j) θ)
    collarHi_slab_upper := fun x s m hxm =>
      P'.collarLo_slab_upper (eB.symm x) (collarLoToUnitInterval.symm s) m hxm
    collarHi_slab_lower := fun x s m hxm =>
      P'.collarLo_slab_lower (eB.symm x) (collarLoToUnitInterval.symm s) m hxm
    h3_slab_upper := fun j q m hjm => by
      have hle : D'.slabOf (eCrit j) ≤ 2 * m + 1 := by
        cases hs : D'.slabOf (eCrit j) with
        | zero => omega
        | succ s =>
          have hmem : (eCrit j).1 ∈ wallFreeSlabOn r_sm slabCut' δ_wall' (s + 1) := hs ▸ D'.slabOf_mem (eCrit j)
          have hgt : slabCut' s < r_sm j.1 := wallFreeSlabOn_gt_slabCut hδ'_pos hmem
          have hlt_idx : s + 1 < 2 * m + 2 := hslab_mono.lt_iff_lt.mp (lt_trans hgt hjm)
          omega
      exact P'.h2_slab_upper (eCrit j) (modelH2EquivModelH3.symm q) m hle
    h3_slab_lower := fun j q m hjm => by
      have hge : 2 * m + 1 ≤ D'.slabOf (eCrit j) := by
        have hmem := D'.slabOf_mem (eCrit j)
        have hlt : r_sm j.1 < slabCut' (D'.slabOf (eCrit j)) :=
          wallFreeSlabOn_lt_slabCut hδ'_pos hmem
        have hlt_idx : 2 * m + 1 < D'.slabOf (eCrit j) + 1 :=
          hslab_mono.lt_iff_lt.mp (lt_trans hjm hlt)
        omega
      exact P'.h2_slab_lower (eCrit j) (modelH2EquivModelH3.symm q) m hge }⟩

end Pure3HandleLayer5D

end Poincare4DModern.Outer
