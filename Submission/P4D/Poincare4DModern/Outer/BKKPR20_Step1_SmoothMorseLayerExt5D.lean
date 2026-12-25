import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerRegularStrip5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 (Part G) — Boundaryless Smooth Extension `CappedExt U` & Wall-Trapped VF Extension

Given a `WallTrappedSelfIndexedStructure hU D eU δ` `S` on `CappedCylinder U` together with the
natural boundary collar data `CappedBoundaryCollarData5D S` (which ALREADY holds out of the box from
`WallTrappedMorseFlow5D.exists_wall_trapped_gradient_on_cappedCylinder` and is automatically
preserved by compact-support interior self-indexing and handle trading), this module constructs:

1. The boundaryless smooth metrizable second-countable 5-manifold
   `CappedExt U := {z : P × ℝ // -1/2 < z.2 ∧ (z.2 < 1 ∨ (z.1 ∈ U ∧ z.2 < 3/2))}`
   equipped with canonical product charts matching `CappedInterior U` identically in coordinates.
2. Smooth extensions `F_ext, r_ext : CappedExt U → ℝ` agreeing identically with `(S.F_self, S.r_sm)`
   on `CappedInterior U`, with:
   - `eCyl : CappedCylinder U ≃ₜ {z : CappedExt U // -1/2 ≤ F_ext z ∧ F_ext z ≤ 11/2}`,
   - `eBotLvl : {z : CappedExt U // F_ext z = -1/2} ≃ₜ P` (`x ↦ cappedBottom U x`),
   - `eTopLvl : {z : CappedExt U // F_ext z = 11/2} ≃ₜ (⟨U, hU⟩ : TopologicalSpace.Opens P)`,
   - `eMidLvl : {z : CappedExt U // F_ext z = 5/2} ≃ₜ {w : CappedInterior U // S.F_self w.1 = 5/2}`
     (with `ContMDiff ∞` in both directions!).
3. A globally `C^∞` wall-trapped gradient-like vector field `X_ext : SmoothVectorField 5 (CappedExt U)`
   gluing `S.X_self` (on `E_int`) with `∂/∂t + c_col(z) * σ_wall(r_ext z) • G_r(z)` (on `E_bot ∪ E_top`),
   satisfying:
   - `HasAlternatingWallSignsOn r_ext S.slabCut S.δ_wall true X_ext` EVERYWHERE on `CappedExt U`,
   - `0 ≤ X_ext.lieDeriv F_ext z` and `0 < X_ext.lieDeriv F_ext z ↔ ¬ IsCriticalPt 5 F_ext z`,
   - compact sublevels `{z | r_ext z ≤ S.slabCut k ∧ a ≤ F_ext z ∧ F_ext z ≤ b}` for all `[a, b] ⊆ [-1/2, 11/2]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Natural Boundary Collar Data & Boundaryless Open Extension `CappedExt U` -/

section CappedExtManifold5D

/-- Natural boundary collar data on `CappedCylinder U` directly inherited from
`WallTrappedMorseFlow5D.exists_wall_trapped_gradient_on_cappedCylinder` and preserved by all
compactly supported interior edits (self-indexing & handle trading). -/
structure CappedBoundaryCollarData5D
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : WallTrappedSelfIndexedStructure hU D eU δ) where
  V₀ : Set (CappedCylinder U)
  V₁ : Set (CappedCylinder U)
  β : ℝ → ℝ
  hV₀_open : IsOpen V₀
  hV₁_open : IsOpen V₁
  hV₀₁_disj : Disjoint V₀ V₁
  hM₀_V₀ : Set.range (cappedBottom U) ⊆ V₀
  hM₁_V₁ : Set.range (cappedTop U) ⊆ V₁
  hV₁_sub : V₁ ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U}
  hβ_sm : ContDiff ℝ ∞ β
  hβ_bound : ∀ s : ℝ, |β s| ≤ 1
  hF_collar : ∀ w ∈ V₀ ∪ V₁,
    S.F_self w = 6 * ((w.1.2 : ℝ) + (1 / 4 : ℝ) * (w.1.2 : ℝ) * (1 - (w.1.2 : ℝ)) * β (S.r_sm w)) - 1 / 2
  hr_bot_indep : ∀ w ∈ V₀, S.r_sm w = S.r_sm (cappedBottom U w.1.1)
  hr_top_indep : ∀ w ∈ V₁, ∀ hw : w.1.1 ∈ U, S.r_sm w = S.r_sm (cappedTop U ⟨w.1.1, hw⟩)
  hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (S.r_sm ∘ cappedBottom U)
  hr_top_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
    (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => S.r_sm (cappedTop U u))

variable {P : Type} [MetricSpace P] [SecondCountableTopology P]

/-- Underlying open subset of `P × ℝ` extending `CappedCylinder U` across both ends `t = 0` and
`t = 1` without boundary. -/
def CappedExtSet (U : Set P) : Set (P × ℝ) :=
  {z | (-1 / 2 : ℝ) < z.2 ∧ (z.2 < 1 ∨ (z.1 ∈ U ∧ z.2 < 3 / 2))}

lemma isOpen_cappedExtSet {U : Set P} (hU : IsOpen U) : IsOpen (CappedExtSet U) :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).union
      ((hU.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)))

/-- Dedicated wrapper type for the open boundaryless 5-manifold extending `CappedCylinder U`
(avoids any `ChartedSpace` diamond with `P × ℝ`). -/
structure CappedExt (U : Set P) where
  val : P × ℝ
  prop : val ∈ CappedExtSet U

namespace CappedExt

lemma ext {U : Set P} {z₁ z₂ : CappedExt U} (h : z₁.val = z₂.val) : z₁ = z₂ := by
  cases z₁; cases z₂; cases h; rfl

instance instMetricSpace (U : Set P) : MetricSpace (CappedExt U) :=
  MetricSpace.induced CappedExt.val (fun _ _ h => CappedExt.ext h) inferInstance

lemma isInducing_val (U : Set P) : Topology.IsInducing (CappedExt.val : CappedExt U → P × ℝ) :=
  ⟨rfl⟩

lemma continuous_val (U : Set P) : Continuous (CappedExt.val : CappedExt U → P × ℝ) :=
  (isInducing_val U).continuous

lemma continuous_fst (U : Set P) : Continuous (fun z : CappedExt U => z.val.1) :=
  _root_.continuous_fst.comp (continuous_val U)

lemma continuous_snd (U : Set P) : Continuous (fun z : CappedExt U => z.val.2) :=
  _root_.continuous_snd.comp (continuous_val U)

instance instSecondCountable (U : Set P) : SecondCountableTopology (CappedExt U) :=
  (isInducing_val U).secondCountableTopology

lemma val_snd_gt {U : Set P} (z : CappedExt U) : (-1 / 2 : ℝ) < z.val.2 := z.prop.1

lemma val_snd_lt {U : Set P} (z : CappedExt U) : z.val.2 < 3 / 2 := by
  rcases z.prop.2 with h | h
  · linarith
  · exact h.2

lemma mem_U_of_one_le {U : Set P} {z : CappedExt U} (h1 : 1 ≤ z.val.2) : z.val.1 ∈ U := by
  rcases z.prop.2 with h | h
  · linarith
  · exact h.1

/-- Canonical open chart on `{z : CappedExt U | z.val.1 ∈ eP.source ∧ z.val.2 < 1}`. -/
def mkLoChart (U : Set P) (eP : OpenPartialHomeomorph P Euc4) :
    OpenPartialHomeomorph (CappedExt U) Euc5 where
  toFun z := euc4ProdRealIsoEuc5 (eP z.val.1, z.val.2)
  invFun y :=
    if h : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 1 then
      ⟨(eP.symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2),
        ⟨h.2.1, Or.inl h.2.2⟩⟩
    else
      ⟨(eP.symm (euc4ProdRealIsoEuc5.symm y).1, 0), ⟨by norm_num, Or.inl (by norm_num)⟩⟩
  source := {z : CappedExt U | z.val.1 ∈ eP.source ∧ z.val.2 < 1}
  target := euc4ProdRealIsoEuc5.symm ⁻¹' (eP.target ×ˢ Set.Ioo (-1 / 2 : ℝ) 1)
  map_source' z hz := by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨eP.map_source hz.1, z.prop.1, hz.2⟩
  map_target' y hy := by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo] at hy
    have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 1 := ⟨hy.1, hy.2.1, hy.2.2⟩
    simp only [dif_pos hcond, Set.mem_setOf_eq]
    exact ⟨eP.map_target hy.1, hy.2.2⟩
  left_inv' z hz := by
    apply CappedExt.ext
    have hcond : eP z.val.1 ∈ eP.target ∧ (-1 / 2 : ℝ) < z.val.2 ∧ z.val.2 < 1 :=
      ⟨eP.map_source hz.1, z.prop.1, hz.2⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply, dif_pos hcond]
    exact Prod.ext (eP.left_inv hz.1) rfl
  right_inv' y hy := by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo] at hy
    have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 1 := ⟨hy.1, hy.2.1, hy.2.2⟩
    simp only [dif_pos hcond]
    rw [eP.right_inv hy.1]
    exact euc4ProdRealIsoEuc5.apply_symm_apply y
  open_source := (eP.open_source.preimage (continuous_fst U)).inter
    (isOpen_lt (continuous_snd U) continuous_const)
  open_target := (eP.open_target.prod isOpen_Ioo).preimage euc4ProdRealIsoEuc5.symm.continuous
  continuousOn_toFun :=
    euc4ProdRealIsoEuc5.continuous.comp_continuousOn
      ((eP.continuousOn.comp (continuous_fst U).continuousOn (fun _ hz => (by exact hz.1))).prodMk
        (continuous_snd U).continuousOn)
  continuousOn_invFun := by
    rw [(isInducing_val U).continuousOn_iff]
    have hcont : ContinuousOn (fun y : Euc5 =>
        (eP.symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2))
        (euc4ProdRealIsoEuc5.symm ⁻¹' (eP.target ×ˢ Set.Ioo (-1 / 2 : ℝ) 1)) :=
      (eP.continuousOn_symm.comp
        (_root_.continuous_fst.comp euc4ProdRealIsoEuc5.symm.continuous).continuousOn
        (fun _ hy => (by exact hy.1))).prodMk
        (_root_.continuous_snd.comp euc4ProdRealIsoEuc5.symm.continuous).continuousOn
    refine hcont.congr fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo] at hy
    have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 1 := ⟨hy.1, hy.2.1, hy.2.2⟩
    change CappedExt.val (if h : _ then _ else _) = _
    rw [dif_pos hcond]

/-- Canonical open chart on `{z : CappedExt U | z.val.1 ∈ eP.source ∩ U}`. -/
def mkHiChart {U : Set P} (hU : IsOpen U) (eP : OpenPartialHomeomorph P Euc4) :
    OpenPartialHomeomorph (CappedExt U) Euc5 where
  toFun z := euc4ProdRealIsoEuc5 (eP z.val.1, z.val.2)
  invFun y :=
    if h : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        eP.symm (euc4ProdRealIsoEuc5.symm y).1 ∈ U ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 3 / 2 then
      ⟨(eP.symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2),
        ⟨h.2.2.1, Or.inr ⟨h.2.1, h.2.2.2⟩⟩⟩
    else
      ⟨(eP.symm (euc4ProdRealIsoEuc5.symm y).1, 0), ⟨by norm_num, Or.inl (by norm_num)⟩⟩
  source := {z : CappedExt U | z.val.1 ∈ eP.source ∩ U}
  target := euc4ProdRealIsoEuc5.symm ⁻¹' ((eP.target ∩ eP.symm ⁻¹' U) ×ˢ Set.Ioo (-1 / 2 : ℝ) (3 / 2))
  map_source' z hz := by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioo,
      ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨⟨eP.map_source hz.1, by rw [eP.left_inv hz.1]; exact hz.2⟩, z.val_snd_gt, z.val_snd_lt⟩
  map_target' y hy := by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioo] at hy
    have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        eP.symm (euc4ProdRealIsoEuc5.symm y).1 ∈ U ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 3 / 2 := ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
    simp only [dif_pos hcond, Set.mem_setOf_eq, Set.mem_inter_iff]
    exact ⟨eP.map_target hy.1.1, hy.1.2⟩
  left_inv' z hz := by
    apply CappedExt.ext
    have hcond : eP z.val.1 ∈ eP.target ∧ eP.symm (eP z.val.1) ∈ U ∧
        (-1 / 2 : ℝ) < z.val.2 ∧ z.val.2 < 3 / 2 :=
      ⟨eP.map_source hz.1, by rw [eP.left_inv hz.1]; exact hz.2, z.val_snd_gt, z.val_snd_lt⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply, dif_pos hcond]
    exact Prod.ext (eP.left_inv hz.1) rfl
  right_inv' y hy := by
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioo] at hy
    have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        eP.symm (euc4ProdRealIsoEuc5.symm y).1 ∈ U ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 3 / 2 := ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
    simp only [dif_pos hcond]
    rw [eP.right_inv hy.1.1]
    exact euc4ProdRealIsoEuc5.apply_symm_apply y
  open_source := (eP.open_source.inter hU).preimage (continuous_fst U)
  open_target :=
    ((eP.continuousOn_symm.isOpen_inter_preimage eP.open_target hU).prod isOpen_Ioo).preimage
      euc4ProdRealIsoEuc5.symm.continuous
  continuousOn_toFun :=
    euc4ProdRealIsoEuc5.continuous.comp_continuousOn
      ((eP.continuousOn.comp (continuous_fst U).continuousOn (fun _ hz => (by exact hz.1))).prodMk
        (continuous_snd U).continuousOn)
  continuousOn_invFun := by
    rw [(isInducing_val U).continuousOn_iff]
    have hcont : ContinuousOn (fun y : Euc5 =>
        (eP.symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2))
        (euc4ProdRealIsoEuc5.symm ⁻¹' ((eP.target ∩ eP.symm ⁻¹' U) ×ˢ Set.Ioo (-1 / 2 : ℝ) (3 / 2))) :=
      (eP.continuousOn_symm.comp
        (_root_.continuous_fst.comp euc4ProdRealIsoEuc5.symm.continuous).continuousOn
        (fun _ hy => (by exact hy.1.1))).prodMk
        (_root_.continuous_snd.comp euc4ProdRealIsoEuc5.symm.continuous).continuousOn
    refine hcont.congr fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioo] at hy
    have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
        eP.symm (euc4ProdRealIsoEuc5.symm y).1 ∈ U ∧
        (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
        (euc4ProdRealIsoEuc5.symm y).2 < 3 / 2 := ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
    change CappedExt.val (if h : _ then _ else _) = _
    rw [dif_pos hcond]

lemma mkLoChart_symm_val (U : Set P) (eP : OpenPartialHomeomorph P Euc4)
    {y : Euc5} (hy : y ∈ (mkLoChart U eP).target) :
    ((mkLoChart U eP).symm y).val =
      (eP.symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2) := by
  simp only [mkLoChart, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo] at hy
  have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
      (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
      (euc4ProdRealIsoEuc5.symm y).2 < 1 := ⟨hy.1, hy.2.1, hy.2.2⟩
  change CappedExt.val (if h : _ then _ else _) = _
  rw [dif_pos hcond]

lemma mkHiChart_symm_val {U : Set P} (hU : IsOpen U) (eP : OpenPartialHomeomorph P Euc4)
    {y : Euc5} (hy : y ∈ (mkHiChart hU eP).target) :
    ((mkHiChart hU eP).symm y).val =
      (eP.symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2) := by
  simp only [mkHiChart, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioo] at hy
  have hcond : (euc4ProdRealIsoEuc5.symm y).1 ∈ eP.target ∧
      eP.symm (euc4ProdRealIsoEuc5.symm y).1 ∈ U ∧
      (-1 / 2 : ℝ) < (euc4ProdRealIsoEuc5.symm y).2 ∧
      (euc4ProdRealIsoEuc5.symm y).2 < 3 / 2 := ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
  change CappedExt.val (if h : _ then _ else _) = _
  rw [dif_pos hcond]

/-- Canonical `ChartedSpace Euc5` on `CappedExt U`. -/
def chartedSpace [ChartedSpace Euc4 P] {U : Set P} (hU : IsOpen U) :
    ChartedSpace Euc5 (CappedExt U) where
  atlas := (mkLoChart U) '' (atlas Euc4 P) ∪ (mkHiChart hU) '' (atlas Euc4 P)
  chartAt z :=
    if z.val.2 < 1 then mkLoChart U (chartAt Euc4 z.val.1)
    else mkHiChart hU (chartAt Euc4 z.val.1)
  mem_chart_source z := by
    by_cases hlt : z.val.2 < 1
    · simp only [hlt, ↓reduceIte]; exact ⟨mem_chart_source Euc4 z.val.1, hlt⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨mem_chart_source Euc4 z.val.1, mem_U_of_one_le (not_lt.mp hlt)⟩
  chart_mem_atlas z := by
    by_cases hlt : z.val.2 < 1
    · simp only [hlt, ↓reduceIte]
      exact Or.inl ⟨chartAt Euc4 z.val.1, chart_mem_atlas Euc4 z.val.1, rfl⟩
    · simp only [hlt, ↓reduceIte]
      exact Or.inr ⟨chartAt Euc4 z.val.1, chart_mem_atlas Euc4 z.val.1, rfl⟩

/-- `CappedExt U` is a smooth `C^∞` 5-manifold modeled on `𝓘(ℝ, Euc5)`. -/
lemma isManifold [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] {U : Set P} (hU : IsOpen U) :
    let _ := chartedSpace hU
    IsManifold (𝓘(ℝ, Euc5)) ∞ (CappedExt U) := by
  intro _
  refine { compatible := ?_ }
  have hcomp_gen : ∀ {e₁ e₂ : OpenPartialHomeomorph (CappedExt U) Euc5}
      {f₁ f₂ : OpenPartialHomeomorph P Euc4},
      f₁ ∈ atlas Euc4 P → f₂ ∈ atlas Euc4 P →
      (∀ z, e₂ z = euc4ProdRealIsoEuc5 (f₂ z.val.1, z.val.2)) →
      (∀ y ∈ e₁.target, (e₁.symm y).val = (f₁.symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2)) →
      (∀ y ∈ e₁.target, (euc4ProdRealIsoEuc5.symm y).1 ∈ f₁.target) →
      (∀ z ∈ e₂.source, z.val.1 ∈ f₂.source) →
      ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source := by
    intro e₁ e₂ f₁ f₂ hf₁ hf₂ he₂ he₁_symm he₁_tgt he₂_src
    have hcomp := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc4))) hf₁ hf₂
    have hcd12 : ContDiffOn ℝ ∞ (f₂ ∘ f₁.symm) (f₁.symm ≫ₕ f₂).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
    let g : Euc5 → Euc5 := fun y =>
      euc4ProdRealIsoEuc5 ((f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm y).1,
        (euc4ProdRealIsoEuc5.symm y).2)
    have hg_cd : ContDiffOn ℝ ∞ g (e₁.symm ≫ₕ e₂).source := by
      have hfst : ContDiffOn ℝ ∞ (fun y : Euc5 => (f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm y).1)
          (e₁.symm ≫ₕ e₂).source := by
        refine hcd12.comp (contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn ?_
        intro y ⟨hy_tgt, hy_src⟩
        refine ⟨he₁_tgt y hy_tgt, ?_⟩
        have h1 := he₂_src (e₁.symm y) hy_src
        rwa [he₁_symm y hy_tgt] at h1
      exact euc4ProdRealIsoEuc5.contDiff.comp_contDiffOn
        (hfst.prodMk (contDiff_snd.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn)
    refine hg_cd.congr fun y ⟨hy_tgt, _⟩ => ?_
    change e₂ (e₁.symm y) = g y
    rw [he₂, he₁_symm y hy_tgt]
    rfl
  intro e₁ e₂ he₁ he₂
  have h1 : ∀ {a b : OpenPartialHomeomorph (CappedExt U) Euc5},
      a ∈ atlas Euc5 (CappedExt U) → b ∈ atlas Euc5 (CappedExt U) →
      ContDiffOn ℝ ∞ (b ∘ a.symm) (a.symm ≫ₕ b).source := by
    intro a b ha hb
    rcases ha with ⟨f₁, hf₁, rfl⟩ | ⟨f₁, hf₁, rfl⟩ <;> rcases hb with ⟨f₂, hf₂, rfl⟩ | ⟨f₂, hf₂, rfl⟩
    · exact hcomp_gen hf₁ hf₂ (fun _ => rfl) (fun y hy => mkLoChart_symm_val U f₁ hy)
        (fun y hy => hy.1) (fun _ hz => hz.1)
    · exact hcomp_gen hf₁ hf₂ (fun _ => rfl) (fun y hy => mkLoChart_symm_val U f₁ hy)
        (fun y hy => hy.1) (fun _ hz => hz.1)
    · exact hcomp_gen hf₁ hf₂ (fun _ => rfl) (fun y hy => mkHiChart_symm_val hU f₁ hy)
        (fun y hy => hy.1.1) (fun _ hz => hz.1)
    · exact hcomp_gen hf₁ hf₂ (fun _ => rfl) (fun y hy => mkHiChart_symm_val hU f₁ hy)
        (fun y hy => hy.1.1) (fun _ hz => hz.1)
  refine ⟨?_, ?_⟩
  · simpa [contDiffPregroupoid, Function.comp_def, OpenPartialHomeomorph.trans_source] using h1 he₁ he₂
  · have hEq : (e₁.symm ≫ₕ e₂).target = (e₂.symm ≫ₕ e₁).source := by
      ext y; simp [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_source]
    simpa [contDiffPregroupoid, Function.comp_def, hEq] using h1 he₂ he₁

lemma sigmaCompactSpace [LocallyCompactSpace P] {U : Set P} (hU : IsOpen U) :
    SigmaCompactSpace (CappedExt U) := by
  have hopen : IsOpen (CappedExtSet U) := isOpen_cappedExtSet hU
  have : LocallyCompactSpace (CappedExtSet U) := hopen.locallyCompactSpace
  let e : CappedExt U ≃ₜ CappedExtSet U :=
    { toFun := fun z => ⟨z.val, z.prop⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => CappedExt.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := (continuous_val U).subtype_mk _
      continuous_invFun := (isInducing_val U).continuous_iff.mpr continuous_subtype_val }
  have : LocallyCompactSpace (CappedExt U) := e.isClosedEmbedding.locallyCompactSpace
  infer_instance

lemma chartAt_apply [ChartedSpace Euc4 P] {U : Set P} (hU : IsOpen U) (z₀ z : CappedExt U) :
    (let _ := chartedSpace hU; chartAt Euc5 z₀ z) =
      euc4ProdRealIsoEuc5 (chartAt Euc4 z₀.val.1 z.val.1, z.val.2) := by
  change (if z₀.val.2 < 1 then mkLoChart U (chartAt Euc4 z₀.val.1)
    else mkHiChart hU (chartAt Euc4 z₀.val.1)) z = _
  split_ifs <;> rfl

lemma chartAt_symm_val [ChartedSpace Euc4 P] {U : Set P} (hU : IsOpen U)
    (z₀ : CappedExt U) {y : Euc5}
    (hy : let _ := chartedSpace hU; y ∈ (chartAt Euc5 z₀).target) :
    (let _ := chartedSpace hU; ((chartAt Euc5 z₀).symm y).val) =
      ((chartAt Euc4 z₀.val.1).symm (euc4ProdRealIsoEuc5.symm y).1, (euc4ProdRealIsoEuc5.symm y).2) := by
  change y ∈ (if z₀.val.2 < 1 then mkLoChart U (chartAt Euc4 z₀.val.1)
    else mkHiChart hU (chartAt Euc4 z₀.val.1)).target at hy
  change ((if z₀.val.2 < 1 then mkLoChart U (chartAt Euc4 z₀.val.1)
    else mkHiChart hU (chartAt Euc4 z₀.val.1)).symm y).val = _
  split_ifs at hy ⊢
  · exact mkLoChart_symm_val U (chartAt Euc4 z₀.val.1) hy
  · exact mkHiChart_symm_val hU (chartAt Euc4 z₀.val.1) hy

/-- Coordinate projections `z ↦ z.val.1` and `z ↦ z.val.2` are `C^∞` on `CappedExt U`. -/
lemma contMDiff_fst [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) :
    let _ := chartedSpace hU
    ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ (fun z : CappedExt U => z.val.1) := by
  intro _ z₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_fst U).continuousAt, ?_⟩
  let e := chartAt Euc5 z₀
  have hmem : e z₀ ∈ e.target := e.map_source (mem_chart_source Euc5 z₀)
  have hev : writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) z₀ (fun z : CappedExt U => z.val.1) =ᶠ[𝓝 (e z₀)]
      fun y : Euc5 => (euc4ProdRealIsoEuc5.symm y).1 := by
    filter_upwards [e.open_target.mem_nhds hmem] with y hy
    change chartAt Euc4 z₀.val.1 (e.symm y).val.1 = (euc4ProdRealIsoEuc5.symm y).1
    rw [chartAt_symm_val hU z₀ hy]
    have htgt : (euc4ProdRealIsoEuc5.symm y).1 ∈ (chartAt Euc4 z₀.val.1).target := by
      change y ∈ (if z₀.val.2 < 1 then mkLoChart U (chartAt Euc4 z₀.val.1)
        else mkHiChart hU (chartAt Euc4 z₀.val.1)).target at hy
      split_ifs at hy
      · exact hy.1
      · exact hy.1.1
    exact (chartAt Euc4 z₀.val.1).right_inv htgt
  exact ((contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

lemma contMDiff_snd [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) :
    let _ := chartedSpace hU
    ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z : CappedExt U => z.val.2) := by
  intro _ z₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_snd U).continuousAt, ?_⟩
  let e := chartAt Euc5 z₀
  have hmem : e z₀ ∈ e.target := e.map_source (mem_chart_source Euc5 z₀)
  have hev : writtenInExtChartAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) z₀ (fun z : CappedExt U => z.val.2) =ᶠ[𝓝 (e z₀)]
      fun y : Euc5 => (euc4ProdRealIsoEuc5.symm y).2 := by
    filter_upwards [e.open_target.mem_nhds hmem] with y hy
    change (e.symm y).val.2 = (euc4ProdRealIsoEuc5.symm y).2
    rw [chartAt_symm_val hU z₀ hy]
  exact ((contDiff_snd.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Canonical open smooth embedding `iotaInt : CappedInterior U → CappedExt U`. -/
def iotaInt (U : Set P) (w : CappedInterior U) : CappedExt U :=
  ⟨(w.1.1.1, (w.1.1.2 : ℝ)), ⟨by linarith [w.2.1], Or.inl w.2.2⟩⟩

lemma iotaInt_injective (U : Set P) : Function.Injective (iotaInt U) := by
  rintro ⟨⟨⟨p₁, ⟨t₁, _⟩⟩, _⟩, _⟩ ⟨⟨⟨p₂, ⟨t₂, _⟩⟩, _⟩, _⟩ h
  have hv := congrArg CappedExt.val h
  simp only [iotaInt, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, rfl⟩
  rfl

lemma continuous_iotaInt (U : Set P) : Continuous (iotaInt U) :=
  (isInducing_val U).continuous_iff.mpr
    ((_root_.continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (_root_.continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))

lemma contMDiff_iotaInt [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) :
    let _ := chartedSpace hU
    ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (iotaInt U) := by
  intro _ w₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_iotaInt U).continuousAt, ?_⟩
  have heq_chart : chartAt Euc5 (iotaInt U w₀) = mkLoChart U (chartAt Euc4 w₀.1.1.1) := by
    change (if (w₀.1.1.2 : ℝ) < 1 then mkLoChart U (chartAt Euc4 w₀.1.1.1)
      else mkHiChart hU (chartAt Euc4 w₀.1.1.1)) = _
    rw [if_pos w₀.2.2]
  have hev : writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) w₀ (iotaInt U) =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) w₀ w₀)]
      id := by
    have hopen : IsOpen (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).target :=
      (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).open_target
    have hmem : extChartAt (𝓘(ℝ, Euc5)) w₀ w₀ ∈ (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).target :=
      (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).map_source (mem_chart_source Euc5 w₀)
    filter_upwards [hopen.mem_nhds hmem] with y hy
    change (chartAt Euc5 (iotaInt U w₀)) (iotaInt U ((mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).symm y)) = y
    rw [heq_chart]
    exact (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).right_inv hy
  exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

lemma mfderiv_iotaInt_eq_id [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) (w₀ : CappedInterior U) :
    let _ := chartedSpace hU
    mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (iotaInt U) w₀ = ContinuousLinearMap.id ℝ Euc5 := by
  intro _
  have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (iotaInt U) w₀ :=
    (contMDiff_iotaInt hU w₀).mdifferentiableAt (by simp)
  have heq_chart : chartAt Euc5 (iotaInt U w₀) = mkLoChart U (chartAt Euc4 w₀.1.1.1) := by
    change (if (w₀.1.1.2 : ℝ) < 1 then mkLoChart U (chartAt Euc4 w₀.1.1.1)
      else mkHiChart hU (chartAt Euc4 w₀.1.1.1)) = _
    rw [if_pos w₀.2.2]
  have hev : writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) w₀ (iotaInt U) =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) w₀ w₀)]
      id := by
    have hopen : IsOpen (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).target :=
      (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).open_target
    have hmem : extChartAt (𝓘(ℝ, Euc5)) w₀ w₀ ∈ (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).target :=
      (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).map_source (mem_chart_source Euc5 w₀)
    filter_upwards [hopen.mem_nhds hmem] with y hy
    change (chartAt Euc5 (iotaInt U w₀)) (iotaInt U ((mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).symm y)) = y
    rw [heq_chart]
    exact (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).right_inv hy
  ext v
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  rfl

/-- Local inverse `iotaIntInv : CappedExt U → CappedInterior U` on `{z | 0 < z.val.2 < 1}`. -/
def iotaIntInv (U : Set P) (z : CappedExt U) (h : 0 < z.val.2 ∧ z.val.2 < 1) : CappedInterior U :=
  ⟨⟨(z.val.1, ⟨z.val.2, h.1.le, h.2.le⟩), Or.inl (Subtype.mk_lt_mk.mpr h.2)⟩, h⟩

lemma iotaInt_iotaIntInv (U : Set P) (z : CappedExt U) (h : 0 < z.val.2 ∧ z.val.2 < 1) :
    iotaInt U (iotaIntInv U z h) = z := CappedExt.ext rfl

lemma iotaIntInv_iotaInt (U : Set P) (w : CappedInterior U) :
    iotaIntInv U (iotaInt U w) w.2 = w :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl)))

lemma contMDiffAt_iotaIntInv [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) (f : CappedExt U → CappedInterior U)
    (z₀ : CappedExt U) (hz₀ : 0 < z₀.val.2 ∧ z₀.val.2 < 1)
    (hf : ∀ z, (h : 0 < z.val.2 ∧ z.val.2 < 1) → f z = iotaIntInv U z h) :
    let _ := chartedSpace hU
    ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ f z₀ := by
  intro _
  have hopen_int : IsOpen {z : CappedExt U | 0 < z.val.2 ∧ z.val.2 < 1} :=
    (isOpen_lt continuous_const (continuous_snd U)).inter (isOpen_lt (continuous_snd U) continuous_const)
  have hf_cont : ContinuousAt f z₀ := by
    rw [show ContinuousAt f z₀ ↔ ContinuousAt (fun z => (f z).1) z₀ from
      Topology.IsInducing.subtypeVal'.continuousAt_iff]
    rw [show ContinuousAt (fun z => (f z).1) z₀ ↔ ContinuousAt (fun z => (f z).1.1) z₀ from
      Topology.IsInducing.subtypeVal'.continuousAt_iff]
    have h1 : ContinuousAt (fun z => (f z).1.1.1) z₀ :=
      (continuous_fst U).continuousAt.congr (by
        filter_upwards [hopen_int.mem_nhds hz₀] with z hz
        rw [hf z hz]; rfl)
    have h2 : ContinuousAt (fun z => (f z).1.1.2) z₀ := by
      rw [show ContinuousAt (fun z => (f z).1.1.2) z₀ ↔ ContinuousAt (fun z => ((f z).1.1.2 : ℝ)) z₀ from
        Topology.IsInducing.subtypeVal'.continuousAt_iff]
      exact (continuous_snd U).continuousAt.congr (by
        filter_upwards [hopen_int.mem_nhds hz₀] with z hz
        rw [hf z hz]; rfl)
    exact h1.prodMk h2
  rw [contMDiffAt_iff]
  refine ⟨hf_cont, ?_⟩
  have heq_chart : chartAt Euc5 z₀ = mkLoChart U (chartAt Euc4 z₀.val.1) := by
    change (if z₀.val.2 < 1 then mkLoChart U (chartAt Euc4 z₀.val.1)
      else mkHiChart hU (chartAt Euc4 z₀.val.1)) = _
    rw [if_pos hz₀.2]
  have hf_z₀ : f z₀ = iotaIntInv U z₀ hz₀ := hf z₀ hz₀
  have hopen_tgt : IsOpen (euc4ProdRealIsoEuc5.symm ⁻¹' ((chartAt Euc4 z₀.val.1).target ×ˢ Set.Ioo (0 : ℝ) 1)) :=
    ((chartAt Euc4 z₀.val.1).open_target.prod isOpen_Ioo).preimage euc4ProdRealIsoEuc5.symm.continuous
  have hmem_tgt : extChartAt (𝓘(ℝ, Euc5)) z₀ z₀ ∈
      euc4ProdRealIsoEuc5.symm ⁻¹' ((chartAt Euc4 z₀.val.1).target ×ˢ Set.Ioo (0 : ℝ) 1) := by
    change euc4ProdRealIsoEuc5.symm (chartAt Euc5 z₀ z₀) ∈ (chartAt Euc4 z₀.val.1).target ×ˢ Set.Ioo (0 : ℝ) 1
    rw [chartAt_apply hU z₀ z₀, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨(chartAt Euc4 z₀.val.1).map_source (mem_chart_source Euc4 z₀.val.1), hz₀⟩
  have hev : writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) z₀ f =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) z₀ z₀)] id := by
    filter_upwards [hopen_tgt.mem_nhds hmem_tgt] with y hy
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo] at hy
    have hyt : y ∈ (chartAt Euc5 z₀).target := by
      rw [heq_chart]
      exact ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩
    have hsymm := chartAt_symm_val hU z₀ hyt
    have hz_int : 0 < ((chartAt Euc5 z₀).symm y).val.2 ∧ ((chartAt Euc5 z₀).symm y).val.2 < 1 := by
      rw [hsymm]; exact hy.2
    change mkCappedInteriorChart U (chartAt Euc4 (f z₀).1.1.1) (f ((chartAt Euc5 z₀).symm y)) = y
    rw [hf_z₀, hf _ hz_int]
    change euc4ProdRealIsoEuc5 (chartAt Euc4 z₀.val.1 ((chartAt Euc5 z₀).symm y).val.1,
      ((chartAt Euc5 z₀).symm y).val.2) = y
    rw [hsymm, (chartAt Euc4 z₀.val.1).right_inv hy.1]
    exact euc4ProdRealIsoEuc5.apply_symm_apply y
  exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

end CappedExt

end CappedExtManifold5D

/-! ## Part 2 — Smooth Extensions `(F_ext, r_ext)`, Homeomorphisms, and Alternating Wall Bump -/

section ExtensionsAndHomes5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Oscillating collar formula `6 * (t + (1/4) * t * (1 - t) * b) - 1/2`. -/
def collarOsc (t b : ℝ) : ℝ :=
  6 * (t + (1 / 4 : ℝ) * t * (1 - t) * b) - 1 / 2

lemma collarOsc_zero (b : ℝ) : collarOsc 0 b = -1 / 2 := by unfold collarOsc; ring
lemma collarOsc_one (b : ℝ) : collarOsc 1 b = 11 / 2 := by unfold collarOsc; ring

lemma collarOsc_lt_bot {t b : ℝ} (ht_gt : -1 / 2 < t) (ht_neg : t < 0) (hb : |b| ≤ 1) :
    collarOsc t b < -1 / 2 := by
  unfold collarOsc
  have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.mp hb
  have hfac : 0 < 1 + (1 / 4 : ℝ) * (1 - t) * b := by nlinarith
  nlinarith

lemma collarOsc_gt_top {t b : ℝ} (ht_gt : 1 < t) (ht_lt : t < 3 / 2) (hb : |b| ≤ 1) :
    11 / 2 < collarOsc t b := by
  unfold collarOsc
  have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.mp hb
  have hfac : 0 < 1 - (1 / 4 : ℝ) * t * b := by nlinarith
  nlinarith

lemma collarOsc_deriv_t_ge {t b : ℝ} (ht1 : -1 / 2 < t) (ht2 : t < 3 / 2) (hb : |b| ≤ 1) :
    (3 : ℝ) ≤ 6 * (1 + (1 / 4 : ℝ) * (1 - 2 * t) * b) := by
  have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.mp hb
  nlinarith

/-- Smooth extension `r_ext : CappedExt U → ℝ` of `S.r_sm`. -/
def rExt (S : WallTrappedSelfIndexedStructure hU D eU δ) (z : CappedExt U) : ℝ :=
  if h0 : z.val.2 ≤ 0 then
    S.r_sm (cappedBottom U z.val.1)
  else if h1 : z.val.2 < 1 then
    S.r_sm (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩).1
  else
    S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le (le_of_not_gt h1)⟩)

/-- Smooth extension `F_ext : CappedExt U → ℝ` of `S.F_self`. -/
def FExt (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (z : CappedExt U) : ℝ :=
  if h0 : z.val.2 ≤ 0 then
    collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1)))
  else if h1 : z.val.2 < 1 then
    S.F_self (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩).1
  else
    collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le (le_of_not_gt h1)⟩)))

lemma rExt_iotaInt (S : WallTrappedSelfIndexedStructure hU D eU δ) (w : CappedInterior U) :
    rExt S (CappedExt.iotaInt U w) = S.r_sm w.1 := by
  unfold rExt
  have h0 : ¬ (CappedExt.iotaInt U w).val.2 ≤ 0 := not_le.mpr w.2.1
  have h1 : (CappedExt.iotaInt U w).val.2 < 1 := w.2.2
  rw [dif_neg h0, dif_pos h1]
  exact congrArg S.r_sm (congrArg Subtype.val (CappedExt.iotaIntInv_iotaInt U w))

lemma FExt_iotaInt (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (w : CappedInterior U) :
    FExt S C (CappedExt.iotaInt U w) = S.F_self w.1 := by
  unfold FExt
  have h0 : ¬ (CappedExt.iotaInt U w).val.2 ≤ 0 := not_le.mpr w.2.1
  have h1 : (CappedExt.iotaInt U w).val.2 < 1 := w.2.2
  rw [dif_neg h0, dif_pos h1]
  exact congrArg S.F_self (congrArg Subtype.val (CappedExt.iotaIntInv_iotaInt U w))

/-- Open interior, bottom-collar, and top-collar cover of `CappedExt U`. -/
def extInt (U : Set P) : Set (CappedExt U) := {z | 0 < z.val.2 ∧ z.val.2 < 1}

def extBot (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S) :
    Set (CappedExt U) :=
  {z | z.val.2 ≤ 0} ∪ {z | ∃ h : 0 < z.val.2 ∧ z.val.2 < 1, (CappedExt.iotaIntInv U z h).1 ∈ C.V₀}

def extTop (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S) :
    Set (CappedExt U) :=
  {z | 1 ≤ z.val.2} ∪ {z | ∃ h : 0 < z.val.2 ∧ z.val.2 < 1, (CappedExt.iotaIntInv U z h).1 ∈ C.V₁}

lemma isOpen_extInt (U : Set P) : IsOpen (extInt U) :=
  (isOpen_lt continuous_const (CappedExt.continuous_snd U)).inter
    (isOpen_lt (CappedExt.continuous_snd U) continuous_const)

lemma isOpen_extBot (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S) :
    IsOpen (extBot S C) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases hneg : z.val.2 < 0
  · exact Filter.mem_of_superset ((isOpen_lt (CappedExt.continuous_snd U) continuous_const).mem_nhds hneg)
      fun w (hw : w.val.2 < 0) => Or.inl hw.le
  · push Not at hneg
    have hlt1 : z.val.2 < 1 := by
      rcases hz with h0 | ⟨h, _⟩
      · have h0' : z.val.2 ≤ 0 := h0; linarith
      · exact h.2
    let W_lo : Set (CappedExt U) := {w | w.val.2 < 1}
    have hWlo_open : IsOpen W_lo := isOpen_lt (CappedExt.continuous_snd U) continuous_const
    let clamp : W_lo → CappedCylinder U := fun w =>
      ⟨(w.1.val.1, ⟨max w.1.val.2 0, le_max_right _ _, max_le w.2.le zero_le_one⟩),
        Or.inl (Subtype.mk_lt_mk.mpr (max_lt w.2 zero_lt_one))⟩
    have hclamp_cont : Continuous clamp :=
      (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
        ((((CappedExt.continuous_snd U).comp continuous_subtype_val).max continuous_const).subtype_mk _)).subtype_mk _
    have hz_V₀ : clamp ⟨z, hlt1⟩ ∈ C.V₀ := by
      rcases eq_or_lt_of_le hneg with h0 | hpos
      · have heq : clamp ⟨z, hlt1⟩ = cappedBottom U z.val.1 := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          change max z.val.2 0 = 0; rw [← h0, max_self]
        rw [heq]; exact C.hM₀_V₀ ⟨z.val.1, rfl⟩
      · rcases hz with hle | ⟨h, hmem⟩
        · have hle' : z.val.2 ≤ 0 := hle; linarith
        · have heq : clamp ⟨z, hlt1⟩ = (CappedExt.iotaIntInv U z h).1 := by
            refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
            change max z.val.2 0 = z.val.2; exact max_eq_left hpos.le
          rwa [heq]
    let O : Set (CappedExt U) := Subtype.val '' (clamp ⁻¹' C.V₀)
    have hO_open : IsOpen O :=
      hWlo_open.isOpenMap_subtype_val _ (C.hV₀_open.preimage hclamp_cont)
    refine Filter.mem_of_superset (hO_open.mem_nhds ⟨⟨z, hlt1⟩, hz_V₀, rfl⟩) ?_
    rintro w ⟨⟨w', hw'lt⟩, hw'V₀, rfl⟩
    by_cases hw0 : w'.val.2 ≤ 0
    · exact Or.inl hw0
    · push Not at hw0
      refine Or.inr ⟨⟨hw0, hw'lt⟩, ?_⟩
      have heq : (CappedExt.iotaIntInv U w' ⟨hw0, hw'lt⟩).1 = clamp ⟨w', hw'lt⟩ := by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        change w'.val.2 = max w'.val.2 0; exact (max_eq_left hw0.le).symm
      rw [heq]; exact hw'V₀

lemma isOpen_extTop (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S) :
    IsOpen (extTop S C) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases hgt1 : 1 < z.val.2
  · exact Filter.mem_of_superset ((isOpen_lt continuous_const (CappedExt.continuous_snd U)).mem_nhds hgt1)
      fun w (hw : 1 < w.val.2) => Or.inl hw.le
  · push Not at hgt1
    have hpos : 0 < z.val.2 ∧ z.val.1 ∈ U := by
      rcases hz with h1 | ⟨h, hmem⟩
      · have h1' : 1 ≤ z.val.2 := h1; exact ⟨by linarith, CappedExt.mem_U_of_one_le h1'⟩
      · exact ⟨h.1, (C.hV₁_sub hmem).2⟩
    let W_hi : Set (CappedExt U) := {w | 0 < w.val.2 ∧ w.val.1 ∈ U}
    have hWhi_open : IsOpen W_hi :=
      (isOpen_lt continuous_const (CappedExt.continuous_snd U)).inter (hU.preimage (CappedExt.continuous_fst U))
    let clamp : W_hi → CappedCylinder U := fun w =>
      ⟨(w.1.val.1, ⟨min w.1.val.2 1, le_min w.2.1.le zero_le_one, min_le_right _ _⟩), Or.inr w.2.2⟩
    have hclamp_cont : Continuous clamp :=
      (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
        ((((CappedExt.continuous_snd U).comp continuous_subtype_val).min continuous_const).subtype_mk _)).subtype_mk _
    have hz_V₁ : clamp ⟨z, hpos⟩ ∈ C.V₁ := by
      rcases eq_or_lt_of_le hgt1 with h1 | hlt
      · have heq : clamp ⟨z, hpos⟩ = cappedTop U ⟨z.val.1, hpos.2⟩ := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          change min z.val.2 1 = 1; rw [h1, min_self]
        rw [heq]; exact C.hM₁_V₁ ⟨⟨z.val.1, hpos.2⟩, rfl⟩
      · rcases hz with hge | ⟨h, hmem⟩
        · have hge' : 1 ≤ z.val.2 := hge; linarith
        · have heq : clamp ⟨z, hpos⟩ = (CappedExt.iotaIntInv U z h).1 := by
            refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
            change min z.val.2 1 = z.val.2; exact min_eq_left hlt.le
          rwa [heq]
    let O : Set (CappedExt U) := Subtype.val '' (clamp ⁻¹' C.V₁)
    have hO_open : IsOpen O :=
      hWhi_open.isOpenMap_subtype_val _ (C.hV₁_open.preimage hclamp_cont)
    refine Filter.mem_of_superset (hO_open.mem_nhds ⟨⟨z, hpos⟩, hz_V₁, rfl⟩) ?_
    rintro w ⟨⟨w', hw'hi⟩, hw'V₁, rfl⟩
    by_cases hw1 : 1 ≤ w'.val.2
    · exact Or.inl hw1
    · push Not at hw1
      refine Or.inr ⟨⟨hw'hi.1, hw1⟩, ?_⟩
      have heq : (CappedExt.iotaIntInv U w' ⟨hw'hi.1, hw1⟩).1 = clamp ⟨w', hw'hi⟩ := by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        change w'.val.2 = min w'.val.2 1; exact (min_eq_left hw1.le).symm
      rw [heq]; exact hw'V₁

lemma extBot_eq (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {z : CappedExt U} (hz : z ∈ extBot S C) :
    rExt S z = S.r_sm (cappedBottom U z.val.1) ∧
    FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
  rcases hz with h0 | ⟨h, hV₀⟩
  · have h0' : z.val.2 ≤ 0 := h0
    exact ⟨by unfold rExt; rw [dif_pos h0'], by unfold FExt; rw [dif_pos h0']⟩
  · have hr : rExt S z = S.r_sm (cappedBottom U z.val.1) := by
      unfold rExt; rw [dif_neg (not_le.mpr h.1), dif_pos h.2]
      exact C.hr_bot_indep _ hV₀
    refine ⟨hr, ?_⟩
    unfold FExt; rw [dif_neg (not_le.mpr h.1), dif_pos h.2]
    rw [C.hF_collar _ (Or.inl hV₀), C.hr_bot_indep _ hV₀]; rfl

lemma extTop_mem_U (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {z : CappedExt U} (hz : z ∈ extTop S C) :
    z.val.1 ∈ U := by
  rcases hz with h1 | ⟨_, hV₁⟩
  · exact CappedExt.mem_U_of_one_le h1
  · exact (C.hV₁_sub hV₁).2

lemma extTop_eq (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {z : CappedExt U} (hz : z ∈ extTop S C) :
    rExt S z = S.r_sm (cappedTop U ⟨z.val.1, extTop_mem_U S C hz⟩) ∧
    FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, extTop_mem_U S C hz⟩))) := by
  rcases hz with h1 | ⟨h, hV₁⟩
  · have h1' : 1 ≤ z.val.2 := h1
    exact ⟨by unfold rExt; rw [dif_neg (by linarith), dif_neg (not_lt.mpr h1')],
           by unfold FExt; rw [dif_neg (by linarith), dif_neg (not_lt.mpr h1')]⟩
  · have hu : z.val.1 ∈ U := extTop_mem_U S C (Or.inr ⟨h, hV₁⟩)
    have hr : rExt S z = S.r_sm (cappedTop U ⟨z.val.1, hu⟩) := by
      unfold rExt; rw [dif_neg (not_le.mpr h.1), dif_pos h.2]
      exact C.hr_top_indep _ hV₁ hu
    refine ⟨hr, ?_⟩
    unfold FExt; rw [dif_neg (not_le.mpr h.1), dif_pos h.2]
    rw [C.hF_collar _ (Or.inr hV₁), C.hr_top_indep _ hV₁ hu]; rfl

lemma contMDiff_rExt_and_FExt (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) ∧
    ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) := by
  intro _ _
  have hcolOsc_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => collarOsc p.1 p.2) := by
    unfold collarOsc
    exact ((contDiff_const.mul (contDiff_fst.add
      (((contDiff_const.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst)).mul contDiff_snd))).sub
      contDiff_const)
  have h_on_bot : ∀ z₀ ∈ extBot S C,
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ ∧
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := fun z₀ hz₀ => by
    have hr_loc : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z : CappedExt U => S.r_sm (cappedBottom U z.val.1)) :=
      C.hr_bot_sm.comp (CappedExt.contMDiff_fst hU)
    have hr_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ :=
      (hr_loc z₀).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extBot S C).mem_nhds hz₀] with z hz; exact (extBot_eq S C hz).1)
    have hF_loc : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
        (fun z : CappedExt U => collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1)))) := by
      have hs := CappedExt.contMDiff_snd hU
      have hb := C.hβ_sm.contMDiff.comp hr_loc
      unfold collarOsc
      exact (contMDiff_const.mul (hs.add
        (((contMDiff_const.mul hs).mul (contMDiff_const.sub hs)).mul hb))).sub contMDiff_const
    have hF_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ :=
      (hF_loc z₀).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extBot S C).mem_nhds hz₀] with z hz; exact (extBot_eq S C hz).2)
    exact ⟨hr_at, hF_at⟩
  have h_on_top : ∀ z₀ ∈ extTop S C,
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ ∧
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := fun z₀ hz₀ => by
    let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
    let r₁ : Uopen → ℝ := fun u => S.r_sm (cappedTop U u)
    have hr₁_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ := by
      let projU : CappedExt U → Uopen := fun z =>
        if hu : z.val.1 ∈ U then (⟨z.val.1, hu⟩ : Uopen) else ⟨z₀.val.1, extTop_mem_U S C hz₀⟩
      have hproj_z₀ : projU z₀ = ⟨z₀.val.1, extTop_mem_U S C hz₀⟩ := dif_pos (extTop_mem_U S C hz₀)
      have hproj_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ projU z₀ := by
        rw [contMDiffAt_iff]
        have hopenU : IsOpen {z : CappedExt U | z.val.1 ∈ U} := hU.preimage (CappedExt.continuous_fst U)
        have hcont : ContinuousAt projU z₀ := by
          rw [show ContinuousAt projU z₀ ↔ ContinuousAt (fun z : CappedExt U => (projU z).1) z₀ from
            Topology.IsInducing.subtypeVal'.continuousAt_iff]
          exact (CappedExt.continuous_fst U).continuousAt.congr (by
            filter_upwards [hopenU.mem_nhds (extTop_mem_U S C hz₀)] with z hz; simp [projU, dif_pos hz])
        refine ⟨hcont, ?_⟩
        have hmd1 := (CappedExt.contMDiff_fst hU z₀)
        rw [contMDiffAt_iff] at hmd1
        refine hmd1.2.congr_of_eventuallyEq ?_ ?_
        · let he := chartAt Euc5 z₀
          have hmem : he z₀ ∈ he.target := he.map_source (mem_chart_source Euc5 z₀)
          have hpreU : IsOpen (he.target ∩ he.symm ⁻¹' {z : CappedExt U | z.val.1 ∈ U}) :=
            he.continuousOn_symm.isOpen_inter_preimage he.open_target hopenU
          have hmem' : he z₀ ∈ he.target ∩ he.symm ⁻¹' {z : CappedExt U | z.val.1 ∈ U} :=
            ⟨hmem, by change (he.symm (he z₀)).val.1 ∈ U; rw [he.left_inv (mem_chart_source Euc5 z₀)]; exact extTop_mem_U S C hz₀⟩
          filter_upwards [nhdsWithin_le_nhds (hpreU.mem_nhds hmem')] with y hy
          have hyU : (he.symm y).val.1 ∈ U := hy.2
          dsimp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
          rw [hproj_z₀]
          change chartAt Euc4 z₀.val.1 (projU (he.symm y)).1 = chartAt Euc4 z₀.val.1 (he.symm y).val.1
          simp only [projU, dif_pos hyU]
        · dsimp only [writtenInExtChartAt, Function.comp_apply]
          rw [(extChartAt (𝓘(ℝ, Euc5)) z₀).left_inv (mem_extChartAt_source z₀), hproj_z₀]
          rfl
      have hcomp := (C.hr_top_sm (projU z₀)).comp z₀ hproj_at
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extTop S C).mem_nhds hz₀] with z hz
      have hzU := extTop_mem_U S C hz
      dsimp only [Function.comp_apply]
      rw [(extTop_eq S C hz).1]; simp only [projU, dif_pos hzU]
    have hF₁_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := by
      have hs := CappedExt.contMDiff_snd hU z₀
      have hb := (C.hβ_sm.contMDiff (rExt S z₀)).comp z₀ hr₁_at
      have hloc : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞
          (fun z : CappedExt U => collarOsc z.val.2 (C.β (rExt S z))) z₀ := by
        unfold collarOsc
        exact (contMDiffAt_const.mul (hs.add
          (((contMDiffAt_const.mul hs).mul (contMDiffAt_const.sub hs)).mul hb))).sub contMDiffAt_const
      refine hloc.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extTop S C).mem_nhds hz₀] with z hz
      rw [(extTop_eq S C hz).2, (extTop_eq S C hz).1]
    exact ⟨hr₁_at, hF₁_at⟩
  have h_on_int : ∀ z₀ ∈ extInt U,
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ ∧
      ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ := fun z₀ hz₀ => by
    let f : CappedExt U → CappedInterior U := fun z =>
      if h : 0 < z.val.2 ∧ z.val.2 < 1 then CappedExt.iotaIntInv U z h else CappedExt.iotaIntInv U z₀ hz₀
    have hf_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ f z₀ :=
      CappedExt.contMDiffAt_iotaIntInv hU f z₀ hz₀ fun z hz => by simp [f, dif_pos hz]
    have hr_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) z₀ :=
      ((S.r_sm_smooth_int (f z₀)).comp z₀ hf_at).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extInt U).mem_nhds hz₀] with z hz
        dsimp only [Function.comp_apply]
        unfold rExt; rw [dif_neg (not_le.mpr hz.1), dif_pos hz.2]
        have hz' : 0 < z.val.2 ∧ z.val.2 < 1 := hz
        simp only [f, dif_pos hz'])
    have hF_at : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) z₀ :=
      ((S.F_self_smooth_int (f z₀)).comp z₀ hf_at).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_extInt U).mem_nhds hz₀] with z hz
        dsimp only [Function.comp_apply]
        unfold FExt; rw [dif_neg (not_le.mpr hz.1), dif_pos hz.2]
        have hz' : 0 < z.val.2 ∧ z.val.2 < 1 := hz
        simp only [f, dif_pos hz'])
    exact ⟨hr_at, hF_at⟩
  refine ⟨fun z => ?_, fun z => ?_⟩
  · by_cases h0 : z.val.2 ≤ 0
    · exact (h_on_bot z (Or.inl h0)).1
    · by_cases h1 : z.val.2 < 1
      · exact (h_on_int z ⟨lt_of_not_ge h0, h1⟩).1
      · exact (h_on_top z (Or.inl (le_of_not_gt h1))).1
  · by_cases h0 : z.val.2 ≤ 0
    · exact (h_on_bot z (Or.inl h0)).2
    · by_cases h1 : z.val.2 < 1
      · exact (h_on_int z ⟨lt_of_not_ge h0, h1⟩).2
      · exact (h_on_top z (Or.inl (le_of_not_gt h1))).2

/-- Canonical homeomorphism `CappedCylinder U ≃ₜ {z : CappedExt U // -1/2 ≤ FExt S C z ∧ FExt S C z ≤ 11/2}`! -/
def cappedCylinderEquivExtStrip (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) :
    CappedCylinder U ≃ₜ {z : CappedExt U // (-1 / 2 : ℝ) ≤ FExt S C z ∧ FExt S C z ≤ 11 / 2} where
  toFun w :=
    let z : CappedExt U := ⟨(w.1.1, (w.1.2 : ℝ)), ⟨by linarith [w.1.2.2.1], by
      rcases w.2 with hlt | hu
      · exact Or.inl hlt
      · exact Or.inr ⟨hu, by linarith [w.1.2.2.2]⟩⟩⟩
    ⟨z, by
      by_cases h0 : z.val.2 ≤ 0
      · have hw0 : z.val.2 = 0 := le_antisymm h0 w.1.2.2.1
        have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
          unfold FExt; exact dif_pos h0
        rw [hF, hw0, collarOsc_zero]; norm_num
      · by_cases h1 : z.val.2 < 1
        · have hwI : 0 < z.val.2 ∧ z.val.2 < 1 := ⟨lt_of_not_ge h0, h1⟩
          unfold FExt; rw [dif_neg h0, dif_pos h1]
          have hb := S.F_self_int_bounds (CappedExt.iotaIntInv U z hwI)
          exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
        · have hw1 : z.val.2 = 1 := le_antisymm w.1.2.2.2 (le_of_not_gt h1)
          have hzU : z.val.1 ∈ U := CappedExt.mem_U_of_one_le (z := z) (le_of_not_gt h1)
          have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, hzU⟩))) := by
            unfold FExt; rw [dif_neg h0, dif_neg h1]
          rw [hF, hw1, collarOsc_one]; norm_num⟩
  invFun z :=
    have h01 : 0 ≤ z.1.val.2 ∧ z.1.val.2 ≤ 1 := by
      constructor
      · by_contra hlt; push Not at hlt
        have hF : FExt S C z.1 = collarOsc z.1.val.2 (C.β (S.r_sm (cappedBottom U z.1.val.1))) := by
          unfold FExt; rw [dif_pos hlt.le]
        have hltF := collarOsc_lt_bot z.1.val_snd_gt hlt (C.hβ_bound (S.r_sm (cappedBottom U z.1.val.1)))
        linarith [z.2.1]
      · by_contra hgt; push Not at hgt
        have hF : FExt S C z.1 = collarOsc z.1.val.2
            (C.β (S.r_sm (cappedTop U ⟨z.1.val.1, CappedExt.mem_U_of_one_le hgt.le⟩))) := by
          unfold FExt; rw [dif_neg (by linarith), dif_neg (by linarith)]
        have hgtF := collarOsc_gt_top hgt z.1.val_snd_lt
          (C.hβ_bound (S.r_sm (cappedTop U ⟨z.1.val.1, CappedExt.mem_U_of_one_le hgt.le⟩)))
        linarith [z.2.2]
    ⟨(z.1.val.1, ⟨z.1.val.2, h01.1, h01.2⟩), by
      rcases z.1.prop.2 with hlt | hu
      · exact Or.inl (Subtype.mk_lt_mk.mpr hlt)
      · exact Or.inr hu.1⟩
  left_inv w := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
  right_inv z := Subtype.ext (CappedExt.ext rfl)
  continuous_toFun :=
    ((CappedExt.isInducing_val U).continuous_iff.mpr
      ((_root_.continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (_root_.continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun :=
    (((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
      (((CappedExt.continuous_snd U).comp continuous_subtype_val).subtype_mk _)).subtype_mk _

lemma cappedCylinderEquivExtStrip_F_and_r (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (w : CappedCylinder U) :
    FExt S C (cappedCylinderEquivExtStrip S C w).1 = S.F_self w ∧
    rExt S (cappedCylinderEquivExtStrip S C w).1 = S.r_sm w := by
  let z := (cappedCylinderEquivExtStrip S C w).1
  have hzv1 : z.val.1 = w.1.1 := rfl
  have hzv2 : z.val.2 = (w.1.2 : ℝ) := rfl
  by_cases h0 : z.val.2 ≤ 0
  · have hw0 : (w.1.2 : ℝ) = 0 := le_antisymm h0 w.1.2.2.1
    have hwb : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl (Subtype.ext hw0))
    have hFb : S.F_self w = -1 / 2 := by rw [hwb, S.F_self_bot]; ring
    have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
      unfold FExt; exact dif_pos h0
    have hr : rExt S z = S.r_sm (cappedBottom U z.val.1) := by
      unfold rExt; exact dif_pos h0
    exact ⟨by change FExt S C z = S.F_self w; rw [hF, hzv2, hw0, collarOsc_zero, hFb],
           by change rExt S z = S.r_sm w; rw [hr, hzv1, ← hwb]⟩
  · by_cases h1 : z.val.2 < 1
    · have hwI : 0 < z.val.2 ∧ z.val.2 < 1 := ⟨lt_of_not_ge h0, h1⟩
      have heq : (CappedExt.iotaIntInv U z hwI).1 = w :=
        Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
      exact ⟨by change FExt S C z = S.F_self w; unfold FExt; rw [dif_neg h0, dif_pos h1, heq],
             by change rExt S z = S.r_sm w; unfold rExt; rw [dif_neg h0, dif_pos h1, heq]⟩
    · have hw1 : (w.1.2 : ℝ) = 1 := le_antisymm w.1.2.2.2 (le_of_not_gt h1)
      have hwu : w.1.1 ∈ U := by
        rcases w.2 with hlt | hu
        · exact absurd (show (w.1.2 : ℝ) < 1 from hlt) (by linarith)
        · exact hu
      have hwt : w = cappedTop U ⟨w.1.1, hwu⟩ := Subtype.ext (Prod.ext rfl (Subtype.ext hw1))
      have hFt : S.F_self w = 11 / 2 := by rw [hwt]; exact S.F_self_top ⟨w.1.1, hwu⟩
      have hzU : z.val.1 ∈ U := CappedExt.mem_U_of_one_le (le_of_not_gt h1)
      have hF : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, hzU⟩))) := by
        unfold FExt; rw [dif_neg h0, dif_neg h1]
      have hr : rExt S z = S.r_sm (cappedTop U ⟨z.val.1, hzU⟩) := by
        unfold rExt; rw [dif_neg h0, dif_neg h1]
      exact ⟨by change FExt S C z = S.F_self w; rw [hF, hzv2, hw1, collarOsc_one, hFt],
             by change rExt S z = S.r_sm w; rw [hr]; exact congrArg S.r_sm hwt.symm⟩

lemma FExt_eq_bot_iff (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (z : CappedExt U) :
    FExt S C z = -1 / 2 ↔ z.val.2 = 0 := by
  constructor
  · intro hF
    by_cases h0 : z.val.2 ≤ 0
    · by_contra hne
      have hlt : z.val.2 < 0 := lt_of_le_of_ne h0 hne
      unfold FExt at hF; rw [dif_pos h0] at hF
      linarith [collarOsc_lt_bot z.val_snd_gt hlt (C.hβ_bound (S.r_sm (cappedBottom U z.val.1)))]
    · by_cases h1 : z.val.2 < 1
      · unfold FExt at hF; rw [dif_neg h0, dif_pos h1] at hF
        linarith [(S.F_self_int_bounds (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩)).1]
      · have hge : 1 ≤ z.val.2 := le_of_not_gt h1
        have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1,
            CappedExt.mem_U_of_one_le hge⟩))) := by unfold FExt; rw [dif_neg h0, dif_neg h1]
        rw [hF'] at hF
        rcases eq_or_lt_of_le hge with heq1 | hgt1
        · rw [← heq1, collarOsc_one] at hF; norm_num at hF
        · linarith [collarOsc_gt_top hgt1 z.val_snd_lt
            (C.hβ_bound (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le hge⟩)))]
  · intro h0
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
      unfold FExt; exact dif_pos h0.le
    rw [hF', h0, collarOsc_zero]

lemma FExt_eq_top_iff (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (z : CappedExt U) :
    FExt S C z = 11 / 2 ↔ z.val.2 = 1 := by
  constructor
  · intro hF
    by_cases h0 : z.val.2 ≤ 0
    · have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
        unfold FExt; exact dif_pos h0
      rw [hF'] at hF
      rcases eq_or_lt_of_le h0 with heq0 | hlt0
      · rw [heq0, collarOsc_zero] at hF; norm_num at hF
      · linarith [collarOsc_lt_bot z.val_snd_gt hlt0 (C.hβ_bound (S.r_sm (cappedBottom U z.val.1)))]
    · by_cases h1 : z.val.2 < 1
      · unfold FExt at hF; rw [dif_neg h0, dif_pos h1] at hF
        linarith [(S.F_self_int_bounds (CappedExt.iotaIntInv U z ⟨lt_of_not_ge h0, h1⟩)).2]
      · have hge : 1 ≤ z.val.2 := le_of_not_gt h1
        by_contra hne
        have hgt : 1 < z.val.2 := lt_of_le_of_ne hge (Ne.symm hne)
        have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1,
            CappedExt.mem_U_of_one_le hge⟩))) := by unfold FExt; rw [dif_neg h0, dif_neg h1]
        rw [hF'] at hF
        linarith [collarOsc_gt_top hgt z.val_snd_lt
          (C.hβ_bound (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le hge⟩)))]
  · intro h1
    have hzU : z.val.1 ∈ U := CappedExt.mem_U_of_one_le h1.ge
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1, hzU⟩))) := by
      unfold FExt; rw [dif_neg (by linarith), dif_neg (by linarith)]
    rw [hF', h1, collarOsc_one]

lemma extInt_of_FExt_Ioo (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {z : CappedExt U}
    (h1 : -1 / 2 < FExt S C z) (h2 : FExt S C z < 11 / 2) :
    0 < z.val.2 ∧ z.val.2 < 1 := by
  constructor
  · by_contra hle; push Not at hle
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedBottom U z.val.1))) := by
      unfold FExt; exact dif_pos hle
    rw [hF'] at h1
    rcases eq_or_lt_of_le hle with h0 | hlt
    · rw [h0, collarOsc_zero] at h1; linarith
    · linarith [collarOsc_lt_bot z.val_snd_gt hlt (C.hβ_bound (S.r_sm (cappedBottom U z.val.1)))]
  · by_contra hge; push Not at hge
    have hF' : FExt S C z = collarOsc z.val.2 (C.β (S.r_sm (cappedTop U ⟨z.val.1,
        CappedExt.mem_U_of_one_le hge⟩))) := by unfold FExt; rw [dif_neg (by linarith), dif_neg (not_lt.mpr hge)]
    rw [hF'] at h2
    rcases eq_or_lt_of_le hge with h1' | hgt
    · rw [← h1', collarOsc_one] at h2; linarith
    · linarith [collarOsc_gt_top hgt z.val_snd_lt
        (C.hβ_bound (S.r_sm (cappedTop U ⟨z.val.1, CappedExt.mem_U_of_one_le hge⟩)))]

/-- Canonical homeomorphism `{z : CappedExt U // FExt S C z = -1/2} ≃ₜ P`. -/
def extBotLevelEquiv (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) :
    {z : CappedExt U // FExt S C z = -1 / 2} ≃ₜ P where
  toFun z := z.1.val.1
  invFun x := ⟨⟨(x, 0), ⟨by norm_num, Or.inl (by norm_num)⟩⟩,
    (FExt_eq_bot_iff S C _).mpr rfl⟩
  left_inv z := Subtype.ext (CappedExt.ext (Prod.ext rfl ((FExt_eq_bot_iff S C z.1).mp z.2).symm))
  right_inv _ := rfl
  continuous_toFun := (CappedExt.continuous_fst U).comp continuous_subtype_val
  continuous_invFun :=
    ((CappedExt.isInducing_val U).continuous_iff.mpr (continuous_id.prodMk continuous_const)).subtype_mk _

/-- Canonical homeomorphism `{z : CappedExt U // FExt S C z = 11/2} ≃ₜ (⟨U, hU⟩ : Opens P)`. -/
def extTopLevelEquiv (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) :
    {z : CappedExt U // FExt S C z = 11 / 2} ≃ₜ (⟨U, hU⟩ : TopologicalSpace.Opens P) where
  toFun z := ⟨z.1.val.1, CappedExt.mem_U_of_one_le (le_of_eq ((FExt_eq_top_iff S C z.1).mp z.2).symm)⟩
  invFun u := ⟨⟨(u.1, 1), ⟨by norm_num, Or.inr ⟨u.2, by norm_num⟩⟩⟩,
    (FExt_eq_top_iff S C _).mpr rfl⟩
  left_inv z := Subtype.ext (CappedExt.ext (Prod.ext rfl ((FExt_eq_top_iff S C z.1).mp z.2).symm))
  right_inv _ := Subtype.ext rfl
  continuous_toFun := ((CappedExt.continuous_fst U).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((CappedExt.isInducing_val U).continuous_iff.mpr
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

/-- Canonical `C^∞` level homeomorphism `{z : CappedExt U // FExt S C z = c} ≃ₜ {w : CappedInterior U // S.F_self w.1 = c}`
for every interior level `c ∈ (-1/2, 11/2)`. -/
def extInteriorLevelEquiv (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {c : ℝ} (hc1 : -1 / 2 < c) (hc2 : c < 11 / 2) :
    {z : CappedExt U // FExt S C z = c} ≃ₜ {w : CappedInterior U // S.F_self w.1 = c} where
  toFun z :=
    let h := extInt_of_FExt_Ioo S C (z.2.symm ▸ hc1) (z.2.symm ▸ hc2)
    ⟨CappedExt.iotaIntInv U z.1 h, by
      have hF := z.2
      unfold FExt at hF; rw [dif_neg (not_le.mpr h.1), dif_pos h.2] at hF
      exact hF⟩
  invFun w := ⟨CappedExt.iotaInt U w.1, (FExt_iotaInt S C w.1).trans w.2⟩
  left_inv z := Subtype.ext (CappedExt.ext rfl)
  right_inv w := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl))))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    exact ((CappedExt.continuous_fst U).comp continuous_subtype_val).prodMk
      (((CappedExt.continuous_snd U).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((CappedExt.continuous_iotaInt U).comp continuous_subtype_val).subtype_mk _

lemma extInteriorLevelEquiv_contMDiff (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {c : ℝ} (hc1 : -1 / 2 < c) (hc2 : c < 11 / 2)
    (hreg_int : ∀ w : CappedInterior U, S.F_self w.1 = c → ¬ IsCriticalPt 5 (fun w : CappedInterior U => S.F_self w.1) w)
    (hreg_ext : let _ := CappedExt.chartedSpace hU; let _ := CappedExt.isManifold hU
      ∀ z : CappedExt U, FExt S C z = c → ¬ IsCriticalPt 5 (FExt S C) z) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    let hF_sm := (contMDiff_rExt_and_FExt S C).2
    let _ := regularLevelChartedSpace hF_sm hreg_ext
    let _ := regularLevelChartedSpace (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extInteriorLevelEquiv S C hc1 hc2) ∧
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extInteriorLevelEquiv S C hc1 hc2).symm := by
  intro _ _ hF_sm _ _
  let _ := (regular_level_is_smooth_4manifold hF_sm hreg_ext).1
  let _ := (regular_level_is_smooth_4manifold (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int).1
  constructor
  · intro z₀
    refine contMDiffAt_regularLevel_subtype_mk (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int ?_
    have hz₀ := extInt_of_FExt_Ioo S C (z₀.2.symm ▸ hc1) (z₀.2.symm ▸ hc2)
    let f : CappedExt U → CappedInterior U := fun z =>
      if h : 0 < z.val.2 ∧ z.val.2 < 1 then CappedExt.iotaIntInv U z h
      else CappedExt.iotaIntInv U z₀.1 hz₀
    have hf_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ f z₀.1 :=
      CappedExt.contMDiffAt_iotaIntInv hU f z₀.1 hz₀ fun z hz => by simp [f, dif_pos hz]
    have hcomp := hf_at.comp z₀ ((regular_level_is_smooth_4manifold hF_sm hreg_ext).2 z₀)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    have hz := extInt_of_FExt_Ioo S C (z.2.symm ▸ hc1) (z.2.symm ▸ hc2)
    change CappedExt.iotaIntInv U z.1 hz = f z.1
    simp [f, dif_pos hz]
  · intro w₀
    refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_ext ?_
    exact (CappedExt.contMDiff_iotaInt hU w₀.1).comp w₀
      ((regular_level_is_smooth_4manifold (g := fun w : CappedInterior U => S.F_self w.1) S.F_self_smooth_int hreg_int).2 w₀)

lemma isCompact_ext_sublevel (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {a b : ℝ} (ha : -1 / 2 ≤ a) (hb : b ≤ 11 / 2) (k : ℕ) :
    IsCompact {z : CappedExt U | rExt S z ≤ S.slabCut k ∧ a ≤ FExt S C z ∧ FExt S C z ≤ b} := by
  let e := cappedCylinderEquivExtStrip S C
  let K_cyl : Set (CappedCylinder U) := {w | S.r_sm w ≤ S.slabCut k ∧ a ≤ S.F_self w ∧ S.F_self w ≤ b}
  have hK_cpt : IsCompact K_cyl :=
    (S.sublevel_compact k).inter_right
      ((isClosed_le continuous_const S.F_self_continuous).inter
        (isClosed_le S.F_self_continuous continuous_const))
  have hEq : {z : CappedExt U | rExt S z ≤ S.slabCut k ∧ a ≤ FExt S C z ∧ FExt S C z ≤ b} =
      (fun w => (e w).1) '' K_cyl := by
    ext z; constructor
    · rintro ⟨hr, hFa, hFb⟩
      have hz_strip : (-1 / 2 : ℝ) ≤ FExt S C z ∧ FExt S C z ≤ 11 / 2 := ⟨ha.trans hFa, hFb.trans hb⟩
      let w := e.symm ⟨z, hz_strip⟩
      have hew : (e w).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz_strip⟩)
      have hFr := cappedCylinderEquivExtStrip_F_and_r S C w
      rw [hew] at hFr
      exact ⟨w, ⟨hFr.2 ▸ hr, hFr.1 ▸ hFa, hFr.1 ▸ hFb⟩, hew⟩
    · rintro ⟨w, ⟨hr, hFa, hFb⟩, rfl⟩
      have hFr := cappedCylinderEquivExtStrip_F_and_r S C w
      exact ⟨hFr.2.symm ▸ hr, hFr.1.symm ▸ hFa, hFr.1.symm ▸ hFb⟩
  rw [hEq]
  exact hK_cpt.image (continuous_subtype_val.comp e.continuous)

/-- Smooth alternating wall-sign function `σ_wall : ℝ → [-1, 1]` equal to `+1` on
`|s - slabCut (2k)| ≤ 1/16` and `-1` on `|s - slabCut (2k+1)| ≤ 1/16`. -/
private def wallSignTerm (slabCut : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (if Even k then (1 : ℝ) else -1) *
    (1 - Real.smoothTransition (((s - slabCut k) ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2)))

private def wallSignBump (slabCut : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ᶠ k : ℕ, wallSignTerm slabCut k s

private lemma wallSignTerm_eq_zero_of_ge (slabCut : ℕ → ℝ) {k : ℕ} {s : ℝ}
    (hs : 3 / 32 ≤ |s - slabCut k|) : wallSignTerm slabCut k s = 0 := by
  unfold wallSignTerm
  have h1 : 1 ≤ ((s - slabCut k) ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by norm_num)]
    have hsq : (3 / 32 : ℝ) ^ 2 ≤ (s - slabCut k) ^ 2 := by
      rw [← sq_abs (s - slabCut k)]; nlinarith
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero]

private lemma wallSignTerm_eq_sign_of_le (slabCut : ℕ → ℝ) {k : ℕ} {s : ℝ}
    (hs : |s - slabCut k| ≤ 1 / 16) :
    wallSignTerm slabCut k s = if Even k then 1 else -1 := by
  unfold wallSignTerm
  have h0 : ((s - slabCut k) ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 := by
    rw [div_nonpos_iff]; right
    have hsq : (s - slabCut k) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs (s - slabCut k)]; nlinarith [abs_nonneg (s - slabCut k)]
    constructor <;> linarith
  rw [Real.smoothTransition.zero_of_nonpos h0, sub_zero, mul_one]

private lemma wallSignBump_props {slabCut : ℕ → ℝ} (hstep : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) :
    ContDiff ℝ ∞ (wallSignBump slabCut) ∧
    (∀ s : ℝ, |wallSignBump slabCut s| ≤ 1) ∧
    (∀ (k : ℕ) (s : ℝ), |s - slabCut (2 * k)| ≤ 1 / 16 → wallSignBump slabCut s = 1) ∧
    (∀ (k : ℕ) (s : ℝ), |s - slabCut (2 * k + 1)| ≤ 1 / 16 → wallSignBump slabCut s = -1) := by
  have hsep : ∀ (s₀ : ℝ) (j k : ℕ) (t₁ t₂ : ℝ),
      |t₁ - s₀| < 1 / 32 → |t₂ - s₀| < 1 / 32 →
      |t₁ - slabCut j| < 3 / 32 → |t₂ - slabCut k| < 3 / 32 → j = k := by
    intro s₀ j k t₁ t₂ h1 h2 hj hk
    by_contra hne
    have hge : 1 / 4 ≤ |slabCut k - slabCut j| := by
      have hmono : ∀ m n : ℕ, m < n → slabCut m + 1 / 4 ≤ slabCut n := by
        intro m n hmn
        induction n with
        | zero => omega
        | succ n ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
          · linarith [ih hlt, hstep n]
          · exact hstep m
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono j k hlt; rw [abs_of_pos (by linarith)]; linarith
      · have := hmono k j hgt; rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    have h1' := abs_lt.mp h1; have h2' := abs_lt.mp h2
    have hj' := abs_lt.mp hj; have hk' := abs_lt.mp hk
    rcases le_or_gt 0 (slabCut k - slabCut j) with hp | hn
    · rw [abs_of_nonneg hp] at hge; linarith [h1'.1, h1'.2, h2'.1, h2'.2, hj'.1, hj'.2, hk'.1, hk'.2]
    · rw [abs_of_neg hn] at hge; linarith [h1'.1, h1'.2, h2'.1, h2'.2, hj'.1, hj'.2, hk'.1, hk'.2]
  have hterm_cd : ∀ k : ℕ, ContDiff ℝ ∞ (wallSignTerm slabCut k) := fun k =>
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _)))
  have hsingle : ∀ (k : ℕ) (s : ℝ), |s - slabCut k| < 3 / 32 →
      wallSignBump slabCut s = wallSignTerm slabCut k s := fun k s hs => by
    unfold wallSignBump
    refine finsum_eq_single _ k fun j hjk => ?_
    apply wallSignTerm_eq_zero_of_ge
    by_contra hlt; push Not at hlt
    exact hjk (hsep s j k s s (by simp) (by simp) hlt hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro s₀
    by_cases hex : ∃ k : ℕ, ∃ t : ℝ, |t - s₀| < 1 / 32 ∧ |t - slabCut k| < 3 / 32
    · rcases hex with ⟨k, t₀, ht₀1, ht₀2⟩
      refine (hterm_cd k).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds s₀ (show (0 : ℝ) < 1 / 32 by norm_num)] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      unfold wallSignBump
      refine finsum_eq_single _ k fun j hjk => ?_
      apply wallSignTerm_eq_zero_of_ge
      by_contra hlt; push Not at hlt
      exact hjk (hsep s₀ j k s t₀ hs ht₀1 hlt ht₀2)
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds s₀ (show (0 : ℝ) < 1 / 32 by norm_num)] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      unfold wallSignBump
      apply finsum_eq_zero_of_forall_eq_zero; intro j
      apply wallSignTerm_eq_zero_of_ge
      by_contra hlt; push Not at hlt
      exact hex ⟨j, s, hs, hlt⟩
  · intro s
    by_cases hex : ∃ k : ℕ, |s - slabCut k| < 3 / 32
    · rcases hex with ⟨k, hk⟩
      rw [hsingle k s hk]; unfold wallSignTerm
      have h0 := Real.smoothTransition.nonneg ((s - slabCut k) ^ 2 - (1 / 16 : ℝ) ^ 2)
      have htr0 := Real.smoothTransition.nonneg
        (((s - slabCut k) ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))
      have htr1 := Real.smoothTransition.le_one
        (((s - slabCut k) ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · push Not at hex
      have h0 : wallSignBump slabCut s = 0 := by
        unfold wallSignBump
        exact finsum_eq_zero_of_forall_eq_zero fun k => wallSignTerm_eq_zero_of_ge slabCut (hex k)
      rw [h0, abs_zero]; norm_num
  · intro k s hs
    rw [hsingle (2 * k) s (by linarith), wallSignTerm_eq_sign_of_le slabCut hs]
    simp [even_two_mul]
  · intro k s hs
    rw [hsingle (2 * k + 1) s (by linarith), wallSignTerm_eq_sign_of_le slabCut hs]
    have hne : ¬ Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
    simp [hne]

end ExtensionsAndHomes5D

/-! ## Part 3 — Globally `C^∞` Wall-Trapped Gradient-Like Vector Field `X_ext` on `CappedExt U` -/

section ExtendedVectorField5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

private lemma euc4ProdRealIsoEuc5_symm_e4 :
    euc4ProdRealIsoEuc5.symm (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) = (0, 1) := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single, Pi.single_apply]
  · simp [euc4ProdRealIsoEuc5, EuclideanSpace.single]

/-- Helper: evaluating `chartVec (chartAt Euc5 x) X` at `chartAt Euc5 x x` returns `X x`. -/
private lemma chartVec_chartAt_self_5d {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x) (x : M) :
    chartVec (chartAt Euc5 x) X (chartAt Euc5 x x) = X x := by
  let e := chartAt Euc5 x
  have hx : x ∈ e.source := mem_chart_source Euc5 x
  have hxt : e x ∈ e.target := e.map_source hx
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
  have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e x :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hev : writtenInExtChartAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) x e =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) x x)] id := by
    filter_upwards [e.open_target.mem_nhds hxt] with w hw
    exact e.right_inv hw
  change (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x)) (X (e.symm (e x))) : Euc5) = X x
  have hcast : ∀ {z₁ z₂ : M} (h : z₁ = z₂),
      (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e z₁ (X z₁) : Euc5) =
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e z₂ (X z₂) : Euc5) := fun h => by subst h; rfl
  rw [hcast (e.left_inv hx)]
  simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [hev.fderiv_eq, fderiv_id]; rfl

private lemma chartVec_chartAt_self_cast_5d {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x) (x : M) :
    chartVec (chartAt Euc5 x) X (chartAt Euc5 x x) = tangentSpaceCastModel (𝓘(ℝ, Euc5)) x (X x) :=
  chartVec_chartAt_self_5d X x

/-- Canonical unit vertical vector field `∂/∂t` on `CappedExt U`. -/
def verticalExtVF (hU : IsOpen U) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    SmoothVectorField 5 (CappedExt U) := by
  let _ := CappedExt.chartedSpace hU
  let _ := CappedExt.isManifold hU
  have he4_chart : ∀ (z₀ : CappedExt U),
      ∀ y ∈ (chartAt Euc5 z₀).target,
        chartVec (chartAt Euc5 z₀) (fun _ : CappedExt U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5)) y =
          EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
    intro z₀ y hy
    let e₀ := chartAt Euc5 z₀
    let x := e₀.symm y
    have hx : x ∈ e₀.source := e₀.map_target hy
    let ex := chartAt Euc5 x
    have htrans_deriv : fderiv ℝ (e₀ ∘ ex.symm) (ex x) (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) =
        EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
      have hopen : IsOpen (ex.target ∩ ex.symm ⁻¹' e₀.source) :=
        ex.continuousOn_symm.isOpen_inter_preimage ex.open_target e₀.open_source
      have hmem : ex x ∈ ex.target ∩ ex.symm ⁻¹' e₀.source :=
        ⟨ex.map_source (mem_chart_source Euc5 x), by change ex.symm (ex x) ∈ e₀.source; rwa [ex.left_inv (mem_chart_source Euc5 x)]⟩
      have hline : ∀ᶠ τ in 𝓝 (0 : ℝ),
          (e₀ ∘ ex.symm) (ex x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) =
            e₀ x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
        have hcont : Continuous (fun τ : ℝ => ex x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [hcont.continuousAt.eventually (by
          dsimp only; rw [zero_smul, add_zero]; exact hopen.mem_nhds hmem)] with τ hτ
        change e₀ (ex.symm (ex x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) = _
        rw [CappedExt.chartAt_apply hU z₀, CappedExt.chartAt_apply hU z₀, CappedExt.chartAt_symm_val hU x hτ.1]
        have h1 : (euc4ProdRealIsoEuc5.symm (ex x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).1 =
            (euc4ProdRealIsoEuc5.symm (ex x)).1 := by
          ext i; fin_cases i <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single, Pi.single_apply]
        have h2 : (euc4ProdRealIsoEuc5.symm (ex x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).2 =
            x.val.2 + τ := by
          have : (euc4ProdRealIsoEuc5.symm (ex x)).2 = x.val.2 := by
            rw [CappedExt.chartAt_apply hU x x, ContinuousLinearEquiv.symm_apply_apply]
          rw [map_add, map_smul, euc4ProdRealIsoEuc5_symm_e4]; simp [this]
        have h1' : (chartAt Euc4 x.val.1).symm (euc4ProdRealIsoEuc5.symm (ex x)).1 = x.val.1 := by
          rw [CappedExt.chartAt_apply hU x x, ContinuousLinearEquiv.symm_apply_apply]
          exact (chartAt Euc4 x.val.1).left_inv (mem_chart_source Euc4 x.val.1)
        rw [h1, h1', h2]
        ext i; fin_cases i <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single, Pi.single_apply]
      have hcd : ContDiffAt ℝ ∞ (e₀ ∘ ex.symm) (ex x) := by
        have h1 := (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z₀)).contMDiffAt
          (e₀.open_source.mem_nhds (by rwa [ex.left_inv (mem_chart_source Euc5 x)] : ex.symm (ex x) ∈ e₀.source))
        have h2 := (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x)).contMDiffAt
          (ex.open_target.mem_nhds (ex.map_source (mem_chart_source Euc5 x)))
        exact (h1.comp (ex x) h2).contDiffAt
      have hline_d : HasDerivAt (fun τ : ℝ => ex x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).const_add (ex x)
      have hfd_at : HasFDerivAt (e₀ ∘ ex.symm) (fderiv ℝ (e₀ ∘ ex.symm) (ex x))
          (ex x + (0 : ℝ) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
        rw [zero_smul, add_zero]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
      have hd1 := hfd_at.comp_hasDerivAt (0 : ℝ) hline_d
      have hd2 : HasDerivAt (fun τ : ℝ => e₀ x + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).const_add (e₀ x)
      exact (hd1.congr_of_eventuallyEq (hline.mono fun _ h => h.symm)).unique hd2
    have hch := SmoothVectorField.chartVec_change
      (fun _ : CappedExt U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z₀)
      (ex.map_source (mem_chart_source Euc5 x)) (by change ex.symm (ex x) ∈ e₀.source; rwa [ex.left_inv (mem_chart_source Euc5 x)])
    have hself : chartVec ex (fun _ : CappedExt U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5)) (ex x) =
        EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
      chartVec_chartAt_self_5d (fun _ : CappedExt U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5)) x
    rw [ex.left_inv (mem_chart_source Euc5 x), e₀.right_inv hy, hself, htrans_deriv] at hch
    exact hch
  exact
    { toFun := fun _ => EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
      smooth_chartVec := fun e he y hy => by
        let x := e.symm y
        have hx : x ∈ e.source := e.map_target hy
        let e₀ := chartAt Euc5 x
        have hx₀ : x ∈ e₀.source := mem_chart_source Euc5 x
        have he₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
        let V := e.target ∩ e.symm ⁻¹' e₀.source
        have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
        have hyV : y ∈ V := ⟨hy, hx₀⟩
        have hcd_e0_e : ContDiffOn ℝ ∞ (e₀ ∘ e.symm) V :=
          ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he₀).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) (fun _ hz => hz.2))
        have hopen_img : IsOpen (e₀ '' (e₀.source ∩ e.source)) :=
          e₀.isOpen_image_of_subset_source (e₀.open_source.inter e.open_source) inter_subset_left
        have hcd_e_e0 : ContDiffOn ℝ ∞ (e ∘ e₀.symm) (e₀ '' (e₀.source ∩ e.source)) :=
          ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono fun w hw => by
              rcases hw with ⟨z, hz, rfl⟩; exact e₀.map_source hz.1)
            (fun w hw => by rcases hw with ⟨z, hz, rfl⟩; change e₀.symm (e₀ z) ∈ e.source; rw [e₀.left_inv hz.1]; exact hz.2))
        have hsm_at : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (e ∘ e₀.symm) (e₀ (e.symm w))
            (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) y :=
          (((hcd_e_e0.fderiv_of_isOpen hopen_img (by simp)).contDiffAt
            (hopen_img.mem_nhds ⟨x, ⟨hx₀, hx⟩, rfl⟩)).comp y (hcd_e0_e.contDiffAt (hV_open.mem_nhds hyV))).clm_apply
            contDiffAt_const
        refine (hsm_at.congr_of_eventuallyEq ?_).contDiffWithinAt
        filter_upwards [hV_open.mem_nhds hyV] with w hw
        have hch := SmoothVectorField.chartVec_change
          (fun _ : CappedExt U => (EuclideanSpace.single (4 : Fin 5) (1 : ℝ) : Euc5)) he₀ he
          (e₀.map_source hw.2) (by change e₀.symm (e₀ (e.symm w)) ∈ e.source; rw [e₀.left_inv hw.2]; exact e.map_target hw.1)
        rw [e₀.left_inv hw.2, e.right_inv hw.1, he4_chart x _ (e₀.map_source hw.2)] at hch
        exact hch }

lemma verticalExtVF_lieDeriv_on_collar (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) {z : CappedExt U} (hz : z ∈ extBot S C ∪ extTop S C) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    (verticalExtVF hU).lieDeriv (rExt S) z = 0 ∧
    (verticalExtVF hU).lieDeriv (FExt S C) z =
      6 * (1 + (1 / 4 : ℝ) * (1 - 2 * z.val.2) * C.β (rExt S z)) := by
  intro _ _
  have hrF_sm := contMDiff_rExt_and_FExt S C
  let e := chartAt Euc5 z
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedExt U) :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z
  have hzs : z ∈ e.source := mem_chart_source Euc5 z
  have hzt : e z ∈ e.target := e.map_source hzs
  have hcv : chartVec e (verticalExtVF hU).toFun (e z) = EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
    chartVec_chartAt_self_5d (verticalExtVF hU).toFun z
  have hopen_col : IsOpen (extBot S C ∪ extTop S C) := (isOpen_extBot S C).union (isOpen_extTop S C)
  have hline_col : ∀ᶠ τ in 𝓝 (0 : ℝ),
      let yτ := e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
      yτ ∈ e.target ∧ e.symm yτ ∈ extBot S C ∪ extTop S C ∧
      (e.symm yτ).val = (z.val.1, z.val.2 + τ) := by
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' (extBot S C ∪ extTop S C)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hopen_col
    have hcont : Continuous (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : e z ∈ e.target ∩ e.symm ⁻¹' (extBot S C ∪ extTop S C) :=
      ⟨hzt, by change e.symm (e z) ∈ extBot S C ∪ extTop S C; rwa [e.left_inv hzs]⟩
    filter_upwards [hcont.continuousAt.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hO.mem_nhds hmem)]
      with τ hτ
    refine ⟨hτ.1, hτ.2, ?_⟩
    rw [CappedExt.chartAt_symm_val hU z hτ.1]
    have h1 : (euc4ProdRealIsoEuc5.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).1 =
        chartAt Euc4 z.val.1 z.val.1 := by
      have : (euc4ProdRealIsoEuc5.symm (e z)).1 = chartAt Euc4 z.val.1 z.val.1 := by
        rw [CappedExt.chartAt_apply hU z z, ContinuousLinearEquiv.symm_apply_apply]
      rw [← this]; ext i; fin_cases i <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single, Pi.single_apply]
    have h2 : (euc4ProdRealIsoEuc5.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).2 = z.val.2 + τ := by
      have : (euc4ProdRealIsoEuc5.symm (e z)).2 = z.val.2 := by
        rw [CappedExt.chartAt_apply hU z z, ContinuousLinearEquiv.symm_apply_apply]
      rw [map_add, map_smul, euc4ProdRealIsoEuc5_symm_e4]; simp [this]
    rw [h1, (chartAt Euc4 z.val.1).left_inv (mem_chart_source Euc4 z.val.1), h2]
  have hconst_r : (fun τ : ℝ => (rExt S ∘ e.symm) (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => rExt S z := by
    rcases hz with hzb | hzt_mem
    · have hOb := (e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_extBot S C))
      have hcont : Continuous (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : e z ∈ e.target ∩ e.symm ⁻¹' extBot S C := ⟨hzt, by change e.symm (e z) ∈ extBot S C; rwa [e.left_inv hzs]⟩
      filter_upwards [hline_col, hcont.continuousAt.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hOb.mem_nhds hmem)]
        with τ hτ hτb
      change rExt S (e.symm _) = rExt S z
      rw [(extBot_eq S C hτb.2).1, (extBot_eq S C hzb).1, hτ.2.2]
    · have hOt := (e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_extTop S C))
      have hcont : Continuous (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : e z ∈ e.target ∩ e.symm ⁻¹' extTop S C := ⟨hzt, by change e.symm (e z) ∈ extTop S C; rwa [e.left_inv hzs]⟩
      filter_upwards [hline_col, hcont.continuousAt.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hOt.mem_nhds hmem)]
        with τ hτ hτt
      change rExt S (e.symm _) = rExt S z
      rw [(extTop_eq S C hτt.2).1, (extTop_eq S C hzt_mem).1]
      have hfst : (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).val.1 = z.val.1 := by
        rw [hτ.2.2]
      exact congrArg S.r_sm (congrArg (cappedTop U) (Subtype.ext hfst))
  have hF_ev : (fun τ : ℝ => (FExt S C ∘ e.symm) (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      fun τ => collarOsc (z.val.2 + τ) (C.β (rExt S z)) := by
    filter_upwards [hline_col, hconst_r] with τ hτ hrτ
    dsimp only [Function.comp_apply] at hrτ
    change FExt S C (e.symm _) = _
    have hF_col : FExt S C (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) =
        collarOsc (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).val.2
          (C.β (rExt S (e.symm (e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))))) := by
      rcases hτ.2.1 with htb | htt
      · rw [(extBot_eq S C htb).2, (extBot_eq S C htb).1]
      · rw [(extTop_eq S C htt).2, (extTop_eq S C htt).1]
    rw [hF_col, hτ.2.2, hrτ]
  have hlie_r := (verticalExtVF hU).lieDeriv_chart hrF_sm.1 he hzt
  rw [e.left_inv hzs, hcv] at hlie_r
  have hlie_F := (verticalExtVF hU).lieDeriv_chart hrF_sm.2 he hzt
  rw [e.left_inv hzs, hcv] at hlie_F
  have hline_d : HasDerivAt (fun τ : ℝ => e z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
      (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).const_add (e z)
  have hdr_at : HasFDerivAt (rExt S ∘ e.symm) (fderiv ℝ (rExt S ∘ e.symm) (e z))
      (e z + (0 : ℝ) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact (((contDiffOn_comp_chart_symm le_rfl he hrF_sm.1).contDiffAt (e.open_target.mem_nhds hzt)).differentiableAt (by simp)).hasFDerivAt
  have hdF_at : HasFDerivAt (FExt S C ∘ e.symm) (fderiv ℝ (FExt S C ∘ e.symm) (e z))
      (e z + (0 : ℝ) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
    rw [zero_smul, add_zero]
    exact (((contDiffOn_comp_chart_symm le_rfl he hrF_sm.2).contDiffAt (e.open_target.mem_nhds hzt)).differentiableAt (by simp)).hasFDerivAt
  have hdr := hdr_at.comp_hasDerivAt (0 : ℝ) hline_d
  have hdF := hdF_at.comp_hasDerivAt (0 : ℝ) hline_d
  constructor
  · rw [hlie_r]
    exact (hdr.congr_of_eventuallyEq hconst_r.symm).unique (hasDerivAt_const (0 : ℝ) (rExt S z))
  · rw [hlie_F]
    have hd_osc : HasDerivAt (fun τ : ℝ => collarOsc (z.val.2 + τ) (C.β (rExt S z)))
        (6 * (1 + (1 / 4 : ℝ) * (1 - 2 * z.val.2) * C.β (rExt S z))) 0 := by
      unfold collarOsc
      have h1 : HasDerivAt (fun τ : ℝ => z.val.2 + τ) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add z.val.2
      have h2 : HasDerivAt (fun τ : ℝ => 1 - (z.val.2 + τ)) (-1) 0 := by
        simpa using h1.const_sub 1
      have h3 := ((h1.const_mul (1 / 4 : ℝ)).mul h2).mul_const (C.β (rExt S z))
      have h4 := ((h1.add h3).const_mul (6 : ℝ)).sub_const (1 / 2 : ℝ)
      convert h4 using 1; ring
    exact (hdF.congr_of_eventuallyEq hF_ev.symm).unique hd_osc

set_option maxHeartbeats 1600000 in
/-- Unconditional existence of the complete boundaryless extended wall-trapped Morse data on
`CappedExt U`: `(F_ext, r_ext, X_ext)` agreeing with `(S.F_self, S.r_sm, S.X_self)` on
`CappedInterior U \ (V₀ ∪ V₁)`, with strict alternating wall signs EVERYWHERE on `CappedExt U`! -/
theorem exists_extended_capped_morse_data_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) :
    let _ := CappedExt.chartedSpace hU
    let _ := CappedExt.isManifold hU
    ∃ X_ext : SmoothVectorField 5 (CappedExt U),
      HasAlternatingWallSignsOn (rExt S) S.slabCut S.δ_wall true X_ext ∧
      (∀ z : CappedExt U, 0 ≤ X_ext.lieDeriv (FExt S C) z) ∧
      (∀ z : CappedExt U, 0 < X_ext.lieDeriv (FExt S C) z ↔ ¬ IsCriticalPt 5 (FExt S C) z) ∧
      (∀ z : CappedExt U, IsCriticalPt 5 (FExt S C) z →
        ∃ w : CappedInterior U, z = CappedExt.iotaInt U w ∧ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (FExt S C) (CappedExt.iotaInt U w) ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) := by
  classical
  intro _ _
  have : SigmaCompactSpace (CappedExt U) := CappedExt.sigmaCompactSpace hU
  have hrF_sm := contMDiff_rExt_and_FExt S C
  have hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (rExt S) := hrF_sm.1
  have hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (FExt S C) := hrF_sm.2
  -- Step 1: Critical points of `FExt S C` lie strictly inside `extInt U` and match `S.F_self`!
  have hcrit_int : ∀ w : CappedInterior U,
      IsCriticalPt 5 (FExt S C) (CappedExt.iotaInt U w) ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := fun w => by
    rw [← mfderivReal_eq_zero_iff 5, ← mfderivReal_eq_zero_iff 5]
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) w
      ((hF_sm (CappedExt.iotaInt U w)).mdifferentiableAt (by simp))
      ((CappedExt.contMDiff_iotaInt hU w).mdifferentiableAt (by simp))
    have hfun : (FExt S C) ∘ (CappedExt.iotaInt U) = S.F_self ∘ Subtype.val := funext (FExt_iotaInt S C)
    rw [hfun, CappedExt.mfderiv_iotaInt_eq_id hU w] at hcomp
    have hpt : ∀ v : Euc5, mfderivReal 5 (S.F_self ∘ Subtype.val) w v =
        mfderivReal 5 (FExt S C) (CappedExt.iotaInt U w) v := fun v =>
      congrArg (fun L => (L v : ℝ)) hcomp
    constructor <;> intro h <;> ext v
    · rw [hpt v]; exact congrArg (fun L => L v) h
    · rw [← hpt v]; exact congrArg (fun L => L v) h
  have hreg_collar : ∀ z ∈ extBot S C ∪ extTop S C, ¬ IsCriticalPt 5 (FExt S C) z := fun z hz => by
    have hv := (verticalExtVF_lieDeriv_on_collar S C hz).2
    have hpos : 0 < (verticalExtVF hU).lieDeriv (FExt S C) z := by
      rw [hv]; linarith [collarOsc_deriv_t_ge z.val_snd_gt z.val_snd_lt (C.hβ_bound (rExt S z))]
    exact not_isCriticalPt_of_lieDeriv_pos hpos
  have hcrit_to_int : ∀ z : CappedExt U, IsCriticalPt 5 (FExt S C) z →
      ∃ w : CappedInterior U, z = CappedExt.iotaInt U w ∧ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
    intro z hcz
    have hz_n0 : ¬ z.val.2 ≤ 0 := fun h0 => hreg_collar z (Or.inl (Or.inl h0)) hcz
    have hz_n1 : ¬ 1 ≤ z.val.2 := fun h1 => hreg_collar z (Or.inr (Or.inl h1)) hcz
    have hz_int : 0 < z.val.2 ∧ z.val.2 < 1 := ⟨lt_of_not_ge hz_n0, lt_of_not_ge hz_n1⟩
    refine ⟨CappedExt.iotaIntInv U z hz_int, (CappedExt.iotaInt_iotaIntInv U z hz_int).symm, ?_⟩
    exact (hcrit_int _).mp (by rwa [CappedExt.iotaInt_iotaIntInv])
  -- Step 2: Regularity of `rExt S` on EVERY wall collar inside `extBot ∪ extTop` (directly from `S.X_self_walls`!)
  have hr_reg_wall_collar : ∀ (k : ℕ) (z : CappedExt U),
      z ∈ extBot S C ∪ extTop S C → |rExt S z - S.slabCut k| ≤ S.δ_wall k →
      ¬ IsCriticalPt 5 (rExt S) z := by
    intro k z hz hwal
    -- Pick a witness `w ∈ CappedInterior U` in the same collar fiber `(z.val.1, t_w)`!
    have hex_w : ∃ w : CappedInterior U,
        CappedExt.iotaInt U w ∈ extBot S C ∪ extTop S C ∧
        w.1.1.1 = z.val.1 ∧
        rExt S (CappedExt.iotaInt U w) = rExt S z ∧
        ((z ∈ extBot S C ∧ CappedExt.iotaInt U w ∈ extBot S C) ∨
         (z ∈ extTop S C ∧ CappedExt.iotaInt U w ∈ extTop S C)) := by
      rcases hz with hzb | hzt
      · have hmem0 : cappedBottom U z.val.1 ∈ C.V₀ := C.hM₀_V₀ ⟨z.val.1, rfl⟩
        let γ : ℝ → CappedCylinder U := fun t =>
          ⟨(z.val.1, ⟨max 0 (min t (1 / 2)), le_max_left _ _,
            max_le zero_le_one ((min_le_right _ _).trans (by norm_num))⟩),
            Or.inl (Subtype.mk_lt_mk.mpr (max_lt zero_lt_one ((min_le_right _ _).trans_lt (by norm_num))))⟩
        have hγ_cont : Continuous γ :=
          (continuous_const.prodMk ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)).subtype_mk _
        have hγ0 : γ 0 = cappedBottom U z.val.1 := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          change max (0 : ℝ) (min 0 (1 / 2)) = 0; norm_num
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
          (hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact C.hV₀_open.mem_nhds hmem0))
        let t : ℝ := min (ε / 2) (1 / 4)
        have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by norm_num)
        have ht_le : t ≤ 1 / 4 := min_le_right _ _
        have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]
        have hγt_V₀ : γ t ∈ C.V₀ := hε_sub ht_ball
        have hγt_eq : (γ t).1.2.1 = t := by
          change max (0 : ℝ) (min t (1 / 2)) = t
          rw [min_eq_left (by linarith), max_eq_right ht_pos.le]
        let w : CappedInterior U := ⟨γ t, by change 0 < (γ t).1.2.1 ∧ (γ t).1.2.1 < 1; rw [hγt_eq]; exact ⟨ht_pos, by linarith⟩⟩
        have hiw_bot : CappedExt.iotaInt U w ∈ extBot S C :=
          Or.inr ⟨w.2, by rw [CappedExt.iotaIntInv_iotaInt]; exact hγt_V₀⟩
        refine ⟨w, Or.inl hiw_bot, rfl, ?_, Or.inl ⟨hzb, hiw_bot⟩⟩
        rw [(extBot_eq S C hiw_bot).1, (extBot_eq S C hzb).1]; rfl
      · have hzU : z.val.1 ∈ U := extTop_mem_U S C hzt
        have hmem1 : cappedTop U ⟨z.val.1, hzU⟩ ∈ C.V₁ := C.hM₁_V₁ ⟨⟨z.val.1, hzU⟩, rfl⟩
        let γ : ℝ → CappedCylinder U := fun t =>
          ⟨(z.val.1, ⟨min 1 (max t (1 / 2)), le_min zero_le_one ((le_max_right _ _).trans' (by norm_num)),
            min_le_left _ _⟩), Or.inr hzU⟩
        have hγ_cont : Continuous γ :=
          (continuous_const.prodMk ((continuous_const.min (continuous_id.max continuous_const)).subtype_mk _)).subtype_mk _
        have hγ1 : γ 1 = cappedTop U ⟨z.val.1, hzU⟩ := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          change min (1 : ℝ) (max 1 (1 / 2)) = 1; norm_num
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
          (hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ1]; exact C.hV₁_open.mem_nhds hmem1))
        let t : ℝ := 1 - min (ε / 2) (1 / 4)
        have ht_gt : 1 / 2 < t := by dsimp only [t]; linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
        have ht_lt1 : t < 1 := by dsimp only [t]; linarith [lt_min (half_pos hε_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
        have ht_ball : t ∈ Metric.ball (1 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          dsimp only [t]; linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]
        have hγt_V₁ : γ t ∈ C.V₁ := hε_sub ht_ball
        have hγt_eq : (γ t).1.2.1 = t := by
          change min (1 : ℝ) (max t (1 / 2)) = t
          rw [max_eq_left ht_gt.le, min_eq_right ht_lt1.le]
        let w : CappedInterior U := ⟨γ t, by change 0 < (γ t).1.2.1 ∧ (γ t).1.2.1 < 1; rw [hγt_eq]; exact ⟨by linarith, ht_lt1⟩⟩
        have hiw_top : CappedExt.iotaInt U w ∈ extTop S C :=
          Or.inr ⟨w.2, by rw [CappedExt.iotaIntInv_iotaInt]; exact hγt_V₁⟩
        refine ⟨w, Or.inr hiw_top, rfl, ?_, Or.inr ⟨hzt, hiw_top⟩⟩
        rw [(extTop_eq S C hiw_top).1, (extTop_eq S C hzt).1]
        rfl
    obtain ⟨w, _, hw_fst, hwr_eq, hsame⟩ := hex_w
    have hw_not_crit_int : ¬ IsCriticalPt 5 (S.r_sm ∘ Subtype.val) w := by
      have hwal_w : |S.r_sm w.1 - S.slabCut k| ≤ S.δ_wall k := by
        rw [← rExt_iotaInt S w, hwr_eq]; exact hwal
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hwal_w
        have hpos : 0 < S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) w := by
          simpa using S.X_self_walls.1 m w hwal_w
        exact not_isCriticalPt_of_lieDeriv_pos hpos
      · have hneg : S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) w < 0 := by
          simpa using S.X_self_walls.2 m w hwal_w
        exact fun hc => by
          have h0 : S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) w = 0 := by
            unfold SmoothVectorField.lieDeriv
            rw [(mfderivReal_eq_zero_iff 5 _ w).mpr hc]; rfl
          linarith
    have hw_not_crit_ext : ¬ IsCriticalPt 5 (rExt S) (CappedExt.iotaInt U w) := by
      intro hc; apply hw_not_crit_int
      rw [← mfderivReal_eq_zero_iff 5] at hc ⊢
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) w
        ((hr_sm (CappedExt.iotaInt U w)).mdifferentiableAt (by simp))
        ((CappedExt.contMDiff_iotaInt hU w).mdifferentiableAt (by simp))
      have hfun : (rExt S) ∘ (CappedExt.iotaInt U) = S.r_sm ∘ Subtype.val := funext (rExt_iotaInt S)
      rw [hfun, CappedExt.mfderiv_iotaInt_eq_id hU w] at hcomp
      ext v
      have hv1 : mfderivReal 5 (S.r_sm ∘ Subtype.val) w v = mfderivReal 5 (rExt S) (CappedExt.iotaInt U w) v :=
        congrArg (fun L => (L v : ℝ)) hcomp
      rw [hv1]; exact congrArg (fun L => L v) hc
    -- Compare `fderiv` of `rExt S ∘ (chartAt z).symm` and `rExt S ∘ (chartAt (iotaInt w)).symm`!
    intro hcz
    apply hw_not_crit_ext
    have hfd_eq : fderiv ℝ (rExt S ∘ (chartAt Euc5 (CappedExt.iotaInt U w)).symm)
          (chartAt Euc5 (CappedExt.iotaInt U w) (CappedExt.iotaInt U w)) =
        fderiv ℝ (rExt S ∘ (chartAt Euc5 z).symm) (chartAt Euc5 z z) := by
      let ez := chartAt Euc5 z
      let ew := chartAt Euc5 (CappedExt.iotaInt U w)
      let eP := chartAt Euc4 z.val.1
      have hwP : (CappedExt.iotaInt U w).val.1 = z.val.1 := hw_fst
      have hshift : ∀ (z₁ : CappedExt U) (hz₁_fst : z₁.val.1 = z.val.1)
          (hz₁_col : (z ∈ extBot S C ∧ z₁ ∈ extBot S C) ∨ (z ∈ extTop S C ∧ z₁ ∈ extTop S C)),
          fderiv ℝ (rExt S ∘ (chartAt Euc5 z₁).symm) (chartAt Euc5 z₁ z₁) =
            (fderiv ℝ (fun u : Euc4 =>
                if h : z ∈ extBot S C then S.r_sm (cappedBottom U (eP.symm u))
                else if hu : eP.symm u ∈ U then S.r_sm (cappedTop U ⟨eP.symm u, hu⟩) else 0)
              (eP z.val.1)).comp
              ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap) := by
        intro z₁ hz₁_fst hz₁_col
        let e₁ := chartAt Euc5 z₁
        have hz₁s : z₁ ∈ e₁.source := mem_chart_source Euc5 z₁
        have hz₁t : e₁ z₁ ∈ e₁.target := e₁.map_source hz₁s
        let g : Euc4 → ℝ := fun u =>
          if h : z ∈ extBot S C then S.r_sm (cappedBottom U (eP.symm u))
          else if hu : eP.symm u ∈ U then S.r_sm (cappedTop U ⟨eP.symm u, hu⟩) else 0
        have hev : (rExt S ∘ e₁.symm) =ᶠ[𝓝 (e₁ z₁)] fun y => g (euc4ProdRealIsoEuc5.symm y).1 := by
          rcases hz₁_col with ⟨hzb, hz₁b⟩ | ⟨hzt, hz₁t_col⟩
          · have hO : IsOpen (e₁.target ∩ e₁.symm ⁻¹' extBot S C) :=
              e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target (isOpen_extBot S C)
            have hmem1 : e₁ z₁ ∈ e₁.target ∩ e₁.symm ⁻¹' extBot S C :=
              ⟨hz₁t, by change e₁.symm (e₁ z₁) ∈ extBot S C; rwa [e₁.left_inv hz₁s]⟩
            filter_upwards [hO.mem_nhds hmem1] with y hy
            change rExt S (e₁.symm y) = g (euc4ProdRealIsoEuc5.symm y).1
            rw [(extBot_eq S C hy.2).1, CappedExt.chartAt_symm_val hU z₁ hy.1]
            simp only [g, dif_pos hzb, eP, hz₁_fst]
          · have hnotb : z ∉ extBot S C := by
              intro hzb
              rcases hzb with h0 | ⟨h, hV₀⟩
              · have h0' : z.val.2 ≤ 0 := h0
                rcases hzt with h1 | ⟨h', _⟩
                · have h1' : 1 ≤ z.val.2 := h1; linarith
                · linarith [h'.1]
              · rcases hzt with h1 | ⟨h', hV₁⟩
                · have h1' : 1 ≤ z.val.2 := h1; linarith [h.2]
                · exact Set.disjoint_left.mp C.hV₀₁_disj hV₀ (by
                    have : CappedExt.iotaIntInv U z h = CappedExt.iotaIntInv U z h' := Subtype.ext (Subtype.ext rfl)
                    rwa [this])
            have hO : IsOpen (e₁.target ∩ e₁.symm ⁻¹' extTop S C) :=
              e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target (isOpen_extTop S C)
            have hmem1 : e₁ z₁ ∈ e₁.target ∩ e₁.symm ⁻¹' extTop S C :=
              ⟨hz₁t, by change e₁.symm (e₁ z₁) ∈ extTop S C; rwa [e₁.left_inv hz₁s]⟩
            filter_upwards [hO.mem_nhds hmem1] with y hy
            have hval := CappedExt.chartAt_symm_val hU z₁ hy.1
            have hfst_y : (e₁.symm y).val.1 = eP.symm (euc4ProdRealIsoEuc5.symm y).1 :=
              (congrArg Prod.fst hval).trans (by simp only [eP, hz₁_fst])
            have hyU' : eP.symm (euc4ProdRealIsoEuc5.symm y).1 ∈ U := hfst_y ▸ extTop_mem_U S C hy.2
            change rExt S (e₁.symm y) = g (euc4ProdRealIsoEuc5.symm y).1
            rw [(extTop_eq S C hy.2).1]
            simp only [g, dif_neg hnotb, dif_pos hyU']
            congr 1; apply congrArg (cappedTop U); exact Subtype.ext hfst_y
        have hg_diff : DifferentiableAt ℝ g (eP z.val.1) := by
          rcases hz₁_col with ⟨hzb, _⟩ | ⟨hzt, _⟩
          · have h1 : g = fun u => S.r_sm (cappedBottom U (eP.symm u)) := funext fun u => by simp [g, dif_pos hzb]
            rw [h1]
            have hcd := contDiffOn_comp_chart_symm le_rfl (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) z.val.1) C.hr_bot_sm
            exact (hcd.contDiffAt (eP.open_target.mem_nhds (eP.map_source (mem_chart_source Euc4 z.val.1)))).differentiableAt (by simp)
          · have hnotb : z ∉ extBot S C := by
              intro hzb
              rcases hzb with h0 | ⟨h, hV₀⟩
              · have h0' : z.val.2 ≤ 0 := h0
                rcases hzt with h1 | ⟨h', _⟩
                · have h1' : 1 ≤ z.val.2 := h1; linarith
                · linarith [h'.1]
              · rcases hzt with h1 | ⟨h', hV₁⟩
                · have h1' : 1 ≤ z.val.2 := h1; linarith [h.2]
                · exact Set.disjoint_left.mp C.hV₀₁_disj hV₀ (by
                    have : CappedExt.iotaIntInv U z h = CappedExt.iotaIntInv U z h' := Subtype.ext (Subtype.ext rfl)
                    rwa [this])
            have hzU : z.val.1 ∈ U := extTop_mem_U S C hzt
            let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
            have hcd := contDiffOn_comp_chart_symm le_rfl
              (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (⟨z.val.1, hzU⟩ : Uopen)) C.hr_top_sm
            have hO : IsOpen (eP.target ∩ eP.symm ⁻¹' U) := eP.continuousOn_symm.isOpen_inter_preimage eP.open_target hU
            have hmem : eP z.val.1 ∈ eP.target ∩ eP.symm ⁻¹' U :=
              ⟨eP.map_source (mem_chart_source Euc4 z.val.1), by change eP.symm (eP z.val.1) ∈ U; rwa [eP.left_inv (mem_chart_source Euc4 z.val.1)]⟩
            have hev_g : g =ᶠ[𝓝 (eP z.val.1)] fun u =>
                (fun v : Uopen => S.r_sm (cappedTop U v)) ((chartAt Euc4 (⟨z.val.1, hzU⟩ : Uopen)).symm u) := by
              let eU_ch := chartAt Euc4 (⟨z.val.1, hzU⟩ : Uopen)
              have heU_tgt : eP z.val.1 ∈ eU_ch.target :=
                eU_ch.map_source (mem_chart_source Euc4 (⟨z.val.1, hzU⟩ : Uopen))
              filter_upwards [hO.mem_nhds hmem, eU_ch.open_target.mem_nhds heU_tgt] with u hu hu_tgt
              have huU : eP.symm u ∈ U := hu.2
              have hval_u : (eU_ch.symm u).1 = eP.symm u := by
                have hsrc : (eU_ch.symm u).1 ∈ eP.source := (eU_ch.map_target hu_tgt).2
                have hr : eP (eU_ch.symm u).1 = u := eU_ch.right_inv hu_tgt
                exact (eP.left_inv hsrc).symm.trans (congrArg eP.symm hr)
              change (if h : z ∈ extBot S C then _ else if hu' : eP.symm u ∈ U then S.r_sm (cappedTop U ⟨eP.symm u, hu'⟩) else 0) = _
              rw [dif_neg hnotb, dif_pos huU]
              exact congrArg S.r_sm (congrArg (cappedTop U) (Subtype.ext hval_u.symm))
            have hnhd_U : (chartAt Euc4 (⟨z.val.1, hzU⟩ : Uopen)).target ∈ 𝓝 (eP z.val.1) :=
              (chartAt Euc4 (⟨z.val.1, hzU⟩ : Uopen)).open_target.mem_nhds
                ((chartAt Euc4 (⟨z.val.1, hzU⟩ : Uopen)).map_source (mem_chart_source Euc4 (⟨z.val.1, hzU⟩ : Uopen)))
            exact ((hcd.contDiffAt hnhd_U).differentiableAt (by simp)).congr_of_eventuallyEq hev_g
        have hfst_val : (euc4ProdRealIsoEuc5.symm (e₁ z₁)).1 = eP z.val.1 := by
          rw [CappedExt.chartAt_apply hU z₁ z₁, ContinuousLinearEquiv.symm_apply_apply]; simp only [eP, hz₁_fst]
        rw [hev.fderiv_eq, ← hfst_val]
        rw [← hfst_val] at hg_diff
        exact (hg_diff.hasFDerivAt.comp (e₁ z₁)
          (((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).hasFDerivAt)).fderiv
      have hsame_z : (z ∈ extBot S C ∧ z ∈ extBot S C) ∨ (z ∈ extTop S C ∧ z ∈ extTop S C) := by
        rcases hsame with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨h1, h1⟩
        · exact Or.inr ⟨h1, h1⟩
      rw [hshift (CappedExt.iotaInt U w) hwP hsame, ← hshift z rfl hsame_z]
    rw [← mfderivReal_eq_zero_iff 5] at hcz ⊢
    have hmf_iff : ∀ (z₁ : CappedExt U),
        mfderivReal 5 (rExt S) z₁ = 0 ↔ fderiv ℝ (rExt S ∘ (chartAt Euc5 z₁).symm) (chartAt Euc5 z₁ z₁) = 0 := fun z₁ => by
      have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (rExt S) z₁ := (hr_sm z₁).mdifferentiableAt (by simp)
      constructor
      · intro h0; ext v
        have hv := congrArg (fun L => (L ((tangentSpaceCastModel (𝓘(ℝ, Euc5)) z₁).symm v) : ℝ)) h0
        simpa [mfderivReal, mfderiv, hmd, writtenInExtChartAt, extChartAt, fderivWithin_univ] using hv
      · intro h0; ext v
        change (mfderivReal 5 (rExt S) z₁ v : ℝ) = 0
        simpa [mfderivReal, mfderiv, hmd, writtenInExtChartAt, extChartAt, fderivWithin_univ, h0]
    exact (hmf_iff (CappedExt.iotaInt U w)).mpr (hfd_eq.trans ((hmf_iff z).mp hcz))
  have hmf_apply : ∀ {g : CappedExt U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
      (z : CappedExt U) (v : Euc5),
      mfderivReal 5 g z ((tangentSpaceCastModel (𝓘(ℝ, Euc5)) z).symm v) =
        fderiv ℝ (g ∘ (chartAt Euc5 z).symm) (chartAt Euc5 z z) v := by
    intro g hg z v
    have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) g z := (hg z).mdifferentiableAt (by simp)
    simp only [mfderivReal, mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  -- Step 3: Build global 5D Riemannian gradient `G_r` of `rExt S` on `CappedExt U`!
  obtain ⟨ρG, hρG_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc5))
    (M := CappedExt U) isClosed_univ
    (fun i : CappedExt U => (chartAt Euc5 i).source) (fun i => (chartAt Euc5 i).open_source)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, mem_chart_source Euc5 z⟩)
  let chartGrad_r : CappedExt U → ∀ z : CappedExt U, TangentSpace (𝓘(ℝ, Euc 5)) z := fun i z =>
    (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) z).symm <|
      if hz : z ∈ (chartAt Euc5 i).source then
        ρG i z • fderiv ℝ (chartAt Euc5 z ∘ (chartAt Euc5 i).symm) (chartAt Euc5 i z)
          ((InnerProductSpace.toDual ℝ Euc5).symm
            (fderiv ℝ (rExt S ∘ (chartAt Euc5 i).symm) (chartAt Euc5 i z)))
      else 0
  have hGr_toFun_sm : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedExt U),
      ContDiffOn ℝ ∞ (chartVec e fun z => ∑ᶠ i : CappedExt U, chartGrad_r i z) e.target := by
    intro e' he' y hy
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e'.symm y
    have hx' : x ∈ e'.source := e'.map_target hy
    obtain ⟨W, hW_nhd, hW_fin⟩ := ρG.locallyFinite x
    obtain ⟨W₀, hW₀_sub, hW₀_open, hxW₀⟩ := _root_.mem_nhds_iff.mp hW_nhd
    let Ffin : Finset (CappedExt U) := hW_fin.toFinset
    have hterm_cd : ∀ i : CappedExt U, ContDiffAt ℝ ∞ (chartVec e' (chartGrad_r i)) y := by
      intro i
      let e := chartAt Euc5 i
      have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) i
      by_cases hx_tsupp : x ∈ tsupport (ρG i)
      · have hxe : x ∈ e.source := hρG_sub i hx_tsupp
        let V := e'.target ∩ e'.symm ⁻¹' e.source
        have hV_open : IsOpen V := e'.continuousOn_symm.isOpen_inter_preimage e'.open_target e.open_source
        have hyV : y ∈ V := ⟨hy, hxe⟩
        have hopen_img : IsOpen (e '' (e.source ∩ e'.source)) :=
          e.isOpen_image_of_subset_source (e.open_source.inter e'.open_source) inter_subset_left
        have htrans_sm : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e '' (e.source ∩ e'.source)) :=
          ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he').comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun z hz => by rcases hz with ⟨w, hw, rfl⟩; exact e.map_source hw.1)
            (fun z hz => by rcases hz with ⟨w, hw, rfl⟩; change e.symm (e w) ∈ e'.source; rw [e.left_inv hw.1]; exact hw.2))
        have he_e'_sm : ContDiffOn ℝ ∞ (e ∘ e'.symm) V :=
          ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he').mono inter_subset_left) (fun _ hz => hz.2))
        have hgrad_sm : ContDiffOn ℝ ∞ (fun u => (InnerProductSpace.toDual ℝ Euc5).symm
            (fderiv ℝ (rExt S ∘ e.symm) u)) e.target :=
          (InnerProductSpace.toDual ℝ Euc5).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
            ((contDiffOn_comp_chart_symm le_rfl he hr_sm).fderiv_of_isOpen e.open_target (by simp))
        have hg_sm : ContDiffAt ℝ ∞ (fun z => ρG i (e'.symm z) •
            fderiv ℝ (e' ∘ e.symm) (e (e'.symm z))
              ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ e.symm) (e (e'.symm z))))) y := by
          have h1 := (contDiffOn_comp_chart_symm le_rfl he' (ρG i).contMDiff).contDiffAt (e'.open_target.mem_nhds hy)
          have h2 := he_e'_sm.contDiffAt (hV_open.mem_nhds hyV)
          have h3 := ((htrans_sm.fderiv_of_isOpen hopen_img (by simp)).contDiffAt
            (hopen_img.mem_nhds ⟨x, ⟨hxe, hx'⟩, rfl⟩)).comp y h2
          have h4 := (hgrad_sm.contDiffAt (e.open_target.mem_nhds (e.map_source hxe))).comp y h2
          exact h1.smul (h3.clm_apply h4)
        refine hg_sm.congr_of_eventuallyEq ?_
        filter_upwards [hV_open.mem_nhds hyV] with z hz
        have hch := SmoothVectorField.chartVec_change (chartGrad_r i)
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (e'.symm z)) he'
          ((chartAt Euc5 (e'.symm z)).map_source (mem_chart_source Euc5 (e'.symm z)))
          (by change (chartAt Euc5 (e'.symm z)).symm (chartAt Euc5 (e'.symm z) (e'.symm z)) ∈ e'.source; rw [(chartAt Euc5 (e'.symm z)).left_inv (mem_chart_source Euc5 (e'.symm z))]; exact e'.map_target hz.1)
        rw [(chartAt Euc5 (e'.symm z)).left_inv (mem_chart_source Euc5 (e'.symm z)), e'.right_inv hz.1] at hch
        have hself : chartVec (chartAt Euc5 (e'.symm z)) (chartGrad_r i) (chartAt Euc5 (e'.symm z) (e'.symm z)) =
            tangentSpaceCastModel (𝓘(ℝ, Euc5)) (e'.symm z) (chartGrad_r i (e'.symm z)) :=
          chartVec_chartAt_self_cast_5d (chartGrad_r i) (e'.symm z)
        have hzi : e'.symm z ∈ (chartAt Euc5 i).source := hz.2
        rw [hch, hself]
        dsimp only [chartGrad_r]
        rw [ContinuousLinearEquiv.apply_symm_apply, dif_pos hzi, map_smul]
        congr 1
        let e_z := chartAt Euc5 (e'.symm z)
        have hcomp_fd : fderiv ℝ (e' ∘ e_z.symm) (e_z (e'.symm z))
            (fderiv ℝ (e_z ∘ e.symm) (e (e'.symm z))
              ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ e.symm) (e (e'.symm z))))) =
            fderiv ℝ (e' ∘ e.symm) (e (e'.symm z))
              ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ e.symm) (e (e'.symm z)))) := by
          have hd1 : DifferentiableAt ℝ (e_z ∘ e.symm) (e (e'.symm z)) := by
            have hx_eq : e.symm (e (e'.symm z)) = e'.symm z := e.left_inv hz.2
            have h1 := (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (e'.symm z))).contMDiffAt
              (e_z.open_source.mem_nhds (mem_chart_source Euc5 (e'.symm z)))
            change ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_z (e'.symm z) at h1
            rw [← hx_eq] at h1
            have h2 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hz.2))
            exact (h1.comp (e (e'.symm z)) h2).contDiffAt.differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ (e' ∘ e_z.symm) (e_z (e'.symm z)) := by
            have hx_eq2 : e_z.symm (e_z (e'.symm z)) = e'.symm z :=
              e_z.left_inv (mem_chart_source Euc5 (e'.symm z))
            have h1 := (contMDiffOn_of_mem_maximalAtlas he').contMDiffAt
              (e'.open_source.mem_nhds (e'.map_target hz.1))
            rw [← hx_eq2] at h1
            have h2 := (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (e'.symm z))).contMDiffAt
              (e_z.open_target.mem_nhds (e_z.map_source (mem_chart_source Euc5 (e'.symm z))))
            exact (h1.comp _ h2).contDiffAt.differentiableAt (by simp)
          have hd2' : DifferentiableAt ℝ (e' ∘ e_z.symm) ((e_z ∘ e.symm) (e (e'.symm z))) := by
            simpa only [Function.comp_apply, e.left_inv hz.2] using hd2
          have hchain := (hd2'.hasFDerivAt.comp (e (e'.symm z)) hd1.hasFDerivAt).fderiv
          have hev_c : (e' ∘ e_z.symm) ∘ (e_z ∘ e.symm) =ᶠ[𝓝 (e (e'.symm z))] (e' ∘ e.symm) := by
            have hO' : IsOpen (e.target ∩ e.symm ⁻¹' e_z.source) :=
              e.continuousOn_symm.isOpen_inter_preimage e.open_target e_z.open_source
            filter_upwards [hO'.mem_nhds ⟨e.map_source hz.2, by change e.symm (e (e'.symm z)) ∈ e_z.source; rw [e.left_inv hz.2]; exact mem_chart_source Euc5 (e'.symm z)⟩] with u hu
            simp only [Function.comp_apply, e_z.left_inv hu.2]
          rw [hev_c.fderiv_eq] at hchain
          simp only [Function.comp_apply, e.left_inv hz.2] at hchain
          exact (congrArg (fun L : Euc5 →L[ℝ] Euc5 =>
            L ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ e.symm) (e (e'.symm z))))) hchain).symm
        exact hcomp_fd
      · refine contDiffAt_const (c := (0 : Euc5)) |>.congr_of_eventuallyEq ?_
        have hO : IsOpen (e'.target ∩ e'.symm ⁻¹' (tsupport (ρG i))ᶜ) :=
          e'.continuousOn_symm.isOpen_inter_preimage e'.open_target (isClosed_tsupport _).isOpen_compl
        filter_upwards [hO.mem_nhds ⟨hy, hx_tsupp⟩] with z hz
        have h0 : ρG i (e'.symm z) = 0 := image_eq_zero_of_notMem_tsupport hz.2
        have hv0 : chartGrad_r i (e'.symm z) = 0 := by dsimp only [chartGrad_r]; split_ifs <;> simp [h0]
        rw [SmoothVectorField.chartVec_eq_raw, hv0, map_zero]; rfl
    have hsum_cd : ContDiffAt ℝ ∞ (fun z => ∑ i ∈ Ffin, chartVec e' (chartGrad_r i) z) y :=
      ContDiffAt.sum fun i _ => hterm_cd i
    refine hsum_cd.congr_of_eventuallyEq ?_
    have hO : IsOpen (e'.target ∩ e'.symm ⁻¹' W₀) :=
      e'.continuousOn_symm.isOpen_inter_preimage e'.open_target hW₀_open
    filter_upwards [hO.mem_nhds ⟨hy, hxW₀⟩] with z hz
    have hsupp : Function.support (fun i => chartGrad_r i (e'.symm z)) ⊆ (Ffin : Set (CappedExt U)) := by
      intro i hi
      have hρne : ρG i (e'.symm z) ≠ 0 := fun h0 => by
        rw [Function.mem_support] at hi
        apply hi; dsimp only [chartGrad_r]; split_ifs <;> simp [h0]
      exact hW_fin.mem_toFinset.mpr ⟨e'.symm z, hρne, hW₀_sub hz.2⟩
    rw [SmoothVectorField.chartVec_eq_raw, finsum_eq_sum_of_support_subset _ hsupp, map_sum]; rfl
  let G_r : SmoothVectorField 5 (CappedExt U) :=
    { toFun := fun z => ∑ᶠ i : CappedExt U, chartGrad_r i z
      smooth_chartVec := hGr_toFun_sm }
  -- Compute `G_r.lieDeriv (rExt S) z` and `G_r.lieDeriv (FExt S C) z` on `extBot ∪ extTop`!
  have hGr_lie_r : ∀ z : CappedExt U,
      G_r.lieDeriv (rExt S) z = ∑ᶠ i : CappedExt U,
        if z ∈ (chartAt Euc5 i).source then
          ρG i z * ‖(InnerProductSpace.toDual ℝ Euc5).symm
            (fderiv ℝ (rExt S ∘ (chartAt Euc5 i).symm) (chartAt Euc5 i z))‖ ^ 2
        else 0 := by
    intro z
    obtain ⟨W, hW_nhd, hW_fin⟩ := ρG.locallyFinite z
    let Ffin : Finset (CappedExt U) := hW_fin.toFinset
    have hsupp1 : Function.support (fun i => chartGrad_r i z) ⊆ (Ffin : Set (CappedExt U)) := fun i hi => by
      have hρne : ρG i z ≠ 0 := fun h0 => by
        rw [Function.mem_support] at hi
        apply hi; dsimp only [chartGrad_r]; split_ifs <;> simp [h0]
      exact hW_fin.mem_toFinset.mpr ⟨z, hρne, mem_of_mem_nhds hW_nhd⟩
    have hsupp2 : Function.support (fun i => if z ∈ (chartAt Euc5 i).source then
        ρG i z * ‖(InnerProductSpace.toDual ℝ Euc5).symm
          (fderiv ℝ (rExt S ∘ (chartAt Euc5 i).symm) (chartAt Euc5 i z))‖ ^ 2 else 0) ⊆ (Ffin : Set (CappedExt U)) :=
      fun i hi => by
        have hρne : ρG i z ≠ 0 := fun h0 => by
          rw [Function.mem_support] at hi
          apply hi; split_ifs <;> simp [h0]
        exact hW_fin.mem_toFinset.mpr ⟨z, hρne, mem_of_mem_nhds hW_nhd⟩
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 (rExt S) z (∑ᶠ i : CappedExt U, chartGrad_r i z) = _
    rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hzi : z ∈ (chartAt Euc5 i).source
    · dsimp only [chartGrad_r]
      rw [dif_pos hzi, if_pos hzi, map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
      congr 1
      let ei := chartAt Euc5 i
      let ez := chartAt Euc5 z
      have hei := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) i
      have hez := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z
      have hhz : z ∈ ez.source := mem_chart_source Euc5 z
      have hz_eq : ei.symm (ei z) = z := ei.left_inv hzi
      have hd1 : DifferentiableAt ℝ (ez ∘ ei.symm) (ei z) := by
        have h1 := (contMDiffOn_of_mem_maximalAtlas hez).contMDiffAt (ez.open_source.mem_nhds hhz)
        change ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ez z at h1
        rw [← hz_eq] at h1
        have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hei).contMDiffAt (ei.open_target.mem_nhds (ei.map_source hzi))
        exact (h1.comp (ei z) h2).contDiffAt.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (rExt S ∘ ez.symm) ((ez ∘ ei.symm) (ei z)) := by
        simp only [Function.comp_apply, hz_eq]
        exact ((contDiffOn_comp_chart_symm le_rfl hez hr_sm).contDiffAt (ez.open_target.mem_nhds (ez.map_source hhz))).differentiableAt (by simp)
      have hchain := (hd2.hasFDerivAt.comp (ei z) hd1.hasFDerivAt).fderiv
      have hev : (rExt S ∘ ez.symm) ∘ (ez ∘ ei.symm) =ᶠ[𝓝 (ei z)] (rExt S ∘ ei.symm) := by
        have hO : IsOpen (ei.target ∩ ei.symm ⁻¹' ez.source) :=
          ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ez.open_source
        filter_upwards [hO.mem_nhds ⟨ei.map_source hzi, by change ei.symm (ei z) ∈ ez.source; rw [ei.left_inv hzi]; exact hhz⟩] with u hu
        simp only [Function.comp_apply, ez.left_inv hu.2]
      rw [hev.fderiv_eq] at hchain
      simp only [Function.comp_apply, hz_eq] at hchain
      rw [hmf_apply hr_sm z]
      have hstep : fderiv ℝ (rExt S ∘ ez.symm) (ez z)
          (fderiv ℝ (ez ∘ ei.symm) (ei z) ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z)))) =
          fderiv ℝ (rExt S ∘ ei.symm) (ei z) ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z))) :=
        (congrArg (fun L : Euc5 →L[ℝ] ℝ => L _) hchain).symm
      rw [hstep]
      let g := (InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z))
      have hdual : fderiv ℝ (rExt S ∘ ei.symm) (ei z) g = inner ℝ g g := by
        have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Euc5) (y := fderiv ℝ (rExt S ∘ ei.symm) (ei z)) (x := g)
        rw [real_inner_comm]; exact this.symm
      rw [hdual, real_inner_self_eq_norm_sq]
    · simp [chartGrad_r, dif_neg hzi, if_neg hzi]
  have hGr_r_pos : ∀ z : CappedExt U, ¬ IsCriticalPt 5 (rExt S) z → 0 < G_r.lieDeriv (rExt S) z := by
    intro z hreg
    rw [hGr_lie_r z]
    obtain ⟨W, hW_nhd, hW_fin⟩ := ρG.locallyFinite z
    let Ffin : Finset (CappedExt U) := hW_fin.toFinset
    have hsupp : Function.support (fun i => if z ∈ (chartAt Euc5 i).source then
        ρG i z * ‖(InnerProductSpace.toDual ℝ Euc5).symm
          (fderiv ℝ (rExt S ∘ (chartAt Euc5 i).symm) (chartAt Euc5 i z))‖ ^ 2 else 0) ⊆ (Ffin : Set (CappedExt U)) :=
      fun i hi => by
        have hρne : ρG i z ≠ 0 := fun h0 => by
          rw [Function.mem_support] at hi
          apply hi; split_ifs <;> simp [h0]
        exact hW_fin.mem_toFinset.mpr ⟨z, hρne, mem_of_mem_nhds hW_nhd⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hsum1 : ∑ i ∈ Ffin, ρG i z = 1 := by
      have h1 := ρG.sum_eq_one (Set.mem_univ z)
      have hsp : Function.support (fun i => ρG i z) ⊆ (Ffin : Set (CappedExt U)) := fun i hi =>
        hW_fin.mem_toFinset.mpr ⟨z, hi, mem_of_mem_nhds hW_nhd⟩
      rwa [finsum_eq_sum_of_support_subset _ hsp] at h1
    obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ : ∃ i₀ ∈ Ffin, 0 < ρG i₀ z := by
      by_contra hall; push Not at hall
      have hle : ∑ i ∈ Ffin, ρG i z ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hzi₀ : z ∈ (chartAt Euc5 i₀).source := hρG_sub i₀ (subset_tsupport _ hi₀_pos.ne')
    have hfd_ne : fderiv ℝ (rExt S ∘ (chartAt Euc5 i₀).symm) (chartAt Euc5 i₀ z) ≠ 0 := by
      intro h0; apply hreg
      rw [← mfderivReal_eq_zero_iff 5]
      let ei := chartAt Euc5 i₀; let ez := chartAt Euc5 z
      have hei := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) i₀
      have hez := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z
      have hz_eq : ez.symm (ez z) = z := ez.left_inv (mem_chart_source Euc5 z)
      have hd1 : DifferentiableAt ℝ (ei ∘ ez.symm) (ez z) := by
        have h1 := (contMDiffOn_of_mem_maximalAtlas hei).contMDiffAt (ei.open_source.mem_nhds hzi₀)
        rw [← hz_eq] at h1
        have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hez).contMDiffAt
          (ez.open_target.mem_nhds (ez.map_source (mem_chart_source Euc5 z)))
        exact (h1.comp (ez z) h2).contDiffAt.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (rExt S ∘ ei.symm) ((ei ∘ ez.symm) (ez z)) := by
        simp only [Function.comp_apply, hz_eq]
        exact ((contDiffOn_comp_chart_symm le_rfl hei hr_sm).contDiffAt
          (ei.open_target.mem_nhds (ei.map_source hzi₀))).differentiableAt (by simp)
      have hchain := (hd2.hasFDerivAt.comp (ez z) hd1.hasFDerivAt).fderiv
      have hev : (rExt S ∘ ei.symm) ∘ (ei ∘ ez.symm) =ᶠ[𝓝 (ez z)] (rExt S ∘ ez.symm) := by
        have hO : IsOpen (ez.target ∩ ez.symm ⁻¹' ei.source) :=
          ez.continuousOn_symm.isOpen_inter_preimage ez.open_target ei.open_source
        filter_upwards [hO.mem_nhds ⟨ez.map_source (mem_chart_source Euc5 z),
          by change ez.symm (ez z) ∈ ei.source; rw [ez.left_inv (mem_chart_source Euc5 z)]; exact hzi₀⟩] with u hu
        simp only [Function.comp_apply, ei.left_inv hu.2]
      rw [hev.fderiv_eq] at hchain
      simp only [Function.comp_apply, hz_eq] at hchain
      have hchain0 : fderiv ℝ (rExt S ∘ (chartAt Euc5 z).symm) (chartAt Euc5 z z) = 0 := by
        change fderiv ℝ (rExt S ∘ ez.symm) (ez z) = 0
        rw [hchain]
        change (fderiv ℝ (rExt S ∘ (chartAt Euc5 i₀).symm) (chartAt Euc5 i₀ z)).comp _ = 0
        rw [h0, ContinuousLinearMap.zero_comp]
      have hmd : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (rExt S) z := (hr_sm z).mdifferentiableAt (by simp)
      ext v
      change (mfderivReal 5 (rExt S) z v : ℝ) = 0
      simp [mfderivReal, mfderiv, hmd, writtenInExtChartAt, extChartAt, fderivWithin_univ, hchain0]
    have hnorm_pos : 0 < ‖(InnerProductSpace.toDual ℝ Euc5).symm
        (fderiv ℝ (rExt S ∘ (chartAt Euc5 i₀).symm) (chartAt Euc5 i₀ z))‖ ^ 2 := by
      have hne : (InnerProductSpace.toDual ℝ Euc5).symm
          (fderiv ℝ (rExt S ∘ (chartAt Euc5 i₀).symm) (chartAt Euc5 i₀ z)) ≠ 0 :=
        fun h => hfd_ne ((InnerProductSpace.toDual ℝ Euc5).symm.injective (h.trans (map_zero _).symm))
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    refine Finset.sum_pos' (fun i _ => ?_)
      ⟨i₀, hi₀_mem, by rw [if_pos hzi₀]; exact mul_pos hi₀_pos hnorm_pos⟩
    by_cases hzi : z ∈ (chartAt Euc5 i).source
    · rw [if_pos hzi]; exact mul_nonneg (ρG.nonneg i z) (sq_nonneg _)
    · rw [if_neg hzi]
  have hGr_lie_F_collar : ∀ z ∈ extBot S C ∪ extTop S C,
      G_r.lieDeriv (FExt S C) z =
        (3 / 2 : ℝ) * z.val.2 * (1 - z.val.2) * deriv C.β (rExt S z) * G_r.lieDeriv (rExt S) z := by
    intro z hz
    -- On `extBot ∪ extTop`, `G_r.lieDeriv (fun w => w.val.2) z = 0` because every chart gradient has 4th coord 0!
    have hGr_snd : G_r.lieDeriv (fun w : CappedExt U => w.val.2) z = 0 := by
      obtain ⟨W, hW_nhd, hW_fin⟩ := ρG.locallyFinite z
      let Ffin : Finset (CappedExt U) := hW_fin.toFinset
      have hsupp : Function.support (fun i => chartGrad_r i z) ⊆ (Ffin : Set (CappedExt U)) := fun i hi => by
        have hρne : ρG i z ≠ 0 := fun h0 => by
          rw [Function.mem_support] at hi
          apply hi; dsimp only [chartGrad_r]; split_ifs <;> simp [h0]
        exact hW_fin.mem_toFinset.mpr ⟨z, hρne, mem_of_mem_nhds hW_nhd⟩
      unfold SmoothVectorField.lieDeriv
      change mfderivReal 5 (fun w : CappedExt U => w.val.2) z (∑ᶠ i : CappedExt U, chartGrad_r i z) = 0
      rw [finsum_eq_sum_of_support_subset _ hsupp, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hzi : z ∈ (chartAt Euc5 i).source
      · dsimp only [chartGrad_r]
        rw [dif_pos hzi, map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
        let ei := chartAt Euc5 i; let ez := chartAt Euc5 z
        have hei := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) i
        have hez := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z
        have hhz : z ∈ ez.source := mem_chart_source Euc5 z
        have hz_eq : ei.symm (ei z) = z := ei.left_inv hzi
        have hd1 : DifferentiableAt ℝ (ez ∘ ei.symm) (ei z) := by
          have h1 := (contMDiffOn_of_mem_maximalAtlas hez).contMDiffAt (ez.open_source.mem_nhds hhz)
          change ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ez z at h1
          rw [← hz_eq] at h1
          have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hei).contMDiffAt (ei.open_target.mem_nhds (ei.map_source hzi))
          exact (h1.comp (ei z) h2).contDiffAt.differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ ((fun w : CappedExt U => w.val.2) ∘ ez.symm) ((ez ∘ ei.symm) (ei z)) := by
          simp only [Function.comp_apply, hz_eq]
          exact ((contDiffOn_comp_chart_symm le_rfl hez (CappedExt.contMDiff_snd hU)).contDiffAt
            (ez.open_target.mem_nhds (ez.map_source hhz))).differentiableAt (by simp)
        have hchain := (hd2.hasFDerivAt.comp (ei z) hd1.hasFDerivAt).fderiv
        have hev : ((fun w : CappedExt U => w.val.2) ∘ ez.symm) ∘ (ez ∘ ei.symm) =ᶠ[𝓝 (ei z)]
            ((fun w : CappedExt U => w.val.2) ∘ ei.symm) := by
          have hO : IsOpen (ei.target ∩ ei.symm ⁻¹' ez.source) :=
            ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ez.open_source
          filter_upwards [hO.mem_nhds ⟨ei.map_source hzi, by change ei.symm (ei z) ∈ ez.source; rw [ei.left_inv hzi]; exact hhz⟩] with u hu
          simp only [Function.comp_apply, ez.left_inv hu.2]
        rw [hev.fderiv_eq] at hchain
        simp only [Function.comp_apply, hz_eq] at hchain
        rw [hmf_apply (CappedExt.contMDiff_snd hU) z]
        have hstep : fderiv ℝ ((fun w : CappedExt U => w.val.2) ∘ ez.symm) (ez z)
            (fderiv ℝ (ez ∘ ei.symm) (ei z)
              ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z)))) =
            fderiv ℝ ((fun w : CappedExt U => w.val.2) ∘ ei.symm) (ei z)
              ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z))) :=
          (congrArg (fun L : Euc5 →L[ℝ] ℝ => L _) hchain).symm
        rw [hstep]
        have hev_snd : ((fun w : CappedExt U => w.val.2) ∘ ei.symm) =ᶠ[𝓝 (ei z)]
            ⇑((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap) := by
          filter_upwards [ei.open_target.mem_nhds (ei.map_source hzi)] with u hu
          change (ei.symm u).val.2 = _; rw [CappedExt.chartAt_symm_val hU i hu]; rfl
        rw [hev_snd.fderiv_eq,
          ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).fderiv]
        have hcoord4 : ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z))) 4 = 0 := by
          have hinner : inner ℝ ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z)))
              (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) =
              fderiv ℝ (rExt S ∘ ei.symm) (ei z) (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
            InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Euc5)
              (y := fderiv ℝ (rExt S ∘ ei.symm) (ei z)) (x := EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
          have h4_eq : ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z))) 4 =
              inner ℝ ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z)))
                (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
            rw [EuclideanSpace.inner_single_right]; simp
          rw [h4_eq, hinner]
          -- `fderiv (rExt S ∘ ei.symm) (ei z) e_4 = (verticalExtVF hU).lieDeriv (rExt S) z = 0`!
          have hv_zero := (verticalExtVF_lieDeriv_on_collar S C hz).1
          have hlie_i := (verticalExtVF hU).lieDeriv_chart hr_sm hei (ei.map_source hzi)
          rw [ei.left_inv hzi] at hlie_i
          have hcv_i : chartVec ei (verticalExtVF hU).toFun (ei z) = EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
            have hch := SmoothVectorField.chartVec_change (verticalExtVF hU).toFun hez hei
              (ez.map_source hhz) (by change ez.symm (ez z) ∈ ei.source; rw [ez.left_inv hhz]; exact hzi)
            rw [ez.left_inv hhz] at hch
            -- Directly use `verticalExtVF`: `chartVec ei = e_4`!
            have hline : ∀ᶠ τ in 𝓝 (0 : ℝ),
                (ei ∘ ez.symm) (ez z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) =
                  ei z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
              have hO : IsOpen (ez.target ∩ ez.symm ⁻¹' ei.source) :=
                ez.continuousOn_symm.isOpen_inter_preimage ez.open_target ei.open_source
              have hcont : Continuous (fun τ : ℝ => ez z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) :=
                continuous_const.add (continuous_id.smul continuous_const)
              filter_upwards [hcont.continuousAt.eventually (by
                dsimp only; rw [zero_smul, add_zero]; exact hO.mem_nhds ⟨ez.map_source hhz, by change ez.symm (ez z) ∈ ei.source; rwa [ez.left_inv hhz]⟩)]
                with τ hτ
              change ei (ez.symm _) = _
              rw [CappedExt.chartAt_apply hU i, CappedExt.chartAt_apply hU i, CappedExt.chartAt_symm_val hU z hτ.1]
              have h1 : (euc4ProdRealIsoEuc5.symm (ez z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).1 =
                  chartAt Euc4 z.val.1 z.val.1 := by
                have : (euc4ProdRealIsoEuc5.symm (ez z)).1 = chartAt Euc4 z.val.1 z.val.1 := by
                  rw [CappedExt.chartAt_apply hU z z, ContinuousLinearEquiv.symm_apply_apply]
                rw [← this]; ext j; fin_cases j <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single, Pi.single_apply]
              have h2 : (euc4ProdRealIsoEuc5.symm (ez z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).2 = z.val.2 + τ := by
                have : (euc4ProdRealIsoEuc5.symm (ez z)).2 = z.val.2 := by
                  rw [CappedExt.chartAt_apply hU z z, ContinuousLinearEquiv.symm_apply_apply]
                rw [map_add, map_smul, euc4ProdRealIsoEuc5_symm_e4]; simp [this]
              rw [h1, (chartAt Euc4 z.val.1).left_inv (mem_chart_source Euc4 z.val.1), h2]
              ext j; fin_cases j <;> simp [euc4ProdRealIsoEuc5, EuclideanSpace.single]
            have hcd_ie : ContDiffAt ℝ ∞ (ei ∘ ez.symm) (ez z) := by
              have hz_eq2 : ez.symm (ez z) = z := ez.left_inv hhz
              have h1 := (contMDiffOn_of_mem_maximalAtlas hei).contMDiffAt (ei.open_source.mem_nhds hzi)
              rw [← hz_eq2] at h1
              have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hez).contMDiffAt (ez.open_target.mem_nhds (ez.map_source hhz))
              exact (h1.comp (ez z) h2).contDiffAt
            have hline_d : HasDerivAt (fun τ : ℝ => ez z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
                (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).const_add (ez z)
            have hfd_ie : HasFDerivAt (ei ∘ ez.symm) (fderiv ℝ (ei ∘ ez.symm) (ez z))
                (ez z + (0 : ℝ) • EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) := by
              rw [zero_smul, add_zero]; exact (hcd_ie.differentiableAt (by simp)).hasFDerivAt
            have hd_l := hfd_ie.comp_hasDerivAt (0 : ℝ) hline_d
            have hd_r : HasDerivAt (fun τ : ℝ => ei z + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
                (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).const_add (ei z)
            have htr_e4 := (hd_l.congr_of_eventuallyEq (hline.mono fun _ h => h.symm)).unique hd_r
            have hself_v : chartVec ez (verticalExtVF hU).toFun (ez z) = EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
              chartVec_chartAt_self_5d (verticalExtVF hU).toFun z
            rw [hself_v, htr_e4] at hch; exact hch
          rw [← hcv_i, ← hlie_i, hv_zero]
        change ρG i z * ((InnerProductSpace.toDual ℝ Euc5).symm (fderiv ℝ (rExt S ∘ ei.symm) (ei z))) 4 = 0
        rw [hcoord4, mul_zero]
      · dsimp only [chartGrad_r]; simp [hzi]
    -- Now apply scalar `HasFDerivAt` product/chain rules in `chartAt Euc5 z` on the open neighborhood `extBot ∪ extTop`!
    let ez := chartAt Euc5 z
    have hez := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) z
    have hzs : z ∈ ez.source := mem_chart_source Euc5 z
    have hzt : ez z ∈ ez.target := ez.map_source hzs
    have hlie_F := G_r.lieDeriv_chart hF_sm hez hzt
    rw [ez.left_inv hzs] at hlie_F
    have hlie_r := G_r.lieDeriv_chart hr_sm hez hzt
    rw [ez.left_inv hzs] at hlie_r
    have hlie_t := G_r.lieDeriv_chart (CappedExt.contMDiff_snd hU) hez hzt
    rw [ez.left_inv hzs] at hlie_t
    let t_c : Euc5 → ℝ := (fun w : CappedExt U => w.val.2) ∘ ez.symm
    let r_c : Euc5 → ℝ := rExt S ∘ ez.symm
    have htc_val : t_c (ez z) = z.val.2 := by simp [t_c, ez.left_inv hzs]
    have hrc_val : r_c (ez z) = rExt S z := by simp [r_c, ez.left_inv hzs]
    have hdt : HasFDerivAt t_c (fderiv ℝ t_c (ez z)) (ez z) :=
      (((contDiffOn_comp_chart_symm le_rfl hez (CappedExt.contMDiff_snd hU)).contDiffAt
        (ez.open_target.mem_nhds hzt)).differentiableAt (by simp)).hasFDerivAt
    have hdr : HasFDerivAt r_c (fderiv ℝ r_c (ez z)) (ez z) :=
      (((contDiffOn_comp_chart_symm le_rfl hez hr_sm).contDiffAt
        (ez.open_target.mem_nhds hzt)).differentiableAt (by simp)).hasFDerivAt
    have hdβ : HasDerivAt C.β (deriv C.β (r_c (ez z))) (r_c (ez z)) :=
      ((C.hβ_sm.contDiffAt).differentiableAt (by simp)).hasDerivAt
    have hdβr := hdβ.comp_hasFDerivAt (ez z) hdr
    have hdF_form := ((hdt.add (((hdt.const_mul (1 / 4 : ℝ)).mul (hdt.const_sub 1)).mul hdβr)).const_mul (6 : ℝ)).sub_const (1 / 2 : ℝ)
    have hev_Fc : (FExt S C ∘ ez.symm) =ᶠ[𝓝 (ez z)]
        fun y => 6 * (t_c y + (1 / 4 : ℝ) * t_c y * (1 - t_c y) * C.β (r_c y)) - 1 / 2 := by
      have hO : IsOpen (ez.target ∩ ez.symm ⁻¹' (extBot S C ∪ extTop S C)) :=
        ez.continuousOn_symm.isOpen_inter_preimage ez.open_target ((isOpen_extBot S C).union (isOpen_extTop S C))
      filter_upwards [hO.mem_nhds ⟨hzt, by change ez.symm (ez z) ∈ extBot S C ∪ extTop S C; rwa [ez.left_inv hzs]⟩] with y hy
      change FExt S C (ez.symm y) = collarOsc (ez.symm y).val.2 (C.β (rExt S (ez.symm y)))
      rcases hy.2 with hwb | hwt
      · rw [(extBot_eq S C hwb).2, (extBot_eq S C hwb).1]
      · rw [(extTop_eq S C hwt).2, (extTop_eq S C hwt).1]
    rw [hlie_F, hev_Fc.fderiv_eq]
    have hfd_form : fderiv ℝ (fun y => 6 * (t_c y + (1 / 4 : ℝ) * t_c y * (1 - t_c y) * C.β (r_c y)) - 1 / 2) (ez z) = _ :=
      hdF_form.fderiv
    rw [hfd_form]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, neg_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply]
    rw [htc_val, hrc_val, ← hlie_t, hGr_snd, ← hlie_r]
    ring
  -- Step 4: Construct `X_col` on `CappedExt U` (valid on `extBot ∪ extTop`) and glue with `S.X_self` (on `extInt`)!
  obtain ⟨hσ_cd, hσ_abs, hσ_even, hσ_odd⟩ := wallSignBump_props S.slabCut_step
  have hβ'_cd : ContDiff ℝ ∞ (deriv C.β) :=
    contDiffOn_univ.mp (C.hβ_sm.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hGr_r_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (G_r.lieDeriv (rExt S)) := G_r.contMDiff_lieDeriv hr_sm
  let c_col : CappedExt U → ℝ := fun z =>
    wallSignBump S.slabCut (rExt S z) /
      (10 * (1 + (deriv C.β (rExt S z)) ^ 2) * (1 + (G_r.lieDeriv (rExt S) z) ^ 2))
  have hc_col_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ c_col := by
    let den : CappedExt U → ℝ := fun z =>
      10 * (1 + (deriv C.β (rExt S z)) ^ 2) * (1 + (G_r.lieDeriv (rExt S) z) ^ 2)
    have hden_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ den :=
      (contMDiff_const.mul (contMDiff_const.add ((hβ'_cd.contMDiff.comp hr_sm).pow 2))).mul
        (contMDiff_const.add (hGr_r_sm.pow 2))
    have hinv_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => (den z)⁻¹) := fun z =>
      (((contDiffAt_id (𝕜 := ℝ)).inv (by dsimp only [den]; positivity : den z ≠ 0)).contMDiffAt).comp z (hden_sm z)
    have heq : c_col = fun z => wallSignBump S.slabCut (rExt S z) * (den z)⁻¹ := funext fun z => div_eq_mul_inv _ _
    rw [heq]
    exact (hσ_cd.contMDiff.comp hr_sm).mul hinv_sm
  let X_col : SmoothVectorField 5 (CappedExt U) :=
    (verticalExtVF hU).add (G_r.smul c_col hc_col_sm)
  have hXcol_F_pos : ∀ z ∈ extBot S C ∪ extTop S C, 0 < X_col.lieDeriv (FExt S C) z := by
    intro z hz
    dsimp only [X_col]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul,
      (verticalExtVF_lieDeriv_on_collar S C hz).2, hGr_lie_F_collar z hz]
    have hv_ge : (3 : ℝ) ≤ 6 * (1 + (1 / 4 : ℝ) * (1 - 2 * z.val.2) * C.β (rExt S z)) :=
      collarOsc_deriv_t_ge z.val_snd_gt z.val_snd_lt (C.hβ_bound _)
    have hprod_le : |z.val.2 * (1 - z.val.2)| ≤ 3 / 4 := by
      have ht1 := z.val_snd_gt; have ht2 := z.val_snd_lt
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.val.2 - 1 / 2)]
    set b' := deriv C.β (rExt S z)
    set gr := G_r.lieDeriv (rExt S) z
    have hden_pos : 0 < 10 * (1 + b' ^ 2) * (1 + gr ^ 2) := by positivity
    have hnum_le : |b' * gr| ≤ (1 + b' ^ 2) * (1 + gr ^ 2) := by
      have h1 : |b'| ≤ 1 + b' ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (b' - 1), sq_nonneg (b' + 1)]
      have h2 : |gr| ≤ 1 + gr ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (gr - 1), sq_nonneg (gr + 1)]
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hterm_abs : |c_col z * ((3 / 2 : ℝ) * z.val.2 * (1 - z.val.2) * b' * gr)| ≤ 1 := by
      dsimp only [c_col]
      change |wallSignBump S.slabCut (rExt S z) / (10 * (1 + b' ^ 2) * (1 + gr ^ 2)) *
          ((3 / 2 : ℝ) * z.val.2 * (1 - z.val.2) * b' * gr)| ≤ 1
      have hEq : wallSignBump S.slabCut (rExt S z) / (10 * (1 + b' ^ 2) * (1 + gr ^ 2)) *
          ((3 / 2 : ℝ) * z.val.2 * (1 - z.val.2) * b' * gr) =
          ((3 / 2 : ℝ) * (z.val.2 * (1 - z.val.2)) * wallSignBump S.slabCut (rExt S z)) *
          ((b' * gr) / (10 * (1 + b' ^ 2) * (1 + gr ^ 2))) := by ring
      have h32 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
      rw [hEq, abs_mul, abs_mul, abs_mul, h32, abs_div, abs_of_pos hden_pos]
      have hfrac : |b' * gr| / (10 * (1 + b' ^ 2) * (1 + gr ^ 2)) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 10)]; nlinarith
      have hleft : (3 / 2 : ℝ) * |z.val.2 * (1 - z.val.2)| * |wallSignBump S.slabCut (rExt S z)| ≤ 9 / 8 := by
        have h1 : (3 / 2 : ℝ) * |z.val.2 * (1 - z.val.2)| ≤ 9 / 8 := by linarith
        have h2 := hσ_abs (rExt S z)
        nlinarith [abs_nonneg (z.val.2 * (1 - z.val.2)), abs_nonneg (wallSignBump S.slabCut (rExt S z))]
      nlinarith [abs_nonneg (z.val.2 * (1 - z.val.2)), abs_nonneg (wallSignBump S.slabCut (rExt S z)),
        div_nonneg (abs_nonneg (b' * gr)) hden_pos.le]
    have hlow := (abs_le.mp hterm_abs).1
    linarith
  have hXcol_walls : ∀ (k : ℕ) (z : CappedExt U), z ∈ extBot S C ∪ extTop S C →
      (|rExt S z - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) → 0 < X_col.lieDeriv (rExt S) z) ∧
      (|rExt S z - S.slabCut (2 * k + 1)| ≤ S.δ_wall (2 * k + 1) → X_col.lieDeriv (rExt S) z < 0) := by
    intro k z hz
    have hlie : X_col.lieDeriv (rExt S) z = c_col z * G_r.lieDeriv (rExt S) z := by
      dsimp only [X_col]
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul,
        (verticalExtVF_lieDeriv_on_collar S C hz).1, zero_add]
    constructor
    · intro hwal
      have hgr_pos : 0 < G_r.lieDeriv (rExt S) z := hGr_r_pos z (hr_reg_wall_collar (2 * k) z hz hwal)
      have hσ1 : wallSignBump S.slabCut (rExt S z) = 1 :=
        hσ_even k (rExt S z) (hwal.trans (S.δ_wall_bounds (2 * k)).2)
      rw [hlie]; dsimp only [c_col]; rw [hσ1]; positivity
    · intro hwal
      have hgr_pos : 0 < G_r.lieDeriv (rExt S) z := hGr_r_pos z (hr_reg_wall_collar (2 * k + 1) z hz hwal)
      have hσm : wallSignBump S.slabCut (rExt S z) = -1 :=
        hσ_odd k (rExt S z) (hwal.trans (S.δ_wall_bounds (2 * k + 1)).2)
      rw [hlie]; dsimp only [c_col]; rw [hσm, neg_div, neg_mul]
      have hpos : 0 < 1 / (10 * (1 + (deriv C.β (rExt S z)) ^ 2) * (1 + (G_r.lieDeriv (rExt S) z) ^ 2)) *
          G_r.lieDeriv (rExt S) z := by positivity
      linarith
  -- Step 5: 2-set `SmoothPartitionOfUnity` subordinate to `{extBot ∪ extTop, extInt}`!
  let Ucov : Bool → Set (CappedExt U) := fun b => if b then extBot S C ∪ extTop S C else extInt U
  have hUcov_open : ∀ b, IsOpen (Ucov b) := fun b => by
    cases b
    · exact isOpen_extInt U
    · exact (isOpen_extBot S C).union (isOpen_extTop S C)
  have hUcov_all : Set.univ ⊆ ⋃ b : Bool, Ucov b := fun z _ => by
    by_cases h0 : z.val.2 ≤ 0
    · exact Set.mem_iUnion.mpr ⟨true, Or.inl (Or.inl h0)⟩
    · by_cases h1 : z.val.2 < 1
      · exact Set.mem_iUnion.mpr ⟨false, ⟨lt_of_not_ge h0, h1⟩⟩
      · exact Set.mem_iUnion.mpr ⟨true, Or.inr (Or.inl (le_of_not_gt h1))⟩
  obtain ⟨ρ2, hρ2_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc5))
    (M := CappedExt U) isClosed_univ Ucov hUcov_open hUcov_all
  let X_int_fun : ∀ z : CappedExt U, TangentSpace (𝓘(ℝ, Euc 5)) z := fun z =>
    if h : 0 < z.val.2 ∧ z.val.2 < 1 then
      (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) z).symm
        ((ρ2 false z) • tangentSpaceCastModel (𝓘(ℝ, Euc 5)) (CappedExt.iotaIntInv U z h)
          (S.X_self.toFun (CappedExt.iotaIntInv U z h)))
    else 0
  have hXint_sm : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedExt U),
      ContDiffOn ℝ ∞ (chartVec e X_int_fun) e.target := by
    intro e he y hy
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hy
    by_cases hx_tsupp : x ∈ tsupport (ρ2 false)
    · have hx_int : 0 < x.val.2 ∧ x.val.2 < 1 := hρ2_sub false hx_tsupp
      let w₀ : CappedInterior U := CappedExt.iotaIntInv U x hx_int
      let eI := chartAt Euc5 w₀
      let eE := chartAt Euc5 x
      have heE : eE = CappedExt.mkLoChart U (chartAt Euc4 x.val.1) := by
        change (if x.val.2 < 1 then CappedExt.mkLoChart U (chartAt Euc4 x.val.1)
          else CappedExt.mkHiChart hU (chartAt Euc4 x.val.1)) = _
        rw [if_pos hx_int.2]
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' (extInt U ∩ eE.source)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target ((isOpen_extInt U).inter eE.open_source)
      have hyO : y ∈ e.target ∩ e.symm ⁻¹' (extInt U ∩ eE.source) :=
        ⟨hy, hx_int, mem_chart_source Euc5 x⟩
      have hopen_img : IsOpen (eE '' (eE.source ∩ e.source)) :=
        eE.isOpen_image_of_subset_source (eE.open_source.inter e.open_source) inter_subset_left
      have heE_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
      have htrans_sm : ContDiffOn ℝ ∞ (e ∘ eE.symm) (eE '' (eE.source ∩ e.source)) :=
        ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas he).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas heE_atlas).mono fun z hz => by
            rcases hz with ⟨w, hw, rfl⟩; exact eE.map_source hw.1)
          (fun z hz => by rcases hz with ⟨w, hw, rfl⟩; change eE.symm (eE w) ∈ e.source; rw [eE.left_inv hw.1]; exact hw.2))
      have heE_e_sm : ContDiffOn ℝ ∞ (eE ∘ e.symm) (e.target ∩ e.symm ⁻¹' (extInt U ∩ eE.source)) :=
        ContMDiffOn.contDiffOn ((contMDiffOn_of_mem_maximalAtlas heE_atlas).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left) (fun _ hz => hz.2.2))
      have hSX_sm : ContDiffOn ℝ ∞ (chartVec eI S.X_self.toFun) eI.target :=
        S.X_self.smooth_chartVec eI (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) w₀)
      have hρ_sm := (contDiffOn_comp_chart_symm le_rfl he (ρ2 false).contMDiff).contDiffAt (e.open_target.mem_nhds hy)
      have h2 := heE_e_sm.contDiffAt (hO.mem_nhds hyO)
      have h3 := ((htrans_sm.fderiv_of_isOpen hopen_img (by simp)).contDiffAt
        (hopen_img.mem_nhds ⟨x, ⟨mem_chart_source Euc5 x, hx⟩, rfl⟩)).comp y h2
      have heE_x : eE (e.symm y) = eI w₀ := by rw [heE]; rfl
      have h4 := (hSX_sm.contDiffAt (eI.open_target.mem_nhds (by
        change eE (e.symm y) ∈ eI.target; rw [heE_x]; exact eI.map_source (mem_chart_source Euc5 w₀)))).comp y h2
      refine (hρ_sm.smul (h3.clm_apply h4)).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hyO] with z hz
      have hch := SmoothVectorField.chartVec_change X_int_fun heE_atlas he (eE.map_source hz.2.2)
        (by change eE.symm (eE (e.symm z)) ∈ e.source; rw [eE.left_inv hz.2.2]; exact e.map_target hz.1)
      rw [eE.left_inv hz.2.2, e.right_inv hz.1] at hch
      rw [hch]
      have hcv_E : chartVec eE X_int_fun (eE (e.symm z)) =
          ρ2 false (e.symm z) • chartVec eI S.X_self.toFun (eE (e.symm z)) := by
        let w : CappedInterior U := CappedExt.iotaIntInv U (e.symm z) hz.2.1
        have heE_w : eE (e.symm z) = eI w := by
          rw [heE]; rfl
        have hx_src : (e.symm z).val.1 ∈ (chartAt Euc4 x.val.1).source := by
          have h := hz.2.2; rw [heE] at h; exact h.1
        have hw_eI : w ∈ eI.source := by
          change w ∈ (mkCappedInteriorChart U (chartAt Euc4 w₀.1.1.1)).source
          rw [mkCappedInteriorChart_source]; exact hx_src
        have hch_E := SmoothVectorField.chartVec_change X_int_fun
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (e.symm z)) heE_atlas
          ((chartAt Euc5 (e.symm z)).map_source (mem_chart_source Euc5 (e.symm z)))
          (by change (chartAt Euc5 (e.symm z)).symm (chartAt Euc5 (e.symm z) (e.symm z)) ∈ eE.source; rw [(chartAt Euc5 (e.symm z)).left_inv (mem_chart_source Euc5 (e.symm z))]; exact hz.2.2)
        have hch_I := SmoothVectorField.chartVec_change S.X_self.toFun
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) w)
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) w₀)
          ((chartAt Euc5 w).map_source (mem_chart_source Euc5 w))
          (by change (chartAt Euc5 w).symm (chartAt Euc5 w w) ∈ eI.source; rw [(chartAt Euc5 w).left_inv (mem_chart_source Euc5 w)]; exact hw_eI)
        have hself_E : chartVec (chartAt Euc5 (e.symm z)) X_int_fun (chartAt Euc5 (e.symm z) (e.symm z)) =
            ρ2 false (e.symm z) • tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w) := by
          rw [chartVec_chartAt_self_cast_5d X_int_fun (e.symm z)]
          have hint : 0 < (e.symm z).val.2 ∧ (e.symm z).val.2 < 1 := hz.2.1
          dsimp only [X_int_fun]
          rw [dif_pos hint, ContinuousLinearEquiv.apply_symm_apply]
        have hself_I : chartVec (chartAt Euc5 w) S.X_self.toFun (chartAt Euc5 w w) =
            tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w) :=
          chartVec_chartAt_self_cast_5d S.X_self.toFun w
        rw [(chartAt Euc5 (e.symm z)).left_inv (mem_chart_source Euc5 (e.symm z)), hself_E] at hch_E
        rw [(chartAt Euc5 w).left_inv (mem_chart_source Euc5 w), hself_I] at hch_I
        have htr_eq : fderiv ℝ (eE ∘ (chartAt Euc5 (e.symm z)).symm) (chartAt Euc5 (e.symm z) (e.symm z)) =
            fderiv ℝ (eI ∘ (chartAt Euc5 w).symm) (chartAt Euc5 w w) := by
          have hpt : chartAt Euc5 (e.symm z) (e.symm z) = chartAt Euc5 w w := by
            rw [CappedExt.chartAt_apply hU]; rfl
          rw [hpt]
          refine Filter.EventuallyEq.fderiv_eq ?_
          have hO2 : IsOpen ((chartAt Euc5 w).target ∩ (chartAt Euc5 w).symm ⁻¹' eI.source) :=
            (chartAt Euc5 w).continuousOn_symm.isOpen_inter_preimage (chartAt Euc5 w).open_target eI.open_source
          filter_upwards [hO2.mem_nhds ⟨(chartAt Euc5 w).map_source (mem_chart_source Euc5 w), by
            change (chartAt Euc5 w).symm (chartAt Euc5 w w) ∈ eI.source
            rw [(chartAt Euc5 w).left_inv (mem_chart_source Euc5 w)]; exact hw_eI⟩]
            with u hu
          have hu_t : u ∈ (chartAt Euc5 (e.symm z)).target := by
            have hlt : (e.symm z).val.2 < 1 := hz.2.1.2
            change u ∈ (if (e.symm z).val.2 < 1 then CappedExt.mkLoChart U (chartAt Euc4 (e.symm z).val.1)
              else CappedExt.mkHiChart hU (chartAt Euc4 (e.symm z).val.1)).target
            rw [if_pos hlt]
            have hu1 : u ∈ (mkCappedInteriorChart U (chartAt Euc4 w.1.1.1)).target := hu.1
            rw [mkCappedInteriorChart_target] at hu1
            exact ⟨hu1.1, by linarith [hu1.2.1], hu1.2.2⟩
          have hht : (((chartAt Euc5 w).symm u).1.1.2 : ℝ) = (euc4ProdRealIsoEuc5.symm u).2 :=
            mkCappedInteriorChart_symm_height U (chartAt Euc4 w.1.1.1) hu.1
          change eE ((chartAt Euc5 (e.symm z)).symm u) = eI ((chartAt Euc5 w).symm u)
          rw [CappedExt.chartAt_apply hU x, CappedExt.chartAt_symm_val hU (e.symm z) hu_t]
          change euc4ProdRealIsoEuc5 (chartAt Euc4 x.val.1 ((chartAt Euc4 (e.symm z).val.1).symm (euc4ProdRealIsoEuc5.symm u).1), (euc4ProdRealIsoEuc5.symm u).2) =
            euc4ProdRealIsoEuc5 (chartAt Euc4 w₀.1.1.1 (((chartAt Euc5 w).symm u).1.1.1), (((chartAt Euc5 w).symm u).1.1.2 : ℝ))
          rw [hht]
          rfl
        rw [hch_E, heE_w, hch_I, map_smul, htr_eq]
      rw [hcv_E, map_smul]; rfl
    · refine contDiffAt_const (c := (0 : Euc5)) |>.congr_of_eventuallyEq ?_
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport (ρ2 false))ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (isClosed_tsupport _).isOpen_compl
      filter_upwards [hO.mem_nhds ⟨hy, hx_tsupp⟩] with z hz
      have h0 : ρ2 false (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport hz.2
      have hv0 : X_int_fun (e.symm z) = 0 := by dsimp only [X_int_fun]; split_ifs <;> simp [h0]
      rw [SmoothVectorField.chartVec_eq_raw, hv0, map_zero]; rfl
  let X_int : SmoothVectorField 5 (CappedExt U) :=
    { toFun := X_int_fun
      smooth_chartVec := hXint_sm }
  let X_ext : SmoothVectorField 5 (CappedExt U) :=
    (X_col.smul (ρ2 true) (ρ2 true).contMDiff).add X_int
  have hXint_lie : ∀ {g : CappedExt U → ℝ}, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ (z : CappedExt U) (h : 0 < z.val.2 ∧ z.val.2 < 1),
        X_int.lieDeriv g z = ρ2 false z * S.X_self.lieDeriv (g ∘ CappedExt.iotaInt U) (CappedExt.iotaIntInv U z h) := by
    intro g hg z h
    let w := CappedExt.iotaIntInv U z h
    have hiw : CappedExt.iotaInt U w = z := CappedExt.iotaInt_iotaIntInv U z h
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, ℝ)) w
      ((hg z).mdifferentiableAt (by simp)) ((CappedExt.contMDiff_iotaInt hU w).mdifferentiableAt (by simp))
    rw [hiw, CappedExt.mfderiv_iotaInt_eq_id hU w] at hcomp
    have hpt : mfderivReal 5 (g ∘ CappedExt.iotaInt U) w (S.X_self.toFun w) =
        mfderivReal 5 g z ((tangentSpaceCastModel (𝓘(ℝ, Euc 5)) z).symm
          (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w))) :=
      congrArg (fun L => (L (S.X_self.toFun w) : ℝ)) hcomp
    have hfun_val : X_int_fun z =
        ρ2 false z • (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) z).symm
          (tangentSpaceCastModel (𝓘(ℝ, Euc 5)) w (S.X_self.toFun w)) := by
      dsimp only [X_int_fun]
      rw [dif_pos h, map_smul]
    change mfderivReal 5 g z (X_int_fun z) = ρ2 false z * mfderivReal 5 (g ∘ CappedExt.iotaInt U) w (S.X_self.toFun w)
    rw [hfun_val, ContinuousLinearMap.map_smul, smul_eq_mul, hpt]
  have hXint_lie_zero : ∀ (g : CappedExt U → ℝ) (z : CappedExt U), z ∉ extInt U → X_int.lieDeriv g z = 0 := by
    intro g z hnot
    have hnot' : ¬ (0 < z.val.2 ∧ z.val.2 < 1) := hnot
    have h0 : X_int_fun z = 0 := dif_neg hnot'
    change mfderivReal 5 g z (X_int_fun z) = 0
    rw [h0, ContinuousLinearMap.map_zero]
  have hsum_ρ2 : ∀ z : CappedExt U, ρ2 true z + ρ2 false z = 1 := fun z => by
    have h1 := ρ2.sum_eq_one (Set.mem_univ z)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1
    exact h1
  have hconv_pos : ∀ {a b A B : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < A → 0 < B → 0 < a * A + b * B := by
    intro a b A B ha hb hab hA hB
    rcases eq_or_lt_of_le ha with rfl | hp
    · rw [zero_mul, zero_add]; nlinarith
    · nlinarith [mul_pos hp hA, mul_nonneg hb hB.le]
  have hconv_neg : ∀ {a b A B : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → A < 0 → B < 0 → a * A + b * B < 0 := by
    intro a b A B ha hb hab hA hB
    rcases eq_or_lt_of_le ha with rfl | hp
    · rw [zero_mul, zero_add]; nlinarith
    · nlinarith [mul_neg_of_pos_of_neg hp hA, mul_nonpos_of_nonneg_of_nonpos hb hB.le]
  refine ⟨X_ext, ?_, ?_, ?_, hcrit_to_int, hcrit_int⟩
  · -- `HasAlternatingWallSignsOn (rExt S) S.slabCut S.δ_wall true X_ext`
    constructor
    · intro k z hwal
      dsimp only [X_ext]
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
      have h1 := hsum_ρ2 z
      have hnn1 := ρ2.nonneg true z; have hnn2 := ρ2.nonneg false z
      by_cases hcol : z ∈ extBot S C ∪ extTop S C
      · have hA : 0 < X_col.lieDeriv (rExt S) z := (hXcol_walls k z hcol).1 hwal
        by_cases hint : z ∈ extInt U
        · rw [hXint_lie hr_sm z hint]
          have hfun : rExt S ∘ CappedExt.iotaInt U = S.r_sm ∘ Subtype.val := funext (rExt_iotaInt S)
          rw [hfun]
          have hB : 0 < S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (CappedExt.iotaIntInv U z hint) := by
            have hwal' : |S.r_sm (CappedExt.iotaIntInv U z hint).1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) := by
              rw [← rExt_iotaInt S, CappedExt.iotaInt_iotaIntInv U z hint]; exact hwal
            simpa using S.X_self_walls.1 k _ hwal'
          exact hconv_pos hnn1 hnn2 h1 hA hB
        · rw [hXint_lie_zero _ z hint, add_zero]
          have hρf0 : ρ2 false z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hint (hρ2_sub false h))
          have hρt1 : ρ2 true z = 1 := by linarith
          rw [hρt1, one_mul]; exact hA
      · have hρt0 : ρ2 true z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hcol (hρ2_sub true h))
        have hρf1 : ρ2 false z = 1 := by linarith
        have hint : z ∈ extInt U := by
          rcases Set.mem_iUnion.mp (hUcov_all (Set.mem_univ z)) with ⟨b, hb⟩
          cases b
          · exact hb
          · exact absurd hb hcol
        rw [hρt0, zero_mul, zero_add, hXint_lie hr_sm z hint, hρf1, one_mul]
        have hfun : rExt S ∘ CappedExt.iotaInt U = S.r_sm ∘ Subtype.val := funext (rExt_iotaInt S)
        rw [hfun]
        have hwal' : |S.r_sm (CappedExt.iotaIntInv U z hint).1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) := by
          rw [← rExt_iotaInt S, CappedExt.iotaInt_iotaIntInv U z hint]; exact hwal
        simpa using S.X_self_walls.1 k _ hwal'
    · intro k z hwal
      dsimp only [X_ext]
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
      have h1 := hsum_ρ2 z
      have hnn1 := ρ2.nonneg true z; have hnn2 := ρ2.nonneg false z
      by_cases hcol : z ∈ extBot S C ∪ extTop S C
      · have hA : X_col.lieDeriv (rExt S) z < 0 := (hXcol_walls k z hcol).2 hwal
        by_cases hint : z ∈ extInt U
        · rw [hXint_lie hr_sm z hint]
          have hfun : rExt S ∘ CappedExt.iotaInt U = S.r_sm ∘ Subtype.val := funext (rExt_iotaInt S)
          rw [hfun]
          have hB : S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (CappedExt.iotaIntInv U z hint) < 0 := by
            have hwal' : |S.r_sm (CappedExt.iotaIntInv U z hint).1 - S.slabCut (2 * k + 1)| ≤ S.δ_wall (2 * k + 1) := by
              rw [← rExt_iotaInt S, CappedExt.iotaInt_iotaIntInv U z hint]; exact hwal
            simpa using S.X_self_walls.2 k _ hwal'
          exact hconv_neg hnn1 hnn2 h1 hA hB
        · rw [hXint_lie_zero _ z hint, add_zero]
          have hρf0 : ρ2 false z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hint (hρ2_sub false h))
          have hρt1 : ρ2 true z = 1 := by linarith
          rw [hρt1, one_mul]; exact hA
      · have hρt0 : ρ2 true z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hcol (hρ2_sub true h))
        have hρf1 : ρ2 false z = 1 := by linarith
        have hint : z ∈ extInt U := by
          rcases Set.mem_iUnion.mp (hUcov_all (Set.mem_univ z)) with ⟨b, hb⟩
          cases b
          · exact hb
          · exact absurd hb hcol
        rw [hρt0, zero_mul, zero_add, hXint_lie hr_sm z hint, hρf1, one_mul]
        have hfun : rExt S ∘ CappedExt.iotaInt U = S.r_sm ∘ Subtype.val := funext (rExt_iotaInt S)
        rw [hfun]
        have hwal' : |S.r_sm (CappedExt.iotaIntInv U z hint).1 - S.slabCut (2 * k + 1)| ≤ S.δ_wall (2 * k + 1) := by
          rw [← rExt_iotaInt S, CappedExt.iotaInt_iotaIntInv U z hint]; exact hwal
        simpa using S.X_self_walls.2 k _ hwal'
  · -- `∀ z, 0 ≤ X_ext.lieDeriv (FExt S C) z`
    intro z
    dsimp only [X_ext]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
    have hA : 0 ≤ ρ2 true z * X_col.lieDeriv (FExt S C) z := by
      by_cases hcol : z ∈ extBot S C ∪ extTop S C
      · exact mul_nonneg (ρ2.nonneg true z) (hXcol_F_pos z hcol).le
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hcol (hρ2_sub true h)), zero_mul]
    have hB : 0 ≤ X_int.lieDeriv (FExt S C) z := by
      by_cases hint : z ∈ extInt U
      · rw [hXint_lie hF_sm z hint]
        have hfun : FExt S C ∘ CappedExt.iotaInt U = S.F_self ∘ Subtype.val := funext (FExt_iotaInt S C)
        rw [hfun]; exact mul_nonneg (ρ2.nonneg false z) (S.X_self_nn _)
      · rw [hXint_lie_zero _ z hint]
    linarith
  · -- `∀ z, 0 < X_ext.lieDeriv (FExt S C) z ↔ ¬ IsCriticalPt 5 (FExt S C) z`
    intro z
    constructor
    · exact not_isCriticalPt_of_lieDeriv_pos
    · intro hreg
      dsimp only [X_ext]
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
      have h1 := hsum_ρ2 z
      have hnn1 := ρ2.nonneg true z; have hnn2 := ρ2.nonneg false z
      by_cases hcol : z ∈ extBot S C ∪ extTop S C
      · have hA : 0 < X_col.lieDeriv (FExt S C) z := hXcol_F_pos z hcol
        by_cases hint : z ∈ extInt U
        · rw [hXint_lie hF_sm z hint]
          have hfun : FExt S C ∘ CappedExt.iotaInt U = S.F_self ∘ Subtype.val := funext (FExt_iotaInt S C)
          rw [hfun]
          have hreg_w : ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) (CappedExt.iotaIntInv U z hint) := fun hc => by
            have h1 := (hcrit_int _).mpr hc
            rw [CappedExt.iotaInt_iotaIntInv U z hint] at h1
            exact hreg h1
          have hB : 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (CappedExt.iotaIntInv U z hint) :=
            (S.X_self_pos _).mpr hreg_w
          exact hconv_pos hnn1 hnn2 h1 hA hB
        · rw [hXint_lie_zero _ z hint, add_zero]
          have hρf0 : ρ2 false z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hint (hρ2_sub false h))
          have hρt1 : ρ2 true z = 1 := by linarith
          rw [hρt1, one_mul]; exact hA
      · have hρt0 : ρ2 true z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hcol (hρ2_sub true h))
        have hρf1 : ρ2 false z = 1 := by linarith
        have hint : z ∈ extInt U := by
          rcases Set.mem_iUnion.mp (hUcov_all (Set.mem_univ z)) with ⟨b, hb⟩
          cases b
          · exact hb
          · exact absurd hb hcol
        rw [hρt0, zero_mul, zero_add, hXint_lie hF_sm z hint, hρf1, one_mul]
        have hfun : FExt S C ∘ CappedExt.iotaInt U = S.F_self ∘ Subtype.val := funext (FExt_iotaInt S C)
        rw [hfun]
        have hreg_w : ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) (CappedExt.iotaIntInv U z hint) := fun hc => by
          have h1 := (hcrit_int _).mpr hc
          rw [CappedExt.iotaInt_iotaIntInv U z hint] at h1
          exact hreg h1
        exact (S.X_self_pos _).mpr hreg_w

end ExtendedVectorField5D

end Poincare4DModern.Outer
