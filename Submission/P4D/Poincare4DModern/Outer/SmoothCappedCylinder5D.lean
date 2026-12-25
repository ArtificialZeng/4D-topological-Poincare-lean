import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Submission.P4D.Poincare4DModern.Outer.CappedCylinderBridge
import Submission.P4D.Poincare4DModern.Outer.ProperControlMap
import Submission.P4D.Poincare4DModern.Outer.ProperHCobordism5D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldMorse
import Submission.P4D.Poincare4DModern.DiffTop.TubularAndMorse
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 5-Manifold Structure, Morse Cobordism Functions, Regular Levels, and Handle Charts on `CappedCylinder U`

This module formalizes **Part C1 of GAP C**, equipping the literal Freedman capped cylinder
`CappedCylinder U = {z : P × unitInterval // z.2 < 1 ∨ z.1 ∈ U}` over a smooth, metrizable,
second-countable, locally compact 4-manifold `P` (with open `U ⊆ P`, `D : CappedProperEndData U`,
and `eU : U ≃ₜ Euc4`) with its full smooth 5-dimensional Morse-theoretic foundation:

1. **Part 1 — Smooth 5-Manifold-with-Boundary & Interior Smooth 5-Manifold Structure**:
   - `CappedInterior U`, canonical homeomorphism `cappedInteriorHomeoProd : CappedInterior U ≃ₜ P × Ioo 0 1`,
     canonical smooth 5-manifold structure `ChartedSpace (Euc 5) (CappedInterior U)` &
     `IsManifold (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U)`, plus `MetricSpace`, `SecondCountableTopology`,
     `LocallyCompactSpace`, and `SigmaCompactSpace`.
   - Canonical smooth 5-manifold-with-boundary structure `cappedChartedSpace hU` on
     `CappedCylinder U`, `isManifold_cappedCylinder`, exact boundary
     `boundary_cappedCylinder : ∂(CappedCylinder U) = range (cappedBottom U) ∪ range (cappedTop U)`,
     exact interior `interior_cappedCylinder`, and smooth compatibility with `CappedInterior U`.
2. **Part 2 — Smooth Proper Control Map & Controlled Smooth Morse Cobordism Functions**:
   - `exists_smooth_proper_control_cappedCylinder` and `exists_smooth_proper_control_cappedInterior`:
     smooth proper control map approximating any `ProperControlMapWitness` within `< η`.
   - `exists_morse_distinct_critical_values_rel`: relative distinct-critical-value perturbation on
     smooth manifolds preserving any closed critical-point-free set `C`.
   - `exists_morse_cobordism_approx_on_cappedCylinder` & `exists_smooth_morse_cobordism_on_cappedCylinder`:
     controlled smooth Morse cobordism functions on `CappedCylinder U` agreeing with the linear
     collar height near `∂(CappedCylinder U)`, smooth up to the boundary, Morse on
     `CappedInterior U` with pairwise distinct critical values.
   - `criticalPoints_in_control_slab_finite`: finiteness of critical points in every control slab
     `{(Wctrl.r w.1).1 ≤ R}`.
3. **Part 3 — Smooth Regular Level Sets `M_c = f⁻¹(c)` Are Smooth 4-Manifolds**:
   - `regular_level_is_smooth_4manifold`: Implicit Function Theorem slice-chart atlas proving every
     regular level set `{x : X // g x = c}` of a `C^∞` function on a smooth 5-manifold `X` is a
     smooth, metrizable, second-countable 4-manifold (`ChartedSpace Euc4`, `IsManifold (𝓘(ℝ, Euc4)) ∞`).
   - `cappedCylinder_regular_level_smooth_4manifold`: direct instantiation to `CappedInterior U`.
4. **Part 4 — Morse Index, Local Handle-Attachment Charts & Compact Regular Cobordism Product**:
   - `morse_critical_point_chart_and_index`: existence and Sylvester-inertia uniqueness of the Morse
     index `k ≤ 5`, `C¹` Morse coordinate chart with `f = f p + morseQuad k 5`, and explicit
     `k`-handle attachment via `MorseSurgery.morse_crossing_homeo_handle` and
     `MorseSurgery.morse_crossing_diffeo_modified`.
   - `regular_compact_cobordism_product_manifold` & `regular_compact_cobordism_product`: global
     chart-pasted normalized gradient-like flow proving `f⁻¹([a, b]) ≃ₜ f⁻¹({a}) × [a, b]` on any
     compact regular cobordism slab.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators NNReal

/-! ## Part 1: Smooth 5-Manifold-with-Boundary & Interior Smooth 5-Manifold Structure -/

section SmoothCappedCylinderStructure

/-- Canonical continuous linear equivalence `(Euc4 × ℝ) ≃L[ℝ] Euc 5`. -/
def euc4ProdRealIsoEuc5 : (Euc4 × ℝ) ≃L[ℝ] Euc 5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.1 3, p.2]
      invFun := fun z => (WithLp.toLp 2 ![z 0, z 1, z 2, z 3], z 4)
      map_add' := fun p q => by
        ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by
        ext i; fin_cases i <;> rfl
      left_inv := fun p => by
        ext i
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun z => by
        ext i; fin_cases i <;> rfl }

@[simp]
lemma euc4ProdRealIsoEuc5_apply_zero (p : Euc4 × ℝ) : euc4ProdRealIsoEuc5 p 0 = p.1 0 := rfl
@[simp]
lemma euc4ProdRealIsoEuc5_apply_one (p : Euc4 × ℝ) : euc4ProdRealIsoEuc5 p 1 = p.1 1 := rfl
@[simp]
lemma euc4ProdRealIsoEuc5_apply_two (p : Euc4 × ℝ) : euc4ProdRealIsoEuc5 p 2 = p.1 2 := rfl
@[simp]
lemma euc4ProdRealIsoEuc5_apply_three (p : Euc4 × ℝ) : euc4ProdRealIsoEuc5 p 3 = p.1 3 := rfl
@[simp]
lemma euc4ProdRealIsoEuc5_apply_four (p : Euc4 × ℝ) : euc4ProdRealIsoEuc5 p 4 = p.2 := rfl

@[simp]
lemma euc4ProdRealIsoEuc5_symm_snd (z : Euc 5) : (euc4ProdRealIsoEuc5.symm z).2 = z 4 := rfl

/-- Standard open chart embedding `Set.Ioo (0 : ℝ) 1` into `ℝ`. -/
def iooChart : OpenPartialHomeomorph (Set.Ioo (0 : ℝ) 1) ℝ where
  toFun t := t.1
  invFun s := if h : s ∈ Set.Ioo (0 : ℝ) 1 then ⟨s, h⟩ else ⟨(1 / 2 : ℝ), by norm_num⟩
  source := Set.univ
  target := Set.Ioo (0 : ℝ) 1
  map_source' t _ := t.2
  map_target' _ _ := trivial
  left_inv' t _ := by simp [t.2]
  right_inv' s hs := by simp [hs]
  open_source := isOpen_univ
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtype_val.congr fun s => ?_
    change s.1 = (if h : s.1 ∈ Set.Ioo (0 : ℝ) 1 then (⟨s.1, h⟩ : Set.Ioo (0 : ℝ) 1)
      else (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)).1
    rw [dite_eq_left s.2]

private lemma iooChart_symm_val {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (iooChart.symm s).1 = s := by
  change (if h : s ∈ Set.Ioo (0 : ℝ) 1 then (⟨s, h⟩ : Set.Ioo (0 : ℝ) 1)
    else (⟨1 / 2, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)).1 = s
  rw [dite_eq_left hs]

section CappedInteriorManifold

variable {P : Type*} [TopologicalSpace P]

/-- The open interior `{w ∈ CappedCylinder U | 0 < w.1.2 < 1}` of the Freedman capped cylinder. -/
def CappedInterior (U : Set P) : Set (CappedCylinder U) :=
  {w | 0 < (w.1.2 : ℝ) ∧ (w.1.2 : ℝ) < 1}

lemma isOpen_cappedInterior (U : Set P) : IsOpen (CappedInterior U) := by
  have hcont : Continuous (fun w : CappedCylinder U => (w.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

lemma cappedInterior_eq_compl_ends (U : Set P) :
    CappedInterior U = (Set.range (cappedBottom U) ∪ Set.range (cappedTop U))ᶜ := by
  rw [range_cappedBottom, range_cappedTop]
  ext w
  simp only [CappedInterior, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩ (hb | ht)
    · have : (w.1.2 : ℝ) = 0 := congrArg Subtype.val hb
      linarith
    · have : (w.1.2 : ℝ) = 1 := congrArg Subtype.val ht
      linarith
  · intro h
    push Not at h
    rcases h with ⟨h0, h1⟩
    have h0' : (w.1.2 : ℝ) ≠ 0 := fun heq => h0 (Subtype.ext heq)
    have h1' : (w.1.2 : ℝ) ≠ 1 := fun heq => h1 (Subtype.ext heq)
    exact ⟨lt_of_le_of_ne w.1.2.2.1 (Ne.symm h0'), lt_of_le_of_ne w.1.2.2.2 h1'⟩

/-- Canonical homeomorphism `CappedInterior U ≃ₜ P × Set.Ioo (0 : ℝ) 1`. -/
def cappedInteriorHomeoProd (U : Set P) : CappedInterior U ≃ₜ P × Set.Ioo (0 : ℝ) 1 where
  toFun w := (w.1.1.1, ⟨(w.1.1.2 : ℝ), w.2⟩)
  invFun p :=
    ⟨⟨(p.1, ⟨p.2.1, ⟨p.2.2.1.le, p.2.2.2.le⟩⟩), Or.inl (Subtype.mk_lt_mk.mpr p.2.2.2)⟩, p.2.2⟩
  left_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl)))
  right_inv _ := Prod.ext rfl (Subtype.ext rfl)
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      ((continuous_subtype_val.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)
  continuous_invFun :=
    ((continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _).subtype_mk _

/-- Product chart on `CappedInterior U` induced by a 4D chart `eP` of `P`. -/
def mkCappedInteriorChart (U : Set P) (eP : OpenPartialHomeomorph P Euc4) :
    OpenPartialHomeomorph (CappedInterior U) (Euc 5) :=
  ((cappedInteriorHomeoProd U).transOpenPartialHomeomorph (eP.prod iooChart)).transHomeomorph
    euc4ProdRealIsoEuc5.toHomeomorph

lemma mkCappedInteriorChart_apply (U : Set P) (eP : OpenPartialHomeomorph P Euc4)
    (w : CappedInterior U) :
    mkCappedInteriorChart U eP w = euc4ProdRealIsoEuc5 (eP w.1.1.1, (w.1.1.2 : ℝ)) := rfl

lemma mkCappedInteriorChart_source (U : Set P) (eP : OpenPartialHomeomorph P Euc4) :
    (mkCappedInteriorChart U eP).source = {w : CappedInterior U | w.1.1.1 ∈ eP.source} := by
  ext w
  simp [mkCappedInteriorChart, cappedInteriorHomeoProd, iooChart]

lemma mkCappedInteriorChart_target (U : Set P) (eP : OpenPartialHomeomorph P Euc4) :
    (mkCappedInteriorChart U eP).target =
      euc4ProdRealIsoEuc5.symm ⁻¹' (eP.target ×ˢ Set.Ioo (0 : ℝ) 1) := by
  ext z
  simp [mkCappedInteriorChart, iooChart]

lemma mkCappedInteriorChart_symm_height (U : Set P) (eP : OpenPartialHomeomorph P Euc4)
    {z : Euc 5} (hz : z ∈ (mkCappedInteriorChart U eP).target) :
    (((mkCappedInteriorChart U eP).symm z).1.1.2 : ℝ) = z 4 := by
  rw [mkCappedInteriorChart_target] at hz
  exact iooChart_symm_val hz.2

/-- Canonical `ChartedSpace (Euc 5)` atlas on `CappedInterior U` induced from `ChartedSpace Euc4 P`. -/
instance instChartedSpaceCappedInterior [ChartedSpace Euc4 P] (U : Set P) :
    ChartedSpace (Euc 5) (CappedInterior U) where
  atlas := (mkCappedInteriorChart U) '' (atlas Euc4 P)
  chartAt w := mkCappedInteriorChart U (chartAt Euc4 w.1.1.1)
  mem_chart_source w := by
    rw [mkCappedInteriorChart_source]
    exact mem_chart_source Euc4 w.1.1.1
  chart_mem_atlas w := ⟨chartAt Euc4 w.1.1.1, chart_mem_atlas Euc4 w.1.1.1, rfl⟩

@[simp]
lemma chartAt_cappedInterior [ChartedSpace Euc4 P] (U : Set P) (w : CappedInterior U) :
    chartAt (Euc 5) w = mkCappedInteriorChart U (chartAt Euc4 w.1.1.1) := rfl

/-- Canonical `C^∞` 5-manifold structure on `CappedInterior U` modeled on `𝓘(ℝ, Euc 5)`. -/
instance instIsManifoldCappedInterior [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) : IsManifold (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) := by
  refine { compatible := ?_ }
  rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  have hcomp : e₁.symm ≫ₕ e₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc4)) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc4))) he₁ he₂
  have hmem_cd : ∀ {f₁ f₂ : OpenPartialHomeomorph P Euc4},
      f₁.symm ≫ₕ f₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc4)) →
      ContDiffOn ℝ ∞ (mkCappedInteriorChart U f₂ ∘ (mkCappedInteriorChart U f₁).symm)
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source := by
    intro f₁ f₂ hf12
    have hcd12 : ContDiffOn ℝ ∞ (f₂ ∘ f₁.symm) (f₁.symm ≫ₕ f₂).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hf12.1
    let g : Euc 5 → Euc 5 := fun z =>
      euc4ProdRealIsoEuc5 ((f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1,
        (euc4ProdRealIsoEuc5.symm z).2)
    have hg_cd : ContDiffOn ℝ ∞ g
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source := by
      have hfst : ContDiffOn ℝ ∞ (fun z : Euc 5 => (f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1)
          ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source := by
        refine hcd12.comp
          (contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn ?_
        intro z hz
        rcases hz with ⟨hz_tgt, hz_src⟩
        change z ∈ (mkCappedInteriorChart U f₁).target at hz_tgt
        change (mkCappedInteriorChart U f₁).symm z ∈ (mkCappedInteriorChart U f₂).source at hz_src
        rw [mkCappedInteriorChart_target] at hz_tgt
        rw [mkCappedInteriorChart_source] at hz_src
        have hfst_eq : ((mkCappedInteriorChart U f₁).symm z).1.1.1 =
            f₁.symm (euc4ProdRealIsoEuc5.symm z).1 := rfl
        refine ⟨hz_tgt.1, ?_⟩
        simpa [hfst_eq] using hz_src
      have hsnd : ContDiffOn ℝ ∞ (fun z : Euc 5 => (euc4ProdRealIsoEuc5.symm z).2)
          ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source :=
        (contDiff_snd.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn
      exact euc4ProdRealIsoEuc5.contDiff.comp_contDiffOn (hfst.prodMk hsnd)
    refine hg_cd.congr fun z hz => ?_
    rcases hz with ⟨hz_tgt, _⟩
    change z ∈ (mkCappedInteriorChart U f₁).target at hz_tgt
    rw [mkCappedInteriorChart_target] at hz_tgt
    have hz4 : z 4 ∈ Set.Ioo (0 : ℝ) 1 := hz_tgt.2
    have hht : (((mkCappedInteriorChart U f₁).symm z).1.1.2 : ℝ) = z 4 :=
      mkCappedInteriorChart_symm_height U f₁ (by rwa [mkCappedInteriorChart_target])
    change euc4ProdRealIsoEuc5 (f₂ (((mkCappedInteriorChart U f₁).symm z).1.1.1),
        (((mkCappedInteriorChart U f₁).symm z).1.1.2 : ℝ)) = g z
    rw [hht]
    rfl
  refine ⟨?_, ?_⟩
  · simpa [contDiffPregroupoid, Function.comp_def] using hmem_cd hcomp
  · simpa [contDiffPregroupoid, Function.comp_def] using hmem_cd hcomp.symm

instance instLocallyCompactSpaceCappedInterior [LocallyCompactSpace P] (U : Set P) :
    LocallyCompactSpace (CappedInterior U) := by
  have : LocallyCompactSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
  exact (cappedInteriorHomeoProd U).isClosedEmbedding.locallyCompactSpace

instance instSigmaCompactSpaceCappedInterior [LocallyCompactSpace P] [SecondCountableTopology P]
    (U : Set P) : SigmaCompactSpace (CappedInterior U) := by
  have : LocallyCompactSpace (CappedInterior U) := instLocallyCompactSpaceCappedInterior U
  infer_instance

/-- The canonical collar height coordinate `w ↦ (w.1.2 : ℝ)` on `CappedCylinder U`. -/
def cappedHeight (U : Set P) (w : CappedCylinder U) : ℝ := (w.1.2 : ℝ)

lemma continuous_cappedHeight (U : Set P) : Continuous (cappedHeight U) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

/-- On `CappedInterior U`, `cappedHeight U ∘ Subtype.val` is `C^∞`. -/
theorem contMDiff_cappedHeight_interior [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) :
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (cappedHeight U ∘ Subtype.val : CappedInterior U → ℝ) := by
  rw [contMDiff_iff]
  refine ⟨(continuous_cappedHeight U).comp continuous_subtype_val, fun w _ => ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    Set.preimage_univ, Set.inter_univ, Function.id_comp]
  have hcd : ContDiffOn ℝ ∞ (fun z : Euc 5 => z 4) (extChartAt (𝓘(ℝ, Euc 5)) w).target :=
    (EuclideanSpace.proj (4 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff.contDiffOn
  refine hcd.congr fun z hz => ?_
  have hz' : z ∈ (mkCappedInteriorChart U (chartAt Euc4 w.1.1.1)).target := by
    simpa [extChartAt] using hz
  exact mkCappedInteriorChart_symm_height U (chartAt Euc4 w.1.1.1) hz'

/-- The collar height projection has ZERO critical points everywhere in `CappedInterior U`. -/
theorem not_isCriticalPt_cappedHeight_interior [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) (w : CappedInterior U) :
    ¬ IsCriticalPt 5 (cappedHeight U ∘ Subtype.val : CappedInterior U → ℝ) w := by
  let e := chartAt (Euc 5) w
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
    IsManifold.chart_mem_maximalAtlas w
  have hw_src : w ∈ e.source := mem_chart_source (Euc 5) w
  have hw_tgt : e w ∈ e.target := e.map_source hw_src
  rw [isCriticalPt_iff_chart he hw_src ((contMDiff_cappedHeight_interior U w).of_le (by norm_num))]
  have hev : (cappedHeight U ∘ Subtype.val) ∘ e.symm =ᶠ[𝓝 (e w)]
      (EuclideanSpace.proj (4 : Fin 5) : Euc 5 →L[ℝ] ℝ) := by
    filter_upwards [e.open_target.mem_nhds hw_tgt] with z hz
    exact mkCappedInteriorChart_symm_height U (chartAt Euc4 w.1.1.1) hz
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]
  intro h0
  have h1 := congrArg (fun L : Euc 5 →L[ℝ] ℝ => L (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) h0
  simp at h1

end CappedInteriorManifold

section CappedCylinderBoundaryManifold

variable {P : Type*} [TopologicalSpace P]

/-- `CappedCylinder U` viewed as an open set of `P × unitInterval`. -/
def cappedOpen {U : Set P} (hU : IsOpen U) : TopologicalSpace.Opens (P × unitInterval) :=
  ⟨CappedCylinder U, isOpen_cappedCylinder hU⟩

/-- Canonical `ChartedSpace` structure on `CappedCylinder U` as a 5-manifold with boundary
modeled on `ModelProd Euc4 (EuclideanHalfSpace 1)`. -/
@[instance_reducible]
def cappedChartedSpace [ChartedSpace Euc4 P] {U : Set P} (hU : IsOpen U) :
    ChartedSpace (ModelProd Euc4 (EuclideanHalfSpace 1)) (CappedCylinder U) :=
  TopologicalSpace.Opens.instChartedSpace (s := cappedOpen hU)

/-- `CappedCylinder U` is a `C^∞` 5-manifold with boundary modeled on `(𝓘(ℝ, Euc4)).prod (𝓡∂ 1)`. -/
theorem isManifold_cappedCylinder [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) := by
  intro _
  change IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (cappedOpen hU)
  infer_instance

/-- The manifold boundary of `CappedCylinder U` is precisely the disjoint union
`Set.range (cappedBottom U) ∪ Set.range (cappedTop U)` (no side boundary at `(P \ U) × {1}`). -/
theorem boundary_cappedCylinder [ChartedSpace Euc4 P]
    {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)).boundary (CappedCylinder U) =
      Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
  intro _
  change ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)).boundary (cappedOpen hU) = _
  rw [ModelWithCorners.boundary_open, ModelWithCorners.boundary_of_boundaryless_left,
    boundary_Icc]
  ext z
  change (True ∧ (z.val.2 = 0 ∨ z.val.2 = 1)) ↔ _
  constructor
  · rintro ⟨_, hz | hz⟩
    · exact Or.inl ⟨z.val.1, Subtype.ext (Prod.ext rfl hz.symm)⟩
    · have hx : z.val.1 ∈ U := z.property.resolve_left (by rw [hz]; exact lt_irrefl _)
      exact Or.inr ⟨⟨z.val.1, hx⟩, Subtype.ext (Prod.ext rfl hz.symm)⟩
  · rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨trivial, Or.inl rfl⟩
    · exact ⟨trivial, Or.inr rfl⟩

/-- The manifold interior of `CappedCylinder U` is precisely `CappedInterior U`. -/
theorem interior_cappedCylinder [ChartedSpace Euc4 P]
    {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)).interior (CappedCylinder U) = CappedInterior U := by
  intro _
  rw [← ModelWithCorners.compl_boundary, boundary_cappedCylinder hU, cappedInterior_eq_compl_ends]

theorem disjoint_cappedBottom_cappedTop (U : Set P) :
    Disjoint (Set.range (cappedBottom U)) (Set.range (cappedTop U)) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, rfl⟩ ⟨u, hu⟩
  have h01 : (1 : unitInterval) = 0 := congrArg (fun q : CappedCylinder U => q.1.2) hu
  exact one_ne_zero h01

theorem side_boundary_cappedCylinder_empty [ChartedSpace Euc4 P]
    {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)).boundary (CappedCylinder U) \
      (Set.range (cappedBottom U) ∪ Set.range (cappedTop U)) = ∅ := by
  intro _
  rw [boundary_cappedCylinder hU, Set.sdiff_self]

lemma locallyCompactSpace_cappedCylinder [LocallyCompactSpace P] {U : Set P} (hU : IsOpen U) :
    LocallyCompactSpace (CappedCylinder U) :=
  (isOpen_cappedCylinder hU).locallyCompactSpace

lemma sigmaCompactSpace_cappedCylinder [LocallyCompactSpace P] [SecondCountableTopology P]
    {U : Set P} (hU : IsOpen U) : SigmaCompactSpace (CappedCylinder U) := by
  have : LocallyCompactSpace (CappedCylinder U) := locallyCompactSpace_cappedCylinder hU
  infer_instance

@[instance_reducible]
def metricSpace_cappedCylinder {Q : Type*} [MetricSpace Q] (U : Set Q) :
    MetricSpace (CappedCylinder U) :=
  inferInstance

lemma secondCountableTopology_cappedCylinder [SecondCountableTopology P] (U : Set P) :
    SecondCountableTopology (CappedCylinder U) :=
  inferInstance

private lemma chartAt_unitInterval_eq (t : unitInterval) :
    chartAt (EuclideanHalfSpace 1) t = IccLeftChart (0 : ℝ) 1 ∨
      chartAt (EuclideanHalfSpace 1) t = IccRightChart (0 : ℝ) 1 := by
  have hmem := chart_mem_atlas (EuclideanHalfSpace 1) t
  change chartAt (EuclideanHalfSpace 1) t ∈ ({IccLeftChart (0 : ℝ) 1, IccRightChart (0 : ℝ) 1} : Set _) at hmem
  simpa using hmem

private lemma IccLeftChart_symm_val (q : EuclideanHalfSpace 1)
    (hq : q ∈ (IccLeftChart (0 : ℝ) 1).target) :
    ((IccLeftChart (0 : ℝ) 1).symm q : ℝ) = q.1 0 := by
  change min (q.1 0 + 0) 1 = q.1 0
  rw [add_zero]
  have hlt : q.1 0 < 1 - 0 := hq
  exact min_eq_left (by linarith)

private lemma IccRightChart_symm_val (q : EuclideanHalfSpace 1)
    (hq : q ∈ (IccRightChart (0 : ℝ) 1).target) :
    ((IccRightChart (0 : ℝ) 1).symm q : ℝ) = 1 - q.1 0 := by
  change max (1 - q.1 0) 0 = 1 - q.1 0
  have hlt : q.1 0 < 1 - 0 := hq
  exact max_eq_left (by linarith)

/-- The canonical projection `Subtype.val : unitInterval → ℝ` is `C^∞` from `𝓡∂ 1` to `𝓘(ℝ, ℝ)`. -/
lemma contMDiff_unitInterval_val :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : unitInterval → ℝ) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun t _ => ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    Set.preimage_univ, Set.inter_univ, Function.id_comp]
  rcases chartAt_unitInterval_eq t with hc | hc
  · have hcd : ContDiffOn ℝ ∞ (fun z : Euc 1 => z 0) (extChartAt (𝓡∂ 1) t).target :=
      (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).contDiff.contDiffOn
    refine hcd.congr fun z hz_tgt => ?_
    have hz_range : z ∈ Set.range (𝓡∂ 1) := (extChartAt_target_subset_range t) hz_tgt
    have hq_tgt : (𝓡∂ 1).symm z ∈ (IccLeftChart (0 : ℝ) 1).target := by
      simpa [extChartAt, hc] using hz_tgt.2
    have hval_eq : (((𝓡∂ 1).symm z).1 0) = z 0 := by
      have heq : ((𝓡∂ 1).symm z).1 = z := (𝓡∂ 1).right_inv hz_range
      rw [heq]
    change (((chartAt (EuclideanHalfSpace 1) t).symm ((𝓡∂ 1).symm z) : unitInterval) : ℝ) = z 0
    rw [hc, IccLeftChart_symm_val _ hq_tgt, hval_eq]
  · have hcd : ContDiffOn ℝ ∞ (fun z : Euc 1 => 1 - z 0) (extChartAt (𝓡∂ 1) t).target :=
      (contDiff_const.sub (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).contDiff).contDiffOn
    refine hcd.congr fun z hz_tgt => ?_
    have hz_range : z ∈ Set.range (𝓡∂ 1) := (extChartAt_target_subset_range t) hz_tgt
    have hq_tgt : (𝓡∂ 1).symm z ∈ (IccRightChart (0 : ℝ) 1).target := by
      simpa [extChartAt, hc] using hz_tgt.2
    have hval_eq : (((𝓡∂ 1).symm z).1 0) = z 0 := by
      have heq : ((𝓡∂ 1).symm z).1 = z := (𝓡∂ 1).right_inv hz_range
      rw [heq]
    change (((chartAt (EuclideanHalfSpace 1) t).symm ((𝓡∂ 1).symm z) : unitInterval) : ℝ) = 1 - z 0
    rw [hc, IccRightChart_symm_val _ hq_tgt, hval_eq]

/-- The collar height function `cappedHeight U` is `C^∞` up to the boundary on `CappedCylinder U`. -/
theorem contMDiff_cappedHeight_cylinder [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (cappedHeight U) := by
  intro _
  have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
      (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
  exact contMDiff_unitInterval_val.comp (contMDiff_snd.comp hval)

/-- The inclusion `Subtype.val : CappedInterior U → CappedCylinder U` is `C^∞` from `𝓘(ℝ, Euc 5)`
to `(𝓘(ℝ, Euc4)).prod (𝓡∂ 1)`. -/
theorem contMDiff_cappedInterior_val [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ContMDiff (𝓘(ℝ, Euc 5)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
      (Subtype.val : CappedInterior U → CappedCylinder U) := by
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  intro w
  rw [contMDiffAt_iff_target]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hchart_at : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (chartAt (Euc 5) w) w :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc 5)) (x := w)).contMDiffAt
      ((chartAt (Euc 5) w).open_source.mem_nhds (mem_chart_source (Euc 5) w))
  have htoEuc1 : ContDiff ℝ ∞ (fun t : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => t) : Euc 1)) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.mpr fun _ => contDiff_id)
  have heq_chart : ∀ z : CappedInterior U,
      extChartAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) w.1 z.1 =
        (chartAt Euc4 w.1.1.1 z.1.1.1,
          (𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) w.1.1.2 z.1.1.2)) := fun _ => rfl
  rcases chartAt_unitInterval_eq w.1.1.2 with hc | hc
  · let Φ : Euc 5 → Euc4 × Euc 1 := fun y =>
      ((euc4ProdRealIsoEuc5.symm y).1,
        WithLp.toLp 2 fun _ : Fin 1 => (euc4ProdRealIsoEuc5.symm y).2)
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      (contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).prodMk
        (htoEuc1.comp (contDiff_snd.comp euc4ProdRealIsoEuc5.symm.contDiff))
    have hcomp : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, Euc4 × Euc 1) ∞
        (Φ ∘ chartAt (Euc 5) w) w :=
      hΦ_cd.contMDiff.contMDiffAt.comp w hchart_at
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    change extChartAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) w.1 z.1 = Φ (chartAt (Euc 5) w z)
    rw [heq_chart z]
    apply Prod.ext
    · simp [Φ, mkCappedInteriorChart_apply]
    · rw [hc, IccLeftChart_apply]
      ext i
      simp [Φ, mkCappedInteriorChart_apply]
  · let Φ : Euc 5 → Euc4 × Euc 1 := fun y =>
      ((euc4ProdRealIsoEuc5.symm y).1,
        WithLp.toLp 2 fun _ : Fin 1 => 1 - (euc4ProdRealIsoEuc5.symm y).2)
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      (contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).prodMk
        (htoEuc1.comp (contDiff_const.sub (contDiff_snd.comp euc4ProdRealIsoEuc5.symm.contDiff)))
    have hcomp : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, Euc4 × Euc 1) ∞
        (Φ ∘ chartAt (Euc 5) w) w :=
      hΦ_cd.contMDiff.contMDiffAt.comp w hchart_at
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    change extChartAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) w.1 z.1 = Φ (chartAt (Euc 5) w z)
    rw [heq_chart z]
    apply Prod.ext
    · simp [Φ, mkCappedInteriorChart_apply]
    · rw [hc, IccRightChart_apply]
      ext i
      simp [Φ, mkCappedInteriorChart_apply]

/-- A function `f : CappedCylinder U → ℝ` that is `C^∞` on `CappedInterior U` (in `𝓘(ℝ, Euc 5)`)
and `C^∞` on an open neighborhood `V` of `∂(CappedCylinder U)` (in `(𝓘(ℝ, Euc4)).prod (𝓡∂ 1)`)
is `C^∞` on the entire manifold-with-boundary `CappedCylinder U`. -/
theorem contMDiff_cappedCylinder_of_interior_and_collar [ChartedSpace Euc4 P]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ P] {U : Set P} (hU : IsOpen U)
    {f : CappedCylinder U → ℝ} {V : Set (CappedCylinder U)}
    (hV_open : IsOpen V)
    (hV_bdry : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V)
    (hf_V : let _ := cappedChartedSpace hU
      ContMDiffOn ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f V)
    (hf_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ)) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f := by
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  intro w
  by_cases hwV : w ∈ V
  · exact hf_V.contMDiffAt (hV_open.mem_nhds hwV)
  · have hw_int : w ∈ CappedInterior U := by
      rw [cappedInterior_eq_compl_ends]
      intro hmem
      exact hwV (hV_bdry hmem)
    let w' : CappedInterior U := ⟨w, hw_int⟩
    let eP : OpenPartialHomeomorph P Euc4 := chartAt Euc4 w.1.1
    let θ : CappedCylinder U → Euc 5 := fun z => euc4ProdRealIsoEuc5 (eP z.1.1, (z.1.2 : ℝ))
    have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
    have hfst_sm : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (𝓘(ℝ, Euc4)) ∞
        (fun z : CappedCylinder U => eP z.1.1) w :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := w.1.1)).contMDiffAt
        (eP.open_source.mem_nhds (mem_chart_source Euc4 w.1.1))).comp w
        (contMDiff_fst.comp hval).contMDiffAt
    have hsnd_sm : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (cappedHeight U) w :=
      (contMDiff_cappedHeight_cylinder hU).contMDiffAt
    have hθ_sm : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (𝓘(ℝ, Euc 5)) ∞ θ w :=
      euc4ProdRealIsoEuc5.contDiff.contMDiff.contMDiffAt.comp w (hfst_sm.prodMk_space hsnd_sm)
    have hf_euc : ContDiffAt ℝ ∞
        ((f ∘ Subtype.val) ∘ (mkCappedInteriorChart U eP).symm) (θ w) := by
      have h1 := contDiffAt_comp_chart_symm le_rfl (IsManifold.chart_mem_maximalAtlas w')
        (mem_chart_source (Euc 5) w') (hf_int w')
      simpa [θ, eP, mkCappedInteriorChart_apply, w'] using h1
    have hcomp_sm : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (((f ∘ Subtype.val) ∘ (mkCappedInteriorChart U eP).symm) ∘ θ) w :=
      hf_euc.contMDiffAt.comp w hθ_sm
    refine hcomp_sm.congr_of_eventuallyEq ?_
    have hnhd : CappedInterior U ∩ (fun z : CappedCylinder U => z.1.1) ⁻¹' eP.source ∈ 𝓝 w :=
      ((isOpen_cappedInterior U).inter
        (eP.open_source.preimage (continuous_fst.comp continuous_subtype_val))).mem_nhds
        ⟨hw_int, mem_chart_source Euc4 w.1.1⟩
    filter_upwards [hnhd] with z hz
    let z' : CappedInterior U := ⟨z, hz.1⟩
    have hz'_src : z' ∈ (mkCappedInteriorChart U eP).source := by
      rw [mkCappedInteriorChart_source]
      exact hz.2
    have hleft := (mkCappedInteriorChart U eP).left_inv hz'_src
    have hθz : θ z = mkCappedInteriorChart U eP z' := rfl
    change f z = f ((mkCappedInteriorChart U eP).symm (θ z)).1
    rw [hθz, hleft]

end CappedCylinderBoundaryManifold

end SmoothCappedCylinderStructure

/-! ## Part 2: Smooth Proper Control Map & Controlled Smooth Morse Cobordism Functions -/

section SmoothControlAndMorseCobordism

/-- Convert properness into `HalfLine` (`Tendsto r (cocompact W) (cocompact HalfLine)`) into
real-valued properness `Tendsto (fun w => (r w).1) (cocompact W) atTop`. -/
lemma tendsto_cocompact_halfLine_val {W : Type*} [TopologicalSpace W]
    {r : W → HalfLine} (hr : Tendsto r (cocompact W) (cocompact HalfLine)) :
    Tendsto (fun w => (r w).1) (cocompact W) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let C : Set HalfLine := {t : HalfLine | t.1 ≤ B}
  have hC_compact : IsCompact C := by
    have hind : Topology.IsInducing (Subtype.val : HalfLine → ℝ) := ⟨rfl⟩
    rw [hind.isCompact_iff]
    have himg : (Subtype.val : HalfLine → ℝ) '' C = Set.Icc (0 : ℝ) B := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
      · rintro ⟨h0, hB⟩; exact ⟨⟨y, h0⟩, hB, rfl⟩
    rw [himg]
    exact isCompact_Icc
  have hmem : r ⁻¹' Cᶜ ∈ cocompact W := hr hC_compact.compl_mem_cocompact
  filter_upwards [hmem] with w hw
  have hnot : ¬ (r w).1 ≤ B := hw
  exact le_of_lt (lt_of_not_ge hnot)

/-- Every closed sublevel `{w | (r w).1 ≤ R}` of a continuous proper map `r : W → HalfLine` is
compact. -/
lemma isCompact_sublevel_of_proper_halfLine {W : Type*} [TopologicalSpace W]
    {r : W → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact W) (cocompact HalfLine)) (R : ℝ) :
    IsCompact {w : W | (r w).1 ≤ R} := by
  have htop := tendsto_cocompact_halfLine_val hr_prop
  have hmem : {w : W | R + 1 ≤ (r w).1} ∈ cocompact W :=
    Filter.tendsto_atTop.mp htop (R + 1)
  rw [Filter.mem_cocompact] at hmem
  rcases hmem with ⟨K, hK_comp, hK_sub⟩
  have hcl : IsClosed {w : W | (r w).1 ≤ R} :=
    isClosed_le (continuous_subtype_val.comp hr_cont) continuous_const
  refine hK_comp.of_isClosed_subset hcl fun w hw => ?_
  by_contra hwK
  have hge : R + 1 ≤ (r w).1 := hK_sub hwK
  linarith [show (r w).1 ≤ R from hw]

/-- **Smooth Proper Control Map on `CappedCylinder U` (up to the boundary)**:
Every `ProperControlMapWitness` `Wctrl` on `CappedCylinder U` is uniformly approximated within
any `η > 0` by a `C^∞` proper control map `r_sm : CappedCylinder U → ℝ` (smooth up to the
boundary AND `C^∞` on `CappedInterior U`). -/
theorem exists_smooth_proper_control_cappedCylinder
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {η : ℝ} (hη : 0 < η) :
    let _ := cappedChartedSpace hU
    ∃ r_sm : CappedCylinder U → ℝ,
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < η) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop := by
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  obtain ⟨r_sm, hr_sm, hr_approx, hr_prop⟩ :=
    exists_smooth_proper_control ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      (continuous_subtype_val.comp Wctrl.continuous_r)
      (tendsto_cocompact_halfLine_val Wctrl.proper_r) hη
  refine ⟨r_sm, hr_sm, hr_sm.comp (contMDiff_cappedInterior_val hU), hr_approx, hr_prop⟩

/-- **Smooth Proper Control Map on `CappedInterior U`**:
Restricts `exists_smooth_proper_control_cappedCylinder` to `CappedInterior U`, yielding a `C^∞`
function `r_sm : CappedInterior U → ℝ` approximating `Wctrl.r ∘ Subtype.val` within `< η` and
extending to a `C^∞` proper control map on `CappedCylinder U` (so every interior control slab
away from an open collar neighborhood of `∂(CappedCylinder U)` is compact). -/
theorem exists_smooth_proper_control_cappedInterior
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {η : ℝ} (hη : 0 < η) :
    ∃ r_sm : CappedInterior U → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      (∀ w : CappedInterior U, |r_sm w - (Wctrl.r w.1).1| < η) ∧
      (∀ (R : ℝ) (V_collar : Set (CappedCylinder U)),
        IsOpen V_collar →
        Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V_collar →
        IsCompact {w : CappedInterior U | w.1 ∉ V_collar ∧ r_sm w ≤ R}) := by
  let _ := cappedChartedSpace hU
  obtain ⟨r_ext, hr_ext_sm, hr_int_sm, hr_approx, hr_prop⟩ :=
    exists_smooth_proper_control_cappedCylinder hU D eU Wctrl hη
  refine ⟨r_ext ∘ Subtype.val, hr_int_sm, fun w => hr_approx w.1, ?_⟩
  intro R V_collar hV_open hV_bdry
  have hmem : {z : CappedCylinder U | R + 1 ≤ r_ext z} ∈ cocompact (CappedCylinder U) :=
    Filter.tendsto_atTop.mp hr_prop (R + 1)
  rw [Filter.mem_cocompact] at hmem
  rcases hmem with ⟨K_cpt, hK_cpt, hK_sub⟩
  have hKR_cpt : IsCompact {z : CappedCylinder U | r_ext z ≤ R} := by
    refine hK_cpt.of_isClosed_subset (isClosed_le hr_ext_sm.continuous continuous_const) fun z hz => ?_
    by_contra hzK
    have hge : R + 1 ≤ r_ext z := hK_sub hzK
    linarith [show r_ext z ≤ R from hz]
  have hdiff_cpt : IsCompact ({z : CappedCylinder U | r_ext z ≤ R} \ V_collar) :=
    hKR_cpt.diff hV_open
  rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
  have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
      {w : CappedInterior U | w.1 ∉ V_collar ∧ (r_ext ∘ Subtype.val) w ≤ R} =
      {z : CappedCylinder U | r_ext z ≤ R} \ V_collar := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwV, hwr⟩, rfl⟩
      exact ⟨hwr, hwV⟩
    · rintro ⟨hzr, hzV⟩
      have hz_int : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]
        intro hmem'
        exact hzV (hV_bdry hmem')
      exact ⟨⟨z, hz_int⟩, ⟨hzV, hzr⟩, rfl⟩
  rw [himg]
  exact hdiff_cpt

/-- **Relative Distinct-Critical-Value Perturbation on Smooth Manifolds**:
Given a `C^∞` Morse function `f : M → ℝ` on a Hausdorff second-countable smooth `n`-manifold `M`,
a closed subset `C ⊆ M` containing no critical points of `f`, and a continuous positive error
function `ε : M → ℝ`, there exists a `C^∞` Morse function `g : M → ℝ` with:
- the exact same critical set as `f`,
- `EqOn g f C` (completely unmodified on `C`),
- `∀ x, |g x - f x| < ε x`,
- pairwise distinct critical values (`Set.InjOn g {x | IsCriticalPt n g x}`). -/
theorem exists_morse_distinct_critical_values_rel {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f) (hmorse : IsMorse n f)
    {C : Set M} (hC : IsClosed C) (hC_reg : ∀ x ∈ C, ¬ IsCriticalPt n f x)
    {ε : M → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ x, 0 < ε x) :
    ∃ g : M → ℝ, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g ∧
      IsMorse n g ∧
      {x : M | IsCriticalPt n g x} = {x : M | IsCriticalPt n f x} ∧
      EqOn g f C ∧
      (∀ x, |g x - f x| < ε x) ∧
      Set.InjOn g {x : M | IsCriticalPt n g x} := by
  classical
  have : LocallyCompactSpace (Euc n) := (𝓘(ℝ, Euc n)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  let Crit : Set M := {x : M | IsCriticalPt n f x}
  have hCrit_cnt : Crit.Countable :=
    criticalPoints_countable_of_isMorse (hf.of_le (by norm_num)) hmorse
  have : Countable Crit := hCrit_cnt.to_subtype
  obtain ⟨enc, henc_inj⟩ := exists_injective_nat Crit
  let K : CompactExhaustion M := CompactExhaustion.choice M
  have hmem_int : ∀ x : M, ∃ m : ℕ, x ∈ interior (K m) := fun x => by
    obtain ⟨m, hm⟩ := K.exists_mem x
    exact ⟨m + 1, K.subset_interior_succ m hm⟩
  let shell : M → ℕ := fun x => Nat.find (hmem_int x)
  have hshell_mem : ∀ x : M, x ∈ interior (K (shell x)) := fun x => Nat.find_spec (hmem_int x)
  have hshell_out : ∀ x : M, 2 ≤ shell x → x ∉ K (shell x - 2) := by
    intro x h2 hxK
    have hlt : shell x - 1 < shell x := by omega
    have hsub : K (shell x - 2) ⊆ interior (K (shell x - 1)) := by
      have heq : shell x - 2 + 1 = shell x - 1 := by omega
      rw [← heq]
      exact K.subset_interior_succ (shell x - 2)
    exact Nat.find_min (hmem_int x) hlt (hsub hxK)
  let pt : ℕ → Option Crit := fun k =>
    if h : ∃ p : Crit, enc p = k then some h.choose else none
  have hpt_enc : ∀ p : Crit, pt (enc p) = some p := fun p => by
    have hex : ∃ q : Crit, enc q = enc p := ⟨p, rfl⟩
    have hch : hex.choose = p := henc_inj hex.choose_spec
    dsimp [pt]
    simp only [hex, ↓reduceDIte, hch]
  have hpt_eq_some_iff : ∀ k p, pt k = some p ↔ enc p = k := by
    intro k p
    constructor
    · intro hk
      dsimp [pt] at hk
      split_ifs at hk with hex
      · have hch : hex.choose = p := Option.some.inj hk
        rw [← hch]
        exact hex.choose_spec
    · rintro rfl
      exact hpt_enc p
  let Entry := Option (Σ p : Crit, SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1)
  let suppOf : Entry → Set M := fun e =>
    match e with
    | none => ∅
    | some ⟨_, χ⟩ => tsupport χ
  have hsuppOf_closed : ∀ e : Entry, IsClosed (suppOf e) := fun e => by
    cases e with
    | none => exact isClosed_empty
    | some _ => exact isClosed_closure
  let Valid (k : ℕ) (e : Entry) : Prop :=
    match pt k, e with
    | none, none => True
    | some p, some ⟨q, χ⟩ =>
      q = p ∧
      tsupport χ ⊆ interior (K (shell p.1)) ∧
      (2 ≤ shell p.1 → tsupport χ ⊆ (K (shell p.1 - 2))ᶜ) ∧
      tsupport χ ∩ Crit = {p.1} ∧
      Disjoint (tsupport χ) C
    | _, _ => False
  let Prefix (m : ℕ) :=
    { arr : Fin m → Entry //
      (∀ j : Fin m, Valid j.1 (arr j)) ∧
      ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (suppOf (arr j₁)) (suppOf (arr j₂)) }
  have hextend : ∀ (m : ℕ) (Pr : Prefix m),
      ∃ e : Entry, Valid m e ∧ ∀ j : Fin m, Disjoint (suppOf e) (suppOf (Pr.1 j)) := by
    intro m Pr
    cases hm : pt m with
    | none =>
      refine ⟨none, ?_, fun j => Set.empty_disjoint _⟩
      simp [Valid, hm]
    | some p =>
      obtain ⟨Vp, hVp_open, hpVp, hVp_eq⟩ :=
        criticalPoints_discrete_of_isMorse (hf.of_le (by norm_num)) hmorse p.1 p.2
      let Wshell : Set M := interior (K (shell p.1)) ∩
        if 2 ≤ shell p.1 then (K (shell p.1 - 2))ᶜ else Set.univ
      have hWshell_open : IsOpen Wshell := by
        refine isOpen_interior.inter ?_
        split_ifs
        · exact (K.isCompact _).isClosed.isOpen_compl
        · exact isOpen_univ
      have hp_Wshell : p.1 ∈ Wshell := by
        refine ⟨hshell_mem p.1, ?_⟩
        split_ifs with h2
        · exact hshell_out p.1 h2
        · trivial
      let PrevUnion : Set M := ⋃ j : Fin m, suppOf (Pr.1 j)
      have hPrev_closed : IsClosed PrevUnion :=
        isClosed_iUnion_of_finite fun j => hsuppOf_closed (Pr.1 j)
      have hp_not_prev : p.1 ∉ PrevUnion := by
        simp only [PrevUnion, Set.mem_iUnion, not_exists]
        intro j hpj
        have hvj := Pr.2.1 j
        cases hj : pt j.1 with
        | none =>
          cases he : Pr.1 j with
          | none => simp [suppOf, he] at hpj
          | some _ => simp [Valid, hj, he] at hvj
        | some q =>
          cases he : Pr.1 j with
          | none => simp [Valid, hj, he] at hvj
          | some s =>
            rcases s with ⟨q', χ⟩
            simp only [Valid, hj, he] at hvj
            rcases hvj with ⟨rfl, _, _, hq_crit, _⟩
            have hp_ts : p.1 ∈ tsupport χ := by simpa [suppOf, he] using hpj
            have hp_eq_q : p.1 = q'.1 := by
              have hmem : p.1 ∈ tsupport χ ∩ Crit := ⟨hp_ts, p.2⟩
              rwa [hq_crit, Set.mem_singleton_iff] at hmem
            have hpq : q' = p := Subtype.ext hp_eq_q.symm
            have hjm : j.1 = m := by
              rw [← (hpt_eq_some_iff j.1 q').mp hj, hpq, (hpt_eq_some_iff m p).mp hm]
            exact Nat.ne_of_lt j.2 hjm
      have hp_not_C : p.1 ∉ C := fun hpC => hC_reg p.1 hpC p.2
      let W : Set M := Vp ∩ Wshell ∩ PrevUnionᶜ ∩ Cᶜ
      have hW_nhds : W ∈ 𝓝 p.1 :=
        (((hVp_open.inter hWshell_open).inter hPrev_closed.isOpen_compl).inter
          hC.isOpen_compl).mem_nhds ⟨⟨⟨hpVp, hp_Wshell⟩, hp_not_prev⟩, hp_not_C⟩
      obtain ⟨χ, -, hχ_sub⟩ :=
        (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Euc n)) p.1).mem_iff.mp hW_nhds
      have hχ_crit : tsupport χ ∩ Crit = {p.1} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hzts, hzC⟩
          have : z ∈ Vp ∩ Crit := ⟨(hχ_sub hzts).1.1.1, hzC⟩
          rwa [hVp_eq, Set.mem_singleton_iff] at this
        · rintro rfl
          exact ⟨subset_closure χ.c_mem_support, p.2⟩
      refine ⟨some ⟨p, χ⟩, ?_, fun j => ?_⟩
      · simp only [Valid, hm, true_and]
        refine ⟨fun z hz => (hχ_sub hz).1.1.2.1, fun h2 z hz => ?_, hχ_crit, ?_⟩
        · simpa [h2] using (hχ_sub hz).1.1.2.2
        · rw [Set.disjoint_left]
          intro z hzts hzC
          exact (hχ_sub hzts).2 hzC
      · rw [Set.disjoint_left]
        intro z hz1 hz2
        exact (hχ_sub hz1).1.2 (Set.mem_iUnion.mpr ⟨j, hz2⟩)
  let snocPrefix (m : ℕ) (Pr : Prefix m) : Prefix (m + 1) :=
    let e := (hextend m Pr).choose
    let he := (hextend m Pr).choose_spec
    ⟨fun j => if h : j.1 < m then Pr.1 ⟨j.1, h⟩ else e,
     ⟨fun j => by
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]; exact Pr.2.1 ⟨j.1, hj⟩
        · have hjm : j.1 = m := by omega
          simp only [hj, ↓reduceDIte]
          rw [hjm]
          exact he.1,
      fun j₁ j₂ hne => by
        by_cases h₁ : j₁.1 < m <;> by_cases h₂ : j₂.1 < m
        · simp only [h₁, h₂, ↓reduceDIte]
          exact Pr.2.2 ⟨j₁.1, h₁⟩ ⟨j₂.1, h₂⟩ fun h => hne (Fin.ext (Fin.mk.inj h))
        · simp only [h₁, h₂, ↓reduceDIte]
          exact (he.2 ⟨j₁.1, h₁⟩).symm
        · simp only [h₁, h₂, ↓reduceDIte]
          exact he.2 ⟨j₂.1, h₂⟩
        · exact (hne (Fin.ext (by omega))).elim⟩⟩
  let pref : (m : ℕ) → Prefix m :=
    Nat.rec ⟨fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩⟩ snocPrefix
  have hpref_agree : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (j : Fin m₁),
      (pref m₂).1 ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = (pref m₁).1 j := by
    intro m₁ m₂ hle
    induction m₂, hle using Nat.le_induction with
    | base => intro j; rfl
    | succ m hm ih =>
      intro j
      change (snocPrefix m (pref m)).1 ⟨j.1, _⟩ = _
      have hjlt : j.1 < m := lt_of_lt_of_le j.2 hm
      simp only [snocPrefix, hjlt, ↓reduceDIte]
      exact ih j
  let entry : ℕ → Entry := fun k => (pref (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  have hentry_valid : ∀ k, Valid k (entry k) := fun k =>
    (pref (k + 1)).2.1 ⟨k, Nat.lt_succ_self k⟩
  let T : ℕ → Set M := fun k => suppOf (entry k)
  have hT_closed : ∀ k, IsClosed (T k) := fun k => hsuppOf_closed (entry k)
  have hT_disj_C : ∀ k, Disjoint (T k) C := by
    intro k
    have hvk := hentry_valid k
    cases he : entry k with
    | none => simp [T, suppOf, he]
    | some s =>
      rcases s with ⟨p, χ⟩
      cases hk : pt k with
      | none => simp [Valid, hk, he] at hvk
      | some q =>
        simp only [Valid, hk, he] at hvk
        simpa [T, suppOf, he] using hvk.2.2.2.2
  have hT_disj : Pairwise (fun j k => Disjoint (T j) (T k)) := by
    intro j k hne
    let m := max j k + 1
    have hj : j < m := by omega
    have hk : k < m := by omega
    have h1 : entry j = (pref m).1 ⟨j, hj⟩ :=
      (hpref_agree (by omega : j + 1 ≤ m) ⟨j, Nat.lt_succ_self j⟩).symm
    have h2 : entry k = (pref m).1 ⟨k, hk⟩ :=
      (hpref_agree (by omega : k + 1 ≤ m) ⟨k, Nat.lt_succ_self k⟩).symm
    simp only [T, h1, h2]
    exact (pref m).2.2 ⟨j, hj⟩ ⟨k, hk⟩ (fun h => hne (Fin.mk.inj h))
  have hT_locfin : LocallyFinite T := by
    intro x
    obtain ⟨r, hr⟩ := hmem_int x
    refine ⟨interior (K r), isOpen_interior.mem_nhds hr, ?_⟩
    have hfin_crit : (K (r + 1) ∩ Crit).Finite :=
      criticalPoints_inter_compact_finite (hf.of_le (by norm_num)) (K.isCompact (r + 1))
        (hmorse.mono (subset_univ _))
    let S_idx : Set ℕ := enc '' {p : Crit | p.1 ∈ K (r + 1)}
    have hS_idx_fin : S_idx.Finite := by
      refine ((hfin_crit.preimage Subtype.val_injective.injOn).image enc).subset ?_
      rintro _ ⟨p, hpK, rfl⟩
      exact ⟨p, ⟨hpK, p.2⟩, rfl⟩
    refine hS_idx_fin.subset ?_
    rintro k ⟨y, hyTk, hyKr⟩
    have hvk := hentry_valid k
    cases hk : pt k with
    | none =>
      cases he : entry k with
      | none => simp [T, suppOf, he] at hyTk
      | some _ => simp [Valid, hk, he] at hvk
    | some p =>
      cases he : entry k with
      | none => simp [Valid, hk, he] at hvk
      | some s =>
        rcases s with ⟨q, χ⟩
        simp only [Valid, hk, he] at hvk
        rcases hvk with ⟨rfl, _, hshell2, _, _⟩
        have hy_ts : y ∈ tsupport χ := by simpa [T, suppOf, he] using hyTk
        have hp_shell_le : shell q.1 ≤ r + 1 := by
          by_contra hgt
          push Not at hgt
          have h2 : 2 ≤ shell q.1 := by omega
          exact hshell2 h2 hy_ts (K.subset (by omega) (interior_subset hyKr))
        have hpK : q.1 ∈ K (r + 1) :=
          K.subset hp_shell_le (interior_subset (hshell_mem q.1))
        exact ⟨q, hpK, (hpt_eq_some_iff k q).mp hk⟩
  have hradius_gen : ∀ (p : Crit) (χ : SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1),
      tsupport χ ∩ Crit = {p.1} →
      ∃ r : ℝ, 0 < r ∧ (∀ x ∈ tsupport χ, r ≤ ε x) ∧
        ∀ c : ℝ, |c| < r →
          ∀ x ∈ tsupport χ,
            (IsCriticalPt n (fun z => f z + c * χ z) x ↔ x = p.1) ∧
            (x = p.1 → IsNondegenerateCrit n (fun z => f z + c * χ z) x) := by
    intro p χ hχ_crit
    let e := chartAt (Euc n) p.1
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas p.1
    have hts_ne : (tsupport χ).Nonempty := ⟨p.1, subset_closure χ.c_mem_support⟩
    obtain ⟨x_min, _, hx_min⟩ := χ.hasCompactSupport.exists_isMinOn hts_ne hε_cont.continuousOn
    let δ_loc : ℝ := ε x_min
    have hδ_loc : 0 < δ_loc := hε_pos x_min
    let O_k : Set M := interior {z : M | χ z = 1}
    let A_k : Set M := tsupport χ \ O_k
    have hAk_comp : IsCompact A_k := χ.hasCompactSupport.diff isOpen_interior
    have hAk_src : A_k ⊆ e.source := Set.sdiff_subset.trans χ.tsupport_subset_chartAt_source
    have hAk_img_comp : IsCompact (e '' A_k) :=
      hAk_comp.image_of_continuousOn (e.continuousOn.mono hAk_src)
    have hAk_img_sub : e '' A_k ⊆ e.target := by
      rintro _ ⟨z, hz, rfl⟩
      exact e.map_source (hAk_src hz)
    have hf_cd : ContDiffOn ℝ 1 (f ∘ e.symm) e.target :=
      contDiffOn_comp_chart_symm (by norm_num) he (hf.of_le (by norm_num))
    have hχ_cd : ContDiffOn ℝ 1 (χ ∘ e.symm) e.target :=
      contDiffOn_comp_chart_symm (by norm_num) he (χ.contMDiff.of_le (by norm_num))
    have hdf_cont : ContinuousOn (fun y => ‖fderiv ℝ (f ∘ e.symm) y‖) (e '' A_k) :=
      ((hf_cd.fderiv_of_isOpen e.open_target (m := 0) (by norm_num)).continuousOn.norm).mono
        hAk_img_sub
    have hdχ_cont : ContinuousOn (fun y => ‖fderiv ℝ (χ ∘ e.symm) y‖) (e '' A_k) :=
      ((hχ_cd.fderiv_of_isOpen e.open_target (m := 0) (by norm_num)).continuousOn.norm).mono
        hAk_img_sub
    have hbounds : ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧
        ∀ y ∈ e '' A_k, α ≤ ‖fderiv ℝ (f ∘ e.symm) y‖ ∧ ‖fderiv ℝ (χ ∘ e.symm) y‖ ≤ β := by
      by_cases hne : (e '' A_k).Nonempty
      · obtain ⟨y₀, hy₀, hy₀_min⟩ := hAk_img_comp.exists_isMinOn hne hdf_cont
        obtain ⟨β₀, hβ₀⟩ := hAk_img_comp.exists_bound_of_continuousOn hdχ_cont
        have hα_pos : 0 < ‖fderiv ℝ (f ∘ e.symm) y₀‖ := by
          rcases hy₀ with ⟨z₀, hz₀A, rfl⟩
          rw [norm_pos_iff]
          intro h0
          have hz₀_crit : IsCriticalPt n f z₀ :=
            (isCriticalPt_iff_chart he (hAk_src hz₀A) ((hf z₀).of_le (by norm_num))).mpr h0
          have hz₀_eq : z₀ = p.1 := by
            have hmem : z₀ ∈ tsupport χ ∩ Crit := ⟨hz₀A.1, hz₀_crit⟩
            rwa [hχ_crit, Set.mem_singleton_iff] at hmem
          subst hz₀_eq
          exact hz₀A.2 (mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one)
        refine ⟨‖fderiv ℝ (f ∘ e.symm) y₀‖, max β₀ 0, hα_pos, le_max_right _ _, fun y hy => ?_⟩
        refine ⟨hy₀_min hy, ?_⟩
        have h1 : ‖‖fderiv ℝ (χ ∘ e.symm) y‖‖ ≤ β₀ := hβ₀ y hy
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, 0, zero_lt_one, le_rfl, fun y hy => by rw [hne] at hy; exact hy.elim⟩
    obtain ⟨α, β, hα_pos, hβ_nn, hαβ⟩ := hbounds
    let r : ℝ := min δ_loc (α / (β + 1))
    have hr_pos : 0 < r := lt_min hδ_loc (div_pos hα_pos (by linarith))
    refine ⟨r, hr_pos, fun x hx => (min_le_left _ _).trans (hx_min hx), fun c hc x hxts => ?_⟩
    have hgc_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun z => f z + c * χ z) :=
      hf.add (contMDiff_const.mul χ.contMDiff)
    have hconst_O : ∀ z ∈ O_k, (fun w => f w + c * χ w) =ᶠ[𝓝 z] (fun w => f w + c) := by
      intro z hzO
      filter_upwards [isOpen_interior.mem_nhds hzO] with w hw
      have h1 : χ w = 1 := interior_subset (s := {u : M | χ u = 1}) hw
      simp [h1]
    have hadd_crit : ∀ z : M, IsCriticalPt n (fun w => f w + c) z ↔ IsCriticalPt n f z := by
      intro z
      have hadd_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun w => f w + c) :=
        hf.add contMDiff_const
      rw [isCriticalPt_iff_localRep (hadd_sm.mdifferentiable (by norm_num) z),
        isCriticalPt_iff_localRep (hf.mdifferentiable (by norm_num) z)]
      have hloc : localRep n (fun w => f w + c) z = fun y => localRep n f z y + c := rfl
      rw [hloc, fderiv_add_const]
    have hadd_nd : ∀ z : M,
        IsNondegenerateCrit n (fun w => f w + c) z ↔ IsNondegenerateCrit n f z := by
      intro z
      unfold IsNondegenerateCrit
      rw [hadd_crit]
      have hloc : localRep n (fun w => f w + c) z = fun y => localRep n f z y + c := rfl
      have hfd : fderiv ℝ (localRep n (fun w => f w + c) z) = fderiv ℝ (localRep n f z) := by
        ext y v
        rw [hloc, fderiv_add_const]
      rw [hfd]
    constructor
    · by_cases hxO : x ∈ O_k
      · rw [isCriticalPt_congr_of_eventuallyEq (hconst_O x hxO), hadd_crit]
        constructor
        · intro hxC
          have hmem : x ∈ tsupport χ ∩ Crit := ⟨hxts, hxC⟩
          rwa [hχ_crit, Set.mem_singleton_iff] at hmem
        · rintro rfl
          exact p.2
      · have hxA : x ∈ A_k := ⟨hxts, hxO⟩
        have hx_ne : x ≠ p.1 := by
          rintro rfl
          exact hxO (mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one)
        have hnot_crit : ¬ IsCriticalPt n (fun z => f z + c * χ z) x := by
          intro hcrit
          have hx_src : x ∈ e.source := hAk_src hxA
          have h0 : fderiv ℝ ((fun z => f z + c * χ z) ∘ e.symm) (e x) = 0 :=
            (isCriticalPt_iff_chart he hx_src ((hgc_sm x).of_le (by norm_num))).mp hcrit
          have hex_tgt : e x ∈ e.target := e.map_source hx_src
          have hd_f : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) :=
            ((hf_cd.contDiffAt (e.open_target.mem_nhds hex_tgt)).differentiableAt
              one_ne_zero).hasFDerivAt
          have hd_χ : HasFDerivAt (χ ∘ e.symm) (fderiv ℝ (χ ∘ e.symm) (e x)) (e x) :=
            ((hχ_cd.contDiffAt (e.open_target.mem_nhds hex_tgt)).differentiableAt
              one_ne_zero).hasFDerivAt
          have hsum_fd : fderiv ℝ ((fun z => f z + c * χ z) ∘ e.symm) (e x) =
              fderiv ℝ (f ∘ e.symm) (e x) + c • fderiv ℝ (χ ∘ e.symm) (e x) := by
            have hfun : (fun z => f z + c * χ z) ∘ e.symm =
                fun y => (f ∘ e.symm) y + c • (χ ∘ e.symm) y := by
              ext y; simp [smul_eq_mul]
            rw [hfun]
            exact (hd_f.fun_add (hd_χ.const_smul c)).fderiv
          rw [hsum_fd] at h0
          have heq_neg : fderiv ℝ (f ∘ e.symm) (e x) = -(c • fderiv ℝ (χ ∘ e.symm) (e x)) :=
            eq_neg_of_add_eq_zero_left h0
          have hnorm_eq : ‖fderiv ℝ (f ∘ e.symm) (e x)‖ = |c| * ‖fderiv ℝ (χ ∘ e.symm) (e x)‖ := by
            rw [heq_neg, norm_neg, norm_smul, Real.norm_eq_abs]
          obtain ⟨hα_le, hβ_ge⟩ := hαβ (e x) ⟨x, hxA, rfl⟩
          have hc_lt : |c| < α / (β + 1) := lt_of_lt_of_le hc (min_le_right _ _)
          have hprod_lt : |c| * ‖fderiv ℝ (χ ∘ e.symm) (e x)‖ < α := by
            calc |c| * ‖fderiv ℝ (χ ∘ e.symm) (e x)‖
                ≤ |c| * β := mul_le_mul_of_nonneg_left hβ_ge (abs_nonneg c)
              _ ≤ |c| * (β + 1) := by nlinarith [abs_nonneg c]
              _ < (α / (β + 1)) * (β + 1) := mul_lt_mul_of_pos_right hc_lt (by linarith)
              _ = α := div_mul_cancel₀ α (by linarith)
          linarith
        exact ⟨fun h => (hnot_crit h).elim, fun h => (hx_ne h).elim⟩
    · rintro rfl
      have hpO : p.1 ∈ O_k := mem_interior_iff_mem_nhds.mpr χ.eventuallyEq_one
      rw [isNondegenerateCrit_congr_of_eventuallyEq (hconst_O p.1 hpO), hadd_nd]
      exact hmorse p.1 (mem_univ p.1) p.2
  have hr_exists : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ (∀ x ∈ T k, r ≤ ε x) ∧
      ∀ (p : Crit) (χ : SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1),
        entry k = some ⟨p, χ⟩ →
        ∀ c : ℝ, |c| < r →
          ∀ x ∈ tsupport χ,
            (IsCriticalPt n (fun z => f z + c * χ z) x ↔ x = p.1) ∧
            (x = p.1 → IsNondegenerateCrit n (fun z => f z + c * χ z) x) := by
    intro k
    have hvk := hentry_valid k
    cases he : entry k with
    | none =>
      refine ⟨1, zero_lt_one, ?_, fun _ _ h => by cases h⟩
      intro x hx
      simp [T, suppOf, he] at hx
    | some s =>
      rcases s with ⟨p, χ⟩
      cases hk : pt k with
      | none => simp [Valid, hk, he] at hvk
      | some q =>
        simp only [Valid, hk, he] at hvk
        rcases hvk with ⟨rfl, _, _, hχ_crit, _⟩
        obtain ⟨r, hr_pos, hr_le, hr_spec⟩ := hradius_gen p χ hχ_crit
        refine ⟨r, hr_pos, by simpa [T, suppOf, he] using hr_le, fun p' χ' heq => ?_⟩
        have hs : (⟨p', χ'⟩ : Σ q : Crit, SmoothBumpFunction (𝓘(ℝ, Euc n)) q.1) = ⟨p, χ⟩ :=
          Option.some.inj heq.symm
        cases hs
        exact hr_spec
  choose rVal hrVal_pos hrVal_le hrVal_spec using hr_exists
  let ValPrefix (m : ℕ) :=
    { c : Fin m → ℝ //
      (∀ j : Fin m, |c j| < rVal j.1) ∧
      ∀ (j₁ j₂ : Fin m) (p₁ p₂ : Crit), pt j₁.1 = some p₁ → pt j₂.1 = some p₂ →
        j₁ ≠ j₂ → f p₁.1 + c j₁ ≠ f p₂.1 + c j₂ }
  have hval_step : ∀ (m : ℕ) (vp : ValPrefix m),
      ∃ cm : ℝ, |cm| < rVal m ∧
        ∀ (j : Fin m) (p q : Crit), pt m = some p → pt j.1 = some q →
          f p.1 + cm ≠ f q.1 + vp.1 j := by
    intro m vp
    cases hm : pt m with
    | none =>
      exact ⟨0, by simpa using hrVal_pos m, fun _ _ _ h _ => by cases h⟩
    | some p =>
      let forbidden : Set ℝ := Set.range fun j : Fin m =>
        match pt j.1 with
        | none => 0
        | some q => f q.1 + vp.1 j
      have hforb_fin : forbidden.Finite := Set.finite_range _
      have hIoo_inf : (Set.Ioo (f p.1 - rVal m) (f p.1 + rVal m)).Infinite :=
        Set.Ioo_infinite (by linarith [hrVal_pos m])
      obtain ⟨v, hv_Ioo, hv_not⟩ := (hIoo_inf.sdiff hforb_fin).nonempty
      refine ⟨v - f p.1, ?_, ?_⟩
      · rw [abs_lt]
        exact ⟨by linarith [hv_Ioo.1], by linarith [hv_Ioo.2]⟩
      · intro j p' q hp' hq heq
        have hp_eq : p' = p := Option.some.inj hp'.symm
        subst hp_eq
        apply hv_not
        refine ⟨j, ?_⟩
        simp only [hq]
        linarith
  let snocVal (m : ℕ) (vp : ValPrefix m) : ValPrefix (m + 1) :=
    let cm := (hval_step m vp).choose
    let hcm := (hval_step m vp).choose_spec
    ⟨fun j => if h : j.1 < m then vp.1 ⟨j.1, h⟩ else cm,
     ⟨fun j => by
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]; exact vp.2.1 ⟨j.1, hj⟩
        · have hjm : j.1 = m := by omega
          simp only [hj, ↓reduceDIte]
          rw [hjm]
          exact hcm.1,
      fun j₁ j₂ p₁ p₂ hp₁ hp₂ hne => by
        by_cases h₁ : j₁.1 < m <;> by_cases h₂ : j₂.1 < m
        · simp only [h₁, h₂, ↓reduceDIte]
          exact vp.2.2 ⟨j₁.1, h₁⟩ ⟨j₂.1, h₂⟩ p₁ p₂ hp₁ hp₂
            (fun h => hne (Fin.ext (Fin.mk.inj h)))
        · have hj₂ : j₂.1 = m := by omega
          simp only [h₁, h₂, ↓reduceDIte]
          exact (hcm.2 ⟨j₁.1, h₁⟩ p₂ p₁ (hj₂ ▸ hp₂) hp₁).symm
        · have hj₁ : j₁.1 = m := by omega
          simp only [h₁, h₂, ↓reduceDIte]
          exact hcm.2 ⟨j₂.1, h₂⟩ p₁ p₂ (hj₁ ▸ hp₁) hp₂
        · exact (hne (Fin.ext (by omega))).elim⟩⟩
  let valPref : (m : ℕ) → ValPrefix m :=
    Nat.rec ⟨fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩⟩ snocVal
  have hvalPref_agree : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (j : Fin m₁),
      (valPref m₂).1 ⟨j.1, lt_of_lt_of_le j.2 hle⟩ = (valPref m₁).1 j := by
    intro m₁ m₂ hle
    induction m₂, hle using Nat.le_induction with
    | base => intro j; rfl
    | succ m hm ih =>
      intro j
      change (snocVal m (valPref m)).1 ⟨j.1, _⟩ = _
      have hjlt : j.1 < m := lt_of_lt_of_le j.2 hm
      simp only [snocVal, hjlt, ↓reduceDIte]
      exact ih j
  let cScalar : ℕ → ℝ := fun k => (valPref (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  have hcScalar_lt : ∀ k, |cScalar k| < rVal k := fun k =>
    (valPref (k + 1)).2.1 ⟨k, Nat.lt_succ_self k⟩
  have hcScalar_distinct : ∀ {j k : ℕ} {p q : Crit},
      pt j = some p → pt k = some q → j ≠ k → f p.1 + cScalar j ≠ f q.1 + cScalar k := by
    intro j k p q hp hq hne
    let m := max j k + 1
    have hj : j < m := by omega
    have hk : k < m := by omega
    have h1 : cScalar j = (valPref m).1 ⟨j, hj⟩ :=
      (hvalPref_agree (by omega : j + 1 ≤ m) ⟨j, Nat.lt_succ_self j⟩).symm
    have h2 : cScalar k = (valPref m).1 ⟨k, hk⟩ :=
      (hvalPref_agree (by omega : k + 1 ≤ m) ⟨k, Nat.lt_succ_self k⟩).symm
    rw [h1, h2]
    exact (valPref m).2.2 ⟨j, hj⟩ ⟨k, hk⟩ p q hp hq (fun h => hne (Fin.mk.inj h))
  let term : ℕ → M → ℝ := fun k x =>
    match entry k with
    | none => 0
    | some ⟨_, χ⟩ => cScalar k * χ x
  have hterm_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (term k) := by
    intro k
    dsimp [term]
    cases he : entry k with
    | none => exact contMDiff_const
    | some s => exact contMDiff_const.mul s.2.contMDiff
  have hterm_supp : ∀ k, Function.support (term k) ⊆ T k := by
    intro k x hx
    dsimp [term] at hx
    cases he : entry k with
    | none => rw [he] at hx; simp at hx
    | some s =>
      rw [he] at hx
      have hχne : s.2 x ≠ 0 := right_ne_zero_of_mul hx
      have hmem : x ∈ tsupport s.2 := subset_closure hχne
      simpa [T, suppOf, he] using hmem
  have hterm_locfin : LocallyFinite (fun k => Function.support (term k)) :=
    hT_locfin.subset hterm_supp
  let g : M → ℝ := fun x => f x + ∑ᶠ k : ℕ, term k x
  have hg_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g :=
    hf.add (contMDiff_finsum hterm_sm hterm_locfin)
  have hg_ev_out : ∀ x, (∀ k, x ∉ T k) → g =ᶠ[𝓝 x] f := by
    intro x hx
    have hcl : IsClosed (⋃ k : ℕ, T k) := hT_locfin.isClosed_iUnion hT_closed
    have hx_compl : x ∈ (⋃ k : ℕ, T k)ᶜ := by simpa using hx
    filter_upwards [hcl.isOpen_compl.mem_nhds hx_compl] with y hy
    have hzero : ∀ k, term k y = 0 := fun k => by
      by_contra hne
      exact hy (Set.mem_iUnion.mpr ⟨k, hterm_supp k hne⟩)
    simp [g, hzero]
  have hg_ev_in : ∀ k x, x ∈ T k → g =ᶠ[𝓝 x] fun z => f z + term k z := by
    intro k x hx
    let Other : Set M := ⋃ (j : ℕ), if j = k then ∅ else T j
    have hOther_locfin : LocallyFinite (fun j : ℕ => if j = k then (∅ : Set M) else T j) :=
      hT_locfin.subset fun j => by split_ifs <;> simp
    have hOther_closed : IsClosed Other :=
      hOther_locfin.isClosed_iUnion fun j => by split_ifs; exact isClosed_empty; exact hT_closed j
    have hx_not : x ∉ Other := by
      simp only [Other, Set.mem_iUnion, not_exists]
      intro j
      split_ifs with hjk
      · exact Set.notMem_empty x
      · exact Set.disjoint_left.mp (hT_disj (Ne.symm hjk)) hx
    filter_upwards [hOther_closed.isOpen_compl.mem_nhds hx_not] with y hy
    have hzero : ∀ j, j ≠ k → term j y = 0 := fun j hjk => by
      by_contra hne
      apply hy
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp [hjk, hterm_supp j hne]
    have hsum : ∑ᶠ j : ℕ, term j y = term k y := finsum_eq_single (fun j => term j y) k hzero
    simp [g, hsum]
  have hg_eq_C : EqOn g f C := by
    intro x hxC
    have hnot : ∀ k, x ∉ T k := fun k hxT => Set.disjoint_left.mp (hT_disj_C k) hxT hxC
    exact (hg_ev_out x hnot).eq_of_nhds
  have hg_close : ∀ x : M, |g x - f x| < ε x := by
    intro x
    by_cases hx : ∃ k, x ∈ T k
    · obtain ⟨k, hxk⟩ := hx
      have heq : g x = f x + term k x := (hg_ev_in k x hxk).eq_of_nhds
      rw [heq, add_sub_cancel_left]
      cases he : entry k with
      | none =>
        simpa [term, he] using hε_pos x
      | some s =>
        simp only [term, he]
        rw [abs_mul, abs_of_nonneg s.2.nonneg]
        calc |cScalar k| * s.2 x
            ≤ |cScalar k| * 1 := mul_le_mul_of_nonneg_left s.2.le_one (abs_nonneg _)
          _ = |cScalar k| := mul_one _
          _ < rVal k := hcScalar_lt k
          _ ≤ ε x := hrVal_le k x hxk
    · push Not at hx
      have heq : g x = f x := (hg_ev_out x hx).eq_of_nhds
      simpa [heq] using hε_pos x
  have hcrit_eq : {x : M | IsCriticalPt n g x} = Crit := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : ∃ k, x ∈ T k
    · obtain ⟨k, hxk⟩ := hx
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_in k x hxk)]
      have hvk := hentry_valid k
      cases he : entry k with
      | none => simp [T, suppOf, he] at hxk
      | some s =>
        rcases s with ⟨p, χ⟩
        cases hk : pt k with
        | none => simp [Valid, hk, he] at hvk
        | some q =>
          simp only [Valid, hk, he] at hvk
          rcases hvk with ⟨rfl, _, _, hχ_crit, _⟩
          have hxts : x ∈ tsupport χ := by simpa [T, suppOf, he] using hxk
          have hterm_eq : (fun z => f z + term k z) = fun z => f z + cScalar k * χ z := by
            ext z; simp [term, he]
          rw [hterm_eq, (hrVal_spec k p χ he (cScalar k) (hcScalar_lt k) x hxts).1]
          constructor
          · rintro rfl; exact p.2
          · intro hxC
            have hmem : x ∈ tsupport χ ∩ Crit := ⟨hxts, hxC⟩
            rwa [hχ_crit, Set.mem_singleton_iff] at hmem
    · push Not at hx
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_out x hx)]
      rfl
  have hcrit_entry : ∀ p : Crit, ∃ χ : SmoothBumpFunction (𝓘(ℝ, Euc n)) p.1,
      entry (enc p) = some ⟨p, χ⟩ := by
    intro p
    have hvk := hentry_valid (enc p)
    have hpk := hpt_enc p
    cases he : entry (enc p) with
    | none => simp [Valid, hpk, he] at hvk
    | some s =>
      rcases s with ⟨q, χ⟩
      simp only [Valid, hpk, he] at hvk
      rcases hvk with ⟨rfl, _, _, _, _⟩
      exact ⟨χ, rfl⟩
  have hg_morse : IsMorse n g := by
    intro x _ hcrit_g
    have hxC : x ∈ Crit := by rwa [← hcrit_eq]
    let p : Crit := ⟨x, hxC⟩
    obtain ⟨χ, he⟩ := hcrit_entry p
    have hxts : x ∈ tsupport χ := subset_closure χ.c_mem_support
    have hxk : x ∈ T (enc p) := by simpa [T, suppOf, he] using hxts
    rw [isNondegenerateCrit_congr_of_eventuallyEq (hg_ev_in (enc p) x hxk)]
    have hterm_eq : (fun z => f z + term (enc p) z) = fun z => f z + cScalar (enc p) * χ z := by
      ext z; simp [term, he]
    rw [hterm_eq]
    exact (hrVal_spec (enc p) p χ he (cScalar (enc p)) (hcScalar_lt (enc p)) x hxts).2 rfl
  have hg_inj : Set.InjOn g {x : M | IsCriticalPt n g x} := by
    rw [hcrit_eq]
    intro x hx y hy hgxy
    by_contra hne
    let p : Crit := ⟨x, hx⟩
    let q : Crit := ⟨y, hy⟩
    have hjk : enc p ≠ enc q := fun h => hne (congrArg Subtype.val (henc_inj h))
    obtain ⟨χp, hep⟩ := hcrit_entry p
    obtain ⟨χq, heq⟩ := hcrit_entry q
    have hxts : x ∈ tsupport χp := subset_closure χp.c_mem_support
    have hyts : y ∈ tsupport χq := subset_closure χq.c_mem_support
    have hxj : x ∈ T (enc p) := by simpa [T, suppOf, hep] using hxts
    have hyk : y ∈ T (enc q) := by simpa [T, suppOf, heq] using hyts
    have hgx : g x = f p.1 + cScalar (enc p) := by
      have h1 := (hg_ev_in (enc p) x hxj).eq_of_nhds
      simpa [term, hep, p, χp.eq_one] using h1
    have hgy : g y = f q.1 + cScalar (enc q) := by
      have h1 := (hg_ev_in (enc q) y hyk).eq_of_nhds
      simpa [term, heq, q, χq.eq_one] using h1
    exact hcScalar_distinct (hpt_enc p) (hpt_enc q) hjk (by rw [← hgx, ← hgy, hgxy])
  exact ⟨g, hg_sm, hg_morse, hcrit_eq, hg_eq_C, hg_close, hg_inj⟩

/-- **General Controlled Morse Approximation on `CappedCylinder U`**:
Given ANY smooth cobordism function `f₀ : CappedCylinder U → ℝ` that agrees with the linear collar
height `w.1.2` on an open collar neighborhood `U_collar` of `∂(CappedCylinder U)` and maps
`CappedInterior U` into `(0, 1)`, and any closed collar subset `C_collar ⊆ U_collar` containing
an open neighborhood `V_collar` of `∂(CappedCylinder U)` and any `η > 0`, there exists a
function `f : CappedCylinder U → ℝ` such that:
- `f` is continuous and `C^∞` up to the boundary on `CappedCylinder U`,
- `f` agrees identically with `f₀` (hence with the exact linear collar height `w.1.2`) on `C_collar`,
- `f (cappedBottom U x) = 0` and `f (cappedTop U u) = 1`,
- `0 < f w ∧ f w < 1` on `CappedInterior U`,
- `f ∘ Subtype.val` is `C^∞` and `IsMorse 5` on `CappedInterior U` with pairwise distinct critical
  values,
- `∀ w : CappedCylinder U, |f w - f₀ w| < η`. -/
theorem exists_morse_cobordism_approx_on_cappedCylinder
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    {f₀ : CappedCylinder U → ℝ}
    {C_collar V_collar U_collar : Set (CappedCylinder U)}
    (hC_closed : IsClosed C_collar)
    (hV_open : IsOpen V_collar)
    (hU_open : IsOpen U_collar)
    (hbdry_V : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V_collar)
    (hV_C : V_collar ⊆ C_collar)
    (hC_U : C_collar ⊆ U_collar)
    (hf₀_collar : ∀ w ∈ U_collar, f₀ w = (w.1.2 : ℝ))
    (hf₀_int_bounds : ∀ w : CappedInterior U, 0 < f₀ w.1 ∧ f₀ w.1 < 1)
    (hf₀_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f₀ ∘ Subtype.val : CappedInterior U → ℝ))
    {η : ℝ} (hη : 0 < η) :
    let _ := cappedChartedSpace hU
    ∃ f : CappedCylinder U → ℝ,
      Continuous f ∧
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x : P, f (cappedBottom U x) = 0) ∧
      (∀ u : U, f (cappedTop U u) = 1) ∧
      (∀ w ∈ C_collar, f w = (w.1.2 : ℝ)) ∧
      (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (f ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w} ∧
      (∀ w : CappedInterior U, w.1 ∈ V_collar → ¬ IsCriticalPt 5 (f ∘ Subtype.val) w) ∧
      (∀ w : CappedCylinder U, |f w - f₀ w| < η) := by
  intro _
  classical
  let C_int : Set (CappedInterior U) := Subtype.val ⁻¹' C_collar
  let U_int : Set (CappedInterior U) := Subtype.val ⁻¹' U_collar
  have hC_int_closed : IsClosed C_int := hC_closed.preimage continuous_subtype_val
  have hU_int_open : IsOpen U_int := hU_open.preimage continuous_subtype_val
  have hf₀_no_crit_U : ∀ w ∈ U_int, ¬ IsCriticalPt 5 (f₀ ∘ Subtype.val : CappedInterior U → ℝ) w := by
    intro w hw
    have hev : (f₀ ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w]
        (cappedHeight U ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [hU_int_open.mem_nhds hw] with z hz
      exact hf₀_collar z.1 hz
    rw [isCriticalPt_congr_of_eventuallyEq hev]
    exact not_isCriticalPt_cappedHeight_interior U w
  have hf₀_morse_U : IsManifoldMorseOn 5 (f₀ ∘ Subtype.val : CappedInterior U → ℝ) U_int :=
    fun w hw hcrit => (hf₀_no_crit_U w hw hcrit).elim
  let ε : CappedInterior U → ℝ := fun w => min (η / 2) (min (f₀ w.1) (1 - f₀ w.1) / 4)
  have hε_cont : Continuous ε :=
    continuous_const.min
      ((hf₀_sm.continuous.min (continuous_const.sub hf₀_sm.continuous)).div_const 4)
  have hε_pos : ∀ w : CappedInterior U, 0 < ε w := fun w => by
    have hb := hf₀_int_bounds w
    exact lt_min (half_pos hη) (div_pos (lt_min hb.1 (by linarith)) (by norm_num))
  -- Step 1: Choose an intermediate open neighborhood `W_mid` with `C_collar ⊆ W_mid ⊆ closure W_mid ⊆ U_collar`
  -- so `g₁'` agrees with `f₀` on `closure W_mid ∩ CappedInterior U` and has NO critical points on `C_int`.
  obtain ⟨W_mid, hW_mid_open, hC_Wmid, hclWmid_U⟩ :=
    normal_exists_closure_subset hC_closed hU_open hC_U
  let C_big : Set (CappedInterior U) := Subtype.val ⁻¹' closure W_mid
  have hC_big_closed : IsClosed C_big := isClosed_closure.preimage continuous_subtype_val
  have hC_big_U : C_big ⊆ U_int := fun _ hw => hclWmid_U hw
  obtain ⟨g₁', hg₁'_sm, hg₁'_morse, hg₁'_eq_Cbig, hg₁'_close⟩ :=
    exists_morse_approx_manifold hf₀_sm hC_big_closed hU_int_open hC_big_U hf₀_morse_U hε_cont hε_pos
  have hg₁'_reg_C : ∀ w ∈ C_int, ¬ IsCriticalPt 5 g₁' w := by
    intro w hw
    have hw_Wmid : w ∈ (Subtype.val ⁻¹' W_mid : Set (CappedInterior U)) := hC_Wmid hw
    have hev : g₁' =ᶠ[𝓝 w] (cappedHeight U ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [(hW_mid_open.preimage continuous_subtype_val).mem_nhds hw_Wmid] with z hz
      rw [hg₁'_eq_Cbig (subset_closure hz)]
      exact hf₀_collar z.1 (hclWmid_U (subset_closure hz))
    rw [isCriticalPt_congr_of_eventuallyEq hev]
    exact not_isCriticalPt_cappedHeight_interior U w
  -- Step 2: Distinct critical values while keeping `C_int` completely fixed!
  obtain ⟨g, hg_sm, hg_morse, hg_crit_eq, hg_eq_C, hg_close, hg_inj⟩ :=
    exists_morse_distinct_critical_values_rel hg₁'_sm hg₁'_morse hC_int_closed hg₁'_reg_C
      hε_cont hε_pos
  -- Step 3: Extend `g` to `CappedCylinder U` by `cappedHeight U` on `∂`.
  let f : CappedCylinder U → ℝ := fun w =>
    if hw : w ∈ CappedInterior U then g ⟨w, hw⟩ else (w.1.2 : ℝ)
  have hf_eq_g : (f ∘ Subtype.val : CappedInterior U → ℝ) = g := by
    ext w
    simp [f, w.2]
  have hf_C : ∀ w ∈ C_collar, f w = (w.1.2 : ℝ) := by
    intro w hwC
    by_cases hw : w ∈ CappedInterior U
    · simp only [f, dite_eq_left hw]
      have h1 : g ⟨w, hw⟩ = g₁' ⟨w, hw⟩ := hg_eq_C hwC
      have h2 : g₁' ⟨w, hw⟩ = f₀ w := hg₁'_eq_Cbig (subset_closure (hC_Wmid hwC))
      rw [h1, h2, hf₀_collar w (hC_U hwC)]
    · simp [f, hw]
  have hf_V : ContMDiffOn ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f V_collar := by
    refine (contMDiff_cappedHeight_cylinder hU).contMDiffOn.congr fun w hw => ?_
    exact hf_C w (hV_C hw)
  have hf_cyl_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_cappedCylinder_of_interior_and_collar hU hV_open hbdry_V hf_V (hf_eq_g ▸ hg_sm)
  refine ⟨f, hf_cyl_sm.continuous, hf_cyl_sm, ?_, ?_, hf_C, ?_, hf_eq_g ▸ hg_sm,
    hf_eq_g ▸ hg_morse, hf_eq_g ▸ hg_inj, ?_, ?_⟩
  · intro x
    have hmem : cappedBottom U x ∈ C_collar := hV_C (hbdry_V (Or.inl ⟨x, rfl⟩))
    rw [hf_C _ hmem]
    rfl
  · intro u
    have hmem : cappedTop U u ∈ C_collar := hV_C (hbdry_V (Or.inr ⟨u, rfl⟩))
    rw [hf_C _ hmem]
    rfl
  · intro w
    rw [show f w.1 = g w by simp [f, w.2]]
    have h1 := hg_close w
    have h2 := hg₁'_close w
    have hε_le : ε w ≤ min (f₀ w.1) (1 - f₀ w.1) / 4 := min_le_right _ _
    have hdist : |g w - f₀ w.1| < min (f₀ w.1) (1 - f₀ w.1) / 2 := by
      calc |g w - f₀ w.1|
          = |(g w - g₁' w) + (g₁' w - f₀ w.1)| := by ring_nf
        _ ≤ |g w - g₁' w| + |g₁' w - f₀ w.1| := abs_add_le _ _
        _ < ε w + ε w := add_lt_add h1 h2
        _ ≤ min (f₀ w.1) (1 - f₀ w.1) / 4 + min (f₀ w.1) (1 - f₀ w.1) / 4 := add_le_add hε_le hε_le
        _ = min (f₀ w.1) (1 - f₀ w.1) / 2 := by ring
    rw [abs_lt] at hdist
    have hm1 : min (f₀ w.1) (1 - f₀ w.1) ≤ f₀ w.1 := min_le_left _ _
    have hm2 : min (f₀ w.1) (1 - f₀ w.1) ≤ 1 - f₀ w.1 := min_le_right _ _
    have hb := hf₀_int_bounds w
    exact ⟨by linarith, by linarith⟩
  · intro w hwV
    rw [hf_eq_g]
    have hwC : w ∈ C_int := hV_C hwV
    have hcrit_iff : IsCriticalPt 5 g w ↔ IsCriticalPt 5 g₁' w := by
      have h := Set.ext_iff.mp hg_crit_eq w
      simpa using h
    rw [hcrit_iff]
    exact hg₁'_reg_C w hwC
  · intro w
    by_cases hw : w ∈ CappedInterior U
    · let w' : CappedInterior U := ⟨w, hw⟩
      rw [show f w = g w' by simp only [f, dite_eq_left hw]; rfl]
      have h1 := hg_close w'
      have h2 := hg₁'_close w'
      have hε_le : ε w' ≤ η / 2 := min_le_left _ _
      calc |g w' - f₀ w|
          = |(g w' - g₁' w') + (g₁' w' - f₀ w)| := by ring_nf
        _ ≤ |g w' - g₁' w'| + |g₁' w' - f₀ w| := abs_add_le _ _
        _ < ε w' + ε w' := add_lt_add h1 h2
        _ ≤ η / 2 + η / 2 := add_le_add hε_le hε_le
        _ = η := add_halves η
    · have hw_bdry : w ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        rw [cappedInterior_eq_compl_ends] at hw
        exact not_not.mp hw
      have hwC : w ∈ C_collar := hV_C (hbdry_V hw_bdry)
      rw [hf_C w hwC, hf₀_collar w (hC_U hwC), sub_self, abs_zero]
      exact hη

/-- **Controlled Smooth Morse Cobordism Function on `CappedCylinder U`**:
For ANY smooth cobordism function `f₀ : CappedCylinder U → ℝ` agreeing with the linear collar
height `w.1.2` on `{w | (w.1.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (w.1.2 : ℝ)}` and mapping
`CappedInterior U` into `(0, 1)` (in particular, any bump-perturbed height function or smooth
cobordism function with linear collars), and any `η > 0`, there exists `f : CappedCylinder U → ℝ`
satisfying:
(a) `∀ x : P, f (cappedBottom U x) = 0` and `∀ u : U, f (cappedTop U u) = 1`;
(b) `f` agrees identically with `w.1.2` on `{w | (w.1.2 : ℝ) < 1 / 4}` AND on
    `{w | 3 / 4 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U}` (in fact on `{w | w.1.2 ≤ 1/4 ∨ 3/4 ≤ w.1.2}`),
    is `C^∞` up to the boundary, and has ZERO critical points on that collar;
(c) `0 < f w.1 ∧ f w.1 < 1` for all `w : CappedInterior U`;
(d) `ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ)`;
(e) `IsMorse 5 (f ∘ Subtype.val)` with pairwise distinct critical values and `|f w - f₀ w| < η`. -/
theorem exists_smooth_morse_cobordism_on_cappedCylinder
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    {f₀ : CappedCylinder U → ℝ}
    (hf₀_collar : ∀ w : CappedCylinder U,
      (w.1.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (w.1.2 : ℝ) → f₀ w = (w.1.2 : ℝ))
    (hf₀_int_bounds : ∀ w : CappedInterior U, 0 < f₀ w.1 ∧ f₀ w.1 < 1)
    (hf₀_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f₀ ∘ Subtype.val : CappedInterior U → ℝ))
    {η : ℝ} (hη : 0 < η) :
    let _ := cappedChartedSpace hU
    ∃ f : CappedCylinder U → ℝ,
      Continuous f ∧
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x : P, f (cappedBottom U x) = 0) ∧
      (∀ u : U, f (cappedTop U u) = 1) ∧
      (∀ w : CappedCylinder U, (w.1.2 : ℝ) < 1 / 4 → f w = (w.1.2 : ℝ)) ∧
      (∀ w : CappedCylinder U, 3 / 4 < (w.1.2 : ℝ) → w.1.1 ∈ U → f w = (w.1.2 : ℝ)) ∧
      (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (f ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w} ∧
      (∀ w : CappedInterior U,
        (w.1.1.2 : ℝ) < 1 / 4 ∨ 3 / 4 < (w.1.1.2 : ℝ) →
        ¬ IsCriticalPt 5 (f ∘ Subtype.val) w) ∧
      (∀ w : CappedCylinder U, |f w - f₀ w| < η) := by
  intro _
  let C_col : Set (CappedCylinder U) := {w | (w.1.2 : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (w.1.2 : ℝ)}
  let V_col : Set (CappedCylinder U) := {w | (w.1.2 : ℝ) < 1 / 4 ∨ 3 / 4 < (w.1.2 : ℝ)}
  let U_col : Set (CappedCylinder U) := {w | (w.1.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (w.1.2 : ℝ)}
  have hht : Continuous (cappedHeight U) := continuous_cappedHeight U
  have hC_closed : IsClosed C_col :=
    (isClosed_le hht continuous_const).union (isClosed_le continuous_const hht)
  have hV_open : IsOpen V_col :=
    (isOpen_lt hht continuous_const).union (isOpen_lt continuous_const hht)
  have hU_open : IsOpen U_col :=
    (isOpen_lt hht continuous_const).union (isOpen_lt continuous_const hht)
  have hbdry_V : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V_col := by
    rintro w (⟨x, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl (by change (0 : ℝ) < 1 / 4; norm_num)
    · exact Or.inr (by change (3 : ℝ) / 4 < 1; norm_num)
  have hV_C : V_col ⊆ C_col := fun w hw => hw.imp le_of_lt le_of_lt
  have hC_U : C_col ⊆ U_col := fun w hw => hw.imp (fun h => by linarith) (fun h => by linarith)
  obtain ⟨f, hf_cont, hf_cyl_sm, hf_bot, hf_top, hf_C, hf_bounds, hf_int_sm, hf_morse, hf_inj,
    hf_reg_V, hf_close⟩ :=
    exists_morse_cobordism_approx_on_cappedCylinder hU hC_closed hV_open hU_open hbdry_V hV_C hC_U
      hf₀_collar hf₀_int_bounds hf₀_sm hη
  refine ⟨f, hf_cont, hf_cyl_sm, hf_bot, hf_top,
    fun w hw => hf_C w (Or.inl hw.le),
    fun w hw _ => hf_C w (Or.inr hw.le),
    hf_bounds, hf_int_sm, hf_morse, hf_inj,
    fun w hw => hf_reg_V w hw, hf_close⟩

/-- **Compact Finiteness of Critical Points on `CappedCylinder U`**:
For any `f : CappedCylinder U → ℝ` that is `C^∞` and Morse on `CappedInterior U` with no critical
points in an open collar neighborhood `V_collar` of `∂(CappedCylinder U)`, the critical points of
`f` lying inside ANY compact subset `K ⊆ CappedCylinder U` form a **FINITE** set. -/
theorem criticalPoints_inter_compact_cappedCylinder_finite
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P}
    {f : CappedCylinder U → ℝ}
    (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hf_morse : IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ))
    {V_collar : Set (CappedCylinder U)} (hV_open : IsOpen V_collar)
    (hV_bdry : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V_collar)
    (hf_reg_V : ∀ w : CappedInterior U, w.1 ∈ V_collar →
      ¬ IsCriticalPt 5 (f ∘ Subtype.val) w)
    {K : Set (CappedCylinder U)} (hK : IsCompact K) :
    {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w ∧ w.1 ∈ K}.Finite := by
  let K_int_cyl : Set (CappedCylinder U) := K \ V_collar
  have hK_diff : IsCompact K_int_cyl := hK.diff hV_open
  let K_int : Set (CappedInterior U) := Subtype.val ⁻¹' K_int_cyl
  have hK_int_compact : IsCompact K_int := by
    rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
    have himg : (Subtype.val : CappedInterior U → CappedCylinder U) '' K_int = K_int_cyl := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz
        have hz_int : z ∈ CappedInterior U := by
          rw [cappedInterior_eq_compl_ends]
          intro hmem
          exact hz.2 (hV_bdry hmem)
        exact ⟨⟨z, hz_int⟩, hz, rfl⟩
    rw [himg]
    exact hK_diff
  have hfin := criticalPoints_inter_compact_finite (hf_sm.of_le (by norm_num)) hK_int_compact
    (hf_morse.mono (subset_univ _))
  refine hfin.subset fun w hw => ?_
  refine ⟨⟨hw.2, fun hwV => hf_reg_V w hwV hw.1⟩, hw.1⟩

/-- **Control-Slab Finiteness of Critical Points**:
For any `ProperControlMapWitness` `Wctrl` on `CappedCylinder U`, any `f : CappedCylinder U → ℝ`
that is `C^∞` and Morse on `CappedInterior U` with no critical points in an open collar
neighborhood `V_collar` of `∂(CappedCylinder U)`, and EVERY `R : ℝ`, the set
`{w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w ∧ (Wctrl.r w.1).1 ≤ R}` is **FINITE**! -/
theorem criticalPoints_in_control_slab_finite
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {f : CappedCylinder U → ℝ}
    (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hf_morse : IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ))
    {V_collar : Set (CappedCylinder U)} (hV_open : IsOpen V_collar)
    (hV_bdry : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V_collar)
    (hf_reg_V : ∀ w : CappedInterior U, w.1 ∈ V_collar →
      ¬ IsCriticalPt 5 (f ∘ Subtype.val) w)
    (R : ℝ) :
    {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w ∧ (Wctrl.r w.1).1 ≤ R}.Finite :=
  criticalPoints_inter_compact_cappedCylinder_finite hf_sm hf_morse hV_open hV_bdry hf_reg_V
    (isCompact_sublevel_of_proper_halfLine Wctrl.continuous_r Wctrl.proper_r R)

end SmoothControlAndMorseCobordism

/-! ## Part 3: Smooth Regular Level Sets `M_c = f⁻¹(c)` Are Smooth 4-Manifolds -/

section RegularLevelSets

/-- Coordinate projection `Euc 5 →L[ℝ] Euc4` dropping coordinate `j : Fin 5`. -/
def dropCoord5 (j : Fin 5) : Euc 5 →L[ℝ] Euc4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (fun i : Fin 4 => y (j.succAbove i))
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

/-- Coordinate insertion `Euc4 →L[ℝ] Euc 5` placing `0` at index `j : Fin 5`. -/
def insertZero5 (j : Fin 5) : Euc4 →L[ℝ] Euc 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) (0 : ℝ) (fun i : Fin 4 => u i))
      map_add' := fun u v => by
        ext k
        induction k using j.succAboveCases with
        | x =>
          change j.insertNth (α := fun _ => ℝ) 0 (fun i => u i + v i) j =
            j.insertNth (α := fun _ => ℝ) 0 (fun i => u i) j +
            j.insertNth (α := fun _ => ℝ) 0 (fun i => v i) j
          simp
        | p i =>
          change j.insertNth (α := fun _ => ℝ) 0 (fun m => u m + v m) (j.succAbove i) =
            j.insertNth (α := fun _ => ℝ) 0 (fun m => u m) (j.succAbove i) +
            j.insertNth (α := fun _ => ℝ) 0 (fun m => v m) (j.succAbove i)
          simp
      map_smul' := fun a u => by
        ext k
        induction k using j.succAboveCases with
        | x =>
          change j.insertNth (α := fun _ => ℝ) 0 (fun i => a * u i) j =
            a * j.insertNth (α := fun _ => ℝ) 0 (fun i => u i) j
          simp
        | p i =>
          change j.insertNth (α := fun _ => ℝ) 0 (fun m => a * u m) (j.succAbove i) =
            a * j.insertNth (α := fun _ => ℝ) 0 (fun m => u m) (j.succAbove i)
          simp }

lemma dropCoord5_insertZero5 (j : Fin 5) (u : Euc4) :
    dropCoord5 j (insertZero5 j u) = u := by
  ext i
  change j.insertNth (α := fun _ => ℝ) (0 : ℝ) (fun k : Fin 4 => u k) (j.succAbove i) = u i
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j (0 : ℝ) (fun k : Fin 4 => u k) i

lemma dropCoord5_single (j : Fin 5) :
    dropCoord5 j (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  ext i
  change (EuclideanSpace.single j (1 : ℝ)) (j.succAbove i) = 0
  simp [EuclideanSpace.single, Fin.succAbove_ne j i]

lemma eq_insertZero5_add_single (j : Fin 5) (v : Euc 5) :
    v = insertZero5 j (dropCoord5 j v) + (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  induction k using j.succAboveCases with
  | x =>
    change v j = j.insertNth (α := fun _ => ℝ) (0 : ℝ) (fun i : Fin 4 => v (j.succAbove i)) j +
      v j * (EuclideanSpace.single j (1 : ℝ)) j
    rw [Fin.insertNth_apply_same (α := fun _ => ℝ)]
    simp [EuclideanSpace.single]
  | p i =>
    change v (j.succAbove i) =
      j.insertNth (α := fun _ => ℝ) (0 : ℝ) (fun m : Fin 4 => v (j.succAbove m)) (j.succAbove i) +
      v j * (EuclideanSpace.single j (1 : ℝ)) (j.succAbove i)
    rw [Fin.insertNth_apply_succAbove (α := fun _ => ℝ)]
    simp [EuclideanSpace.single, Fin.succAbove_ne j i]

/-- Explicit continuous linear equivalence `(dropCoord5 j, L) : Euc 5 ≃L[ℝ] Euc4 × ℝ` whenever
`L (e_j) ≠ 0`. -/
def submersionLinearEquiv (j : Fin 5) (L : Euc 5 →L[ℝ] ℝ)
    (hL : L (EuclideanSpace.single j (1 : ℝ)) ≠ 0) : Euc 5 ≃L[ℝ] (Euc4 × ℝ) :=
  let α : ℝ := L (EuclideanSpace.single j (1 : ℝ))
  let invMap : (Euc4 × ℝ) →ₗ[ℝ] Euc 5 :=
    { toFun := fun p =>
        insertZero5 j p.1 + (α⁻¹ * (p.2 - L (insertZero5 j p.1))) • EuclideanSpace.single j (1 : ℝ)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        have hscal : α⁻¹ * (p.2 + q.2 - (L (insertZero5 j p.1) + L (insertZero5 j q.1))) =
            α⁻¹ * (p.2 - L (insertZero5 j p.1)) + α⁻¹ * (q.2 - L (insertZero5 j q.1)) := by ring
        rw [hscal, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_eq_mul]
        have hscal : α⁻¹ * (c * p.2 - c * L (insertZero5 j p.1)) =
            c * (α⁻¹ * (p.2 - L (insertZero5 j p.1))) := by ring
        rw [hscal, smul_add, mul_smul] }
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (dropCoord5 j v, L v)
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp
      invFun := invMap
      left_inv := fun v => by
        change insertZero5 j (dropCoord5 j v) +
          (α⁻¹ * (L v - L (insertZero5 j (dropCoord5 j v)))) •
            EuclideanSpace.single j (1 : ℝ) = v
        have hLv : L v = L (insertZero5 j (dropCoord5 j v)) + v j * α := by
          conv_lhs => rw [eq_insertZero5_add_single j v]
          simp [α, smul_eq_mul]
        have hcoeff : α⁻¹ * (L v - L (insertZero5 j (dropCoord5 j v))) = v j := by
          rw [hLv]
          have : L (insertZero5 j (dropCoord5 j v)) + v j * α -
              L (insertZero5 j (dropCoord5 j v)) = v j * α := by ring
          rw [this, mul_comm α⁻¹, mul_assoc, mul_inv_cancel₀ hL, mul_one]
        rw [hcoeff]
        exact (eq_insertZero5_add_single j v).symm
      right_inv := fun p => by
        change (dropCoord5 j (insertZero5 j p.1 +
            (α⁻¹ * (p.2 - L (insertZero5 j p.1))) • EuclideanSpace.single j (1 : ℝ)),
          L (insertZero5 j p.1 +
            (α⁻¹ * (p.2 - L (insertZero5 j p.1))) • EuclideanSpace.single j (1 : ℝ))) = p
        apply Prod.ext
        · simp [dropCoord5_insertZero5, dropCoord5_single]
        · simp only [map_add, map_smul, smul_eq_mul]
          change L (insertZero5 j p.1) + α⁻¹ * (p.2 - L (insertZero5 j p.1)) * α = p.2
          rw [mul_assoc, mul_comm (p.2 - L (insertZero5 j p.1)) α, ← mul_assoc,
            inv_mul_cancel₀ hL, one_mul]
          ring }

private lemma exists_coord_fderiv_ne_zero {n : ℕ} {L : Euc n →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ j : Fin n, L (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
  by_contra h
  push Not at h
  apply hL
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hv, map_sum]
  exact Finset.sum_eq_zero fun j _ => by simp [h j]

/-- Internal slice-chart data at a point `p` of a regular level set `{x : X // g x = c}`. -/
private structure LevelSliceChartData {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 5) X]
    (g : X → ℝ) (c : ℝ) (p : {x : X // g x = c}) where
  eX : OpenPartialHomeomorph X (Euc 5)
  heX : eX ∈ atlas (Euc 5) X
  ph : OpenPartialHomeomorph (Euc 5) (Euc4 × ℝ)
  hph_sub : ph.source ⊆ eX.target
  hph_cd : ContDiffOn ℝ ∞ ph ph.source
  hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target
  hph_snd : ∀ y ∈ ph.source, (ph y).2 = g (eX.symm y)
  hp_src : p.1 ∈ (eX.trans ph).source
  chart : OpenPartialHomeomorph {x : X // g x = c} Euc4
  hchart_src : chart.source = Subtype.val ⁻¹' (eX.trans ph).source
  hchart_tgt : chart.target = {u : Euc4 | (u, c) ∈ ph.target}
  hchart_toFun : ∀ x ∈ chart.source, chart x = (ph (eX x.1)).1
  hchart_symm : ∀ u ∈ chart.target, (chart.symm u).1 = eX.symm (ph.symm (u, c))

/-- Construct an Implicit-Function-Theorem slice chart at any point `p` of a regular level set
`{x : X // g x = c}` of a `C^∞` function `g : X → ℝ` on a smooth 5-manifold `X`. -/
private def mkLevelSliceChartData {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 5) X]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    (p : {x : X // g x = c}) : LevelSliceChartData g c p := by
  classical
  let eX : OpenPartialHomeomorph X (Euc 5) := chartAt (Euc 5) p.1
  have heX_atlas : eX ∈ atlas (Euc 5) X := chart_mem_atlas (Euc 5) p.1
  have heX_max : eX ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X :=
    IsManifold.chart_mem_maximalAtlas p.1
  have hp_eX : p.1 ∈ eX.source := mem_chart_source (Euc 5) p.1
  let y₀ : Euc 5 := eX p.1
  have hy₀_tgt : y₀ ∈ eX.target := eX.map_source hp_eX
  let h : Euc 5 → ℝ := g ∘ eX.symm
  have hh_cd : ContDiffOn ℝ ∞ h eX.target := contDiffOn_comp_chart_symm le_rfl heX_max hg
  have hh_ne : fderiv ℝ h y₀ ≠ 0 := by
    intro h0
    exact hreg p.1 p.2
      ((isCriticalPt_iff_chart heX_max hp_eX ((hg p.1).of_le (by norm_num))).mpr h0)
  have hex_j := exists_coord_fderiv_ne_zero hh_ne
  let j : Fin 5 := hex_j.choose
  have hj : fderiv ℝ h y₀ (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := hex_j.choose_spec
  let Φ : Euc 5 → Euc4 × ℝ := fun y => (dropCoord5 j y, h y)
  have hΦ_cd : ContDiffOn ℝ ∞ Φ eX.target := (dropCoord5 j).contDiff.contDiffOn.prodMk hh_cd
  have hΦ_cd_at : ContDiffAt ℝ ∞ Φ y₀ := hΦ_cd.contDiffAt (eX.open_target.mem_nhds hy₀_tgt)
  let L : Euc 5 ≃L[ℝ] (Euc4 × ℝ) := submersionLinearEquiv j (fderiv ℝ h y₀) hj
  have hΦ_fd : HasFDerivAt Φ (L : Euc 5 →L[ℝ] Euc4 × ℝ) y₀ := by
    have hh_fd : HasFDerivAt h (fderiv ℝ h y₀) y₀ :=
      ((hh_cd.contDiffAt (eX.open_target.mem_nhds hy₀_tgt)).differentiableAt (by simp)).hasFDerivAt
    have hprod := (dropCoord5 j).hasFDerivAt.prodMk hh_fd
    convert hprod using 1
    exact ContinuousLinearMap.ext fun _ => rfl
  let ph₀ : OpenPartialHomeomorph (Euc 5) (Euc4 × ℝ) :=
    hΦ_cd_at.toOpenPartialHomeomorph Φ hΦ_fd (by simp)
  have hΦ_df_cont : ContinuousOn (fderiv ℝ Φ) eX.target :=
    (hΦ_cd.fderiv_of_isOpen eX.open_target (m := 0) (by simp)).continuousOn
  let U_reg : Set (Euc 5) := {y ∈ eX.target | Function.Bijective (fderiv ℝ Φ y)}
  have hU_reg_open : IsOpen U_reg := isOpen_bijective_clm_on eX.open_target hΦ_df_cont
  let V₀ : Set (Euc 5) := ph₀.source ∩ U_reg
  have hV₀_open : IsOpen V₀ := ph₀.open_source.inter hU_reg_open
  have hy₀_V₀ : y₀ ∈ V₀ :=
    ⟨hΦ_cd_at.mem_toOpenPartialHomeomorph_source hΦ_fd (by simp),
      hy₀_tgt, by rw [hΦ_fd.fderiv]; exact L.bijective⟩
  let ph : OpenPartialHomeomorph (Euc 5) (Euc4 × ℝ) := ph₀.restrOpen V₀ hV₀_open
  have hph_src : ph.source = V₀ := Set.inter_eq_right.mpr Set.inter_subset_left
  have hph_sub : ph.source ⊆ eX.target := by
    rw [hph_src]
    exact fun _ hy => hy.2.1
  have hph_apply : ∀ y, ph y = Φ y := fun _ => rfl
  have hph_cd : ContDiffOn ℝ ∞ ph ph.source := hΦ_cd.mono hph_sub
  have hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target := by
    intro z hz
    have hy_src : ph.symm z ∈ ph.source := ph.map_target hz
    rw [hph_src] at hy_src
    have hy_cd : ContDiffAt ℝ ∞ ph (ph.symm z) :=
      hΦ_cd.contDiffAt (eX.open_target.mem_nhds hy_src.2.1)
    let Lz : Euc 5 ≃L[ℝ] (Euc4 × ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ Φ (ph.symm z)).toLinearMap hy_src.2.2).toContinuousLinearEquiv
    have hLz_fd : HasFDerivAt ph (Lz : Euc 5 →L[ℝ] Euc4 × ℝ) (ph.symm z) := by
      have hLeq : (Lz : Euc 5 →L[ℝ] Euc4 × ℝ) = fderiv ℝ Φ (ph.symm z) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hy_cd.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hz hLz_fd hy_cd).contDiffWithinAt
  have hph_snd : ∀ y ∈ ph.source, (ph y).2 = g (eX.symm y) := fun _ _ => rfl
  let e_amb : OpenPartialHomeomorph X (Euc4 × ℝ) := eX.trans ph
  have he_amb_tgt : e_amb.target = ph.target := by
    ext z
    simp only [e_amb, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage,
      and_iff_left_iff_imp]
    intro hz
    exact hph_sub (ph.map_target hz)
  have hp_src : p.1 ∈ e_amb.source := ⟨hp_eX, by rw [hph_src]; exact hy₀_V₀⟩
  have hmem_level : ∀ u : Euc4, (u, c) ∈ ph.target → g (eX.symm (ph.symm (u, c))) = c := by
    intro u hu
    have h1 := hph_snd (ph.symm (u, c)) (ph.map_target hu)
    rw [ph.right_inv hu] at h1
    exact h1.symm
  let chart : OpenPartialHomeomorph {x : X // g x = c} Euc4 :=
    { toFun := fun x => (ph (eX x.1)).1
      invFun := fun u =>
        if hu : (u, c) ∈ ph.target then ⟨eX.symm (ph.symm (u, c)), hmem_level u hu⟩ else p
      source := Subtype.val ⁻¹' e_amb.source
      target := {u : Euc4 | (u, c) ∈ ph.target}
      map_source' := fun x hx => by
        have hx_eX : x.1 ∈ eX.source := hx.1
        have hx_ph : eX x.1 ∈ ph.source := hx.2
        have h2 : (ph (eX x.1)).2 = c := by
          rw [hph_snd (eX x.1) hx_ph, eX.left_inv hx_eX, x.2]
        have hpair : ((ph (eX x.1)).1, c) = ph (eX x.1) := Prod.ext rfl h2.symm
        change ((ph (eX x.1)).1, c) ∈ ph.target
        rw [hpair]
        exact ph.map_source hx_ph
      map_target' := fun u hu => by
        have hu0 : (u, c) ∈ ph.target := hu
        change (if hu' : (u, c) ∈ ph.target then
            (⟨eX.symm (ph.symm (u, c)), hmem_level u hu'⟩ : {x : X // g x = c}) else p).1 ∈
          e_amb.source
        rw [dite_eq_left hu0]
        have hy : ph.symm (u, c) ∈ ph.source := ph.map_target hu0
        refine ⟨eX.map_target (hph_sub hy), ?_⟩
        change eX (eX.symm (ph.symm (u, c))) ∈ ph.source
        rwa [eX.right_inv (hph_sub hy)]
      left_inv' := fun x hx => by
        have hx_eX : x.1 ∈ eX.source := hx.1
        have hx_ph : eX x.1 ∈ ph.source := hx.2
        have h2 : (ph (eX x.1)).2 = c := by
          rw [hph_snd (eX x.1) hx_ph, eX.left_inv hx_eX, x.2]
        have hpair : ((ph (eX x.1)).1, c) = ph (eX x.1) := Prod.ext rfl h2.symm
        have hu : ((ph (eX x.1)).1, c) ∈ ph.target := by rw [hpair]; exact ph.map_source hx_ph
        apply Subtype.ext
        change (if hu' : ((ph (eX x.1)).1, c) ∈ ph.target then
            (⟨eX.symm (ph.symm ((ph (eX x.1)).1, c)), hmem_level _ hu'⟩ : {x : X // g x = c})
          else p).1 = x.1
        rw [dite_eq_left hu]
        change eX.symm (ph.symm ((ph (eX x.1)).1, c)) = x.1
        rw [hpair, ph.left_inv hx_ph, eX.left_inv hx_eX]
      right_inv' := fun u hu => by
        have hu0 : (u, c) ∈ ph.target := hu
        change (ph (eX (if hu' : (u, c) ∈ ph.target then
            (⟨eX.symm (ph.symm (u, c)), hmem_level u hu'⟩ : {x : X // g x = c}) else p).1)).1 = u
        rw [dite_eq_left hu0]
        have hy : ph.symm (u, c) ∈ ph.source := ph.map_target hu0
        change (ph (eX (eX.symm (ph.symm (u, c))))).1 = u
        rw [eX.right_inv (hph_sub hy), ph.right_inv hu0]
      open_source := e_amb.open_source.preimage continuous_subtype_val
      open_target := ph.open_target.preimage (continuous_id.prodMk continuous_const)
      continuousOn_toFun :=
        continuous_fst.comp_continuousOn
          (e_amb.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        have hcont_raw : Continuous (fun u : {u : Euc4 // (u, c) ∈ ph.target} =>
            eX.symm (ph.symm (u.1, c))) :=
          eX.symm.continuousOn.comp_continuous
            (ph.symm.continuousOn.comp_continuous
              (continuous_subtype_val.prodMk continuous_const) (fun u => u.2))
            (fun u => hph_sub (ph.map_target u.2))
        refine hcont_raw.congr fun u => ?_
        have hu0 : (u.1, c) ∈ ph.target := u.2
        change eX.symm (ph.symm (u.1, c)) =
          (if hu : (u.1, c) ∈ ph.target then
            (⟨eX.symm (ph.symm (u.1, c)), hmem_level u.1 hu⟩ : {x : X // g x = c}) else p).1
        rw [dite_eq_left hu0] }
  exact
    { eX := eX
      heX := heX_atlas
      ph := ph
      hph_sub := hph_sub
      hph_cd := hph_cd
      hph_symm_cd := hph_symm_cd
      hph_snd := hph_snd
      hp_src := hp_src
      chart := chart
      hchart_src := rfl
      hchart_tgt := rfl
      hchart_toFun := fun _ _ => rfl
      hchart_symm := fun u hu => by
        have hu0 : (u, c) ∈ ph.target := hu
        change (if hu' : (u, c) ∈ ph.target then
            (⟨eX.symm (ph.symm (u, c)), hmem_level u hu'⟩ : {x : X // g x = c}) else p).1 = _
        rw [dite_eq_left hu0] }

/-- Canonical `ChartedSpace Euc4` atlas on a regular level set `{x : X // g x = c}` built via the
Implicit Function Theorem. -/
@[instance_reducible]
def regularLevelChartedSpace {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 5) X]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x) :
    ChartedSpace Euc4 {x : X // g x = c} where
  atlas := Set.range fun p : {x : X // g x = c} => (mkLevelSliceChartData hg hreg p).chart
  chartAt p := (mkLevelSliceChartData hg hreg p).chart
  mem_chart_source p := by
    rw [(mkLevelSliceChartData hg hreg p).hchart_src]
    exact (mkLevelSliceChartData hg hreg p).hp_src
  chart_mem_atlas p := ⟨p, rfl⟩

/-- **Regular Level Set Smooth 4-Manifold Theorem (`regular_level_is_smooth_4manifold`)**:
For ANY `C^∞` function `g : X → ℝ` on a smooth, metrizable, second-countable 5-manifold `X` and
any regular value `c : ℝ`, the level set `M_c := {x : X // g x = c}` equipped with
`regularLevelChartedSpace hg hreg` is a smooth, metrizable, second-countable 4-manifold
(`IsManifold (𝓘(ℝ, Euc4)) ∞ M_c`), and its inclusion `Subtype.val : M_c → X` is `C^∞`. -/
theorem regular_level_is_smooth_4manifold
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x) :
    let _ := regularLevelChartedSpace hg hreg
    IsManifold (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) := by
  intro _
  have hman : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} := by
    refine { compatible := ?_ }
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    have hdir : ∀ (a b : {x : X // g x = c}),
        let da := mkLevelSliceChartData hg hreg a
        let db := mkLevelSliceChartData hg hreg b
        ContDiffOn ℝ ∞ (db.chart ∘ da.chart.symm) (da.chart.symm ≫ₕ db.chart).source := by
      intro a b
      let da := mkLevelSliceChartData hg hreg a
      let db := mkLevelSliceChartData hg hreg b
      have htrans_X : ContDiffOn ℝ ∞ (db.eX ∘ da.eX.symm) (da.eX.symm ≫ₕ db.eX).source := by
        have hcomp := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc 5)))
          da.heX db.heX
        simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
      let S : Set Euc4 := (da.chart.symm ≫ₕ db.chart).source
      let F : Euc4 → Euc4 := fun u =>
        (db.ph ((db.eX ∘ da.eX.symm) (da.ph.symm (u, c)))).1
      have hstep1 : ContDiffOn ℝ ∞ (fun u : Euc4 => da.ph.symm (u, c)) S :=
        da.hph_symm_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun u hu => by
          have hu_tgt : u ∈ da.chart.target := hu.1
          rwa [da.hchart_tgt] at hu_tgt
      have hstep2 : ContDiffOn ℝ ∞ (fun u : Euc4 => (db.eX ∘ da.eX.symm) (da.ph.symm (u, c))) S :=
        htrans_X.comp hstep1 fun u hu => by
          have hu_tgt : u ∈ da.chart.target := hu.1
          have hu_tgt' : (u, c) ∈ da.ph.target := by rwa [da.hchart_tgt] at hu_tgt
          have hu_src : da.chart.symm u ∈ db.chart.source := hu.2
          rw [db.hchart_src] at hu_src
          have hsymm_eq : (da.chart.symm u).1 = da.eX.symm (da.ph.symm (u, c)) :=
            da.hchart_symm u hu_tgt
          refine ⟨da.hph_sub (da.ph.map_target hu_tgt'), ?_⟩
          simpa [hsymm_eq] using hu_src.1
      have hstep3 : ContDiffOn ℝ ∞ F S :=
        contDiff_fst.comp_contDiffOn
          (db.hph_cd.comp hstep2 fun u hu => by
            have hu_tgt : u ∈ da.chart.target := hu.1
            have hu_src : da.chart.symm u ∈ db.chart.source := hu.2
            rw [db.hchart_src] at hu_src
            have hsymm_eq : (da.chart.symm u).1 = da.eX.symm (da.ph.symm (u, c)) :=
              da.hchart_symm u hu_tgt
            simpa [hsymm_eq] using hu_src.2)
      refine hstep3.congr fun u hu => ?_
      have hu_tgt : u ∈ da.chart.target := hu.1
      have hu_src : da.chart.symm u ∈ db.chart.source := hu.2
      change db.chart (da.chart.symm u) = F u
      rw [db.hchart_toFun (da.chart.symm u) hu_src, da.hchart_symm u hu_tgt]
      rfl
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, Function.comp_def] using hdir p q
    · simpa [contDiffPregroupoid, Function.comp_def] using hdir q p
  refine ⟨hman, ?_⟩
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let dp := mkLevelSliceChartData hg hreg p
  have htrans_X : ContDiffOn ℝ ∞ ((chartAt (Euc 5) p.1) ∘ dp.eX.symm)
      (dp.eX.symm ≫ₕ chartAt (Euc 5) p.1).source := by
    have hcomp := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc 5)))
      dp.heX (chart_mem_atlas (Euc 5) p.1)
    simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
  let F : Euc4 → Euc 5 := fun u =>
    ((chartAt (Euc 5) p.1) ∘ dp.eX.symm) (dp.ph.symm (u, c))
  let u₀ : Euc4 := dp.chart p
  have hu₀_tgt : u₀ ∈ dp.chart.target := dp.chart.map_source (by rw [dp.hchart_src]; exact dp.hp_src)
  have hu₀_tgt' : (u₀, c) ∈ dp.ph.target := by rwa [dp.hchart_tgt] at hu₀_tgt
  have hsymm_p : (dp.chart.symm u₀).1 = p.1 := by
    have hleft := dp.chart.left_inv (by rw [dp.hchart_src]; exact dp.hp_src)
    exact congrArg Subtype.val hleft
  have hsymm_eq : dp.eX.symm (dp.ph.symm (u₀, c)) = p.1 := by
    rw [← dp.hchart_symm u₀ hu₀_tgt, hsymm_p]
  have hy_in : dp.ph.symm (u₀, c) ∈ (dp.eX.symm ≫ₕ chartAt (Euc 5) p.1).source := by
    refine ⟨dp.hph_sub (dp.ph.map_target hu₀_tgt'), ?_⟩
    change dp.eX.symm (dp.ph.symm (u₀, c)) ∈ (chartAt (Euc 5) p.1).source
    rw [hsymm_eq]
    exact mem_chart_source (Euc 5) p.1
  have hF_cd : ContDiffAt ℝ ∞ F u₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun u : Euc4 => dp.ph.symm (u, c)) u₀ :=
      (dp.hph_symm_cd.contDiffAt (dp.ph.open_target.mem_nhds hu₀_tgt')).comp u₀
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have h2 : ContDiffAt ℝ ∞ ((chartAt (Euc 5) p.1) ∘ dp.eX.symm) (dp.ph.symm (u₀, c)) :=
      htrans_X.contDiffAt ((dp.eX.symm ≫ₕ chartAt (Euc 5) p.1).open_source.mem_nhds hy_in)
    have hF_eq : F = ((chartAt (Euc 5) p.1) ∘ dp.eX.symm) ∘ (fun u : Euc4 => dp.ph.symm (u, c)) := rfl
    rw [hF_eq]
    exact h2.comp u₀ h1
  have hcd_within : ContDiffWithinAt ℝ ∞ F (Set.range (𝓘(ℝ, Euc4))) u₀ := hF_cd.contDiffWithinAt
  refine hcd_within.congr_of_eventuallyEq ?_ ?_
  · have hnhd : dp.chart.target ∈ 𝓝[Set.range (𝓘(ℝ, Euc4))] u₀ :=
      nhdsWithin_le_nhds (dp.chart.open_target.mem_nhds hu₀_tgt)
    filter_upwards [hnhd] with u hu
    change (chartAt (Euc 5) p.1) (dp.chart.symm u).1 = F u
    rw [dp.hchart_symm u hu]
    rfl
  · change (chartAt (Euc 5) p.1) (dp.chart.symm u₀).1 = F u₀
    rw [dp.hchart_symm u₀ hu₀_tgt]
    rfl

/-- **Regular Level Sets of `CappedCylinder U` Are Smooth 4-Manifolds**:
Direct instantiation of `regular_level_is_smooth_4manifold` to `X = CappedInterior U`: every
regular level `M_c = {w : CappedInterior U // f w.1 = c}` is a smooth, second-countable,
metrizable 4-manifold (`MetricSpace`, `SecondCountableTopology`, `ChartedSpace Euc4`,
`IsManifold (𝓘(ℝ, Euc4)) ∞`) whose inclusion into `CappedInterior U` is `C^∞`. -/
theorem cappedCylinder_regular_level_smooth_4manifold
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P}
    {f : CappedCylinder U → ℝ}
    (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    {c : ℝ}
    (hreg : ∀ w : CappedInterior U, f w.1 = c → ¬ IsCriticalPt 5 (f ∘ Subtype.val) w) :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // f w.1 = c} :=
      regularLevelChartedSpace (g := f ∘ Subtype.val) hf_sm hreg
    Nonempty (MetricSpace {w : CappedInterior U // f w.1 = c}) ∧
      SecondCountableTopology {w : CappedInterior U // f w.1 = c} ∧
      IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // f w.1 = c} ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞
        (Subtype.val : {w : CappedInterior U // f w.1 = c} → CappedInterior U) := by
  intro _
  obtain ⟨hman, hval⟩ := regular_level_is_smooth_4manifold (g := f ∘ Subtype.val) hf_sm hreg
  exact ⟨⟨inferInstance⟩, inferInstance, hman, hval⟩

end RegularLevelSets

/-! ## Part 4: Morse Index, Local Handle-Attachment Charts & Compact Regular Cobordism Product -/

section MorseIndexAndHandleChart

/-- Reindexing continuous linear equivalence `Euc m ≃L[ℝ] Euc n` along `m = n`. -/
def eucCongr {m n : ℕ} (h : m = n) : Euc m ≃L[ℝ] Euc n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin n => x (i.cast h.symm))
      invFun := fun y => WithLp.toLp 2 (fun i : Fin m => y (i.cast h))
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl
      left_inv := fun x => by ext i; rfl
      right_inv := fun y => by ext i; rfl }

/-- Isometric splitting equivalence `(Euc k × Euc (n - k)) ≃L[ℝ] Euc n` for `k ≤ n`. -/
def eucSplitIso (k n : ℕ) (hk : k ≤ n) : (Euc k × Euc (n - k)) ≃L[ℝ] Euc n :=
  (prodEucIso k (n - k)).trans (eucCongr (Nat.add_sub_of_le hk))

lemma eucSplitIso_norm_sq {k n : ℕ} (hk : k ≤ n) (p : Euc k × Euc (n - k)) :
    ‖eucSplitIso k n hk p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h1 : ‖eucCongr (Nat.add_sub_of_le hk) (prodEucIso k (n - k) p)‖ ^ 2 =
      ‖prodEucIso k (n - k) p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun i _ => i.cast (Nat.add_sub_of_le hk).symm) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨j.cast (Nat.add_sub_of_le hk), Finset.mem_univ _, by ext; simp⟩
    · intro i _
      rfl
  exact h1.trans (prodEucIso_norm_sq p)

lemma morseQuad_eucSplitIso {k n : ℕ} (hk : k ≤ n) (p : Euc k × Euc (n - k)) :
    morseQuad k n (eucSplitIso k n hk p) = morseModel k (n - k) p := by
  rw [← morseQuad_eq_morseModel k (n - k) p]
  unfold morseQuad
  congr 1
  · congr 1
    refine Finset.sum_bij (fun i _ => i.cast (Nat.add_sub_of_le hk).symm) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.cast (Nat.add_sub_of_le hk),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, by ext; simp⟩
    · intro i _; rfl
  · refine Finset.sum_bij (fun i _ => i.cast (Nat.add_sub_of_le hk).symm) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.cast (Nat.add_sub_of_le hk),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩, by ext; simp⟩
    · intro i _; rfl

/-- Bijectivity of `fderiv ℝ (fderiv ℝ h) x₀` implies invertibility of `hessianMatrix h x₀`. -/
lemma hessianMatrix_det_ne_zero_of_bijective {n : ℕ} {h : Euc n → ℝ} {x₀ : Euc n}
    (hh : ContDiffAt ℝ 2 h x₀) (hbij : Function.Bijective (fderiv ℝ (fderiv ℝ h) x₀)) :
    (hessianMatrix h x₀).det ≠ 0 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ h) x₀ :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hentry : ∀ i j : Fin n,
      hessianMatrix h x₀ i j =
        fderiv ℝ (fderiv ℝ h) x₀ (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
    intro i j
    change fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i (1 : ℝ))) x₀
      (EuclideanSpace.single j (1 : ℝ)) = _
    have h0 : HasFDerivAt (fun y => fderiv ℝ h y (EuclideanSpace.single i (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ h) x₀)) x₀ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x₀
        hfd.hasFDerivAt
    simpa using congrArg (fun L : Euc n →L[ℝ] ℝ => L (EuclideanSpace.single j (1 : ℝ))) h0.fderiv
  have hinj : Function.Injective (Matrix.toLin' (hessianMatrix h x₀)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let w : Euc n := WithLp.toLp 2 v
    have hw_eq : w = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [w, EuclideanSpace.single, Pi.single_apply]
    have hHw_zero : fderiv ℝ (fderiv ℝ h) x₀ w = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      have hu : u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
        ext k
        simp [EuclideanSpace.single, Pi.single_apply]
      rw [hu, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      have hrow : fderiv ℝ (fderiv ℝ h) x₀ w (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        have hmul_i : Matrix.mulVec (hessianMatrix h x₀) v i = 0 := by
          have h0 : Matrix.toLin' (hessianMatrix h x₀) v = 0 := hv
          exact congrFun h0 i
        rw [hw_eq, map_sum, FunLike.coe_sum, Finset.sum_apply]
        have hsum_eq : ∑ j : Fin n,
            (fderiv ℝ (fderiv ℝ h) x₀ (v j • EuclideanSpace.single j (1 : ℝ)))
              (EuclideanSpace.single i (1 : ℝ)) = Matrix.mulVec (hessianMatrix h x₀) v i := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_apply, smul_eq_mul, hentry i j, mul_comm]
        rw [hsum_eq, hmul_i]
      rw [hrow, mul_zero]
    have hw0 : w = 0 := hbij.1 (by rw [hHw_zero, map_zero])
    ext i
    exact congrArg (fun z : Euc n => z i) hw0
  have hlin_bij : Function.Bijective (Matrix.toLin' (hessianMatrix h x₀)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hunit : IsUnit (Matrix.toLin' (hessianMatrix h x₀)) :=
    (Module.End.isUnit_iff _).mpr hlin_bij
  have hdet_ne : LinearMap.det (Matrix.toLin' (hessianMatrix h x₀)) ≠ 0 :=
    ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rwa [LinearMap.det_toLin'] at hdet_ne

/-- **Sylvester Law of Inertia / Morse Index Uniqueness**:
For any `C³` function `h : Euc n → ℝ` on an open neighborhood `U₀` of a critical point `x₀`,
if two `C¹` local parametrizations `φ₁, φ₂` around `0 ↦ x₀` with bijective derivatives at `0`
put `h` into standard Morse form `h x₀ + morseQuad k₁ n` and `h x₀ + morseQuad k₂ n`, then
`k₁ = k₂`. -/
lemma morseQuad_index_unique {n : ℕ} {h : Euc n → ℝ} {x₀ : Euc n} {U₀ : Set (Euc n)}
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀) (hh : ContDiffOn ℝ 3 h U₀)
    (hcrit : fderiv ℝ h x₀ = 0)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    {U₁ U₂ : Set (Euc n)} {φ₁ φ₂ : Euc n → Euc n}
    (hU₁ : IsOpen U₁) (h0₁ : (0 : Euc n) ∈ U₁) (hφ₁0 : φ₁ 0 = x₀)
    (hφ₁_cd : ContDiffOn ℝ 1 φ₁ U₁) (hA₁ : Function.Bijective (fderiv ℝ φ₁ 0))
    (hquad₁ : ∀ y ∈ U₁, h (φ₁ y) = h x₀ + morseQuad k₁ n y)
    (hU₂ : IsOpen U₂) (h0₂ : (0 : Euc n) ∈ U₂) (hφ₂0 : φ₂ 0 = x₀)
    (hφ₂_cd : ContDiffOn ℝ 1 φ₂ U₂) (hA₂ : Function.Bijective (fderiv ℝ φ₂ 0))
    (hquad₂ : ∀ y ∈ U₂, h (φ₂ y) = h x₀ + morseQuad k₂ n y) :
    k₁ = k₂ := by
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU₀ x₀ hx₀
  let f₀ : Euc n → ℝ := fun z => h (x₀ + z) - h x₀
  have hshift_maps : Set.MapsTo (fun z : Euc n => x₀ + z) (Metric.ball 0 r) U₀ := by
    intro z hz
    apply hball_sub
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hf₀_c3 : ContDiffOn ℝ (((1 : ℕ) : WithTop ℕ∞) + 2) f₀ (Metric.ball (0 : Euc n) r) := by
    have h3 : (((1 : ℕ) : WithTop ℕ∞) + 2) = 3 := by norm_num
    rw [h3]
    exact (hh.comp (contDiffOn_const.add contDiffOn_id) hshift_maps).sub contDiffOn_const
  have hf₀_0 : f₀ 0 = 0 := by simp [f₀]
  have hf₀_crit : fderiv ℝ f₀ 0 = 0 := by
    have hdiff : HasFDerivAt h (fderiv ℝ h x₀) (x₀ + 0) := by
      rw [add_zero]
      exact ((hh.contDiffAt (hU₀.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
    have htrans : HasFDerivAt (fun z : Euc n => x₀ + z) (ContinuousLinearMap.id ℝ (Euc n)) 0 :=
      (hasFDerivAt_id (0 : Euc n)).const_add x₀
    have hc : HasFDerivAt f₀ ((fderiv ℝ h x₀).comp (ContinuousLinearMap.id ℝ (Euc n))) 0 :=
      (hdiff.comp (0 : Euc n) htrans).sub_const (h x₀)
    rw [hc.fderiv, hcrit, ContinuousLinearMap.zero_comp]
  obtain ⟨H, hH_c1, _, hH_rep, _⟩ :=
    hadamard_quadratic_critical (k := 1) hr_pos hf₀_c3 hf₀_0 hf₀_crit
  let Q : Euc n → ℝ := fun w => ∑ i : Fin n, ∑ j : Fin n, w i * H 0 i j * w j
  have hQ_eq : ∀ {k : ℕ} {U : Set (Euc n)} {φ : Euc n → Euc n},
      IsOpen U → (0 : Euc n) ∈ U → φ 0 = x₀ → ContDiffOn ℝ 1 φ U →
      (∀ y ∈ U, h (φ y) = h x₀ + morseQuad k n y) →
      ∀ v : Euc n, morseQuad k n v = Q (fderiv ℝ φ 0 v) := by
    intro k U φ hU h0U hφ0 hφ_cd hquad v
    have hφ_at : ContDiffAt ℝ 1 φ 0 := hφ_cd.contDiffAt (hU.mem_nhds h0U)
    have hφ_fd : HasFDerivAt φ (fderiv ℝ φ 0) 0 :=
      (hφ_at.differentiableAt one_ne_zero).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ => φ (t • v)) (fderiv ℝ φ 0 v) 0 := by
      have hsmul : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hφ_fd' : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := by simpa using hφ_fd
      exact hφ_fd'.comp_hasDerivAt 0 hsmul
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (φ (t • v) - x₀)) (𝓝[≠] (0 : ℝ))
        (𝓝 (fderiv ℝ φ 0 v)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, hφ0] using hcurve
    have hcoord_lim : ∀ i : Fin n,
        Tendsto (fun t : ℝ => t⁻¹ * (φ (t • v) - x₀) i) (𝓝[≠] (0 : ℝ))
          (𝓝 (fderiv ℝ φ 0 v i)) := fun i => by
      have hproj : Continuous (fun z : Euc n => z i) :=
        (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).continuous
      have hfun : (fun t : ℝ => t⁻¹ * (φ (t • v) - x₀) i) =
          (fun z : Euc n => z i) ∘ (fun t : ℝ => t⁻¹ • (φ (t • v) - x₀)) := by
        ext t; simp [PiLp.smul_apply, smul_eq_mul]
      rw [hfun]
      exact (hproj.tendsto _).comp hslope
    have hw_lim : Tendsto (fun t : ℝ => φ (t • v) - x₀) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Euc n)) := by
      have hsmul_cont : ContinuousAt (fun t : ℝ => t • v) (0 : ℝ) :=
        (continuous_id.smul continuous_const).continuousAt
      have hφ_at' : ContinuousAt φ ((0 : ℝ) • v) := by simpa using hφ_at.continuousAt
      have hcont : ContinuousAt (fun t : ℝ => φ (t • v) - x₀) 0 :=
        (ContinuousAt.comp (g := φ) (f := fun t : ℝ => t • v) hφ_at' hsmul_cont).sub
          continuousAt_const
      simpa [hφ0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hH_lim : ∀ i j : Fin n,
        Tendsto (fun t : ℝ => H (φ (t • v) - x₀) i j) (𝓝[≠] (0 : ℝ)) (𝓝 (H 0 i j)) := fun i j =>
      ((hH_c1 i j).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).tendsto.comp hw_lim
    have hsum_lim : Tendsto
        (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n,
          (t⁻¹ * (φ (t • v) - x₀) i) * H (φ (t • v) - x₀) i j * (t⁻¹ * (φ (t • v) - x₀) j))
        (𝓝[≠] (0 : ℝ)) (𝓝 (Q (fderiv ℝ φ 0 v))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((hcoord_lim i).mul (hH_lim i j)).mul (hcoord_lim j)
    have hconst_lim : Tendsto (fun _ : ℝ => morseQuad k n v) (𝓝[≠] (0 : ℝ))
        (𝓝 (morseQuad k n v)) := tendsto_const_nhds
    have hev : (fun _ : ℝ => morseQuad k n v) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n,
          (t⁻¹ * (φ (t • v) - x₀) i) * H (φ (t • v) - x₀) i j * (t⁻¹ * (φ (t • v) - x₀) j)) := by
      have htv_U : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t • v ∈ U := by
        have hcont : ContinuousAt (fun t : ℝ => t • v) 0 :=
          (continuous_id.smul continuous_const).continuousAt
        exact nhdsWithin_le_nhds (hcont.eventually (hU.mem_nhds (by simpa using h0U)))
      have hw_ball : ∀ᶠ t in 𝓝[≠] (0 : ℝ), φ (t • v) - x₀ ∈ Metric.ball (0 : Euc n) r :=
        hw_lim.eventually (Metric.ball_mem_nhds 0 hr_pos)
      filter_upwards [self_mem_nhdsWithin, htv_U, hw_ball] with t ht_ne htU hwb
      have ht0 : t ≠ 0 := ht_ne
      have hmq_scale : morseQuad k n (t • v) = t ^ 2 * morseQuad k n v := by
        unfold morseQuad
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        ring
      have hf0_eq : f₀ (φ (t • v) - x₀) = morseQuad k n (t • v) := by
        simp only [f₀, add_sub_cancel, hquad (t • v) htU, add_sub_cancel_left]
      have hrep := hH_rep (φ (t • v) - x₀) hwb
      rw [hf0_eq, hmq_scale] at hrep
      calc morseQuad k n v
          = t⁻¹ * t⁻¹ * (t ^ 2 * morseQuad k n v) := by field_simp [ht0]
        _ = t⁻¹ * t⁻¹ * (∑ i : Fin n, ∑ j : Fin n,
              (φ (t • v) - x₀) i * H (φ (t • v) - x₀) i j * (φ (t • v) - x₀) j) := by rw [hrep]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (t⁻¹ * (φ (t • v) - x₀) i) * H (φ (t • v) - x₀) i j * (t⁻¹ * (φ (t • v) - x₀) j) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact tendsto_nhds_unique hconst_lim (hsum_lim.congr' hev.symm)
  have hQ₁ : ∀ v : Euc n, morseQuad k₁ n v = Q (fderiv ℝ φ₁ 0 v) :=
    hQ_eq hU₁ h0₁ hφ₁0 hφ₁_cd hquad₁
  have hQ₂ : ∀ v : Euc n, morseQuad k₂ n v = Q (fderiv ℝ φ₂ 0 v) :=
    hQ_eq hU₂ h0₂ hφ₂0 hφ₂_cd hquad₂
  have hle : ∀ {p q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
      (A₁ A₂ : Euc n →L[ℝ] Euc n),
      Function.Bijective A₁ → Function.Bijective A₂ →
      (∀ v, morseQuad p n v = Q (A₁ v)) →
      (∀ v, morseQuad q n v = Q (A₂ v)) → p ≤ q := by
    intro p q hp hq A₁ A₂ hA1 hA2 hQA1 hQA2
    let Vneg : Submodule ℝ (Euc n) :=
      { carrier := {v : Euc n | ∀ i : Fin n, p ≤ i.1 → v i = 0}
        add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hv i hi => by simp [hv i hi] }
    let Vpos : Submodule ℝ (Euc n) :=
      { carrier := {v : Euc n | ∀ i : Fin n, i.1 < q → v i = 0}
        add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hv i hi => by simp [hv i hi] }
    have hVneg_rank : Module.finrank ℝ Vneg = p := by
      let eNeg : (Fin p → ℝ) ≃ₗ[ℝ] Vneg :=
        { toFun := fun c => ⟨WithLp.toLp 2 (fun i : Fin n => if h : i.1 < p then c ⟨i.1, h⟩ else 0),
            fun i hi => by simp [not_lt.mpr hi]⟩
          map_add' := fun a b => by
            apply Subtype.ext; ext i
            simp only [Submodule.coe_add, PiLp.add_apply, Pi.add_apply]
            split_ifs <;> simp
          map_smul' := fun r a => by
            apply Subtype.ext; ext i
            simp only [Submodule.coe_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            split_ifs <;> simp
          invFun := fun v j => v.1 ⟨j.1, lt_of_lt_of_le j.2 hp⟩
          left_inv := fun c => by ext j; simp [j.2]
          right_inv := fun v => by
            apply Subtype.ext; ext i
            dsimp only
            split_ifs with hi
            · rfl
            · exact (v.2 i (not_lt.mp hi)).symm }
      rw [← eNeg.finrank_eq, Module.finrank_fin_fun]
    have hVpos_rank : Module.finrank ℝ Vpos = n - q := by
      let ePos : (Fin (n - q) → ℝ) ≃ₗ[ℝ] Vpos :=
        { toFun := fun c => ⟨WithLp.toLp 2 (fun i : Fin n =>
            if h : q ≤ i.1 then c ⟨i.1 - q, by omega⟩ else 0),
            fun i hi => by simp [not_le.mpr hi]⟩
          map_add' := fun a b => by
            apply Subtype.ext; ext i
            simp only [Submodule.coe_add, PiLp.add_apply, Pi.add_apply]
            split_ifs <;> simp
          map_smul' := fun r a => by
            apply Subtype.ext; ext i
            simp only [Submodule.coe_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            split_ifs <;> simp
          invFun := fun v j => v.1 ⟨q + j.1, by omega⟩
          left_inv := fun c => by
            ext j
            dsimp only
            have hge : q ≤ q + j.1 := Nat.le_add_right q j.1
            rw [dite_eq_left hge]
            congr 1; exact Fin.ext (Nat.add_sub_cancel_left q j.1)
          right_inv := fun v => by
            apply Subtype.ext; ext i
            dsimp only
            split_ifs with hi
            · exact congrArg (fun k : Fin n => v.1 k) (Fin.ext (Nat.add_sub_of_le hi))
            · exact (v.2 i (not_le.mp hi)).symm }
      rw [← ePos.finrank_eq, Module.finrank_fin_fun]
    let W₁ : Submodule ℝ (Euc n) := Vneg.map A₁.toLinearMap
    let W₂ : Submodule ℝ (Euc n) := Vpos.map A₂.toLinearMap
    have hW₁_rank' : Module.finrank ℝ W₁ = p := by
      let e₁ : Vneg ≃ₗ[ℝ] W₁ := LinearEquiv.ofBijective
        (A₁.toLinearMap.domRestrict Vneg |>.codRestrict W₁ fun x => Submodule.mem_map_of_mem x.2)
        ⟨fun a b hab => Subtype.ext (hA1.1 (congrArg Subtype.val hab)),
         fun ⟨w, u, hu, hwu⟩ => ⟨⟨u, hu⟩, Subtype.ext hwu⟩⟩
      rw [← e₁.finrank_eq, hVneg_rank]
    have hW₂_rank' : Module.finrank ℝ W₂ = n - q := by
      let e₂ : Vpos ≃ₗ[ℝ] W₂ := LinearEquiv.ofBijective
        (A₂.toLinearMap.domRestrict Vpos |>.codRestrict W₂ fun x => Submodule.mem_map_of_mem x.2)
        ⟨fun a b hab => Subtype.ext (hA2.1 (congrArg Subtype.val hab)),
         fun ⟨w, u, hu, hwu⟩ => ⟨⟨u, hu⟩, Subtype.ext hwu⟩⟩
      rw [← e₂.finrank_eq, hVpos_rank]
    have hdisj : W₁ ⊓ W₂ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro w ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hu_eq⟩⟩
      by_contra hw_ne
      have hu_eq' : A₂ u₂ = A₁ u₁ := hu_eq
      have hu₁_ne : u₁ ≠ 0 := fun h0 => hw_ne (by simp [h0])
      have hu₂_ne : u₂ ≠ 0 := fun h0 => hw_ne (by rw [← hu_eq]; simp [h0])
      have hQ_neg : Q (A₁ u₁) < 0 := by
        rw [← hQA1 u₁]
        unfold morseQuad
        have hpos_zero : ∑ i : Fin n with p ≤ i.1, (u₁ i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hu₁ i (Finset.mem_filter.mp hi).2, zero_pow two_ne_zero]
        rw [hpos_zero, add_zero]
        have hex : ∃ i : Fin n, i.1 < p ∧ u₁ i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hu₁_ne
          ext i
          by_cases hi : i.1 < p
          · exact hall i hi
          · exact hu₁ i (not_lt.mp hi)
        obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := hex
        have hsum_pos : 0 < ∑ i : Fin n with i.1 < p, (u₁ i) ^ 2 :=
          Finset.sum_pos' (fun i _ => sq_nonneg _)
            ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt⟩, sq_pos_of_ne_zero hi₀_ne⟩
        linarith
      have hQ_pos : 0 < Q (A₁ u₁) := by
        rw [← hu_eq', ← hQA2 u₂]
        unfold morseQuad
        have hneg_zero : ∑ i : Fin n with i.1 < q, (u₂ i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hu₂ i (Finset.mem_filter.mp hi).2, zero_pow two_ne_zero]
        rw [hneg_zero, neg_zero, zero_add]
        have hex : ∃ i : Fin n, q ≤ i.1 ∧ u₂ i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hu₂_ne
          ext i
          by_cases hi : q ≤ i.1
          · exact hall i hi
          · exact hu₂ i (not_le.mp hi)
        obtain ⟨i₀, hi₀_ge, hi₀_ne⟩ := hex
        exact Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_ge⟩, sq_pos_of_ne_zero hi₀_ne⟩
      linarith
    have hsum_rank := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hdisj, finrank_bot, add_zero, hW₁_rank', hW₂_rank'] at hsum_rank
    have hle_n : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ n := by
      have h1 := Submodule.finrank_le (W₁ ⊔ W₂)
      simpa using h1
    omega
  exact le_antisymm
    (hle hk₁ hk₂ (fderiv ℝ φ₁ 0) (fderiv ℝ φ₂ 0) hA₁ hA₂ hQ₁ hQ₂)
    (hle hk₂ hk₁ (fderiv ℝ φ₂ 0) (fderiv ℝ φ₁ 0) hA₂ hA₁ hQ₂ hQ₁)

/-- **Morse Index & Local Handle-Attachment Chart Theorem (`morse_critical_point_chart_and_index`)**:
At every critical point `p ∈ CappedInterior U` of a `C^∞` Morse function `f` on `CappedInterior U`,
there exists a **unique** Morse index `k ≤ 5` and a `C¹` Morse coordinate chart
`φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)` around `p` (`φ p = 0`) in which
`f (φ.symm y).1 = f p.1 + morseQuad k 5 y`, together with an explicit `ε > 0` embedding the
standard `k`-handle `handleAddedRegion k (5 - k) ε ≃ₜ unitDisk k × unitDisk (5 - k)` (via
`MorseSurgery.morse_crossing_homeo_handle` and `MorseSurgery.morse_crossing_diffeo_modified`)
into `φ.source` across the critical value `f p.1`. -/
theorem morse_critical_point_chart_and_index
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P}
    {f : CappedCylinder U → ℝ}
    (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hf_morse : IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ))
    (p : CappedInterior U)
    (hcrit : IsCriticalPt 5 (f ∘ Subtype.val : CappedInterior U → ℝ) p) :
    ∃ k : ℕ, k ≤ 5 ∧
      (∀ k' ≤ 5, ∀ (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, f (φ'.symm y).1 = f p.1 + morseQuad k' 5 y) →
        k' = k) ∧
      ∃ (φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ.symm φ.target ∧
        (∀ y ∈ φ.target, f (φ.symm y).1 = f p.1 + morseQuad k 5 y) ∧
        ∃ (ε : ℝ), 0 < ε ∧ ∃ (eSplit : (Euc k × Euc (5 - k)) ≃L[ℝ] Euc 5),
          (∀ q ∈ handleAddedRegion k (5 - k) ε,
            eSplit q ∈ φ.target ∧ f (φ.symm (eSplit q)).1 = f p.1 + morseModel k (5 - k) q) ∧
          (∃ eH : handleAddedRegion k (5 - k) ε ≃ₜ (unitDisk k × unitDisk (5 - k)),
            (∀ q : handleAddedRegion k (5 - k) ε,
              (eH q).1.1 ∈ unitSphere k ↔ f (φ.symm (eSplit q.1)).1 = f p.1 - ε) ∧
            (∀ q : handleAddedRegion k (5 - k) ε,
              (eH q).2.1 = 0 ↔ q.1 ∈ handleCore k (5 - k) ε)) ∧
          Nonempty ({q : Euc k × Euc (5 - k) | morseModel k (5 - k) q ≤ ε} ≃ₜ
            {q : Euc k × Euc (5 - k) | F_μ k (5 - k) ε q ≤ -ε}) := by
  let e := chartAt (Euc 5) p
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ e.source := mem_chart_source (Euc 5) p
  let x₀ : Euc 5 := e p
  have hx₀_tgt : x₀ ∈ e.target := e.map_source hp_src
  let h : Euc 5 → ℝ := (f ∘ Subtype.val) ∘ e.symm
  have hh_c3 : ContDiffOn ℝ 3 h e.target :=
    (contDiffOn_comp_chart_symm le_rfl he_max hf_sm).of_le (by norm_num)
  have hnd := hf_morse p (mem_univ p) hcrit
  have hnd_e := (isNondegenerateCrit_iff_chart he_max hp_src ((hf_sm p).of_le (by norm_num))).mp hnd
  have hdet : (hessianMatrix h x₀).det ≠ 0 :=
    hessianMatrix_det_ne_zero_of_bijective
      ((hh_c3.contDiffAt (e.open_target.mem_nhds hx₀_tgt)).of_le (by norm_num)) hnd_e.2
  obtain ⟨k, hk_le, U_m, V_m, φ_m, ψ_m, e_m, hUm_open, h0Um, hVm_open, hx₀Vm, hVm_sub,
    he_m_to, he_m_inv, hφm0, hφm_c1, hψm_c1, hφm_strict_bij, hquad_m⟩ :=
    morse_lemma e.open_target hx₀_tgt hh_c3 hnd_e.1 hdet
  have hquad_m' : ∀ y ∈ U_m, h (φ_m y) = h x₀ + morseQuad k 5 y := by
    intro y hy
    have hq := hquad_m y hy
    have h1 : (∑ i : Fin 5, if i.1 < k then (y i) ^ 2 else 0) =
        ∑ i : Fin 5 with i.1 < k, (y i) ^ 2 := by rw [Finset.sum_filter]
    have h2 : (∑ i : Fin 5, if k ≤ i.1 then (y i) ^ 2 else 0) =
        ∑ i : Fin 5 with k ≤ i.1, (y i) ^ 2 := by rw [Finset.sum_filter]
    rw [h1, h2] at hq
    unfold morseQuad
    linarith
  have hleft_m : ∀ u ∈ U_m, ψ_m (φ_m u) = u := fun u hu => by
    have h1 := congrArg Subtype.val (e_m.symm_apply_apply ⟨u, hu⟩)
    rw [he_m_inv, he_m_to] at h1
    exact h1
  have hright_m : ∀ v ∈ V_m, φ_m (ψ_m v) = v := fun v hv => by
    have h1 := congrArg Subtype.val (e_m.apply_symm_apply ⟨v, hv⟩)
    rw [he_m_to, he_m_inv] at h1
    exact h1
  have hφm_maps : ∀ u ∈ U_m, φ_m u ∈ V_m := fun u hu => by
    rw [← he_m_to ⟨u, hu⟩]; exact (e_m ⟨u, hu⟩).2
  have hψm_maps : ∀ v ∈ V_m, ψ_m v ∈ U_m := fun v hv => by
    rw [← he_m_inv ⟨v, hv⟩]; exact (e_m.symm ⟨v, hv⟩).2
  let ph_m : OpenPartialHomeomorph (Euc 5) (Euc 5) :=
    { toFun := ψ_m
      invFun := φ_m
      source := V_m
      target := U_m
      map_source' := hψm_maps
      map_target' := hφm_maps
      left_inv' := hright_m
      right_inv' := hleft_m
      open_source := hVm_open
      open_target := hUm_open
      continuousOn_toFun := hψm_c1.continuousOn
      continuousOn_invFun := hφm_c1.continuousOn }
  let φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := e.trans ph_m
  have hφ_tgt : φ.target = U_m := by
    ext y
    simp only [φ, OpenPartialHomeomorph.trans_target, ph_m, Set.mem_inter_iff,
      Set.mem_preimage, and_iff_left_iff_imp]
    intro hy
    exact hVm_sub (hφm_maps y hy)
  have hp_φ : p ∈ φ.source := ⟨hp_src, hx₀Vm⟩
  have hφ_p : φ p = 0 := by
    change ψ_m x₀ = 0
    rw [← hφm0, hleft_m 0 h0Um]
  have hφ_c1 : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ φ.source := by
    have he_c1 : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 e e.source :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc 5)) (n := ∞) (x := p)).of_le (by norm_num)
    exact (hψm_c1.contMDiffOn).comp (he_c1.mono fun _ hx => hx.1) (fun _ hx => hx.2)
  have hφ_symm_c1 : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ.symm φ.target := by
    have he_symm_c1 : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 e.symm e.target :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc 5)) (n := ∞) (x := p)).of_le (by norm_num)
    refine he_symm_c1.comp (hφm_c1.contMDiffOn.mono (by rw [hφ_tgt])) ?_
    intro y hy
    rw [hφ_tgt] at hy
    exact hVm_sub (hφm_maps y hy)
  have hφ_quad : ∀ y ∈ φ.target, f (φ.symm y).1 = f p.1 + morseQuad k 5 y := by
    intro y hy
    rw [hφ_tgt] at hy
    have hx₀_eq : h x₀ = f p.1 := by
      change f (e.symm (e p)).1 = f p.1
      rw [e.left_inv hp_src]
    have hq := hquad_m' y hy
    rw [hx₀_eq] at hq
    exact hq
  -- Uniqueness of `k` among all `C¹` Morse charts around `p`:
  have huniq : ∀ k' ≤ 5, ∀ (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
      p ∈ φ'.source → φ' p = 0 →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, f (φ'.symm y).1 = f p.1 + morseQuad k' 5 y) →
      k' = k := by
    intro k' hk' φ' hp' hφ'0 hφ'_c1 hφ'_symm_c1 hφ'_quad
    let U' : Set (Euc 5) := φ'.target ∩ φ'.symm ⁻¹' e.source
    have hU'_open : IsOpen U' :=
      φ'.symm.continuousOn.isOpen_inter_preimage φ'.open_target e.open_source
    have h0U' : (0 : Euc 5) ∈ U' := by
      refine ⟨hφ'0 ▸ φ'.map_source hp', ?_⟩
      change φ'.symm 0 ∈ e.source
      rw [← hφ'0, φ'.left_inv hp']
      exact hp_src
    let α : Euc 5 → Euc 5 := e ∘ φ'.symm
    let β : Euc 5 → Euc 5 := φ' ∘ e.symm
    have hα0 : α 0 = x₀ := by
      change e (φ'.symm 0) = e p
      rw [← hφ'0, φ'.left_inv hp']
    have hα_c1 : ContDiffOn ℝ 1 α U' := by
      have he_c1 : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 e e.source :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Euc 5)) (n := ∞) (x := p)).of_le (by norm_num)
      have hcomp := he_c1.comp (hφ'_symm_c1.mono Set.inter_subset_left) (fun _ hy => hy.2)
      exact contMDiffOn_iff_contDiffOn.mp hcomp
    let V' : Set (Euc 5) := e.target ∩ e.symm ⁻¹' φ'.source
    have hV'_open : IsOpen V' :=
      e.symm.continuousOn.isOpen_inter_preimage e.open_target φ'.open_source
    have hx₀V' : x₀ ∈ V' := ⟨hx₀_tgt, by change e.symm (e p) ∈ φ'.source; rwa [e.left_inv hp_src]⟩
    have hβ_c1 : ContDiffOn ℝ 1 β V' := by
      have he_symm_c1 : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 e.symm e.target :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc 5)) (n := ∞) (x := p)).of_le (by norm_num)
      have hcomp := hφ'_c1.comp (he_symm_c1.mono Set.inter_subset_left) (fun _ hy => hy.2)
      exact contMDiffOn_iff_contDiffOn.mp hcomp
    have hα_bij : Function.Bijective (fderiv ℝ α 0) := by
      have hdα : HasFDerivAt α (fderiv ℝ α 0) 0 :=
        ((hα_c1.contDiffAt (hU'_open.mem_nhds h0U')).differentiableAt one_ne_zero).hasFDerivAt
      have hdβ : HasFDerivAt β (fderiv ℝ β x₀) x₀ :=
        ((hβ_c1.contDiffAt (hV'_open.mem_nhds hx₀V')).differentiableAt one_ne_zero).hasFDerivAt
      have hleft_ev : (β ∘ α) =ᶠ[𝓝 (0 : Euc 5)] id := by
        filter_upwards [hU'_open.mem_nhds h0U'] with y hy
        change φ' (e.symm (e (φ'.symm y))) = y
        rw [e.left_inv hy.2, φ'.right_inv hy.1]
      have hright_ev : (α ∘ β) =ᶠ[𝓝 x₀] id := by
        filter_upwards [hV'_open.mem_nhds hx₀V'] with y hy
        change e (φ'.symm (φ' (e.symm y))) = y
        rw [φ'.left_inv hy.2, e.right_inv hy.1]
      have hdβ' : HasFDerivAt β (fderiv ℝ β x₀) (α 0) := by rwa [hα0]
      have hcompL : (fderiv ℝ β x₀).comp (fderiv ℝ α 0) = ContinuousLinearMap.id ℝ (Euc 5) :=
        (hdβ'.comp 0 hdα).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hleft_ev)
      have hβ0 : β x₀ = 0 := by
        change φ' (e.symm (e p)) = 0
        rw [e.left_inv hp_src, hφ'0]
      have hdα' : HasFDerivAt α (fderiv ℝ α 0) (β x₀) := by rwa [hβ0]
      have hcompR : (fderiv ℝ α 0).comp (fderiv ℝ β x₀) = ContinuousLinearMap.id ℝ (Euc 5) :=
        (hdα'.comp x₀ hdβ).unique ((hasFDerivAt_id x₀).congr_of_eventuallyEq hright_ev)
      exact Function.bijective_iff_has_inverse.mpr
        ⟨fderiv ℝ β x₀, fun v => congrArg (fun L => L v) hcompL,
         fun v => congrArg (fun L => L v) hcompR⟩
    have hα_quad : ∀ y ∈ U', h (α y) = h x₀ + morseQuad k' 5 y := by
      intro y hy
      have hx₀_eq : h x₀ = f p.1 := by
        change f (e.symm (e p)).1 = f p.1; rw [e.left_inv hp_src]
      change f (e.symm (e (φ'.symm y))).1 = h x₀ + morseQuad k' 5 y
      rw [e.left_inv hy.2, hx₀_eq]
      exact hφ'_quad y hy.1
    exact morseQuad_index_unique e.open_target hx₀_tgt hh_c3 hnd_e.1 hk' hk_le
      hU'_open h0U' hα0 hα_c1 hα_bij hα_quad
      hUm_open h0Um hφm0 hφm_c1 (hφm_strict_bij 0 h0Um).2 hquad_m'
  -- Choose `ε > 0` so `handleAddedRegion k (5 - k) ε` maps inside `φ.target = U_m`:
  obtain ⟨ρ, hρ_pos, hball_Um⟩ := Metric.isOpen_iff.mp hUm_open 0 h0Um
  let ε : ℝ := ρ ^ 2 / 4
  have hε_pos : 0 < ε := by positivity
  let eSplit : (Euc k × Euc (5 - k)) ≃L[ℝ] Euc 5 := eucSplitIso k 5 hk_le
  have hhandle_in : ∀ q ∈ handleAddedRegion k (5 - k) ε,
      eSplit q ∈ φ.target ∧ f (φ.symm (eSplit q)).1 = f p.1 + morseModel k (5 - k) q := by
    intro q hq
    have hnorm_sq : ‖eSplit q‖ ^ 2 ≤ 2 * ε := by
      rw [eucSplitIso_norm_sq hk_le q]
      linarith [hq.2.2, sq_nonneg ‖q.2‖]
    have hnorm_lt : ‖eSplit q‖ < ρ := by
      have hsq : ‖eSplit q‖ ^ 2 < ρ ^ 2 := by
        have : 2 * ε = ρ ^ 2 / 2 := by dsimp [ε]; ring
        nlinarith [sq_pos_of_pos hρ_pos]
      nlinarith [norm_nonneg (eSplit q)]
    have hmem : eSplit q ∈ φ.target := by
      rw [hφ_tgt]
      exact hball_Um (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt)
    refine ⟨hmem, ?_⟩
    rw [hφ_quad (eSplit q) hmem, morseQuad_eucSplitIso hk_le q]
  obtain ⟨eH, heH_att, heH_core, _, _⟩ := morse_crossing_homeo_handle k (5 - k) hε_pos
  obtain ⟨_, _, _, _, hcross⟩ := morse_crossing_diffeo_modified k (5 - k) hε_pos
  refine ⟨k, hk_le, huniq, φ, hp_φ, hφ_p, hφ_c1, hφ_symm_c1, hφ_quad,
    ε, hε_pos, eSplit, hhandle_in, ⟨eH, ?_, heH_core⟩, hcross⟩
  intro q
  rw [heH_att q, (hhandle_in q.1 q.2).2]
  constructor <;> intro h <;> linarith

end MorseIndexAndHandleChart

/-! ## Part 4B: Global Compact Regular Cobordism Product Theorem on Smooth Manifolds -/

section CompactRegularCobordismProduct

/-- Pure algebraic commuting-iterates lemma: if `f₁ ∘ f₂ = g` and `f₂ ∘ f₁ = g`, then
`f₁^[k] (f₂^[k] x) = g^[k] x` for every `k : ℕ`. -/
private lemma iterate_comm_eq {α : Type*} {f₁ f₂ g : α → α}
    (h12 : ∀ x, f₁ (f₂ x) = g x) (h21 : ∀ x, f₂ (f₁ x) = g x) :
    ∀ (k : ℕ) (x : α), f₁^[k] (f₂^[k] x) = g^[k] x := by
  have hcomm : ∀ (m : ℕ) (x : α), f₂ (f₁^[m] x) = f₁^[m] (f₂ x) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, h21, ← h12]
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply' f₁, Function.iterate_succ_apply' f₂, ← hcomm,
      Function.iterate_succ_apply' g, ih, h12]

/-- Joint continuity of the `k`-fold iterate `(t, x) ↦ (F (t / N))^[k] x` given joint continuity
of `F` on `[-τ, τ] × X` and `T / N ≤ τ`. -/
private lemma iterate_stepFlow_continuousOn {X : Type*} [TopologicalSpace X]
    {F : ℝ → X → X} {τ T : ℝ} {N : ℕ} (hN : (0 : ℝ) < (N : ℝ)) (hTN : T / (N : ℝ) ≤ τ)
    (hF_cont : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Set.Icc (-τ) τ ×ˢ Set.univ)) :
    ∀ k : ℕ, ContinuousOn (fun p : ℝ × X => (F (p.1 / (N : ℝ)))^[k] p.2)
      (Set.Icc (-T) T ×ˢ Set.univ) := by
  intro k
  induction k with
  | zero =>
    simpa using continuousOn_snd
  | succ k ih =>
    have hstep : (fun p : ℝ × X => (F (p.1 / (N : ℝ)))^[k + 1] p.2) =
        (fun q : ℝ × X => F q.1 q.2) ∘
          (fun p : ℝ × X => (p.1 / (N : ℝ), (F (p.1 / (N : ℝ)))^[k] p.2)) := by
      ext ⟨t, x⟩
      simp [Function.iterate_succ_apply']
    rw [hstep]
    refine hF_cont.comp ((continuousOn_fst.div_const (N : ℝ)).prodMk ih) ?_
    rintro ⟨t, x⟩ ⟨⟨ht1, ht2⟩, _⟩
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · have h1 : -T / (N : ℝ) ≤ t / (N : ℝ) := div_le_div_of_nonneg_right ht1 hN.le
      rw [neg_div] at h1
      linarith
    · exact (div_le_div_of_nonneg_right ht2 hN.le).trans hTN

/-- Helper 1 (Normalized gradient-like atlas vector field on a compact regular set):
Given a compact nonempty subset `K ⊆ X` containing no critical points of `f : X → ℝ`, constructs
an open neighborhood `W_one ⊇ K`, a compact support set `S` (`K ⊆ S`), a smooth cutoff `χ : X → ℝ`
equal to `1` on `W_one` with `tsupport χ = S`, and chart representatives
`W_chart e : Euc n → Euc n` (`e ∈ atlas (Euc n) X`) that are `C¹` on `e.target`, vanish outside
`S`, transform by chart Jacobians, and satisfy `df(W_chart e) = χ`. -/
private lemma exists_normalized_grad_atlas_field
    {n : ℕ} {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓘(ℝ, Euc n)) ∞ X]
    {f : X → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hreg : ∀ x ∈ K, ¬ IsCriticalPt n f x) :
    ∃ (W_one S : Set X) (χ : X → ℝ)
      (W_chart : OpenPartialHomeomorph X (Euc n) → Euc n → Euc n),
      IsOpen W_one ∧ K ⊆ W_one ∧ (∀ x ∈ W_one, χ x = 1) ∧
      IsCompact S ∧ S.Nonempty ∧ IsClosed S ∧
      (∀ (e : OpenPartialHomeomorph X (Euc n)) {y : Euc n},
        y ∈ e.target → e.symm y ∉ S → W_chart e y = 0) ∧
      (∀ {e : OpenPartialHomeomorph X (Euc n)}, e ∈ atlas (Euc n) X →
        ContDiffOn ℝ 1 (W_chart e) e.target) ∧
      (∀ {e₁ e₂ : OpenPartialHomeomorph X (Euc n)},
        e₁ ∈ atlas (Euc n) X → e₂ ∈ atlas (Euc n) X →
        ∀ {x : X}, x ∈ e₁.source → x ∈ e₂.source →
        W_chart e₂ (e₂ x) = fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) (W_chart e₁ (e₁ x))) ∧
      (∀ {e : OpenPartialHomeomorph X (Euc n)}, e ∈ atlas (Euc n) X →
        ∀ {x : X}, x ∈ e.source →
        fderiv ℝ (f ∘ e.symm) (e x) (W_chart e (e x)) = χ x) := by
  classical
  have _ : LocallyCompactSpace (Euc n) := (𝓘(ℝ, Euc n)).locallyCompactSpace
  have _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Euc n) X
  let U_reg : Set X := {x : X | ¬ IsCriticalPt n f x}
  have hU_reg_open : IsOpen U_reg :=
    (isClosed_criticalPoints (hf.of_le (by norm_num))).isOpen_compl
  have hKU_reg : K ⊆ U_reg := hreg
  have hmax : ∀ {e : OpenPartialHomeomorph X (Euc n)},
      e ∈ atlas (Euc n) X → e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ X :=
    fun he => StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) he
  -- Step 1: Finite smooth bump cover of `K` inside `U_reg`.
  obtain ⟨ι, fs, hfs_sub⟩ := SmoothBumpCovering.exists_isSubordinate (𝓘(ℝ, Euc n))
    hK_comp.isClosed (fun x hx => hU_reg_open.mem_nhds (hKU_reg hx))
  have hpos_cov : K ⊆ ⋃ i : ι, {x : X | 0 < fs i x} := by
    intro x hxK
    refine Set.mem_iUnion.mpr ⟨fs.ind x hxK, ?_⟩
    have h1 : fs (fs.ind x hxK) x = 1 := (fs.eventuallyEq_one x hxK).eq_of_nhds
    change 0 < fs (fs.ind x hxK) x
    rw [h1]
    exact zero_lt_one
  obtain ⟨F_idx, hF_cov⟩ := hK_comp.elim_finite_subcover
    (fun i : ι => {x : X | 0 < fs i x})
    (fun i => isOpen_lt continuous_const (fs i).continuous)
    hpos_cov
  let eIdx : Fin F_idx.card ≃ {i : ι // i ∈ F_idx} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe F_idx)).symm
  let ci : Fin F_idx.card → X := fun i => fs.c (eIdx i).1
  let bi : ∀ i : Fin F_idx.card, SmoothBumpFunction (𝓘(ℝ, Euc n)) (ci i) :=
    fun i => fs (eIdx i).1
  let ei : Fin F_idx.card → OpenPartialHomeomorph X (Euc n) :=
    fun i => chartAt (Euc n) (ci i)
  have hei_atlas : ∀ i, ei i ∈ atlas (Euc n) X := fun i => chart_mem_atlas (Euc n) (ci i)
  have hbi_sub_src : ∀ i, tsupport (bi i) ⊆ (ei i).source :=
    fun i => (bi i).tsupport_subset_chartAt_source
  let W_pos : Set X := U_reg ∩ ⋃ i : Fin F_idx.card, {x : X | 0 < bi i x}
  have hW_pos_open : IsOpen W_pos :=
    hU_reg_open.inter (isOpen_iUnion fun i => isOpen_lt continuous_const (bi i).continuous)
  have hKW_pos : K ⊆ W_pos := by
    intro x hxK
    refine ⟨hKU_reg hxK, ?_⟩
    have hx := hF_cov hxK
    simp only [Set.mem_iUnion] at hx
    obtain ⟨j, hjF, hpos⟩ := hx
    have hj_eq : (eIdx (eIdx.symm ⟨j, hjF⟩)).1 = j :=
      congrArg Subtype.val (eIdx.apply_symm_apply ⟨j, hjF⟩)
    refine Set.mem_iUnion.mpr ⟨eIdx.symm ⟨j, hjF⟩, ?_⟩
    change 0 < fs (eIdx (eIdx.symm ⟨j, hjF⟩)).1 x
    rwa [hj_eq]
  -- Step 2: Smooth denominator `s : X → ℝ` positive on `W_pos`.
  let grad_i : Fin F_idx.card → Euc n → Euc n :=
    fun i y => eucGrad (f ∘ (ei i).symm) y
  have hgrad_c1 : ∀ i, ContDiffOn ℝ 1 (grad_i i) (ei i).target := fun i =>
    contDiffOn_eucGrad (ei i).open_target
      ((contDiffOn_comp_chart_symm le_rfl (hmax (hei_atlas i)) hf).of_le (by norm_num))
  let term_s : Fin F_idx.card → X → ℝ := fun i x =>
    if x ∈ (ei i).source then bi i x * ‖grad_i i (ei i x)‖ ^ 2 else 0
  let s : X → ℝ := fun x => ∑ i : Fin F_idx.card, term_s i x
  have hterm_s_c1 : ∀ i, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 1 (term_s i) := by
    intro i x
    by_cases hx : x ∈ (ei i).source
    · have hev : term_s i =ᶠ[𝓝 x]
          fun z => bi i z * inner ℝ (grad_i i (ei i z)) (grad_i i (ei i z)) := by
        filter_upwards [(ei i).open_source.mem_nhds hx] with z hz
        dsimp only [term_s]
        rw [ite_eq_left hz, real_inner_self_eq_norm_sq]
      have hei_c1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) 1 (ei i) x :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc n)) (n := ∞) (x := ci i)).of_le (by norm_num)).contMDiffAt
          ((ei i).open_source.mem_nhds hx)
      have hsq_at : ContDiffAt ℝ 1 (fun y : Euc n => inner ℝ (grad_i i y) (grad_i i y)) (ei i x) := by
        have hg : ContDiffAt ℝ 1 (grad_i i) (ei i x) :=
          (hgrad_c1 i).contDiffAt ((ei i).open_target.mem_nhds ((ei i).map_source hx))
        exact hg.inner ℝ hg
      have hcomp_c1 : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 1
          (fun z => inner ℝ (grad_i i (ei i z)) (grad_i i (ei i z))) x :=
        hsq_at.contMDiffAt.comp x hei_c1
      have hbi_c1 : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 1 (bi i) x :=
        ((bi i).contMDiff x).of_le (by norm_num)
      exact (hbi_c1.mul hcomp_c1).congr_of_eventuallyEq hev
    · have hx_not : x ∉ tsupport (bi i) := fun hts => hx (hbi_sub_src i hts)
      have hev : term_s i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport (bi i)).isOpen_compl.mem_nhds hx_not] with z hz
        have hb0 : bi i z = 0 := Function.notMem_support.mp fun hs => hz (subset_closure hs)
        simp [term_s, hb0]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hs_c1 : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) 1 s :=
    ContMDiff.sum fun i _ => hterm_s_c1 i
  have hs_pos : ∀ x ∈ W_pos, 0 < s x := by
    intro x hx
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx.2
    have hx_src : x ∈ (ei i₀).source :=
      hbi_sub_src i₀ (subset_closure (Function.mem_support.mpr (ne_of_gt hi₀)))
    have hfd_ne : fderiv ℝ (f ∘ (ei i₀).symm) (ei i₀ x) ≠ 0 := by
      intro h0
      exact hx.1 ((isCriticalPt_iff_chart (hmax (hei_atlas i₀)) hx_src
        ((hf x).of_le (by norm_num))).mpr h0)
    have hgnorm_pos : 0 < ‖grad_i i₀ (ei i₀ x)‖ ^ 2 := by
      rw [← fderiv_eucGrad_eq_norm_sq]
      exact (fderiv_eucGrad_pos_iff _ _).mpr hfd_ne
    have hterm_pos : 0 < term_s i₀ x := by
      dsimp only [term_s]
      rw [ite_eq_left hx_src]
      exact mul_pos hi₀ hgnorm_pos
    have hterm_nn : ∀ i : Fin F_idx.card, 0 ≤ term_s i x := fun i => by
      dsimp only [term_s]
      split_ifs
      · exact mul_nonneg (bi i).nonneg (sq_nonneg _)
      · exact le_rfl
    exact Finset.sum_pos' (fun i _ => hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  -- Step 3: Compactly supported smooth cutoff `χ : X → ℝ` with `χ = 1` near `K` and `tsupport χ ⊆ W_pos`.
  have hcomp_nbhd : ∀ x ∈ K, ∃ Lx : Set X, IsCompact Lx ∧ Lx ⊆ W_pos ∧ x ∈ interior Lx := by
    intro x hxK
    obtain ⟨Lx, hLx_comp, hLx_int, hLx_sub⟩ :=
      exists_compact_subset hW_pos_open (hKW_pos hxK)
    exact ⟨Lx, hLx_comp, hLx_sub, hLx_int⟩
  choose Lx hLx_comp hLx_sub hLx_int using hcomp_nbhd
  obtain ⟨FL, hFL_cov⟩ := hK_comp.elim_nhds_subcover'
    (fun x hx => interior (Lx x hx)) (fun x hx => isOpen_interior.mem_nhds (hLx_int x hx))
  let L : Set X := ⋃ x ∈ FL, Lx x.1 x.2
  have hL_comp : IsCompact L := FL.isCompact_biUnion fun x _ => hLx_comp x.1 x.2
  have hL_sub : L ⊆ W_pos := Set.iUnion₂_subset fun x _ => hLx_sub x.1 x.2
  have hK_intL : K ⊆ interior L := by
    intro x hxK
    have hx := hFL_cov hxK
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y, hyFL, hxy⟩ := hx
    exact interior_mono (Set.subset_biUnion_of_mem hyFL) hxy
  have hdisj_KL : Disjoint (interior L)ᶜ K :=
    Set.disjoint_compl_left_iff_subset.mpr hK_intL
  obtain ⟨χ, hχ_sm, _, hχ_zero_nhds, hχ_one_nhds⟩ :=
    exists_smooth_cobordism_function (𝓘(ℝ, Euc n))
      isOpen_interior.isClosed_compl hK_comp.isClosed hdisj_KL
  obtain ⟨W_one, hW_one_open, hKW_one, hχ_one⟩ :=
    eventually_nhdsSet_iff_exists.mp hχ_one_nhds
  have hχ_zero_compl : ∀ x ∉ interior L, χ x = 0 := fun x hx => by
    have h0 : ∀ᶠ y in 𝓝 x, χ y = 0 := eventually_nhdsSet_iff_forall.mp hχ_zero_nhds x hx
    exact h0.self_of_nhds
  let S : Set X := tsupport χ
  have hS_sub_L : S ⊆ L := by
    refine closure_minimal ?_ hL_comp.isClosed
    intro x hx
    by_contra hxL
    have hx_nint : x ∉ interior L := fun h => hxL (interior_subset h)
    exact hx (hχ_zero_compl x hx_nint)
  have hS_comp : IsCompact S := hL_comp.of_isClosed_subset (isClosed_tsupport χ) hS_sub_L
  have hS_sub_Wpos : S ⊆ W_pos := hS_sub_L.trans hL_sub
  have hK_sub_S : K ⊆ S := fun x hxK =>
    subset_closure (Function.mem_support.mpr (by rw [hχ_one x (hKW_one hxK)]; exact one_ne_zero))
  have hS_ne : S.Nonempty := hK_ne.mono hK_sub_S
  -- Step 4: Global normalized gradient-like vector field `W_chart e` in every atlas chart `e`.
  let W_chart (e : OpenPartialHomeomorph X (Euc n)) (y : Euc n) : Euc n :=
    if y ∈ e.target then
      let x := e.symm y
      if x ∈ W_pos then
        (χ x / s x) • ∑ i : Fin F_idx.card,
          if x ∈ (ei i).source then
            bi i x • fderiv ℝ (e ∘ (ei i).symm) (ei i x) (grad_i i (ei i x))
          else 0
      else 0
    else 0
  have hW_zero_off_S : ∀ (e : OpenPartialHomeomorph X (Euc n)) {y : Euc n},
      y ∈ e.target → e.symm y ∉ S → W_chart e y = 0 := by
    intro e y hy hxS
    have hχ0 : χ (e.symm y) = 0 := Function.notMem_support.mp fun hs => hxS (subset_closure hs)
    dsimp only [W_chart]
    rw [ite_eq_left hy]
    split_ifs
    · simp [hχ0]
    · rfl
  have hW_c1 : ∀ {e : OpenPartialHomeomorph X (Euc n)}, e ∈ atlas (Euc n) X →
      ContDiffOn ℝ 1 (W_chart e) e.target := by
    intro e he y hy
    by_cases hxW : e.symm y ∈ W_pos
    · have hU_y : IsOpen (e.target ∩ e.symm ⁻¹' W_pos) :=
        e.symm.continuousOn.isOpen_inter_preimage e.open_target hW_pos_open
      have hyU : y ∈ e.target ∩ e.symm ⁻¹' W_pos := ⟨hy, hxW⟩
      have hev : W_chart e =ᶠ[𝓝 y] fun z =>
          (χ (e.symm z) / s (e.symm z)) • ∑ i : Fin F_idx.card,
            if e.symm z ∈ (ei i).source then
              bi i (e.symm z) •
                fderiv ℝ (e ∘ (ei i).symm) (ei i (e.symm z)) (grad_i i (ei i (e.symm z)))
            else 0 := by
        filter_upwards [hU_y.mem_nhds hyU] with z hz
        have hz2 : e.symm z ∈ W_pos := hz.2
        dsimp only [W_chart]
        rw [ite_eq_left hz.1, ite_eq_left hz2]
      have hχ_c1 : ContDiffAt ℝ 1 (χ ∘ e.symm) y :=
        ((contDiffOn_comp_chart_symm le_rfl (hmax he) hχ_sm).of_le
          (by norm_num)).contDiffAt (e.open_target.mem_nhds hy)
      have hs_c1_at : ContDiffAt ℝ 1 (s ∘ e.symm) y :=
        (contDiffOn_comp_chart_symm (by norm_num) (hmax he) hs_c1).contDiffAt
          (e.open_target.mem_nhds hy)
      have hquot_c1 : ContDiffAt ℝ 1 (fun z => χ (e.symm z) / s (e.symm z)) y :=
        hχ_c1.div hs_c1_at (hs_pos (e.symm y) hxW).ne'
      have hsum_c1 : ContDiffAt ℝ 1 (fun z => ∑ i : Fin F_idx.card,
          if e.symm z ∈ (ei i).source then
            bi i (e.symm z) •
              fderiv ℝ (e ∘ (ei i).symm) (ei i (e.symm z)) (grad_i i (ei i (e.symm z)))
          else 0) y := by
        refine ContDiffAt.sum fun i _ => ?_
        by_cases hxi : e.symm y ∈ (ei i).source
        · have hO : IsOpen (e.target ∩ e.symm ⁻¹' (ei i).source) :=
            e.symm.continuousOn.isOpen_inter_preimage e.open_target (ei i).open_source
          have hyO : y ∈ e.target ∩ e.symm ⁻¹' (ei i).source := ⟨hy, hxi⟩
          have hev_i : (fun z => if e.symm z ∈ (ei i).source then
              bi i (e.symm z) •
                fderiv ℝ (e ∘ (ei i).symm) (ei i (e.symm z)) (grad_i i (ei i (e.symm z)))
              else 0) =ᶠ[𝓝 y]
              fun z => bi i (e.symm z) •
                fderiv ℝ (e ∘ (ei i).symm) (ei i (e.symm z)) (grad_i i (ei i (e.symm z))) := by
            filter_upwards [hO.mem_nhds hyO] with z hz
            have hz2 : e.symm z ∈ (ei i).source := hz.2
            rw [ite_eq_left hz2]
          have hbi_at : ContDiffAt ℝ 1 (bi i ∘ e.symm) y :=
            ((contDiffOn_comp_chart_symm le_rfl (hmax he) (bi i).contMDiff).of_le
              (by norm_num)).contDiffAt (e.open_target.mem_nhds hy)
          have htrans_fwd : ContDiffOn ℝ ∞ (ei i ∘ e.symm) (e.symm ≫ₕ ei i).source := by
            have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) he (hei_atlas i)
            simpa [contDiffPregroupoid, Function.comp_def] using hc.1
          have htrans_bwd : ContDiffOn ℝ ∞ (e ∘ (ei i).symm) ((ei i).symm ≫ₕ e).source := by
            have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) (hei_atlas i) he
            simpa [contDiffPregroupoid, Function.comp_def] using hc.1
          have hfwd_at : ContDiffAt ℝ 1 (ei i ∘ e.symm) y :=
            (htrans_fwd.of_le (by norm_num)).contDiffAt
              ((e.symm ≫ₕ ei i).open_source.mem_nhds ⟨hy, hxi⟩)
          have h_ei_y : ei i (e.symm y) ∈ ((ei i).symm ≫ₕ e).source := by
            refine ⟨(ei i).map_source hxi, ?_⟩
            change (ei i).symm (ei i (e.symm y)) ∈ e.source
            rw [(ei i).left_inv hxi]
            exact e.map_target hy
          have htrans_bwd2 : ContDiffOn ℝ 2 (e ∘ (ei i).symm) ((ei i).symm ≫ₕ e).source :=
            htrans_bwd.of_le (by norm_num)
          have hdf_bwd : ContDiffOn ℝ 1 (fderiv ℝ (e ∘ (ei i).symm)) ((ei i).symm ≫ₕ e).source :=
            htrans_bwd2.fderiv_of_isOpen ((ei i).symm ≫ₕ e).open_source (m := 1) (by norm_num)
          have hdf_at : ContDiffAt ℝ 1 (fderiv ℝ (e ∘ (ei i).symm)) (ei i (e.symm y)) :=
            hdf_bwd.contDiffAt (((ei i).symm ≫ₕ e).open_source.mem_nhds h_ei_y)
          have hgrad_at : ContDiffAt ℝ 1 (grad_i i) (ei i (e.symm y)) :=
            (hgrad_c1 i).contDiffAt ((ei i).open_target.mem_nhds ((ei i).map_source hxi))
          have hclm_at : ContDiffAt ℝ 1
              (fun w => fderiv ℝ (e ∘ (ei i).symm) w (grad_i i w)) (ei i (e.symm y)) :=
            hdf_at.clm_apply hgrad_at
          have hcomp_at : ContDiffAt ℝ 1
              (fun z => fderiv ℝ (e ∘ (ei i).symm) (ei i (e.symm z))
                (grad_i i (ei i (e.symm z)))) y :=
            ContDiffAt.comp
              (g := fun w => fderiv ℝ (e ∘ (ei i).symm) w (grad_i i w))
              (f := ei i ∘ e.symm) y hclm_at hfwd_at
          have hprod_at : ContDiffAt ℝ 1
              (fun z => bi i (e.symm z) •
                fderiv ℝ (e ∘ (ei i).symm) (ei i (e.symm z)) (grad_i i (ei i (e.symm z)))) y :=
            hbi_at.smul hcomp_at
          exact hprod_at.congr_of_eventuallyEq hev_i
        · have hx_not : e.symm y ∉ tsupport (bi i) := fun hts => hxi (hbi_sub_src i hts)
          have hO : IsOpen (e.target ∩ e.symm ⁻¹' (tsupport (bi i))ᶜ) :=
            e.symm.continuousOn.isOpen_inter_preimage e.open_target
              (isClosed_tsupport (bi i)).isOpen_compl
          have hev_i : (fun z => if e.symm z ∈ (ei i).source then
              bi i (e.symm z) •
                fderiv ℝ (e ∘ (ei i).symm) (ei i (e.symm z)) (grad_i i (ei i (e.symm z)))
              else 0) =ᶠ[𝓝 y] fun _ => (0 : Euc n) := by
            filter_upwards [hO.mem_nhds ⟨hy, hx_not⟩] with z hz
            have hb0 : bi i (e.symm z) = 0 :=
              Function.notMem_support.mp fun hs => hz.2 (subset_closure hs)
            split_ifs <;> simp [hb0]
          exact contDiffAt_const.congr_of_eventuallyEq hev_i
      exact ((hquot_c1.smul hsum_c1).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hxS : e.symm y ∉ S := fun hs => hxW (hS_sub_Wpos hs)
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' Sᶜ) :=
        e.symm.continuousOn.isOpen_inter_preimage e.open_target (isClosed_tsupport χ).isOpen_compl
      have hev : W_chart e =ᶠ[𝓝 y] fun _ => (0 : Euc n) := by
        filter_upwards [hO.mem_nhds ⟨hy, hxS⟩] with z hz
        exact hW_zero_off_S e hz.1 hz.2
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hW_push : ∀ {e₁ e₂ : OpenPartialHomeomorph X (Euc n)},
      e₁ ∈ atlas (Euc n) X → e₂ ∈ atlas (Euc n) X →
      ∀ {x : X}, x ∈ e₁.source → x ∈ e₂.source →
      W_chart e₂ (e₂ x) = fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) (W_chart e₁ (e₁ x)) := by
    intro e₁ e₂ he₁ he₂ x hx₁ hx₂
    have hy₁ : e₁ x ∈ e₁.target := e₁.map_source hx₁
    have hy₂ : e₂ x ∈ e₂.target := e₂.map_source hx₂
    dsimp only [W_chart]
    rw [ite_eq_left hy₁, ite_eq_left hy₂, e₁.left_inv hx₁, e₂.left_inv hx₂]
    split_ifs with hxW
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hxi
      · rw [map_smul]
        congr 1
        have htrans12 : ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source := by
          have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) he₁ he₂
          simpa [contDiffPregroupoid, Function.comp_def] using hc.1
        have htrans_i1 : ContDiffOn ℝ ∞ (e₁ ∘ (ei i).symm) ((ei i).symm ≫ₕ e₁).source := by
          have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) (hei_atlas i) he₁
          simpa [contDiffPregroupoid, Function.comp_def] using hc.1
        have h_y1 : e₁ x ∈ (e₁.symm ≫ₕ e₂).source :=
          ⟨hy₁, by change e₁.symm (e₁ x) ∈ e₂.source; rwa [e₁.left_inv hx₁]⟩
        have h_yi : ei i x ∈ ((ei i).symm ≫ₕ e₁).source :=
          ⟨(ei i).map_source hxi, by change (ei i).symm (ei i x) ∈ e₁.source; rwa [(ei i).left_inv hxi]⟩
        have hd12 : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x))
            ((e₁ ∘ (ei i).symm) (ei i x)) := by
          have hEq : (e₁ ∘ (ei i).symm) (ei i x) = e₁ x := by
            change e₁ ((ei i).symm (ei i x)) = e₁ x; rw [(ei i).left_inv hxi]
          rw [hEq]
          exact ((htrans12.contDiffAt ((e₁.symm ≫ₕ e₂).open_source.mem_nhds h_y1)).differentiableAt
            (by simp)).hasFDerivAt
        have hdi1 : HasFDerivAt (e₁ ∘ (ei i).symm) (fderiv ℝ (e₁ ∘ (ei i).symm) (ei i x)) (ei i x) :=
          ((htrans_i1.contDiffAt (((ei i).symm ≫ₕ e₁).open_source.mem_nhds h_yi)).differentiableAt
            (by simp)).hasFDerivAt
        have hev_comp : (e₂ ∘ e₁.symm) ∘ (e₁ ∘ (ei i).symm) =ᶠ[𝓝 (ei i x)] (e₂ ∘ (ei i).symm) := by
          filter_upwards [((ei i).symm ≫ₕ e₁).open_source.mem_nhds h_yi] with w hw
          have hw2 : (ei i).symm w ∈ e₁.source := hw.2
          change e₂ (e₁.symm (e₁ ((ei i).symm w))) = e₂ ((ei i).symm w)
          rw [e₁.left_inv hw2]
        have hd_eq : fderiv ℝ (e₂ ∘ (ei i).symm) (ei i x) =
            (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)).comp (fderiv ℝ (e₁ ∘ (ei i).symm) (ei i x)) :=
          ((hd12.comp (ei i x) hdi1).congr_of_eventuallyEq hev_comp.symm).fderiv
        rw [hd_eq, ContinuousLinearMap.comp_apply]
      · simp
    · simp
  have hW_df : ∀ {e : OpenPartialHomeomorph X (Euc n)}, e ∈ atlas (Euc n) X →
      ∀ {x : X}, x ∈ e.source →
      fderiv ℝ (f ∘ e.symm) (e x) (W_chart e (e x)) = χ x := by
    intro e he x hx
    have hy : e x ∈ e.target := e.map_source hx
    dsimp only [W_chart]
    rw [ite_eq_left hy, e.left_inv hx]
    split_ifs with hxW
    · rw [map_smul, map_sum, smul_eq_mul]
      have hsum_eq : (∑ i : Fin F_idx.card,
          fderiv ℝ (f ∘ e.symm) (e x)
            (if x ∈ (ei i).source then
              bi i x • fderiv ℝ (e ∘ (ei i).symm) (ei i x) (grad_i i (ei i x))
            else 0)) = s x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [term_s]
        split_ifs with hxi
        · rw [map_smul, smul_eq_mul]
          congr 1
          have htrans_ie : ContDiffOn ℝ ∞ (e ∘ (ei i).symm) ((ei i).symm ≫ₕ e).source := by
            have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) (hei_atlas i) he
            simpa [contDiffPregroupoid, Function.comp_def] using hc.1
          have h_yi : ei i x ∈ ((ei i).symm ≫ₕ e).source :=
            ⟨(ei i).map_source hxi, by change (ei i).symm (ei i x) ∈ e.source; rwa [(ei i).left_inv hxi]⟩
          have hdf_e : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x))
              ((e ∘ (ei i).symm) (ei i x)) := by
            have hEq : (e ∘ (ei i).symm) (ei i x) = e x := by
              change e ((ei i).symm (ei i x)) = e x; rw [(ei i).left_inv hxi]
            rw [hEq]
            have hfe_cd := contDiffOn_comp_chart_symm le_rfl (hmax he) hf
            exact ((hfe_cd.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
              (by simp)).hasFDerivAt
          have hdie : HasFDerivAt (e ∘ (ei i).symm) (fderiv ℝ (e ∘ (ei i).symm) (ei i x)) (ei i x) :=
            ((htrans_ie.contDiffAt (((ei i).symm ≫ₕ e).open_source.mem_nhds h_yi)).differentiableAt
              (by simp)).hasFDerivAt
          have hev_comp : (f ∘ e.symm) ∘ (e ∘ (ei i).symm) =ᶠ[𝓝 (ei i x)] (f ∘ (ei i).symm) := by
            filter_upwards [((ei i).symm ≫ₕ e).open_source.mem_nhds h_yi] with w hw
            have hw2 : (ei i).symm w ∈ e.source := hw.2
            change f (e.symm (e ((ei i).symm w))) = f ((ei i).symm w)
            rw [e.left_inv hw2]
          have hd_eq : fderiv ℝ (f ∘ (ei i).symm) (ei i x) =
              (fderiv ℝ (f ∘ e.symm) (e x)).comp (fderiv ℝ (e ∘ (ei i).symm) (ei i x)) :=
            ((hdf_e.comp (ei i x) hdie).congr_of_eventuallyEq hev_comp.symm).fderiv
          have h1 : fderiv ℝ (f ∘ e.symm) (e x)
              (fderiv ℝ (e ∘ (ei i).symm) (ei i x) (grad_i i (ei i x))) =
              fderiv ℝ (f ∘ (ei i).symm) (ei i x) (grad_i i (ei i x)) := by
            rw [hd_eq, ContinuousLinearMap.comp_apply]
          rw [h1, fderiv_eucGrad_eq_norm_sq]
        · simp
      rw [hsum_eq, div_mul_cancel₀ _ (hs_pos x hxW).ne']
    · have hxS : x ∉ S := fun hs => hxW (hS_sub_Wpos hs)
      have hχ0 : χ x = 0 := Function.notMem_support.mp fun hs => hxS (subset_closure hs)
      simp [hχ0]
  exact ⟨W_one, S, χ, W_chart, hW_one_open, hKW_one, hχ_one, hS_comp, hS_ne,
    isClosed_tsupport χ, hW_zero_off_S, hW_c1, hW_push, hW_df⟩

/-- Helper 2 (Global flow of a compactly supported `C¹` atlas vector field on a smooth manifold):
Given a compact nonempty set `S ⊆ X`, chart representatives `W_chart e` vanishing outside `S`,
`C¹` on `e.target`, transforming by chart Jacobians, and satisfying `df(W_chart e) = χ`, together
with a time horizon `T > 0`, constructs a jointly continuous flow `Φ : ℝ → X → X` on `[-T, T] × X`
satisfying `Φ 0 x = x`, the flow group law on `[-T, T]`, and `d/dt f(Φ(t, x)) = χ(Φ(t, x))` on
`(-T, T)`. -/
private lemma exists_global_flow_of_atlas_field
    {n : ℕ} {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓘(ℝ, Euc n)) ∞ X]
    {f χ : X → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {S : Set X} (hS_comp : IsCompact S) (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    {W_chart : OpenPartialHomeomorph X (Euc n) → Euc n → Euc n}
    (hW_zero_off_S : ∀ (e : OpenPartialHomeomorph X (Euc n)) {y : Euc n},
      y ∈ e.target → e.symm y ∉ S → W_chart e y = 0)
    (hW_c1 : ∀ {e : OpenPartialHomeomorph X (Euc n)}, e ∈ atlas (Euc n) X →
      ContDiffOn ℝ 1 (W_chart e) e.target)
    (hW_push : ∀ {e₁ e₂ : OpenPartialHomeomorph X (Euc n)},
      e₁ ∈ atlas (Euc n) X → e₂ ∈ atlas (Euc n) X →
      ∀ {x : X}, x ∈ e₁.source → x ∈ e₂.source →
      W_chart e₂ (e₂ x) = fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) (W_chart e₁ (e₁ x)))
    (hW_df : ∀ {e : OpenPartialHomeomorph X (Euc n)}, e ∈ atlas (Euc n) X →
      ∀ {x : X}, x ∈ e.source →
      fderiv ℝ (f ∘ e.symm) (e x) (W_chart e (e x)) = χ x)
    {T : ℝ} (hT_pos : 0 < T) :
    ∃ Φ : ℝ → X → X,
      (∀ x : X, Φ 0 x = x) ∧
      ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Set.Icc (-T) T ×ˢ Set.univ) ∧
      (∀ {s t : ℝ} (x : X), |s| ≤ T → |t| ≤ T → Φ t (Φ s x) = Φ (s + t) x) ∧
      (∀ (x : X) {t : ℝ}, t ∈ Set.Ioo (-T) T →
        HasDerivAt (fun r => f (Φ r x)) (χ (Φ t x)) t) := by
  classical
  have hmax : ∀ {e : OpenPartialHomeomorph X (Euc n)},
      e ∈ atlas (Euc n) X → e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ X :=
    fun he => StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) he
  -- Step 1: Clopen uniqueness of integral curves of `W_chart` on any compact interval `[c, d]`.
  let IsIntegralCurve (γ : ℝ → X) (J : Set ℝ) : Prop :=
    ∀ t ∈ J, ∀ e ∈ atlas (Euc n) X, γ t ∈ e.source →
      HasDerivAt (e ∘ γ) (W_chart e (e (γ t))) t
  have hcurve_unique : ∀ {c d t₀ : ℝ} {γ₁ γ₂ : ℝ → X},
      t₀ ∈ Set.Icc c d →
      ContinuousOn γ₁ (Set.Icc c d) → ContinuousOn γ₂ (Set.Icc c d) →
      IsIntegralCurve γ₁ (Set.Icc c d) → IsIntegralCurve γ₂ (Set.Icc c d) →
      γ₁ t₀ = γ₂ t₀ → ∀ t ∈ Set.Icc c d, γ₁ t = γ₂ t := by
    intro c d t₀ γ₁ γ₂ ht₀ hγ₁_cont hγ₂_cont hγ₁_ode hγ₂_ode hinit
    let EqSet : Set (Set.Icc c d) := {t | γ₁ t.1 = γ₂ t.1}
    have hEq_ne : EqSet.Nonempty := ⟨⟨t₀, ht₀⟩, hinit⟩
    have hEq_closed : IsClosed EqSet :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hγ₁_cont)
        (continuousOn_iff_continuous_domRestrict.mp hγ₂_cont)
    have hEq_open : IsOpen EqSet := by
      rw [isOpen_iff_mem_nhds]
      intro tstar htstar
      let xstar : X := γ₁ tstar.1
      have hγ₂_eq : γ₂ tstar.1 = xstar := htstar.symm
      let e := chartAt (Euc n) xstar
      have he : e ∈ atlas (Euc n) X := chart_mem_atlas (Euc n) xstar
      have hx_src : xstar ∈ e.source := mem_chart_source (Euc n) xstar
      have hx_tgt : e xstar ∈ e.target := e.map_source hx_src
      obtain ⟨r₀, hr₀_pos, hball_tgt⟩ := Metric.isOpen_iff.mp e.open_target (e xstar) hx_tgt
      let r : ℝ := r₀ / 2
      have hr_pos : 0 < r := half_pos hr₀_pos
      have hcb_tgt : Metric.closedBall (e xstar) r ⊆ e.target :=
        (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hball_tgt
      obtain ⟨W_cut, ρ_cut, _, hcb_Wcut, _, hρ_cd, _, hρ_one, hρ_tsupp, hρ_comp⟩ :=
        exists_smooth_cutoff_on_compact (isCompact_closedBall (e xstar) r) e.open_target hcb_tgt
      let Vloc : Euc n → Euc n := fun y => if y ∈ e.target then ρ_cut y • W_chart e y else 0
      have hVloc_c1 : ContDiff ℝ 1 Vloc := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ e.target
        · have hev : Vloc =ᶠ[𝓝 y] fun z => ρ_cut z • W_chart e z := by
            filter_upwards [e.open_target.mem_nhds hy] with z hz
            dsimp only [Vloc]; rw [ite_eq_left hz]
          exact (((hρ_cd.contDiffAt.of_le (by norm_num)).smul
            ((hW_c1 he).contDiffAt (e.open_target.mem_nhds hy)))).congr_of_eventuallyEq hev
        · have hy_not : y ∉ tsupport ρ_cut := fun hts => hy (hρ_tsupp hts)
          have hev : Vloc =ᶠ[𝓝 y] fun _ => (0 : Euc n) := by
            filter_upwards [(isClosed_tsupport ρ_cut).isOpen_compl.mem_nhds hy_not] with z hz
            have hρ0 : ρ_cut z = 0 :=
              Function.notMem_support.mp fun hs => hz (subset_closure hs)
            simp [Vloc, hρ0]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hVloc_van : ∀ y ∉ tsupport ρ_cut, Vloc y = 0 := fun y hy => by
        have hρ0 : ρ_cut y = 0 := Function.notMem_support.mp fun hs => hy (subset_closure hs)
        simp [Vloc, hρ0]
      obtain ⟨K_lip, hK_lip⟩ := exists_lipschitzWith_of_contDiff_vanish_outside
        hVloc_c1 hρ_comp hVloc_van
      have hW_lip : LipschitzOnWith K_lip (W_chart e) (Metric.closedBall (e xstar) r) := by
        intro u hu v hv
        have heq_u : W_chart e u = Vloc u := by
          dsimp only [Vloc]; rw [ite_eq_left (hcb_tgt hu), hρ_one u (hcb_Wcut hu), one_smul]
        have heq_v : W_chart e v = Vloc v := by
          dsimp only [Vloc]; rw [ite_eq_left (hcb_tgt hv), hρ_one v (hcb_Wcut hv), one_smul]
        rw [heq_u, heq_v]
        exact hK_lip u v
      let O_x : Set X := e.source ∩ e ⁻¹' Metric.ball (e xstar) r
      have hOx_open : IsOpen O_x :=
        e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hx_Ox : xstar ∈ O_x := ⟨hx_src, Metric.mem_ball_self hr_pos⟩
      have hcont1_t : ContinuousAt ((Set.Icc c d).domRestrict γ₁) tstar :=
        (continuousOn_iff_continuous_domRestrict.mp hγ₁_cont).continuousAt
      have hcont2_t : ContinuousAt ((Set.Icc c d).domRestrict γ₂) tstar :=
        (continuousOn_iff_continuous_domRestrict.mp hγ₂_cont).continuousAt
      have hboth : ∀ᶠ t : Set.Icc c d in 𝓝 tstar, γ₁ t.1 ∈ O_x ∧ γ₂ t.1 ∈ O_x :=
        (hcont1_t.eventually (hOx_open.mem_nhds hx_Ox)).and
          (hcont2_t.eventually (hOx_open.mem_nhds (by simpa [hγ₂_eq] using hx_Ox)))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hboth
      let c' : ℝ := max c (tstar.1 - δ / 2)
      let d' : ℝ := min d (tstar.1 + δ / 2)
      have hsub_cd : Set.Icc c' d' ⊆ Set.Icc c d :=
        fun t ht => ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
      have h_in_Ox : ∀ t ∈ Set.Icc c' d', γ₁ t ∈ O_x ∧ γ₂ t ∈ O_x := by
        intro t ht
        have ht_cd : t ∈ Set.Icc c d := hsub_cd ht
        apply hδ (y := ⟨t, ht_cd⟩)
        change |t - tstar.1| < δ
        rw [abs_lt]
        exact ⟨by linarith [(le_max_right c (tstar.1 - δ / 2)).trans ht.1],
               by linarith [ht.2.trans (min_le_right d (tstar.1 + δ / 2))]⟩
      have hc'_le : c' ≤ tstar.1 := max_le tstar.2.1 (by linarith)
      have ht_le_d' : tstar.1 ≤ d' := le_min tstar.2.2 (by linarith)
      have heq_left : Set.EqOn (e ∘ γ₁) (e ∘ γ₂) (Set.Icc c' tstar.1) := by
        have hsubL : Set.Icc c' tstar.1 ⊆ Set.Icc c' d' :=
          fun t ht => ⟨ht.1, ht.2.trans ht_le_d'⟩
        refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => W_chart e)
          (s := fun _ => Metric.closedBall (e xstar) r) (K := K_lip)
          (fun _ _ => hW_lip)
          (e.continuousOn.comp (hγ₁_cont.mono (hsubL.trans hsub_cd))
            fun t ht => (h_in_Ox t (hsubL ht)).1.1)
          (fun t ht => (hγ₁_ode t (hsub_cd (hsubL (Set.Ioc_subset_Icc_self ht)))
            e he (h_in_Ox t (hsubL (Set.Ioc_subset_Icc_self ht))).1.1).hasDerivWithinAt)
          (fun t ht => Metric.ball_subset_closedBall
            (h_in_Ox t (hsubL (Set.Ioc_subset_Icc_self ht))).1.2)
          (e.continuousOn.comp (hγ₂_cont.mono (hsubL.trans hsub_cd))
            fun t ht => (h_in_Ox t (hsubL ht)).2.1)
          (fun t ht => (hγ₂_ode t (hsub_cd (hsubL (Set.Ioc_subset_Icc_self ht)))
            e he (h_in_Ox t (hsubL (Set.Ioc_subset_Icc_self ht))).2.1).hasDerivWithinAt)
          (fun t ht => Metric.ball_subset_closedBall
            (h_in_Ox t (hsubL (Set.Ioc_subset_Icc_self ht))).2.2)
          (by simp [show γ₁ tstar.1 = γ₂ tstar.1 from htstar])
      have heq_right : Set.EqOn (e ∘ γ₁) (e ∘ γ₂) (Set.Icc tstar.1 d') := by
        have hsubR : Set.Icc tstar.1 d' ⊆ Set.Icc c' d' :=
          fun t ht => ⟨hc'_le.trans ht.1, ht.2⟩
        refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => W_chart e)
          (s := fun _ => Metric.closedBall (e xstar) r) (K := K_lip)
          (fun _ _ => hW_lip)
          (e.continuousOn.comp (hγ₁_cont.mono (hsubR.trans hsub_cd))
            fun t ht => (h_in_Ox t (hsubR ht)).1.1)
          (fun t ht => (hγ₁_ode t (hsub_cd (hsubR (Set.Ico_subset_Icc_self ht)))
            e he (h_in_Ox t (hsubR (Set.Ico_subset_Icc_self ht))).1.1).hasDerivWithinAt)
          (fun t ht => Metric.ball_subset_closedBall
            (h_in_Ox t (hsubR (Set.Ico_subset_Icc_self ht))).1.2)
          (e.continuousOn.comp (hγ₂_cont.mono (hsubR.trans hsub_cd))
            fun t ht => (h_in_Ox t (hsubR ht)).2.1)
          (fun t ht => (hγ₂_ode t (hsub_cd (hsubR (Set.Ico_subset_Icc_self ht)))
            e he (h_in_Ox t (hsubR (Set.Ico_subset_Icc_self ht))).2.1).hasDerivWithinAt)
          (fun t ht => Metric.ball_subset_closedBall
            (h_in_Ox t (hsubR (Set.Ico_subset_Icc_self ht))).2.2)
          (by simp [show γ₁ tstar.1 = γ₂ tstar.1 from htstar])
      have hnbhd_open : IsOpen (((↑) : Set.Icc c d → ℝ) ⁻¹'
          Set.Ioo (tstar.1 - δ / 2) (tstar.1 + δ / 2)) :=
        isOpen_Ioo.preimage continuous_subtype_val
      have htstar_mem : tstar ∈ ((↑) : Set.Icc c d → ℝ) ⁻¹'
          Set.Ioo (tstar.1 - δ / 2) (tstar.1 + δ / 2) :=
        ⟨by linarith, by linarith⟩
      filter_upwards [hnbhd_open.mem_nhds htstar_mem] with t ht
      have ht_cd' : t.1 ∈ Set.Icc c' d' :=
        ⟨max_le t.2.1 ht.1.le, le_min t.2.2 ht.2.le⟩
      have he_eq : e (γ₁ t.1) = e (γ₂ t.1) := by
        rcases le_total t.1 tstar.1 with hle | hge
        · exact heq_left ⟨ht_cd'.1, hle⟩
        · exact heq_right ⟨hge, ht_cd'.2⟩
      exact e.injOn (h_in_Ox t.1 ht_cd').1.1 (h_in_Ox t.1 ht_cd').2.1 he_eq
    have _ : PreconnectedSpace (Set.Icc c d) := Subtype.preconnectedSpace isPreconnected_Icc
    have hEq_univ : EqSet = Set.univ := IsClopen.eq_univ ⟨hEq_closed, hEq_open⟩ hEq_ne
    intro t ht
    have hmem : (⟨t, ht⟩ : Set.Icc c d) ∈ EqSet := by rw [hEq_univ]; exact Set.mem_univ _
    exact hmem
  -- Step 2: Cover compact nonempty `S` by finitely many chart balls and build local `CompactVectorField`s.
  have hS_balls : ∀ p ∈ S, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt (Euc n) p p) (3 * r) ⊆ (chartAt (Euc n) p).target := by
    intro p _
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (chartAt (Euc n) p).open_target
      (chartAt (Euc n) p p) (mem_chart_target (Euc n) p)
    refine ⟨δ / 4, by positivity, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hsub
  choose rp hrp_pos hrp_sub using hS_balls
  let Bp : ∀ p ∈ S, Set X := fun p hp =>
    (chartAt (Euc n) p).source ∩
      (chartAt (Euc n) p) ⁻¹' Metric.ball (chartAt (Euc n) p p) (rp p hp)
  have hBp_open : ∀ p hp, IsOpen (Bp p hp) := fun p hp =>
    (chartAt (Euc n) p).continuousOn.isOpen_inter_preimage
      (chartAt (Euc n) p).open_source Metric.isOpen_ball
  obtain ⟨FM, hFM_cov⟩ := hS_comp.elim_nhds_subcover' Bp
    (fun p hp => (hBp_open p hp).mem_nhds ⟨mem_chart_source (Euc n) p, Metric.mem_ball_self (hrp_pos p hp)⟩)
  let eM : Fin FM.card ≃ {p // p ∈ FM} := (Fintype.equivFinOfCardEq (Fintype.card_coe FM)).symm
  have hM_ne : (Finset.univ : Finset (Fin FM.card)).Nonempty := by
    obtain ⟨x₀, hx₀S⟩ := hS_ne
    have hcov := hFM_cov hx₀S
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨p, hpFM, _⟩ := hcov
    exact ⟨eM.symm ⟨p, hpFM⟩, Finset.mem_univ _⟩
  let pm : Fin FM.card → X := fun m => (eM m).1.1
  let em : Fin FM.card → OpenPartialHomeomorph X (Euc n) := fun m => chartAt (Euc n) (pm m)
  have hem_atlas : ∀ m, em m ∈ atlas (Euc n) X := fun m => chart_mem_atlas (Euc n) (pm m)
  let ym : Fin FM.card → Euc n := fun m => em m (pm m)
  let rm : Fin FM.card → ℝ := fun m => rp (eM m).1.1 (eM m).1.2
  have hrm_pos : ∀ m, 0 < rm m := fun m => hrp_pos (eM m).1.1 (eM m).1.2
  have hrm_sub : ∀ m, Metric.closedBall (ym m) (3 * rm m) ⊆ (em m).target :=
    fun m => hrp_sub (eM m).1.1 (eM m).1.2
  let Bm : Fin FM.card → Set X := fun m =>
    (em m).source ∩ (em m) ⁻¹' Metric.ball (ym m) (rm m)
  have hBm_open : ∀ m, IsOpen (Bm m) := fun m =>
    (em m).continuousOn.isOpen_inter_preimage (em m).open_source Metric.isOpen_ball
  have hS_cov_Bm : S ⊆ ⋃ m : Fin FM.card, Bm m := by
    intro x hxS
    have hcov := hFM_cov hxS
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨p, hpFM, hxp⟩ := hcov
    exact Set.mem_iUnion.mpr
      ⟨eM.symm ⟨p, hpFM⟩, by simpa [Bm, em, ym, rm, pm, Bp, Equiv.apply_symm_apply] using hxp⟩
  have hVF_exists : ∀ m : Fin FM.card, ∃ VF : CompactVectorField n,
      (∀ t : ℝ, ∀ y ∈ Metric.closedBall (ym m) (2 * rm m), VF.V t y = W_chart (em m) y) := by
    intro m
    have hcb2_sub : Metric.closedBall (ym m) (2 * rm m) ⊆ Metric.ball (ym m) (3 * rm m) :=
      Metric.closedBall_subset_ball (by linarith [hrm_pos m])
    obtain ⟨Wm, ρm, _, hcb2_Wm, _, hρm_cd, _, hρm_one, hρm_tsupp, hρm_comp⟩ :=
      exists_smooth_cutoff_on_compact (isCompact_closedBall (ym m) (2 * rm m))
        Metric.isOpen_ball hcb2_sub
    have htsupp_tgt : tsupport ρm ⊆ (em m).target :=
      hρm_tsupp.trans (Metric.ball_subset_closedBall.trans (hrm_sub m))
    let Vm : Euc n → Euc n := fun y => if y ∈ (em m).target then ρm y • W_chart (em m) y else 0
    have hVm_c1 : ContDiff ℝ 1 Vm := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ (em m).target
      · have hev : Vm =ᶠ[𝓝 y] fun z => ρm z • W_chart (em m) z := by
          filter_upwards [(em m).open_target.mem_nhds hy] with z hz
          dsimp only [Vm]; rw [ite_eq_left hz]
        exact ((hρm_cd.contDiffAt.of_le (by norm_num)).smul
          ((hW_c1 (hem_atlas m)).contDiffAt ((em m).open_target.mem_nhds hy))).congr_of_eventuallyEq hev
      · have hy_not : y ∉ tsupport ρm := fun hts => hy (htsupp_tgt hts)
        have hev : Vm =ᶠ[𝓝 y] fun _ => (0 : Euc n) := by
          filter_upwards [(isClosed_tsupport ρm).isOpen_compl.mem_nhds hy_not] with z hz
          have hρ0 : ρm z = 0 := Function.notMem_support.mp fun hs => hz (subset_closure hs)
          simp [Vm, hρ0]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hVm_van : ∀ y ∉ tsupport ρm, Vm y = 0 := fun y hy => by
      have hρ0 : ρm y = 0 := Function.notMem_support.mp fun hs => hy (subset_closure hs)
      simp [Vm, hρ0]
    obtain ⟨Lm, hLm⟩ := exists_lipschitzWith_of_contDiff_vanish_outside hVm_c1 hρm_comp hVm_van
    obtain ⟨B0m, hB0m⟩ := hρm_comp.exists_bound_of_continuousOn hVm_c1.continuous.continuousOn
    let Mm : ℝ≥0 := Real.toNNReal (max B0m 0)
    have hMm : ∀ y : Euc n, ‖Vm y‖ ≤ Mm := fun y => by
      rw [Real.coe_toNNReal _ (le_max_right B0m 0)]
      by_cases hy : y ∈ tsupport ρm
      · exact (hB0m y hy).trans (le_max_left B0m 0)
      · rw [hVm_van y hy, norm_zero]; exact le_max_right B0m 0
    refine ⟨{
      V := fun _ y => Vm y
      K := Lm
      M := Mm
      supp := tsupport ρm
      isCompact_supp := hρm_comp
      continuous_time := fun _ => continuous_const
      lipschitz_space := fun _ => hLm
      norm_le := fun _ y => hMm y
      vanish_outside := fun _ y hy => hVm_van y hy
    }, fun _ y hy => ?_⟩
    have hy_tgt : y ∈ (em m).target := (hcb2_sub.trans (Metric.ball_subset_closedBall.trans (hrm_sub m))) hy
    dsimp only [Vm]
    rw [ite_eq_left hy_tgt, hρm_one y (hcb2_Wm hy), one_smul]
  choose VF hVF_eq using hVF_exists
  -- Step 3: Uniform short-time step `τ > 0` keeping every `Bm m` trajectory inside `ball (ym m) (2 * rm m)`.
  let r_min : ℝ := (Finset.univ : Finset (Fin FM.card)).inf' hM_ne rm
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hM_ne).mpr fun m _ => hrm_pos m
  let M_max : ℝ := (Finset.univ : Finset (Fin FM.card)).sup' hM_ne (fun m => ((VF m).M : ℝ))
  have hM_max_nn : 0 ≤ M_max :=
    le_trans (NNReal.coe_nonneg _) (Finset.le_sup' (f := fun m => ((VF m).M : ℝ)) hM_ne.choose_spec)
  let τ : ℝ := r_min / (4 * (M_max + 1))
  have hτ_pos : 0 < τ := div_pos hr_min_pos (by positivity)
  have hflow_in_ball2 : ∀ (m : Fin FM.card) {x : X}, x ∈ Bm m →
      ∀ {t : ℝ}, |t| < 3 * τ →
      (VF m).globalFlow 0 t (em m x) ∈ Metric.ball (ym m) (2 * rm m) := by
    intro m x hx t ht
    have hr_le : r_min ≤ rm m := Finset.inf'_le rm (Finset.mem_univ m)
    have hM_le : ((VF m).M : ℝ) ≤ M_max :=
      Finset.le_sup' (f := fun m => ((VF m).M : ℝ)) (Finset.mem_univ m)
    have hdist_time : dist ((VF m).globalFlow 0 t (em m x)) (em m x) ≤ ((VF m).M : ℝ) * |t| := by
      have h1 := (VF m).globalFlow_norm_sub_time_le 0 0 t (em m x)
      simpa [dist_eq_norm, (VF m).globalFlow_self] using h1
    have hdist_tri : dist ((VF m).globalFlow 0 t (em m x)) (ym m) ≤
        dist ((VF m).globalFlow 0 t (em m x)) (em m x) + dist (em m x) (ym m) :=
      dist_triangle _ _ _
    have hdist_x : dist (em m x) (ym m) < rm m := hx.2
    have hM_mul : ((VF m).M : ℝ) * |t| < rm m := by
      have h1 : ((VF m).M : ℝ) * |t| ≤ M_max * (3 * τ) :=
        mul_le_mul hM_le ht.le (abs_nonneg _) hM_max_nn
      have hden_ne : M_max + 1 ≠ 0 := by linarith
      have h2 : M_max * (3 * τ) = (3 / 4 : ℝ) * (M_max / (M_max + 1)) * r_min := by
        dsimp only [τ]
        field_simp [hden_ne]
      have hfrac : M_max / (M_max + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h3 : (3 / 4 : ℝ) * (M_max / (M_max + 1)) * r_min < r_min := by nlinarith
      linarith
    rw [Metric.mem_ball]
    linarith
  have hchart_curve_ode : ∀ (m : Fin FM.card) {x : X}, x ∈ Bm m →
      IsIntegralCurve (fun t => (em m).symm ((VF m).globalFlow 0 t (em m x)))
        (Set.Icc (-2 * τ) (2 * τ)) := by
    intro m x hx t ht e he hmem_e
    have ht_lt : |t| < 3 * τ := by
      rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let γm : ℝ → X := fun s => (em m).symm ((VF m).globalFlow 0 s (em m x))
    have hball_t : (VF m).globalFlow 0 t (em m x) ∈ Metric.ball (ym m) (2 * rm m) :=
      hflow_in_ball2 m hx ht_lt
    have hball2_tgt : Metric.ball (ym m) (2 * rm m) ⊆ (em m).target :=
      Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith [hrm_pos m])).trans (hrm_sub m))
    have htgt_t : (VF m).globalFlow 0 t (em m x) ∈ (em m).target := hball2_tgt hball_t
    have hflow_cont : Continuous (fun s : ℝ => (VF m).globalFlow 0 s (em m x)) :=
      (VF m).globalFlow_continuous_triple.comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    have hγm_cont_t : ContinuousAt γm t :=
      ContinuousAt.comp (g := (em m).symm) (f := fun s => (VF m).globalFlow 0 s (em m x))
        ((em m).symm.continuousOn.continuousAt ((em m).open_target.mem_nhds htgt_t))
        hflow_cont.continuousAt
    have hev_m : (em m ∘ γm) =ᶠ[𝓝 t] fun s => (VF m).globalFlow 0 s (em m x) := by
      filter_upwards [hflow_cont.continuousAt.eventually ((em m).open_target.mem_nhds htgt_t)] with s hs
      exact (em m).right_inv hs
    have hd_m : HasDerivAt (em m ∘ γm) (W_chart (em m) (em m (γm t))) t := by
      have hd0 : HasDerivAt (fun s => (VF m).globalFlow 0 s (em m x))
          ((VF m).V t ((VF m).globalFlow 0 t (em m x))) t :=
        (VF m).globalFlow_hasDerivAt 0 t (em m x)
      rw [hVF_eq m t _ (Metric.ball_subset_closedBall hball_t)] at hd0
      have h_em_eq : em m (γm t) = (VF m).globalFlow 0 t (em m x) := (em m).right_inv htgt_t
      rw [h_em_eq]
      exact hd0.congr_of_eventuallyEq hev_m
    have htrans_me : ContDiffOn ℝ ∞ (e ∘ (em m).symm) ((em m).symm ≫ₕ e).source := by
      have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) (hem_atlas m) he
      simpa [contDiffPregroupoid, Function.comp_def] using hc.1
    have hmem_trans : em m (γm t) ∈ ((em m).symm ≫ₕ e).source := by
      refine ⟨(em m).map_source ((em m).map_target htgt_t), ?_⟩
      change (em m).symm (em m (γm t)) ∈ e.source
      rwa [(em m).left_inv ((em m).map_target htgt_t)]
    have hd_trans : HasFDerivAt (e ∘ (em m).symm)
        (fderiv ℝ (e ∘ (em m).symm) (em m (γm t))) (em m (γm t)) :=
      ((htrans_me.contDiffAt (((em m).symm ≫ₕ e).open_source.mem_nhds hmem_trans)).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp_deriv : HasDerivAt ((e ∘ (em m).symm) ∘ (em m ∘ γm))
        (fderiv ℝ (e ∘ (em m).symm) (em m (γm t)) (W_chart (em m) (em m (γm t)))) t :=
      hd_trans.comp_hasDerivAt t hd_m
    have hev_e : (e ∘ γm) =ᶠ[𝓝 t] (e ∘ (em m).symm) ∘ (em m ∘ γm) := by
      filter_upwards [hγm_cont_t.eventually ((em m).open_source.mem_nhds
        ((em m).map_target htgt_t))] with s hs
      change e (γm s) = e ((em m).symm (em m (γm s)))
      rw [(em m).left_inv hs]
    rw [← hW_push (hem_atlas m) he ((em m).map_target htgt_t) hmem_e] at hcomp_deriv
    exact hcomp_deriv.congr_of_eventuallyEq hev_e
  have hchart_curve_cont : ∀ (m : Fin FM.card) {x : X}, x ∈ Bm m →
      ContinuousOn (fun t => (em m).symm ((VF m).globalFlow 0 t (em m x)))
        (Set.Icc (-2 * τ) (2 * τ)) := by
    intro m x hx
    have hflow_cont : Continuous (fun s : ℝ => (VF m).globalFlow 0 s (em m x)) :=
      (VF m).globalFlow_continuous_triple.comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    refine (em m).symm.continuousOn.comp hflow_cont.continuousOn fun t ht => ?_
    have ht_lt : |t| < 3 * τ := by rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith [hrm_pos m])).trans (hrm_sub m)))
      (hflow_in_ball2 m hx ht_lt)
  -- Step 4: Chart-independent short-time flow `stepFlow`.
  let stepFlow (t : ℝ) (x : X) : X :=
    if hx : ∃ m : Fin FM.card, x ∈ Bm m then
      (em hx.choose).symm ((VF hx.choose).globalFlow 0 t (em hx.choose x))
    else x
  have hstep_zero : ∀ x : X, stepFlow 0 x = x := by
    intro x
    dsimp only [stepFlow]
    split_ifs with hx
    · rw [(VF hx.choose).globalFlow_self, (em hx.choose).left_inv hx.choose_spec.1]
    · rfl
  have hstep_cont_curve : ∀ x : X,
      ContinuousOn (fun t => stepFlow t x) (Set.Icc (-2 * τ) (2 * τ)) := by
    intro x
    dsimp only [stepFlow]
    split_ifs with hx
    · exact hchart_curve_cont hx.choose hx.choose_spec
    · exact continuousOn_const
  have hstep_ode : ∀ x : X, IsIntegralCurve (fun t => stepFlow t x) (Set.Icc (-2 * τ) (2 * τ)) := by
    intro x
    dsimp only [stepFlow]
    split_ifs with hx
    · exact hchart_curve_ode hx.choose hx.choose_spec
    · intro t _ e _ hx_e
      have hx_notS : x ∉ S := fun hs =>
        hx (let ⟨m, hm⟩ := Set.mem_iUnion.mp (hS_cov_Bm hs); ⟨m, hm⟩)
      have hW0 : W_chart e (e x) = 0 :=
        hW_zero_off_S e (e.map_source hx_e) (by rwa [e.left_inv hx_e])
      rw [hW0]
      exact hasDerivAt_const t (e x)
  have hstep_eq_chart : ∀ (m : Fin FM.card) {x : X}, x ∈ Bm m →
      ∀ {t : ℝ}, t ∈ Set.Icc (-2 * τ) (2 * τ) →
      stepFlow t x = (em m).symm ((VF m).globalFlow 0 t (em m x)) := by
    intro m x hx t ht
    refine hcurve_unique (t₀ := 0) ⟨by linarith, by linarith⟩
      (hstep_cont_curve x) (hchart_curve_cont m hx)
      (hstep_ode x) (hchart_curve_ode m hx) ?_ t ht
    rw [hstep_zero, (VF m).globalFlow_self, (em m).left_inv hx.1]
  have hstep_eq_self_off_S : ∀ {x : X}, x ∉ S → ∀ {t : ℝ}, t ∈ Set.Icc (-2 * τ) (2 * τ) →
      stepFlow t x = x := by
    intro x hxS t ht
    have hconst_ode : IsIntegralCurve (fun _ : ℝ => x) (Set.Icc (-2 * τ) (2 * τ)) := by
      intro s _ e _ hxe
      have hW0 : W_chart e (e x) = 0 :=
        hW_zero_off_S e (e.map_source hxe) (by rwa [e.left_inv hxe])
      rw [hW0]
      exact hasDerivAt_const s (e x)
    exact hcurve_unique (t₀ := 0) ⟨by linarith, by linarith⟩
      (hstep_cont_curve x) continuousOn_const
      (hstep_ode x) hconst_ode (hstep_zero x) t ht
  have hstep_cont : ContinuousOn (fun p : ℝ × X => stepFlow p.1 p.2)
      (Set.Icc (-τ) τ ×ˢ Set.univ) := by
    intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    by_cases hx₀ : ∃ m : Fin FM.card, x₀ ∈ Bm m
    · obtain ⟨m, hm⟩ := hx₀
      have hO_open : IsOpen (Set.univ ×ˢ Bm m : Set (ℝ × X)) := isOpen_univ.prod (hBm_open m)
      have hflow_cont : ContinuousOn (fun p : ℝ × X =>
          (em m).symm ((VF m).globalFlow 0 p.1 (em m p.2)))
          (Set.Icc (-τ) τ ×ˢ Bm m) := by
        have hinner : ContinuousOn (fun p : ℝ × X => (VF m).globalFlow 0 p.1 (em m p.2))
            (Set.Icc (-τ) τ ×ˢ Bm m) :=
          (VF m).globalFlow_continuous_triple.comp_continuousOn
            ((continuousOn_const.prodMk continuousOn_fst).prodMk
              ((em m).continuousOn.comp continuousOn_snd fun _ hp => (by exact hp.2.1)))
        refine (em m).symm.continuousOn.comp hinner fun ⟨t, x⟩ ⟨ht, hx⟩ => ?_
        have ht_lt : |t| < 3 * τ := by rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (Metric.ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall (by linarith [hrm_pos m])).trans (hrm_sub m)))
          (hflow_in_ball2 m hx ht_lt)
      have hmem_nhds : (Set.Icc (-τ) τ ×ˢ Bm m : Set (ℝ × X)) ∈
          𝓝[Set.Icc (-τ) τ ×ˢ Set.univ] (t₀, x₀) := by
        filter_upwards [nhdsWithin_le_nhds (hO_open.mem_nhds ⟨Set.mem_univ _, hm⟩),
          self_mem_nhdsWithin] with ⟨t, x⟩ hxO ⟨ht, _⟩
        exact ⟨ht, hxO.2⟩
      have hcont_at : ContinuousWithinAt (fun p : ℝ × X =>
          (em m).symm ((VF m).globalFlow 0 p.1 (em m p.2)))
          (Set.Icc (-τ) τ ×ˢ Set.univ) (t₀, x₀) :=
        (hflow_cont (t₀, x₀) ⟨ht₀, hm⟩).mono_of_mem_nhdsWithin hmem_nhds
      refine hcont_at.congr_of_eventuallyEq ?_
        (hstep_eq_chart m hm ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
      filter_upwards [hmem_nhds] with ⟨t, x⟩ ⟨ht, hx⟩
      exact hstep_eq_chart m hx ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have hx₀S : x₀ ∉ S := fun hs =>
        hx₀ (let ⟨m, hm⟩ := Set.mem_iUnion.mp (hS_cov_Bm hs); ⟨m, hm⟩)
      have hO_open : IsOpen (Set.univ ×ˢ Sᶜ : Set (ℝ × X)) :=
        isOpen_univ.prod hS_closed.isOpen_compl
      refine continuousWithinAt_snd.congr_of_eventuallyEq ?_
        (hstep_eq_self_off_S hx₀S ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
      filter_upwards [nhdsWithin_le_nhds (hO_open.mem_nhds ⟨Set.mem_univ _, hx₀S⟩),
        self_mem_nhdsWithin] with ⟨t, x⟩ hxO ⟨ht, _⟩
      exact hstep_eq_self_off_S hxO.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hstep_group : ∀ {s t : ℝ} (x : X), |s| ≤ τ → |t| ≤ τ →
      stepFlow t (stepFlow s x) = stepFlow (s + t) x := by
    intro s t x hs ht
    rw [abs_le] at hs ht
    have hshift_sub : Set.MapsTo (fun u : ℝ => s + u) (Set.Icc (-τ) τ) (Set.Icc (-2 * τ) (2 * τ)) :=
      fun u hu => ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
    have hγ₁_cont : ContinuousOn (fun u => stepFlow u (stepFlow s x)) (Set.Icc (-τ) τ) :=
      (hstep_cont_curve (stepFlow s x)).mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hγ₂_cont : ContinuousOn (fun u => stepFlow (s + u) x) (Set.Icc (-τ) τ) :=
      (hstep_cont_curve x).comp (continuousOn_const.add continuousOn_id) hshift_sub
    have hγ₁_ode : IsIntegralCurve (fun u => stepFlow u (stepFlow s x)) (Set.Icc (-τ) τ) :=
      fun u hu e he hmem =>
        hstep_ode (stepFlow s x) u ⟨by linarith [hu.1], by linarith [hu.2]⟩ e he hmem
    have hγ₂_ode : IsIntegralCurve (fun u => stepFlow (s + u) x) (Set.Icc (-τ) τ) := by
      intro u hu e he hmem
      have hd := hstep_ode x (s + u) (hshift_sub hu) e he hmem
      have hlin : HasDerivAt (fun r : ℝ => s + r) 1 u := by
        simpa using (hasDerivAt_id u).const_add s
      have hc := hd.scomp u hlin
      simpa [Function.comp_def] using hc
    exact hcurve_unique (t₀ := 0) ⟨by linarith, by linarith⟩
      hγ₁_cont hγ₂_cont hγ₁_ode hγ₂_ode (by rw [hstep_zero, add_zero]) t ht
  have hstep_fderiv0 : ∀ x : X, HasDerivAt (fun u => f (stepFlow u x)) (χ x) 0 := by
    intro x
    let e := chartAt (Euc n) x
    have he : e ∈ atlas (Euc n) X := chart_mem_atlas (Euc n) x
    have hx_src : x ∈ e.source := mem_chart_source (Euc n) x
    have hx_tgt : e x ∈ e.target := e.map_source hx_src
    have hd_e : HasDerivAt (e ∘ fun u => stepFlow u x) (W_chart e (e x)) 0 := by
      have h0 : (fun u => stepFlow u x) 0 ∈ e.source := by dsimp only; rw [hstep_zero]; exact hx_src
      have h := hstep_ode x 0 ⟨by linarith, by linarith⟩ e he h0
      dsimp only at h
      rwa [hstep_zero] at h
    have hfe_cd := contDiffOn_comp_chart_symm le_rfl (hmax he) hf
    have hd_f : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x))
        ((e ∘ fun u => stepFlow u x) 0) := by
      change HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e (stepFlow 0 x))
      rw [hstep_zero]
      exact ((hfe_cd.contDiffAt (e.open_target.mem_nhds hx_tgt)).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp := hd_f.comp_hasDerivAt 0 hd_e
    rw [hW_df he hx_src] at hcomp
    have hcont0 : ContinuousAt (fun u => stepFlow u x) 0 :=
      (hstep_cont_curve x).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hev : (fun u => f (stepFlow u x)) =ᶠ[𝓝 (0 : ℝ)]
        (f ∘ e.symm) ∘ (e ∘ fun u => stepFlow u x) := by
      filter_upwards [hcont0.eventually (e.open_source.mem_nhds
        (by dsimp only; rw [hstep_zero]; exact hx_src))] with u hu
      change f (stepFlow u x) = f (e.symm (e (stepFlow u x)))
      rw [e.left_inv hu]
    exact hcomp.congr_of_eventuallyEq hev
  -- Step 5: Global flow `Φ t x := (stepFlow (t / N))^[N] x` on `[-T, T] × X`.
  let N : ℕ := ⌈2 * T / τ⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hTN : T / (N : ℝ) ≤ τ / 2 := by
    have h1 : 2 * T / τ ≤ (N : ℝ) := by
      have hceil : 2 * T / τ ≤ (⌈2 * T / τ⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [N]; push_cast; linarith
    have h2 : 2 * T ≤ (N : ℝ) * τ := (div_le_iff₀ hτ_pos).mp h1
    rw [div_le_div_iff₀ hN_pos two_pos]
    linarith
  let Φ (t : ℝ) (x : X) : X := (stepFlow (t / (N : ℝ)))^[N] x
  have hΦ_zero : ∀ x : X, Φ 0 x = x := by
    intro x
    dsimp only [Φ]
    rw [zero_div]
    have hiter : ∀ k : ℕ, (stepFlow 0)^[k] x = x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hstep_zero]
    exact hiter N
  have hΦ_cont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Set.Icc (-T) T ×ˢ Set.univ) :=
    iterate_stepFlow_continuousOn hN_pos (by linarith) hstep_cont N
  have hΦ_group : ∀ {s t : ℝ} (x : X), |s| ≤ T → |t| ≤ T →
      Φ t (Φ s x) = Φ (s + t) x := by
    intro s t x hs ht
    have hsN : |s / (N : ℝ)| ≤ τ := by
      rw [abs_div, abs_of_pos hN_pos]
      exact (div_le_div_of_nonneg_right hs hN_pos.le).trans (by linarith)
    have htN : |t / (N : ℝ)| ≤ τ := by
      rw [abs_div, abs_of_pos hN_pos]
      exact (div_le_div_of_nonneg_right ht hN_pos.le).trans (by linarith)
    have hAB : ∀ z, stepFlow (t / (N : ℝ)) (stepFlow (s / (N : ℝ)) z) =
        stepFlow ((s + t) / (N : ℝ)) z := fun z => by
      rw [hstep_group z hsN htN, add_div]
    have hBA : ∀ z, stepFlow (s / (N : ℝ)) (stepFlow (t / (N : ℝ)) z) =
        stepFlow ((s + t) / (N : ℝ)) z := fun z => by
      rw [hstep_group z htN hsN, add_comm (t / (N : ℝ)), add_div]
    exact iterate_comm_eq hAB hBA N x
  have hΦ_eq_step : ∀ {h : ℝ} (x : X), |h| ≤ τ → Φ h x = stepFlow h x := by
    intro h x hh
    have hiter : ∀ k : ℕ, k ≤ N →
        (stepFlow (h / (N : ℝ)))^[k] x = stepFlow ((k : ℝ) * (h / (N : ℝ))) x := by
      intro k
      induction k with
      | zero =>
        intro _; simp [hstep_zero]
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
        have h1 : |(k : ℝ) * (h / (N : ℝ))| ≤ τ := by
          rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hN_pos]
          have hkN : (k : ℝ) / (N : ℝ) ≤ 1 :=
            (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)
          calc (k : ℝ) * (|h| / (N : ℝ)) = ((k : ℝ) / (N : ℝ)) * |h| := by ring
            _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right hkN (abs_nonneg h)
            _ = |h| := one_mul _
            _ ≤ τ := hh
        have h2 : |h / (N : ℝ)| ≤ τ := by
          rw [abs_div, abs_of_pos hN_pos]
          have h1N : (1 : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
          exact (div_le_self (abs_nonneg h) h1N).trans hh
        rw [hstep_group x h1 h2]
        congr 1
        push_cast; ring
    rw [show Φ h x = (stepFlow (h / (N : ℝ)))^[N] x from rfl, hiter N le_rfl]
    congr 1
    exact mul_div_cancel₀ h hN_pos.ne'
  have hΦ_fderiv : ∀ (x : X) {t : ℝ}, t ∈ Set.Ioo (-T) T →
      HasDerivAt (fun r => f (Φ r x)) (χ (Φ t x)) t := by
    intro x t ht
    have ht_le : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    let δ : ℝ := min T τ
    have hδ_pos : 0 < δ := lt_min hT_pos hτ_pos
    have hev : (fun r => f (Φ r x)) =ᶠ[𝓝 t] fun r => f (stepFlow (r - t) (Φ t x)) := by
      filter_upwards [Metric.ball_mem_nhds t hδ_pos] with r hr
      have hrt : |r - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hr
      have hrt_T : |r - t| ≤ T := (hrt.le).trans (min_le_left _ _)
      have hrt_τ : |r - t| ≤ τ := (hrt.le).trans (min_le_right _ _)
      have hadd : t + (r - t) = r := add_sub_cancel t r
      have hflow_eq : Φ r x = stepFlow (r - t) (Φ t x) := by
        calc Φ r x = Φ (t + (r - t)) x := by rw [hadd]
          _ = Φ (r - t) (Φ t x) := (hΦ_group x ht_le hrt_T).symm
          _ = stepFlow (r - t) (Φ t x) := hΦ_eq_step (Φ t x) hrt_τ
      rw [hflow_eq]
    have hd0 : HasDerivAt (fun u => f (stepFlow u (Φ t x))) (χ (Φ t x)) (t - t) := by
      rw [sub_self]; exact hstep_fderiv0 (Φ t x)
    have hsub : HasDerivAt (fun r : ℝ => r - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := HasDerivAt.comp (h₂ := fun u => f (stepFlow u (Φ t x))) (h := fun r : ℝ => r - t)
      t hd0 hsub
    simpa [Function.comp_def] using hcomp.congr_of_eventuallyEq hev
  exact ⟨Φ, hΦ_zero, hΦ_cont, hΦ_group, hΦ_fderiv⟩

/-- **Global Compact Regular Cobordism Product Theorem on Smooth Manifolds**:
Let `X` be a smooth, metrizable, second-countable `n`-manifold, `f : X → ℝ` be `C^∞`, and `a < b`.
If the cobordism slab `f⁻¹([a, b])` is compact and contains no critical points of `f`, then there
exists a homeomorphism `h : f⁻¹([a, b]) ≃ₜ f⁻¹({a}) × [a, b]` preserving `f`-levels
(`(h x).2.1 = f x.1`) and restricting to the identity on the bottom level `f⁻¹({a})`. -/
theorem regular_compact_cobordism_product_manifold
    {n : ℕ} {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓘(ℝ, Euc n)) ∞ X]
    {f : X → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (hab : a < b)
    (hK : IsCompact (f ⁻¹' Set.Icc a b))
    (hreg : ∀ x : X, a ≤ f x → f x ≤ b → ¬ IsCriticalPt n f x) :
    ∃ h : ↑(f ⁻¹' Set.Icc a b) ≃ₜ (↑(f ⁻¹' {a}) × Set.Icc a b),
      (∀ x, (h x).2.1 = f x.1) ∧
      (∀ x : ↑(f ⁻¹' Set.Icc a b), f x.1 = a → (h x).1.1 = x.1) := by
  classical
  let K : Set X := f ⁻¹' Set.Icc a b
  have hK_comp : IsCompact K := hK
  -- Trivial case: `K = ∅`
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · have hnoK : ∀ x : ↑(f ⁻¹' Set.Icc a b), False := fun x => by
      have hx : x.1 ∈ K := x.2
      rw [hK_empty] at hx
      exact hx
    have hnoA : ∀ x : ↑(f ⁻¹' {a}), False := fun x => by
      have hx : x.1 ∈ K := ⟨x.2.ge, x.2.le.trans hab.le⟩
      rw [hK_empty] at hx
      exact hx
    let h : ↑(f ⁻¹' Set.Icc a b) ≃ₜ (↑(f ⁻¹' {a}) × Set.Icc a b) :=
      { toFun := fun x => (hnoK x).elim
        invFun := fun p => (hnoA p.1).elim
        left_inv := fun x => (hnoK x).elim
        right_inv := fun p => (hnoA p.1).elim
        continuous_toFun := continuous_iff_continuousAt.mpr fun x => (hnoK x).elim
        continuous_invFun := continuous_iff_continuousAt.mpr fun p => (hnoA p.1).elim }
    exact ⟨h, fun x => (hnoK x).elim, fun x _ => (hnoK x).elim⟩
  -- Main case: `K` is compact and nonempty.
  obtain ⟨W_one, S, χ, W_chart, hW_one_open, hKW_one, hχ_one, hS_comp, hS_ne, hS_closed,
    hW_zero_off_S, hW_c1, hW_push, hW_df⟩ :=
    exists_normalized_grad_atlas_field hf hK_comp hK_ne (fun x hx => hreg x hx.1 hx.2)
  let T : ℝ := 2 * (b - a) + 1
  have hT_pos : 0 < T := by dsimp only [T]; linarith
  obtain ⟨Φ, hΦ_zero, hΦ_cont, hΦ_group, hΦ_fderiv⟩ :=
    exists_global_flow_of_atlas_field hf hS_comp hS_ne hS_closed
      hW_zero_off_S hW_c1 hW_push hW_df hT_pos
  -- Clopen stay-in-`K` lemma: `f (Φ t x) = f x + t` and `Φ t x ∈ K`.
  have hstay : ∀ x ∈ K, ∀ s₁ s₂ : ℝ, s₁ ≤ 0 → 0 ≤ s₂ → a ≤ f x + s₁ → f x + s₂ ≤ b →
      ∀ t ∈ Set.Icc s₁ s₂, Φ t x ∈ K ∧ f (Φ t x) = f x + t := by
    intro x hx s₁ s₂ hs₁ hs₂ ha_le hb_le
    have hsub_T : Set.Icc s₁ s₂ ⊆ Set.Ioo (-T) T := fun t ht =>
      ⟨by dsimp only [T]; linarith [ht.1, hx.1, hx.2],
       by dsimp only [T]; linarith [ht.2, hx.1, hx.2]⟩
    let γ : ℝ → X := fun t => Φ t x
    have hγ_cont : ContinuousOn γ (Set.Icc (-T) T) :=
      hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, Set.mem_univ _⟩)
    let Stay : Set (Set.Icc s₁ s₂) := {t | γ t.1 ∈ K ∧ f (γ t.1) = f x + t.1}
    have hStay_ne : Stay.Nonempty := ⟨⟨0, ⟨hs₁, hs₂⟩⟩, by
      show Φ 0 x ∈ K ∧ f (Φ 0 x) = f x + 0
      rw [hΦ_zero, add_zero]
      exact ⟨hx, rfl⟩⟩
    have hStay_closed : IsClosed Stay := by
      have hγ_res : Continuous (fun t : Set.Icc s₁ s₂ => γ t.1) :=
        continuousOn_iff_continuous_domRestrict.mp
          (hγ_cont.mono fun t ht => Set.Ioo_subset_Icc_self (hsub_T ht))
      have h₁ : IsClosed {t : Set.Icc s₁ s₂ | γ t.1 ∈ K} := hK_comp.isClosed.preimage hγ_res
      have h₂ : IsClosed {t : Set.Icc s₁ s₂ | f (γ t.1) = f x + t.1} :=
        isClosed_eq (hf.continuous.comp hγ_res) (continuous_const.add continuous_subtype_val)
      exact h₁.inter h₂
    have hStay_open : IsOpen Stay := by
      rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      have hγ_cont_t₀ : ContinuousAt γ t₀.1 :=
        hγ_cont.continuousAt (Icc_mem_nhds (hsub_T t₀.2).1 (hsub_T t₀.2).2)
      have hnhds : ∀ᶠ s in 𝓝 t₀.1, s ∈ Set.Ioo (-T) T ∧ γ s ∈ W_one :=
        Filter.Eventually.and (isOpen_Ioo.mem_nhds (hsub_T t₀.2))
          (hγ_cont_t₀.eventually (hW_one_open.mem_nhds (hKW_one ht₀.1)))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
      let J : Set ℝ := Set.Ioo (t₀.1 - δ) (t₀.1 + δ)
      have hJ_sub : ∀ s ∈ J, s ∈ Set.Ioo (-T) T ∧ γ s ∈ W_one := fun s hs =>
        hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hconst : ∀ s ∈ J, f (γ s) - (f x + s) = f (γ t₀.1) - (f x + t₀.1) := by
        intro s hs
        have hhd : ∀ r ∈ J, HasDerivAt (fun u : ℝ => f (γ u) - (f x + u)) 0 r := by
          intro r hr
          have hd1 := hΦ_fderiv x (hJ_sub r hr).1
          rw [hχ_one (γ r) (hJ_sub r hr).2] at hd1
          have hd2 : HasDerivAt (fun u : ℝ => f x + u) 1 r := (hasDerivAt_id r).const_add (f x)
          have hd_sub : HasDerivAt (fun u : ℝ => f (γ u) - (f x + u)) (1 - 1) r := hd1.sub hd2
          rwa [sub_self] at hd_sub
        refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (G := ℝ)
          (f := fun u : ℝ => f (γ u) - (f x + u))
          (convex_Ioo (t₀.1 - δ) (t₀.1 + δ))
          (fun r hr => (hhd r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => by
            rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hhd r hr).hasFDerivAt.fderiv]
            ext; simp)
          hs ⟨by linarith, by linarith⟩
      have hopen_pre : IsOpen (((↑) : Set.Icc s₁ s₂ → ℝ) ⁻¹' J) :=
        isOpen_Ioo.preimage continuous_subtype_val
      filter_upwards [hopen_pre.mem_nhds ⟨by linarith, by linarith⟩] with t htJ
      have hfeq : f (γ t.1) = f x + t.1 := by linarith [ht₀.2, hconst t.1 htJ]
      exact ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, hfeq⟩
    have _ : PreconnectedSpace (Set.Icc s₁ s₂) := Subtype.preconnectedSpace isPreconnected_Icc
    have hStay_univ : Stay = Set.univ := IsClopen.eq_univ ⟨hStay_closed, hStay_open⟩ hStay_ne
    intro t ht
    have hmem : (⟨t, ht⟩ : Set.Icc s₁ s₂) ∈ Stay := by rw [hStay_univ]; exact Set.mem_univ _
    exact hmem
  -- Explicit homeomorphism `h : f⁻¹([a, b]) ≃ₜ f⁻¹({a}) × [a, b]`.
  have hbwd_prop : ∀ y : ↑(f ⁻¹' Set.Icc a b),
      Φ (-(f y.1 - a)) y.1 ∈ K ∧ f (Φ (-(f y.1 - a)) y.1) = a := by
    intro y
    have hres := hstay y.1 y.2 (-(f y.1 - a)) 0 (by linarith [y.2.1]) le_rfl
      (by linarith) (by linarith [y.2.2]) (-(f y.1 - a)) ⟨le_rfl, by linarith [y.2.1]⟩
    exact ⟨hres.1, by linarith [hres.2]⟩
  have hfwd_prop : ∀ (x : ↑(f ⁻¹' {a})) (t : Set.Icc a b),
      Φ (t.1 - a) x.1 ∈ K ∧ f (Φ (t.1 - a) x.1) = t.1 := by
    intro x t
    have hfx : f x.1 = a := x.2
    have hxK : x.1 ∈ K := ⟨hfx.ge, hfx.le.trans hab.le⟩
    have hres := hstay x.1 hxK 0 (b - a) le_rfl (sub_nonneg.mpr hab.le)
      (by linarith) (by linarith) (t.1 - a)
      ⟨sub_nonneg.mpr t.2.1, sub_le_sub_right t.2.2 a⟩
    exact ⟨hres.1, by linarith [hres.2]⟩
  let toFun : ↑(f ⁻¹' Set.Icc a b) → (↑(f ⁻¹' {a}) × Set.Icc a b) :=
    fun y => (⟨Φ (-(f y.1 - a)) y.1, (hbwd_prop y).2⟩, ⟨f y.1, y.2⟩)
  let invFun : (↑(f ⁻¹' {a}) × Set.Icc a b) → ↑(f ⁻¹' Set.Icc a b) :=
    fun p => ⟨Φ (p.2.1 - a) p.1.1, (hfwd_prop p.1 p.2).1⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro y
    apply Subtype.ext
    change Φ (f y.1 - a) (Φ (-(f y.1 - a)) y.1) = y.1
    have h1 : |-(f y.1 - a)| ≤ T := by
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr y.2.1)]
      dsimp only [T]; linarith [y.2.1, y.2.2]
    have h2 : |f y.1 - a| ≤ T := by
      rw [abs_of_nonneg (sub_nonneg.mpr y.2.1)]
      dsimp only [T]; linarith [y.2.1, y.2.2]
    rw [hΦ_group y.1 h1 h2, neg_add_cancel, hΦ_zero]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨x, t⟩
    apply Prod.ext
    · apply Subtype.ext
      change Φ (-(f (Φ (t.1 - a) x.1) - a)) (Φ (t.1 - a) x.1) = x.1
      rw [(hfwd_prop x t).2]
      have h1 : |t.1 - a| ≤ T := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
        dsimp only [T]; linarith [t.2.1, t.2.2]
      have h2 : |-(t.1 - a)| ≤ T := by rwa [abs_neg]
      rw [hΦ_group x.1 h1 h2, add_neg_cancel, hΦ_zero]
    · apply Subtype.ext
      exact (hfwd_prop x t).2
  have hcont_to : Continuous toFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk (hf.continuous.comp continuous_subtype_val) _)
    refine Continuous.subtype_mk ?_ _
    refine hΦ_cont.comp_continuous
      ((((hf.continuous.comp continuous_subtype_val).sub continuous_const).neg).prodMk
        continuous_subtype_val) ?_
    intro y
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · change -T ≤ -(f y.1 - a); dsimp only [T]; linarith [y.2.1, y.2.2]
    · change -(f y.1 - a) ≤ T; dsimp only [T]; linarith [y.2.1, y.2.2]
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    refine hΦ_cont.comp_continuous
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).prodMk
        (continuous_subtype_val.comp continuous_fst)) ?_
    rintro ⟨x, t⟩
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · change -T ≤ t.1 - a; dsimp only [T]; linarith [t.2.1, t.2.2]
    · change t.1 - a ≤ T; dsimp only [T]; linarith [t.2.1, t.2.2]
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv
  }, fun _ => rfl, fun y hy => ?_⟩
  change Φ (-(f y.1 - a)) y.1 = y.1
  rw [hy, sub_self, neg_zero, hΦ_zero]

/-- **Compact Regular Cobordism Product Theorem on `CappedInterior U`**:
Direct specialization of `regular_compact_cobordism_product_manifold` to `X = CappedInterior U`:
if `a < b` and `(f ∘ Subtype.val)⁻¹([a, b])` is compact in `CappedInterior U` and contains no
critical points of `f`, then `(f ∘ Subtype.val)⁻¹([a, b]) ≃ₜ (f ∘ Subtype.val)⁻¹({a}) × [a, b]`
preserving `f`-levels and restricting to the identity on the bottom level `f⁻¹({a})`. -/
theorem regular_compact_cobordism_product
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P}
    {f : CappedCylinder U → ℝ}
    (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    {a b : ℝ} (hab : a < b)
    (hK : IsCompact ((f ∘ Subtype.val : CappedInterior U → ℝ) ⁻¹' Set.Icc a b))
    (hreg : ∀ w : CappedInterior U, a ≤ f w.1 → f w.1 ≤ b →
      ¬ IsCriticalPt 5 (f ∘ Subtype.val : CappedInterior U → ℝ) w) :
    ∃ h : ↑((f ∘ Subtype.val : CappedInterior U → ℝ) ⁻¹' Set.Icc a b) ≃ₜ
        (↑((f ∘ Subtype.val : CappedInterior U → ℝ) ⁻¹' {a}) × Set.Icc a b),
      (∀ w, (h w).2.1 = f w.1.1) ∧
      (∀ w : ↑((f ∘ Subtype.val : CappedInterior U → ℝ) ⁻¹' Set.Icc a b),
        f w.1.1 = a → (h w).1.1 = w.1) :=
  regular_compact_cobordism_product_manifold hf_sm hab hK hreg

end CompactRegularCobordismProduct

end Poincare4DModern.Outer
