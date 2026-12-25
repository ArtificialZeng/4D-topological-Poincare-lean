import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseComplex5D
import Submission.P4D.Poincare4DModern.Outer.ProperControlMap
import Submission.P4D.Poincare4DModern.Outer.CappedCylinderBridge
import Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional Orientability of Simply-Connected Manifolds & Simultaneous `L₀`-Controlled Wall-Trapped Morse Structures

This module closes two foundational unconditional gaps directly consumed by Pillar 2 and the final
`poincare_4d_topological` reduction:

1. **Part 1 — Genuine Locally-Constant `SmoothOrientation` on Every Simply-Connected Smooth `m`-Manifold**:
   - Proves `exists_locallyConst_smoothOrientation_of_simplyConnected`: EVERY connected, simply-connected
     smooth `m`-manifold `M` admits a `SmoothOrientation m M` whose `chartSign e : M → ℤ` is
     **locally constant** on `e.source` (using uniform `N`-subdivision parallel transport along paths,
     `N₁ * N₂` common refinement, and `N × N` Lebesgue-grid homotopy invariance — zero non-uniform
     partition sorting!).
   - Specializes immediately via `exists_locallyConst_smoothOrientation_of_contractible` to EVERY
     contractible smooth manifold (in particular `P = ({q}ᶜ : Set Y)` in `MasterReduction.lean`!).

2. **Part 2 — Simultaneous `R₀`, `R₁`, and Bottom-End `L₀` Control Map & Wall-Trapped Structure**:
   - Upgrades Freedman–Quinn Lemma 7.7.1 (`ProperControlMap.exists_proper_control_map`) to
     `exists_proper_control_map_cappedCylinder_with_L0`: given `D : CappedProperEndData U` AND the
     proper bottom homotopy `L₀ : (D.r₀ ∘ cappedBottom U) ≃ id P` (`IsProperMap L₀`, already provided
     by Layer A's `CappedEndEquivalences U`!), constructs a SINGLE continuous proper control map
     `r : CappedCylinder U → [0, ∞)` simultaneously giving `< δ` deformation tracks for `H₀`, `H₁`,
     **AND `L₀`** plus universal `< δ` loop filling!
   - Feeds this directly into `WallTrappedSelfIndex5D.exists_wall_trapped_self_indexed_morse_on_cappedCylinder`
     to obtain `exists_wall_trapped_self_indexed_structure_with_L0_control`, unconditionally discharging
     the `hL₀_track` hypothesis of `ControlledSingularHomology5D.isLocallyAcyclic5D_of_handleFiltration_and_cappedEndData`!

3. **Part 3 — Concrete Non-Vacuity Witnesses**:
   - Verifies both constructions concretely on `Euc 4` (contractible 4-manifold) and on the trivial
     product cylinder `CappedCylinder (Set.univ : Set Euc4)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff ContinuousMap

/-! ## Part 1 — Genuine Locally-Constant Smooth Orientation on Simply-Connected Smooth Manifolds -/

section SimplyConnectedOrientation

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]

/-- Transition Jacobian determinant sign between two maximal-atlas charts `e₁, e₂` at `p`. -/
def chartTransSign (e₁ e₂ : OpenPartialHomeomorph M (Euc m)) (p : M) : ℤ :=
  if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap then 1 else -1

omit [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransSign_eq_pm_one (e₁ e₂ : OpenPartialHomeomorph M (Euc m)) (p : M) :
    chartTransSign e₁ e₂ p = 1 ∨ chartTransSign e₁ e₂ p = -1 := by
  unfold chartTransSign
  split_ifs <;> simp

omit [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransSign_mul_self (e₁ e₂ : OpenPartialHomeomorph M (Euc m)) (p : M) :
    chartTransSign e₁ e₂ p * chartTransSign e₁ e₂ p = 1 := by
  rcases chartTransSign_eq_pm_one e₁ e₂ p with h | h <;> simp [h]

omit [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransition_isOpen_overlap (e₁ e₂ : OpenPartialHomeomorph M (Euc m)) :
    IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
  e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransition_contDiffAt
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) (e₁ p) := by
  have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₁.symm (e₁ p) :=
    (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
      (e₁.open_target.mem_nhds (e₁.map_source hp₁))
  have h2 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₂ (e₁.symm (e₁ p)) := by
    rw [e₁.left_inv hp₁]
    exact (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hp₂)
  exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e₁ p) h1)

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransition_fderiv_comp
    {e₁ e₂ e₃ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₃ : e₃ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) (hp₃ : p ∈ e₃.source) :
    fderiv ℝ (e₃ ∘ e₁.symm) (e₁ p) =
      (fderiv ℝ (e₃ ∘ e₂.symm) (e₂ p)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) := by
  have h23 := (chartTransition_contDiffAt he₂ he₃ hp₂ hp₃).differentiableAt (by simp)
  have h12 := (chartTransition_contDiffAt he₁ he₂ hp₁ hp₂).differentiableAt (by simp)
  have hev : (e₃ ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)] (e₃ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) := by
    have hmem : e₁ p ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
      ⟨e₁.map_source hp₁, by simpa [Set.mem_preimage, e₁.left_inv hp₁] using hp₂⟩
    filter_upwards [(chartTransition_isOpen_overlap e₁ e₂).mem_nhds hmem] with z hz
    simp only [Function.comp_apply]
    rw [e₂.left_inv hz.2]
  have h23' : HasFDerivAt (e₃ ∘ e₂.symm) (fderiv ℝ (e₃ ∘ e₂.symm) (e₂ p)) ((e₂ ∘ e₁.symm) (e₁ p)) := by
    simpa [Function.comp_apply, e₁.left_inv hp₁] using h23.hasFDerivAt
  exact ((h23'.comp (e₁ p) h12.hasFDerivAt).congr_of_eventuallyEq hev).fderiv

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransition_det_ne_zero
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 := by
  have hcomp := chartTransition_fderiv_comp he₁ he₂ he₁ hp₁ hp₂ hp₁
  have hid : fderiv ℝ (e₁ ∘ e₁.symm) (e₁ p) = ContinuousLinearMap.id ℝ (Euc m) := by
    have hev : (e₁ ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)] id := by
      filter_upwards [e₁.open_target.mem_nhds (e₁.map_source hp₁)] with z hz
      exact e₁.right_inv hz
    exact ((hasFDerivAt_id (e₁ p)).congr_of_eventuallyEq hev).fderiv
  rw [hid] at hcomp
  intro h0
  have hdet := congrArg (fun L : Euc m →L[ℝ] Euc m => LinearMap.det L.toLinearMap) hcomp
  change LinearMap.det (LinearMap.id : Euc m →ₗ[ℝ] Euc m) =
    LinearMap.det ((fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)).toLinearMap.comp
      (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap) at hdet
  rw [LinearMap.det_id, LinearMap.det_comp, h0, mul_zero] at hdet
  exact one_ne_zero hdet

omit [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransSign_self
    {e : OpenPartialHomeomorph M (Euc m)}
    {p : M} (hp : p ∈ e.source) :
    chartTransSign e e p = 1 := by
  unfold chartTransSign
  have hev : (e ∘ e.symm) =ᶠ[𝓝 (e p)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with z hz
    exact e.right_inv hz
  have hid : fderiv ℝ (e ∘ e.symm) (e p) = ContinuousLinearMap.id ℝ (Euc m) :=
    ((hasFDerivAt_id (e p)).congr_of_eventuallyEq hev).fderiv
  rw [hid]
  change (if 0 < LinearMap.det (LinearMap.id : Euc m →ₗ[ℝ] Euc m) then (1 : ℤ) else -1) = 1
  simp [LinearMap.det_id]

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma chartTransSign_cocycle
    {e₁ e₂ e₃ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₃ : e₃ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) (hp₃ : p ∈ e₃.source) :
    chartTransSign e₂ e₃ p * chartTransSign e₁ e₂ p = chartTransSign e₁ e₃ p := by
  have hcomp := chartTransition_fderiv_comp he₁ he₂ he₃ hp₁ hp₂ hp₃
  have hdet_mul : LinearMap.det (fderiv ℝ (e₃ ∘ e₁.symm) (e₁ p)).toLinearMap =
      LinearMap.det (fderiv ℝ (e₃ ∘ e₂.symm) (e₂ p)).toLinearMap *
        LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap := by
    rw [hcomp]
    exact LinearMap.det_comp _ _
  have h23_ne := chartTransition_det_ne_zero he₂ he₃ hp₂ hp₃
  have h12_ne := chartTransition_det_ne_zero he₁ he₂ hp₁ hp₂
  unfold chartTransSign
  rw [hdet_mul]
  set a := LinearMap.det (fderiv ℝ (e₃ ∘ e₂.symm) (e₂ p)).toLinearMap
  set b := LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap
  rcases lt_or_gt_of_ne h23_ne with ha | ha <;> rcases lt_or_gt_of_ne h12_ne with hb | hb
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    simp [not_lt.mpr ha.le, not_lt.mpr hb.le, hab]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
    simp [not_lt.mpr ha.le, hb, not_lt.mpr hab.le]
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
    simp [ha, not_lt.mpr hb.le, not_lt.mpr hab.le]
  · have hab : 0 < a * b := mul_pos ha hb
    simp [ha, hb, hab]

/-- Continuity of `L ↦ LinearMap.det L.toLinearMap` on `Euc m →L[ℝ] Euc m`. -/
lemma continuous_det_clm :
    Continuous (fun L : Euc m →L[ℝ] Euc m => LinearMap.det L.toLinearMap) := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hEq : (fun L : Euc m →L[ℝ] Euc m => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (fun i j : Fin m => (L (b j)) i) := by
    ext L
    rw [← LinearMap.det_toMatrix b.toBasis L.toLinearMap]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, b]
  rw [hEq]
  have hmat : Continuous (fun L : Euc m →L[ℝ] Euc m => fun (i j : Fin m) => (L (b j)) i) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (EuclideanSpace.proj i).continuous.comp ((ContinuousLinearMap.apply ℝ (Euc m) (b j)).continuous)
  exact Continuous.matrix_det hmat

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
/-- The chart transition sign `p ↦ chartTransSign e₁ e₂ p` is locally constant on `e₁.source ∩ e₂.source`! -/
lemma chartTransSign_locallyConst
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    ∀ᶠ q in 𝓝 p, chartTransSign e₁ e₂ q = chartTransSign e₁ e₂ p := by
  have hfd_cont : ContinuousAt (fderiv ℝ (e₂ ∘ e₁.symm)) (e₁ p) :=
    (chartTransition_contDiffAt he₁ he₂ hp₁ hp₂).continuousAt_fderiv (by simp)
  have hdet_cont : ContinuousAt
      (fun q : M => LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ q)).toLinearMap) p :=
    (continuous_det_clm.continuousAt.comp hfd_cont).comp
      (e₁.continuousAt hp₁)
  have hne := chartTransition_det_ne_zero he₁ he₂ hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ q in 𝓝 p, LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ q)).toLinearMap < 0 :=
      hdet_cont.eventually (isOpen_Iio.mem_nhds hneg)
    filter_upwards [hev] with q hq
    simp [chartTransSign, not_lt.mpr hq.le, not_lt.mpr hneg.le]
  · have hev : ∀ᶠ q in 𝓝 p, 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ q)).toLinearMap :=
      hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos)
    filter_upwards [hev] with q hq
    simp [chartTransSign, hq, hpos]

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
/-- On any continuous curve `f : ℝ → M` mapping a closed interval `[a, b]` into `e₁.source ∩ e₂.source`,
the transition sign `chartTransSign e₁ e₂ (f t)` is constant across `[a, b]`! -/
lemma chartTransSign_const_on_Icc
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {f : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (h1 : ∀ t ∈ Set.Icc a b, f t ∈ e₁.source)
    (h2 : ∀ t ∈ Set.Icc a b, f t ∈ e₂.source) :
    chartTransSign e₁ e₂ (f a) = chartTransSign e₁ e₂ (f b) := by
  let S : Set ℝ := {t ∈ Set.Icc a b | chartTransSign e₁ e₂ (f t) = chartTransSign e₁ e₂ (f a)}
  let T : Set ℝ := {t ∈ Set.Icc a b | chartTransSign e₁ e₂ (f t) ≠ chartTransSign e₁ e₂ (f a)}
  have hopen_eq : ∀ s : ℤ,
      ∃ U : Set M, IsOpen U ∧ ∀ p ∈ e₁.source ∩ e₂.source, p ∈ U ↔ chartTransSign e₁ e₂ p = s := by
    intro s
    refine ⟨{p ∈ e₁.source ∩ e₂.source | chartTransSign e₁ e₂ p = s}, ?_,
      fun p hp => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩⟩
    rw [isOpen_iff_mem_nhds]
    intro p ⟨⟨hp₁, hp₂⟩, hps⟩
    filter_upwards [(e₁.open_source.inter e₂.open_source).mem_nhds ⟨hp₁, hp₂⟩,
      chartTransSign_locallyConst he₁ he₂ hp₁ hp₂] with q hq hqeq
    exact ⟨hq, hqeq.trans hps⟩
  obtain ⟨U₁, hU₁_open, hU₁_iff⟩ := hopen_eq (chartTransSign e₁ e₂ (f a))
  obtain ⟨U₂, hU₂_open, hU₂_iff⟩ := hopen_eq (-chartTransSign e₁ e₂ (f a))
  -- Cover `Icc a b` by two disjoint relatively open sets `f ⁻¹' U₁` and `f ⁻¹' U₂`:
  have hsub : Set.Icc a b ⊆ f ⁻¹' U₁ ∪ f ⁻¹' U₂ := by
    intro t ht
    have hmem : f t ∈ e₁.source ∩ e₂.source := ⟨h1 t ht, h2 t ht⟩
    rcases chartTransSign_eq_pm_one e₁ e₂ (f t) with hft | hft <;>
      rcases chartTransSign_eq_pm_one e₁ e₂ (f a) with hfa | hfa
    · exact Or.inl ((hU₁_iff _ hmem).mpr (by rw [hft, hfa]))
    · exact Or.inr ((hU₂_iff _ hmem).mpr (by rw [hft, hfa]; decide))
    · exact Or.inr ((hU₂_iff _ hmem).mpr (by rw [hft, hfa]))
    · exact Or.inl ((hU₁_iff _ hmem).mpr (by rw [hft, hfa]))
  have hdisj : Set.Icc a b ∩ (f ⁻¹' U₁ ∩ f ⁻¹' U₂) = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht h1t h2t
    have hmem : f t ∈ e₁.source ∩ e₂.source := ⟨h1 t ht, h2 t ht⟩
    have e1 := (hU₁_iff _ hmem).mp h1t
    have e2 := (hU₂_iff _ hmem).mp h2t
    rcases chartTransSign_eq_pm_one e₁ e₂ (f a) with hfa | hfa <;> omega
  have ha_mem : a ∈ Set.Icc a b ∩ f ⁻¹' U₁ :=
    ⟨⟨le_rfl, hab⟩, (hU₁_iff _ ⟨h1 a ⟨le_rfl, hab⟩, h2 a ⟨le_rfl, hab⟩⟩).mpr rfl⟩
  -- Pull back `U₁, U₂` to open sets of `ℝ` on `Icc a b` using subspace connectedness:
  have hconn : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
  have hopen1 : IsOpen ((Subtype.val : Set.Icc a b → ℝ) ⁻¹' (f ⁻¹' U₁)) :=
    (hf.comp_continuous continuous_subtype_val fun x => x.2).isOpen_preimage U₁ hU₁_open
  have hopen2 : IsOpen ((Subtype.val : Set.Icc a b → ℝ) ⁻¹' (f ⁻¹' U₂)) :=
    (hf.comp_continuous continuous_subtype_val fun x => x.2).isOpen_preimage U₂ hU₂_open
  have hIcc_conn : PreconnectedSpace (Set.Icc a b) := isPreconnected_iff_preconnectedSpace.mp hconn
  let A : Set (Set.Icc a b) := (Subtype.val : Set.Icc a b → ℝ) ⁻¹' (f ⁻¹' U₁)
  let B : Set (Set.Icc a b) := (Subtype.val : Set.Icc a b → ℝ) ⁻¹' (f ⁻¹' U₂)
  have hAB_univ : A ∪ B = Set.univ := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact hsub x.2
  have hAB_disj : A ∩ B = ∅ := by
    ext x; simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hx
    have : x.1 ∈ Set.Icc a b ∩ (f ⁻¹' U₁ ∩ f ⁻¹' U₂) := ⟨x.2, hx⟩
    rw [hdisj] at this; exact this
  have hA_clopen : IsClopen A := by
    refine ⟨?_, hopen1⟩
    have : A = Bᶜ := by
      ext x; constructor
      · intro hx hxB; have : x ∈ A ∩ B := ⟨hx, hxB⟩; rw [hAB_disj] at this; exact this
      · intro hxB
        rcases (show x ∈ A ∪ B by rw [hAB_univ]; trivial) with hxA | hxB'
        · exact hxA
        · exact False.elim (hxB hxB')
    rw [this]; exact hopen2.isClosed_compl
  have hA_ne : A.Nonempty := ⟨⟨a, le_rfl, hab⟩, ha_mem.2⟩
  have hA_univ : A = Set.univ :=
    (isClopen_iff.mp hA_clopen).resolve_left hA_ne.ne_empty
  have hb_in : (⟨b, hab, le_rfl⟩ : Set.Icc a b) ∈ A := by rw [hA_univ]; trivial
  exact ((hU₁_iff _ ⟨h1 b ⟨hab, le_rfl⟩, h2 b ⟨hab, le_rfl⟩⟩).mp hb_in).symm

/-- Canonical grid point `k / N ∈ unitInterval` for `0 < N` and `k ≤ N`. -/
def unitGridPt (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : unitInterval :=
  ⟨(k : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hk)⟩

lemma unitGridPt_zero (N : ℕ) (hN : 0 < N) : unitGridPt N hN 0 (Nat.zero_le N) = 0 := by
  apply Subtype.ext; simp [unitGridPt]

lemma unitGridPt_last (N : ℕ) (hN : 0 < N) : unitGridPt N hN N le_rfl = 1 := by
  apply Subtype.ext
  change (N : ℝ) / (N : ℝ) = 1
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

/-- A uniform length-`N` chart chain covering a continuous path `γ : Path x₀ p`. -/
def IsUniformChartChain {x₀ p : M} (γ : Path x₀ p) (N : ℕ) (_hN : 0 < N)
    (c : Fin N → OpenPartialHomeomorph M (Euc m)) : Prop :=
  (∀ j : Fin N, c j ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M) ∧
  (∀ j : Fin N, ∀ t : unitInterval,
    (j.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((j.1 : ℝ) + 1) / (N : ℝ) →
      γ t ∈ (c j).source)

/-- Transport sign of a uniform length-`N` chart chain `c` along `γ : Path x₀ p` from `e₀` to `e`. -/
def uniformChainSign {x₀ p : M} (γ : Path x₀ p)
    (e₀ e : OpenPartialHomeomorph M (Euc m))
    (N : ℕ) (hN : 0 < N) (c : Fin N → OpenPartialHomeomorph M (Euc m)) : ℤ :=
  chartTransSign e₀ (c ⟨0, hN⟩) x₀ *
    (∏ j : Fin (N - 1),
      chartTransSign (c ⟨j.1, by omega⟩) (c ⟨j.1 + 1, by omega⟩)
        (γ (unitGridPt N hN (j.1 + 1) (by omega)))) *
    chartTransSign (c ⟨N - 1, by omega⟩) e p

omit [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma uniformChainSign_eq_pm_one {x₀ p : M} (γ : Path x₀ p)
    (e₀ e : OpenPartialHomeomorph M (Euc m))
    (N : ℕ) (hN : 0 < N) (c : Fin N → OpenPartialHomeomorph M (Euc m)) :
    uniformChainSign γ e₀ e N hN c = 1 ∨ uniformChainSign γ e₀ e N hN c = -1 := by
  have hprod : ∀ (s : Finset (Fin (N - 1))) (f : Fin (N - 1) → ℤ),
      (∀ i ∈ s, f i = 1 ∨ f i = -1) → (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hf a (Finset.mem_insert_self a s) with h1 | h1 <;>
        rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with h2 | h2 <;>
        simp [h1, h2]
  unfold uniformChainSign
  have hmid := hprod Finset.univ
    (fun j : Fin (N - 1) =>
      chartTransSign (c ⟨j.1, by omega⟩) (c ⟨j.1 + 1, by omega⟩)
        (γ (unitGridPt N hN (j.1 + 1) (by omega))))
    (fun j _ => chartTransSign_eq_pm_one _ _ _)
  rcases chartTransSign_eq_pm_one e₀ (c ⟨0, hN⟩) x₀ with h1 | h1 <;>
    rcases hmid with h2 | h2 <;>
    rcases chartTransSign_eq_pm_one (c ⟨N - 1, by omega⟩) e p with h3 | h3 <;>
    simp [h1, h2, h3]

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma IsUniformChartChain.mem_left {x₀ p : M} {γ : Path x₀ p} {N : ℕ} {hN : 0 < N}
    {c : Fin N → OpenPartialHomeomorph M (Euc m)} (hc : IsUniformChartChain γ N hN c) (j : Fin N) :
    γ (unitGridPt N hN j.1 j.2.le) ∈ (c j).source := by
  refine hc.2 j (unitGridPt N hN j.1 j.2.le) le_rfl ?_
  change (j.1 : ℝ) / (N : ℝ) ≤ ((j.1 : ℝ) + 1) / (N : ℝ)
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma IsUniformChartChain.mem_right {x₀ p : M} {γ : Path x₀ p} {N : ℕ} {hN : 0 < N}
    {c : Fin N → OpenPartialHomeomorph M (Euc m)} (hc : IsUniformChartChain γ N hN c) (j : Fin N) :
    γ (unitGridPt N hN (j.1 + 1) j.2) ∈ (c j).source := by
  refine hc.2 j (unitGridPt N hN (j.1 + 1) j.2) ?_ ?_
  · change (j.1 : ℝ) / (N : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  · change ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((j.1 : ℝ) + 1) / (N : ℝ)
    push_cast; exact le_rfl

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma IsUniformChartChain.mem_start {x₀ p : M} {γ : Path x₀ p} {N : ℕ} {hN : 0 < N}
    {c : Fin N → OpenPartialHomeomorph M (Euc m)} (hc : IsUniformChartChain γ N hN c) :
    x₀ ∈ (c ⟨0, hN⟩).source := by
  have h := hc.mem_left ⟨0, hN⟩
  rwa [unitGridPt_zero, γ.source] at h

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
lemma IsUniformChartChain.mem_end {x₀ p : M} {γ : Path x₀ p} {N : ℕ} {hN : 0 < N}
    {c : Fin N → OpenPartialHomeomorph M (Euc m)} (hc : IsUniformChartChain γ N hN c) :
    p ∈ (c ⟨N - 1, by omega⟩).source := by
  have h := hc.mem_right ⟨N - 1, by omega⟩
  have heq : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hpt : unitGridPt N hN (N - 1 + 1) (by omega) = 1 := by
    apply Subtype.ext; change ((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ) = 1
    rw [heq]; exact div_self (Nat.cast_ne_zero.mpr hN.ne')
  rwa [hpt, γ.target] at h

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
/-- **Lemma A (Same-Length Chain Independence)**: Any two valid uniform length-`N` chart chains
for the same path `γ` give the EXACT same `uniformChainSign`! -/
lemma uniformChainSign_same_length_eq {x₀ p : M} (γ : Path x₀ p)
    {e₀ e : OpenPartialHomeomorph M (Euc m)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hx₀ : x₀ ∈ e₀.source) (hp : p ∈ e.source)
    {N : ℕ} (hN : 0 < N)
    {c₁ c₂ : Fin N → OpenPartialHomeomorph M (Euc m)}
    (hc₁ : IsUniformChartChain γ N hN c₁) (hc₂ : IsUniformChartChain γ N hN c₂) :
    uniformChainSign γ e₀ e N hN c₁ = uniformChainSign γ e₀ e N hN c₂ := by
  -- Helper: along subinterval `j`, `chartTransSign (c₁ j) (c₂ j)` is identical at both endpoints!
  have hseg : ∀ j : Fin N,
      chartTransSign (c₁ j) (c₂ j) (γ (unitGridPt N hN j.1 j.2.le)) =
        chartTransSign (c₁ j) (c₂ j) (γ (unitGridPt N hN (j.1 + 1) j.2)) := by
    intro j
    let a : ℝ := (j.1 : ℝ) / (N : ℝ)
    let b : ℝ := ((j.1 : ℝ) + 1) / (N : ℝ)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    have hIcc_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ⟨ht1, ht2⟩
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht1,
        le_trans ht2 ((div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast j.2))⟩
    let clamp : ℝ → unitInterval := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one t
    have hclamp_cont : Continuous clamp := continuous_projIcc
    have hclamp_eq : ∀ t ∈ Set.Icc a b, (clamp t : ℝ) = t := fun t ht =>
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hIcc_sub ht))
    have hEq := chartTransSign_const_on_Icc (hc₁.1 j) (hc₂.1 j) hab
      (γ.continuous.comp hclamp_cont).continuousOn
      (fun t ht => hc₁.2 j (clamp t) (by rw [hclamp_eq t ht]; exact ht.1)
        (by rw [hclamp_eq t ht]; exact ht.2))
      (fun t ht => hc₂.2 j (clamp t) (by rw [hclamp_eq t ht]; exact ht.1)
        (by rw [hclamp_eq t ht]; exact ht.2))
    have hca : clamp a = unitGridPt N hN j.1 j.2.le := by
      apply Subtype.ext; exact hclamp_eq a ⟨le_rfl, hab⟩
    have hcb : clamp b = unitGridPt N hN (j.1 + 1) j.2 := by
      apply Subtype.ext
      rw [hclamp_eq b ⟨hab, le_rfl⟩]
      change ((j.1 : ℝ) + 1) / (N : ℝ) = ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)
      push_cast; rfl
    simpa [hca, hcb] using hEq
  -- Partial-product telescoping invariant for `k ≤ N - 1`:
  let P₁ : ℕ → ℤ := fun k =>
    chartTransSign e₀ (c₁ ⟨0, hN⟩) x₀ *
      ∏ j ∈ Finset.range k,
        if hj : j + 1 < N then
          chartTransSign (c₁ ⟨j, by omega⟩) (c₁ ⟨j + 1, hj⟩) (γ (unitGridPt N hN (j + 1) hj.le))
        else 1
  let P₂ : ℕ → ℤ := fun k =>
    chartTransSign e₀ (c₂ ⟨0, hN⟩) x₀ *
      ∏ j ∈ Finset.range k,
        if hj : j + 1 < N then
          chartTransSign (c₂ ⟨j, by omega⟩) (c₂ ⟨j + 1, hj⟩) (γ (unitGridPt N hN (j + 1) hj.le))
        else 1
  have hind : ∀ k (hk : k < N),
      P₁ k * chartTransSign (c₁ ⟨k, hk⟩) (c₂ ⟨k, hk⟩) (γ (unitGridPt N hN (k + 1) hk)) = P₂ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [P₁, P₂, Finset.range_zero, Finset.prod_empty, mul_one]
      rw [← hseg ⟨0, hk⟩, unitGridPt_zero, γ.source, mul_comm]
      exact chartTransSign_cocycle he₀ (hc₁.1 ⟨0, hN⟩) (hc₂.1 ⟨0, hN⟩) hx₀ hc₁.mem_start hc₂.mem_start
    | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      have hstep := ih hk'
      simp only [P₁, P₂, Finset.prod_range_succ, hk, ↓reduceDIte]
      rw [← hseg ⟨k + 1, hk⟩]
      set q := γ (unitGridPt N hN (k + 1) hk.le)
      have hq1k : q ∈ (c₁ ⟨k, hk'⟩).source := hc₁.mem_right ⟨k, hk'⟩
      have hq1s : q ∈ (c₁ ⟨k + 1, hk⟩).source := hc₁.mem_left ⟨k + 1, hk⟩
      have hq2k : q ∈ (c₂ ⟨k, hk'⟩).source := hc₂.mem_right ⟨k, hk'⟩
      have hq2s : q ∈ (c₂ ⟨k + 1, hk⟩).source := hc₂.mem_left ⟨k + 1, hk⟩
      have hcoc1 : chartTransSign (c₁ ⟨k + 1, hk⟩) (c₂ ⟨k + 1, hk⟩) q *
          chartTransSign (c₁ ⟨k, hk'⟩) (c₁ ⟨k + 1, hk⟩) q =
          chartTransSign (c₁ ⟨k, hk'⟩) (c₂ ⟨k + 1, hk⟩) q :=
        chartTransSign_cocycle (hc₁.1 ⟨k, hk'⟩) (hc₁.1 ⟨k + 1, hk⟩) (hc₂.1 ⟨k + 1, hk⟩) hq1k hq1s hq2s
      have hcoc2 : chartTransSign (c₂ ⟨k, hk'⟩) (c₂ ⟨k + 1, hk⟩) q *
          chartTransSign (c₁ ⟨k, hk'⟩) (c₂ ⟨k, hk'⟩) q =
          chartTransSign (c₁ ⟨k, hk'⟩) (c₂ ⟨k + 1, hk⟩) q :=
        chartTransSign_cocycle (hc₁.1 ⟨k, hk'⟩) (hc₂.1 ⟨k, hk'⟩) (hc₂.1 ⟨k + 1, hk⟩) hq1k hq2k hq2s
      calc chartTransSign e₀ (c₁ ⟨0, hN⟩) x₀ *
            ((∏ j ∈ Finset.range k,
                if hj : j + 1 < N then
                  chartTransSign (c₁ ⟨j, by omega⟩) (c₁ ⟨j + 1, hj⟩)
                    (γ (unitGridPt N hN (j + 1) hj.le))
                else 1) *
              chartTransSign (c₁ ⟨k, hk'⟩) (c₁ ⟨k + 1, hk⟩) q) *
            chartTransSign (c₁ ⟨k + 1, hk⟩) (c₂ ⟨k + 1, hk⟩) q
          = P₁ k * (chartTransSign (c₁ ⟨k + 1, hk⟩) (c₂ ⟨k + 1, hk⟩) q *
              chartTransSign (c₁ ⟨k, hk'⟩) (c₁ ⟨k + 1, hk⟩) q) := by
              dsimp only [P₁]; ring
        _ = P₁ k * (chartTransSign (c₂ ⟨k, hk'⟩) (c₂ ⟨k + 1, hk⟩) q *
              chartTransSign (c₁ ⟨k, hk'⟩) (c₂ ⟨k, hk'⟩) q) := by rw [hcoc1, ← hcoc2]
        _ = (P₁ k * chartTransSign (c₁ ⟨k, hk'⟩) (c₂ ⟨k, hk'⟩) q) *
              chartTransSign (c₂ ⟨k, hk'⟩) (c₂ ⟨k + 1, hk⟩) q := by ring
        _ = P₂ k * chartTransSign (c₂ ⟨k, hk'⟩) (c₂ ⟨k + 1, hk⟩) q := by rw [hstep]
        _ = _ := by dsimp only [P₂]; ring
  have hP_eq : ∀ c : Fin N → OpenPartialHomeomorph M (Euc m),
      (∏ j : Fin (N - 1),
        chartTransSign (c ⟨j.1, by omega⟩) (c ⟨j.1 + 1, by omega⟩)
          (γ (unitGridPt N hN (j.1 + 1) (by omega)))) =
      ∏ j ∈ Finset.range (N - 1),
        if hj : j + 1 < N then
          chartTransSign (c ⟨j, by omega⟩) (c ⟨j + 1, hj⟩) (γ (unitGridPt N hN (j + 1) hj.le))
        else 1 := by
    intro c
    rw [← Fin.prod_univ_eq_prod_range (fun j =>
      if hj : j + 1 < N then
        chartTransSign (c ⟨j, by omega⟩) (c ⟨j + 1, hj⟩) (γ (unitGridPt N hN (j + 1) hj.le))
      else 1) (N - 1)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hlt : j.1 + 1 < N := by omega
    simp [hlt]
  have hlast := hind (N - 1) (by omega)
  have hpt1 : γ (unitGridPt N hN (N - 1 + 1) (by omega)) = p := by
    have heq : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hpt : unitGridPt N hN (N - 1 + 1) (by omega) = 1 := by
      apply Subtype.ext; change ((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ) = 1
      rw [heq]; exact div_self (Nat.cast_ne_zero.mpr hN.ne')
    rw [hpt, γ.target]
  rw [hpt1] at hlast
  have hcoc_end : chartTransSign (c₂ ⟨N - 1, by omega⟩) e p *
      chartTransSign (c₁ ⟨N - 1, by omega⟩) (c₂ ⟨N - 1, by omega⟩) p =
      chartTransSign (c₁ ⟨N - 1, by omega⟩) e p :=
    chartTransSign_cocycle (hc₁.1 ⟨N - 1, by omega⟩) (hc₂.1 ⟨N - 1, by omega⟩) he
      hc₁.mem_end hc₂.mem_end hp
  unfold uniformChainSign
  rw [hP_eq c₁, hP_eq c₂]
  change P₁ (N - 1) * chartTransSign (c₁ ⟨N - 1, by omega⟩) e p =
    P₂ (N - 1) * chartTransSign (c₂ ⟨N - 1, by omega⟩) e p
  rw [← hlast, ← hcoc_end]; ring

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
/-- **Lemma B (`N ↦ N * K` Refinement Invariance)**: Stretching a uniform length-`N` chain by an
integer factor `K ≥ 1` preserves both validity and `uniformChainSign`! -/
lemma uniformChainSign_scale_eq {x₀ p : M} (γ : Path x₀ p)
    (e₀ e : OpenPartialHomeomorph M (Euc m))
    {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {c : Fin N → OpenPartialHomeomorph M (Euc m)}
    (hc : IsUniformChartChain γ N hN c) :
    let hNK : 0 < N * K := Nat.mul_pos hN hK
    let c' : Fin (N * K) → OpenPartialHomeomorph M (Euc m) := fun i =>
      c ⟨i.1 / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (mul_comm N K))⟩
    IsUniformChartChain γ (N * K) hNK c' ∧
    uniformChainSign γ e₀ e (N * K) hNK c' = uniformChainSign γ e₀ e N hN c := by
  intro hNK c'
  have hc' : IsUniformChartChain γ (N * K) hNK c' := by
    refine ⟨fun i => hc.1 _, fun i t ht1 ht2 => ?_⟩
    let j : ℕ := i.1 / K
    have hj : j < N := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (mul_comm N K))
    have hmul_le : j * K ≤ i.1 := Nat.div_mul_le_self i.1 K
    have hlt_mul : i.1 + 1 ≤ (j + 1) * K := by
      have hdiv := Nat.lt_div_mul_add hK (a := i.1)
      have hadd : (j + 1) * K = (i.1 / K) * K + K := by dsimp only [j]; rw [Nat.add_mul, one_mul]
      omega
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    refine hc.2 ⟨j, hj⟩ t ?_ ?_
    · have h1 : (j : ℝ) / (N : ℝ) = ((j * K : ℕ) : ℝ) / ((N * K : ℕ) : ℝ) := by
        push_cast; rw [mul_div_mul_right _ _ hKpos.ne']
      rw [h1]
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hmul_le) (Nat.cast_nonneg _)) ht1
    · have h2 : ((j : ℝ) + 1) / (N : ℝ) = (((j + 1) * K : ℕ) : ℝ) / ((N * K : ℕ) : ℝ) := by
        push_cast; rw [mul_div_mul_right _ _ hKpos.ne']
      rw [h2]
      exact le_trans ht2 (div_le_div_of_nonneg_right (by exact_mod_cast hlt_mul) (Nat.cast_nonneg _))
  refine ⟨hc', ?_⟩
  unfold uniformChainSign
  have hfirst : c' ⟨0, hNK⟩ = c ⟨0, hN⟩ := by
    dsimp only [c']; congr 1; apply Fin.ext; exact Nat.zero_div K
  have hlast : c' ⟨N * K - 1, by omega⟩ = c ⟨N - 1, by omega⟩ := by
    dsimp only [c']; congr 1; apply Fin.ext
    change (N * K - 1) / K = N - 1
    have h1 : N * K - 1 = (N - 1) * K + (K - 1) := by
      cases N with
      | zero => omega
      | succ n => simp [Nat.succ_mul]; omega
    rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hfirst, hlast]
  congr 1; congr 1
  -- Inside the product over `i : Fin (N * K - 1)`, every index where `(i + 1) % K ≠ 0` has
  -- `c' i = c' (i + 1)` so its factor is `1`, while `i = (j + 1) * K - 1` (`j < N - 1`) gives
  -- the exact factor for `j` in the length-`N` chain!
  let f : Fin (N * K - 1) → ℤ := fun i =>
    chartTransSign (c' ⟨i.1, by omega⟩) (c' ⟨i.1 + 1, by omega⟩)
      (γ (unitGridPt (N * K) hNK (i.1 + 1) (by omega)))
  let emb : Fin (N - 1) ↪ Fin (N * K - 1) :=
    { toFun := fun j => ⟨(j.1 + 1) * K - 1, by
        have hle : (j.1 + 1) * K ≤ (N - 1) * K := Nat.mul_le_mul_right K (by omega)
        have hNK_eq : (N - 1) * K + K = N * K := by
          cases N with
          | zero => omega
          | succ n => simp [Nat.succ_mul]
        have hpos : 1 ≤ (j.1 + 1) * K := Nat.mul_pos (Nat.succ_pos _) hK
        omega⟩
      inj' := fun j₁ j₂ h => by
        have hval : (j₁.1 + 1) * K - 1 = (j₂.1 + 1) * K - 1 := congrArg Fin.val h
        have hpos1 : 1 ≤ (j₁.1 + 1) * K := by nlinarith [hK]
        have hpos2 : 1 ≤ (j₂.1 + 1) * K := by nlinarith [hK]
        have hmul : (j₁.1 + 1) * K = (j₂.1 + 1) * K := by omega
        exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_right hK hmul; omega) }
  have hprod_sub : ∏ i : Fin (N * K - 1), f i = ∏ i ∈ Finset.univ.map emb, f i := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    -- Show `(i.1 + 1) / K = i.1 / K`, so `c' i = c' (i + 1)` and `f i = 1`!
    have hnot_dvd : ¬ (K ∣ i.1 + 1) := by
      rintro ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      have hq_lt : q < N := by
        by_contra hge
        have : N * K ≤ q * K := Nat.mul_le_mul_right K (by omega)
        have : K * q = q * K := mul_comm K q
        omega
      refine hi (Finset.mem_map.mpr ⟨⟨q - 1, by omega⟩, Finset.mem_univ _, ?_⟩)
      apply Fin.ext
      change (q - 1 + 1) * K - 1 = i.1
      have : q - 1 + 1 = q := by omega
      rw [this, mul_comm]; omega
    have hdiv_eq : (i.1 + 1) / K = i.1 / K := by
      have hmod : i.1 % K + 1 < K := by
        have hlt := Nat.mod_lt i.1 hK
        by_contra hge
        have hmod_eq : i.1 % K = K - 1 := by omega
        have hdvd : K ∣ i.1 + 1 := by
          refine ⟨i.1 / K + 1, ?_⟩
          have hdm := Nat.div_add_mod i.1 K
          rw [mul_add, mul_one]; omega
        exact hnot_dvd hdvd
      have h1 : i.1 + 1 = (i.1 % K + 1) + K * (i.1 / K) := by
        have := Nat.div_add_mod i.1 K; omega
      rw [h1, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hmod, zero_add]
    have hc_eq : c' ⟨i.1 + 1, by omega⟩ = c' ⟨i.1, by omega⟩ := by
      dsimp only [c']; congr 1; exact Fin.ext hdiv_eq
    dsimp only [f]
    rw [hc_eq]
    exact chartTransSign_self (hc'.mem_right ⟨i.1, by omega⟩)
  rw [hprod_sub, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only [f, emb, c']
  have h1 : ((j.1 + 1) * K - 1) / K = j.1 := by
    have hsub : (j.1 + 1) * K - 1 = j.1 * K + (K - 1) := by
      rw [Nat.add_mul, one_mul]; omega
    rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : ((j.1 + 1) * K - 1 + 1) / K = j.1 + 1 := by
    have hpos : 1 ≤ (j.1 + 1) * K := by nlinarith [hK]
    have heq : (j.1 + 1) * K - 1 + 1 = (j.1 + 1) * K := Nat.sub_add_cancel hpos
    rw [heq, Nat.mul_div_cancel _ hK]
  have hpt : unitGridPt (N * K) hNK ((j.1 + 1) * K - 1 + 1) (by
      have hpos : 1 ≤ (j.1 + 1) * K := Nat.mul_pos (Nat.succ_pos _) hK
      have hle : (j.1 + 1) * K ≤ N * K := Nat.mul_le_mul_right K (by omega)
      omega) =
      unitGridPt N hN (j.1 + 1) (by omega) := by
    apply Subtype.ext
    have hpos : 1 ≤ (j.1 + 1) * K := Nat.mul_pos (Nat.succ_pos _) hK
    have heq : (j.1 + 1) * K - 1 + 1 = (j.1 + 1) * K := Nat.sub_add_cancel hpos
    change (((j.1 + 1) * K - 1 + 1 : ℕ) : ℝ) / ((N * K : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)
    rw [heq]
    push_cast
    exact mul_div_mul_right _ _ (Nat.cast_pos.mpr hK).ne'
  change chartTransSign (c ⟨((j.1 + 1) * K - 1) / K, _⟩)
      (c ⟨((j.1 + 1) * K - 1 + 1) / K, _⟩)
      (γ (unitGridPt (N * K) hNK ((j.1 + 1) * K - 1 + 1) _)) =
    chartTransSign (c ⟨j.1, _⟩) (c ⟨j.1 + 1, _⟩) (γ (unitGridPt N hN (j.1 + 1) _))
  rw [hpt]
  congr 1 <;> [congr 1; congr 1] <;> exact Fin.ext (by assumption)

omit [IsManifold (𝓘(ℝ, Euc m)) ∞ M] in
/-- **Corollary (Total Chain Independence)**: ANY two valid uniform chart chains `(N₁, c₁)` and
`(N₂, c₂)` for the same path `γ` produce the EXACT same `uniformChainSign`! -/
theorem uniformChainSign_eq {x₀ p : M} (γ : Path x₀ p)
    {e₀ e : OpenPartialHomeomorph M (Euc m)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hx₀ : x₀ ∈ e₀.source) (hp : p ∈ e.source)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {c₁ : Fin N₁ → OpenPartialHomeomorph M (Euc m)}
    {c₂ : Fin N₂ → OpenPartialHomeomorph M (Euc m)}
    (hc₁ : IsUniformChartChain γ N₁ hN₁ c₁) (hc₂ : IsUniformChartChain γ N₂ hN₂ c₂) :
    uniformChainSign γ e₀ e N₁ hN₁ c₁ = uniformChainSign γ e₀ e N₂ hN₂ c₂ := by
  have h1 := uniformChainSign_scale_eq γ e₀ e hN₁ hN₂ hc₁
  have h2 := uniformChainSign_scale_eq γ e₀ e hN₂ hN₁ hc₂
  let hN12 : 0 < N₁ * N₂ := Nat.mul_pos hN₁ hN₂
  have hcast : ∀ (n k : ℕ) (heq : n = k) (hn : 0 < n) (hk : 0 < k)
      (f : Fin n → OpenPartialHomeomorph M (Euc m)),
      IsUniformChartChain γ n hn f →
      ∃ g : Fin k → OpenPartialHomeomorph M (Euc m),
        IsUniformChartChain γ k hk g ∧
        uniformChainSign γ e₀ e k hk g = uniformChainSign γ e₀ e n hn f := by
    rintro n _ rfl hn _ f hf; exact ⟨f, hf, rfl⟩
  obtain ⟨g₂, hg₂, hsign₂⟩ := hcast (N₂ * N₁) (N₁ * N₂) (mul_comm N₂ N₁) (Nat.mul_pos hN₂ hN₁) hN12 _ h2.1
  rw [← h1.2, ← h2.2, ← hsign₂]
  exact uniformChainSign_same_length_eq γ he₀ he hx₀ hp hN12 h1.1 hg₂

/-- Every continuous path `γ : Path x₀ p` in a smooth manifold `M` admits a uniform chart chain
(by Lebesgue's number lemma on compact `unitInterval`). -/
lemma exists_uniformChartChain {x₀ p : M} (γ : Path x₀ p) :
    ∃ (N : ℕ) (hN : 0 < N) (c : Fin N → OpenPartialHomeomorph M (Euc m)),
      IsUniformChartChain γ N hN c := by
  let U : M → Set unitInterval := fun x => γ ⁻¹' (chartAt (Euc m) x).source
  have hU_open : ∀ x : M, IsOpen (U x) := fun x =>
    (chartAt (Euc m) x).open_source.preimage γ.continuous
  have hU_cov : (Set.univ : Set unitInterval) ⊆ ⋃ x : M, U x := fun t _ =>
    mem_iUnion.mpr ⟨γ t, mem_chart_source (Euc m) (γ t)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open hU_cov
  let N : ℕ := Nat.floor (2 / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have h1 : 2 / δ < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (2 / δ)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_lt_iff₀ hNpos]
    have h2 : 2 < (N : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    linarith
  have hchoose : ∀ j : Fin N, ∃ x : M,
      ∀ t : unitInterval, (j.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((j.1 : ℝ) + 1) / (N : ℝ) →
        γ t ∈ (chartAt (Euc m) x).source := by
    intro j
    let t₀ : unitInterval := unitGridPt N hN j.1 j.2.le
    obtain ⟨x, hx⟩ := hleb t₀ (mem_univ _)
    refine ⟨x, fun t ht1 ht2 => hx ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ht0 : (t₀ : ℝ) = (j.1 : ℝ) / (N : ℝ) := rfl
    have hstep : ((j.1 : ℝ) + 1) / (N : ℝ) - (j.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      rw [← sub_div]; ring
    exact ⟨by linarith, by linarith⟩
  refine ⟨N, hN, fun j => chartAt (Euc m) (hchoose j).choose, ?_, fun j => (hchoose j).choose_spec⟩
  intro j
  exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) _

/-- Well-defined orientation transport sign `pathTransportSign γ e₀ e ∈ {1, -1}` along any path
`γ : Path x₀ p` between maximal-atlas charts `e₀` (at `x₀`) and `e` (at `p`). -/
def pathTransportSign {x₀ p : M} (γ : Path x₀ p)
    (e₀ e : OpenPartialHomeomorph M (Euc m)) : ℤ :=
  let h := exists_uniformChartChain (m := m) γ
  uniformChainSign γ e₀ e h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose

lemma pathTransportSign_eq_uniformChainSign {x₀ p : M} (γ : Path x₀ p)
    {e₀ e : OpenPartialHomeomorph M (Euc m)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hx₀ : x₀ ∈ e₀.source) (hp : p ∈ e.source)
    {N : ℕ} (hN : 0 < N) {c : Fin N → OpenPartialHomeomorph M (Euc m)}
    (hc : IsUniformChartChain γ N hN c) :
    pathTransportSign γ e₀ e = uniformChainSign γ e₀ e N hN c := by
  unfold pathTransportSign
  set h := exists_uniformChartChain (m := m) γ
  exact uniformChainSign_eq γ he₀ he hx₀ hp
    h.choose_spec.choose hN h.choose_spec.choose_spec.choose_spec hc

lemma pathTransportSign_eq_pm_one {x₀ p : M} (γ : Path x₀ p)
    (e₀ e : OpenPartialHomeomorph M (Euc m)) :
    pathTransportSign γ e₀ e = 1 ∨ pathTransportSign γ e₀ e = -1 :=
  uniformChainSign_eq_pm_one γ e₀ e _ _ _

/-- Change-of-endpoint-chart transformation law for `pathTransportSign`! -/
lemma pathTransportSign_compat_target {x₀ p : M} (γ : Path x₀ p)
    {e₀ e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    pathTransportSign γ e₀ e₂ = chartTransSign e₁ e₂ p * pathTransportSign γ e₀ e₁ := by
  unfold pathTransportSign uniformChainSign
  set h := exists_uniformChartChain (m := m) γ
  set N := h.choose
  set hN := h.choose_spec.choose
  set c := h.choose_spec.choose_spec.choose
  have hc : IsUniformChartChain γ N hN c := h.choose_spec.choose_spec.choose_spec
  have hcoc := chartTransSign_cocycle (hc.1 ⟨N - 1, by omega⟩) he₁ he₂ hc.mem_end hp₁ hp₂
  change chartTransSign e₀ (c ⟨0, hN⟩) x₀ * _ * chartTransSign (c ⟨N - 1, by omega⟩) e₂ p =
    chartTransSign e₁ e₂ p * (chartTransSign e₀ (c ⟨0, hN⟩) x₀ * _ * chartTransSign (c ⟨N - 1, by omega⟩) e₁ p)
  rw [← hcoc]
  ring

/-- **Lemma C (Homotopy Invariance of Orientation Transport)**:
If `γ₁, γ₂ : Path x₀ p` are path-homotopic (`Path.Homotopic γ₁ γ₂`), then
`pathTransportSign γ₁ e₀ e = pathTransportSign γ₂ e₀ e`! -/
theorem pathTransportSign_homotopy_invariant {x₀ p : M} {γ₁ γ₂ : Path x₀ p}
    (hHom : Path.Homotopic γ₁ γ₂)
    {e₀ e : OpenPartialHomeomorph M (Euc m)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hx₀ : x₀ ∈ e₀.source) (hp : p ∈ e.source) :
    pathTransportSign γ₁ e₀ e = pathTransportSign γ₂ e₀ e := by
  obtain ⟨H⟩ := hHom
  -- Cover compact `I × I` by chart preimages under `H` and pick an `N × N` Lebesgue grid!
  let U : M → Set (unitInterval × unitInterval) := fun x => H ⁻¹' (chartAt (Euc m) x).source
  have hU_open : ∀ x : M, IsOpen (U x) := fun x =>
    (chartAt (Euc m) x).open_source.preimage H.continuous
  have hU_cov : (Set.univ : Set (unitInterval × unitInterval)) ⊆ ⋃ x : M, U x := fun st _ =>
    mem_iUnion.mpr ⟨H st, mem_chart_source (Euc m) (H st)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open hU_cov
  let N : ℕ := Nat.floor (2 / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have h1 : 2 / δ < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (2 / δ)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_lt_iff₀ hNpos]
    have h2 : 2 < (N : ℝ) * δ := by have := (div_lt_iff₀ hδ).mp h1; linarith
    linarith
  have hgrid : ∀ (i j : Fin N), ∃ x : M,
      ∀ s t : unitInterval,
        (i.1 : ℝ) / (N : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ ((i.1 : ℝ) + 1) / (N : ℝ) →
        (j.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((j.1 : ℝ) + 1) / (N : ℝ) →
        H (s, t) ∈ (chartAt (Euc m) x).source := by
    intro i j
    let s₀ : unitInterval := unitGridPt N hN i.1 i.2.le
    let t₀ : unitInterval := unitGridPt N hN j.1 j.2.le
    obtain ⟨x, hx⟩ := hleb (s₀, t₀) (mem_univ _)
    refine ⟨x, fun s t hs1 hs2 ht1 ht2 => hx ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hstep_i : ((i.1 : ℝ) + 1) / (N : ℝ) - (i.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      rw [← sub_div]; ring
    have hstep_j : ((j.1 : ℝ) + 1) / (N : ℝ) - (j.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      rw [← sub_div]; ring
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have : (s₀ : ℝ) = (i.1 : ℝ) / (N : ℝ) := rfl
      exact ⟨by linarith, by linarith⟩
    · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have : (t₀ : ℝ) = (j.1 : ℝ) / (N : ℝ) := rfl
      exact ⟨by linarith, by linarith⟩
  let c : Fin N → Fin N → OpenPartialHomeomorph M (Euc m) :=
    fun i j => chartAt (Euc m) (hgrid i j).choose
  -- Define the intermediate path `rowPath k : Path x₀ p` at height `s = k / N` (`k ≤ N`):
  let rowPath : (k : ℕ) → (hk : k ≤ N) → Path x₀ p := fun k hk =>
    { toFun := fun t => H (unitGridPt N hN k hk, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (H.prop' (unitGridPt N hN k hk) 0 (Or.inl rfl)).trans γ₁.source
      target' := (H.prop' (unitGridPt N hN k hk) 1 (Or.inr rfl)).trans γ₁.target }
  -- Step invariance: `pathTransportSign (rowPath i) = pathTransportSign (rowPath (i + 1))`!
  have hrow_step : ∀ i : Fin N,
      pathTransportSign (rowPath i.1 i.2.le) e₀ e =
        pathTransportSign (rowPath (i.1 + 1) i.2) e₀ e := by
    intro i
    have hci0 : IsUniformChartChain (rowPath i.1 i.2.le) N hN (c i) := by
      refine ⟨fun j => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) _, fun j t ht1 ht2 => ?_⟩
      refine (hgrid i j).choose_spec (unitGridPt N hN i.1 i.2.le) t le_rfl ?_ ht1 ht2
      change (i.1 : ℝ) / (N : ℝ) ≤ ((i.1 : ℝ) + 1) / (N : ℝ)
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    have hci1 : IsUniformChartChain (rowPath (i.1 + 1) i.2) N hN (c i) := by
      refine ⟨fun j => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) _, fun j t ht1 ht2 => ?_⟩
      refine (hgrid i j).choose_spec (unitGridPt N hN (i.1 + 1) i.2) t ?_ ?_ ht1 ht2
      · change (i.1 : ℝ) / (N : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)
        push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
      · change ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((i.1 : ℝ) + 1) / (N : ℝ)
        push_cast; exact le_rfl
    rw [pathTransportSign_eq_uniformChainSign _ he₀ he hx₀ hp hN hci0,
        pathTransportSign_eq_uniformChainSign _ he₀ he hx₀ hp hN hci1]
    unfold uniformChainSign
    congr 1; congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    -- Along the vertical edge `s ∈ [i/N, (i+1)/N]` at `t = (j+1)/N`, `H (s, t)` stays inside
    -- `(c i j).source ∩ (c i (j + 1)).source`, so `chartTransSign` is constant!
    let a : ℝ := (i.1 : ℝ) / (N : ℝ)
    let b : ℝ := ((i.1 : ℝ) + 1) / (N : ℝ)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    have hIcc_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      intro s ⟨hs1, hs2⟩
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hs1,
        le_trans hs2 ((div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast i.2))⟩
    let clamp : ℝ → unitInterval := fun s => Set.projIcc (0 : ℝ) 1 zero_le_one s
    let tj : unitInterval := unitGridPt N hN (j.1 + 1) (by omega)
    have hclamp_eq : ∀ s ∈ Set.Icc a b, (clamp s : ℝ) = s := fun s hs =>
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hIcc_sub hs))
    have hEq := chartTransSign_const_on_Icc
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (hgrid i ⟨j.1, by omega⟩).choose)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (hgrid i ⟨j.1 + 1, by omega⟩).choose) hab
      (H.continuous.comp (continuous_projIcc.prodMk continuous_const)).continuousOn
      (fun s hs => (hgrid i ⟨j.1, by omega⟩).choose_spec (clamp s) tj
        (by rw [hclamp_eq s hs]; exact hs.1) (by rw [hclamp_eq s hs]; exact hs.2)
        (by change (j.1 : ℝ) / (N : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)
            push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N))
        (by change ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((j.1 : ℝ) + 1) / (N : ℝ)
            push_cast; exact le_rfl))
      (fun s hs => (hgrid i ⟨j.1 + 1, by omega⟩).choose_spec (clamp s) tj
        (by rw [hclamp_eq s hs]; exact hs.1) (by rw [hclamp_eq s hs]; exact hs.2)
        le_rfl
        (by change ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (((j.1 + 1 : ℕ) : ℝ) + 1) / (N : ℝ)
            exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)))
    have hca : clamp a = unitGridPt N hN i.1 i.2.le := by
      apply Subtype.ext; exact hclamp_eq a ⟨le_rfl, hab⟩
    have hcb : clamp b = unitGridPt N hN (i.1 + 1) i.2 := by
      apply Subtype.ext
      rw [hclamp_eq b ⟨hab, le_rfl⟩]
      change ((i.1 : ℝ) + 1) / (N : ℝ) = ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)
      push_cast; rfl
    change chartTransSign (c i ⟨j.1, by omega⟩) (c i ⟨j.1 + 1, by omega⟩)
        (H (unitGridPt N hN i.1 i.2.le, tj)) =
      chartTransSign (c i ⟨j.1, by omega⟩) (c i ⟨j.1 + 1, by omega⟩)
        (H (unitGridPt N hN (i.1 + 1) i.2, tj))
    rw [← hca, ← hcb]
    exact hEq
  -- Induct from `k = 0` to `k = N`!
  have hind : ∀ k (hk : k ≤ N),
      pathTransportSign (rowPath 0 (Nat.zero_le N)) e₀ e = pathTransportSign (rowPath k hk) e₀ e := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hrow_step ⟨k, hk⟩)
  have hrow0 : rowPath 0 (Nat.zero_le N) = γ₁ := by
    ext t
    change H (unitGridPt N hN 0 (Nat.zero_le N), t) = γ₁ t
    rw [unitGridPt_zero, H.apply_zero]; rfl
  have hrowN : rowPath N le_rfl = γ₂ := by
    ext t
    change H (unitGridPt N hN N le_rfl, t) = γ₂ t
    rw [unitGridPt_last, H.apply_one]; rfl
  simpa [hrow0, hrowN] using hind N le_rfl

/-- **UNCONDITIONAL EXISTENCE OF LOCALLY-CONSTANT SMOOTH ORIENTATION ON EVERY SIMPLY-CONNECTED
SMOOTH `m`-MANIFOLD (`exists_locallyConst_smoothOrientation_of_simplyConnected`)**:
Every simply-connected smooth `m`-manifold `M` admits a genuine `SmoothOrientation m M` whose
`chartSign e : M → ℤ` is **locally constant** on `e.source`! -/
theorem exists_locallyConst_smoothOrientation_of_simplyConnected [SimplyConnectedSpace M] :
    ∃ O : SmoothOrientation m M,
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M,
        ∀ p ∈ e.source, ∀ᶠ q in 𝓝 p, O.chartSign e q = O.chartSign e p := by
  have : PathConnectedSpace M := inferInstance
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  let e₀ : OpenPartialHomeomorph M (Euc m) := chartAt (Euc m) x₀
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) x₀
  have hx₀ : x₀ ∈ e₀.source := mem_chart_source (Euc m) x₀
  have hloc : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M,
      ∀ p ∈ e.source, ∀ᶠ q in 𝓝 p,
        pathTransportSign (PathConnectedSpace.somePath x₀ q) e₀ e =
          pathTransportSign (PathConnectedSpace.somePath x₀ p) e₀ e := by
    intro e he p hp
    -- Pick a small convex ball `B(e p, r) ⊆ e.target` inside `e.target`:
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
    have hnhds : e.source ∩ e ⁻¹' Metric.ball (e p) r ∈ 𝓝 p :=
      (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball).mem_nhds
        ⟨hp, Metric.mem_ball_self hr⟩
    filter_upwards [hnhds] with q ⟨hq_src, hq_ball⟩
    -- Build a straight-line path `seg : Path p q` completely inside `e.source`!
    have hseg_mem : ∀ t : unitInterval,
        (1 - (t : ℝ)) • e p + (t : ℝ) • e q ∈ Metric.ball (e p) r := by
      intro t
      have hconv : Convex ℝ (Metric.ball (e p) r) := convex_ball (e p) r
      exact hconv (Metric.mem_ball_self hr) hq_ball (by linarith [t.2.2]) t.2.1 (by ring)
    let seg : Path p q :=
      { toFun := fun t => e.symm ((1 - (t : ℝ)) • e p + (t : ℝ) • e q)
        continuous_toFun := by
          refine e.continuousOn_symm.comp_continuous ?_ (fun t => hball (hseg_mem t))
          exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        source' := by simp [e.left_inv hp]
        target' := by simp [e.left_inv hq_src] }
    have hseg_src : ∀ t : unitInterval, seg t ∈ e.source := fun t =>
      e.map_target (hball (hseg_mem t))
    -- Compare `somePath x₀ q` with `(somePath x₀ p).trans seg` via `SimplyConnectedSpace.paths_homotopic`!
    let γp : Path x₀ p := PathConnectedSpace.somePath x₀ p
    let γq : Path x₀ q := PathConnectedSpace.somePath x₀ q
    have hhom : Path.Homotopic γq (γp.trans seg) := SimplyConnectedSpace.paths_homotopic _ _
    have heq_hom : pathTransportSign γq e₀ e = pathTransportSign (γp.trans seg) e₀ e :=
      pathTransportSign_homotopy_invariant hhom he₀ he hx₀ hq_src
    -- Compute `pathTransportSign (γp.trans seg) e₀ e` using a length-`2 * N` chain whose first `N`
    -- steps come from a chain `(N, c)` for `γp` and whose last `N` steps are constantly `e`!
    obtain ⟨N, hN, c, hc⟩ := exists_uniformChartChain (m := m) γp
    let h2N : 0 < 2 * N := by omega
    let c2 : Fin (2 * N) → OpenPartialHomeomorph M (Euc m) := fun i =>
      if hi : i.1 < N then c ⟨i.1, hi⟩ else e
    have hc2 : IsUniformChartChain (γp.trans seg) (2 * N) h2N c2 := by
      refine ⟨fun i => ?_, fun i t ht1 ht2 => ?_⟩
      · dsimp only [c2]; split_ifs with hi
        · exact hc.1 ⟨i.1, hi⟩
        · exact he
      · dsimp only [c2]
        by_cases hi : i.1 < N
        · rw [dite_eq_left hi]
          have hle_half : (t : ℝ) ≤ 1 / 2 := by
            have hiN : ((i.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hi
            have hbound : ((i.1 : ℝ) + 1) / ((2 * N : ℕ) : ℝ) ≤ 1 / 2 := by
              push_cast
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            exact le_trans ht2 hbound
          have htrans : (γp.trans seg) t = γp ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ := by
            rw [Path.trans_apply, dite_eq_left hle_half]
          rw [htrans]
          refine hc.2 ⟨i.1, hi⟩ ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ ?_ ?_
          · change (i.1 : ℝ) / (N : ℝ) ≤ 2 * (t : ℝ)
            have : (i.1 : ℝ) / ((2 * N : ℕ) : ℝ) = (i.1 : ℝ) / (N : ℝ) / 2 := by push_cast; ring
            linarith
          · change 2 * (t : ℝ) ≤ ((i.1 : ℝ) + 1) / (N : ℝ)
            have : ((i.1 : ℝ) + 1) / ((2 * N : ℕ) : ℝ) = ((i.1 : ℝ) + 1) / (N : ℝ) / 2 := by
              push_cast; ring
            linarith
        · rw [dite_eq_right hi]
          have hge_half : 1 / 2 ≤ (t : ℝ) := by
            have hiN : (N : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast not_lt.mp hi
            have hbound : (1 : ℝ) / 2 ≤ (i.1 : ℝ) / ((2 * N : ℕ) : ℝ) := by
              push_cast
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              linarith
            exact le_trans hbound ht1
          by_cases hlt : (t : ℝ) ≤ 1 / 2
          · have heq_half : (t : ℝ) = 1 / 2 := le_antisymm hlt hge_half
            have htrans : (γp.trans seg) t = p := by
              rw [Path.trans_apply, dite_eq_left hlt]
              have h1 : (⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ : unitInterval) = 1 := by
                apply Subtype.ext; change 2 * (t : ℝ) = 1; linarith
              exact (congrArg γp h1).trans γp.target
            rw [htrans]; exact hp
          · have htrans : (γp.trans seg) t = seg ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩ := by
              rw [Path.trans_apply, dite_eq_right hlt]
            rw [htrans]; exact hseg_src _
    -- Compute `uniformChainSign (γp.trans seg) e₀ e (2 * N) h2N c2 = uniformChainSign γp e₀ e N hN c`:
    change pathTransportSign γq e₀ e = pathTransportSign γp e₀ e
    rw [heq_hom, pathTransportSign_eq_uniformChainSign _ he₀ he hx₀ hq_src h2N hc2,
        pathTransportSign_eq_uniformChainSign _ he₀ he hx₀ hp hN hc]
    unfold uniformChainSign
    have hfirst2 : c2 ⟨0, h2N⟩ = c ⟨0, hN⟩ := by simp [c2, hN]
    have hlast2 : c2 ⟨2 * N - 1, by omega⟩ = e := by
      have hnot : ¬ (2 * N - 1 < N) := by omega
      simp [c2, hnot]
    rw [hfirst2, hlast2, chartTransSign_self hq_src, mul_one]
    rw [mul_assoc]
    congr 1
    let g2 : ℕ → ℤ := fun i =>
      if hi : i + 1 < 2 * N then
        chartTransSign (c2 ⟨i, by omega⟩) (c2 ⟨i + 1, hi⟩)
          ((γp.trans seg) (unitGridPt (2 * N) h2N (i + 1) hi.le))
      else 1
    have hprod2 : (∏ i : Fin (2 * N - 1),
        chartTransSign (c2 ⟨i.1, by omega⟩) (c2 ⟨i.1 + 1, by omega⟩)
          ((γp.trans seg) (unitGridPt (2 * N) h2N (i.1 + 1) (by omega)))) =
        ∏ i ∈ Finset.range (2 * N - 1), g2 i := by
      rw [← Fin.prod_univ_eq_prod_range g2 (2 * N - 1)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hlt : i.1 + 1 < 2 * N := by omega
      simp [g2, hlt]
    rw [hprod2]
    have hsplit : 2 * N - 1 = N + (N - 1) := by omega
    rw [hsplit, Finset.prod_range_add]
    have htail : ∏ k ∈ Finset.range (N - 1), g2 (N + k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hlt : N + k + 1 < 2 * N := by have := Finset.mem_range.mp hk; omega
      simp only [g2, hlt, ↓reduceDIte]
      have hnot1 : ¬ (N + k < N) := by omega
      have hnot2 : ¬ (N + k + 1 < N) := by omega
      have hce1 : c2 ⟨N + k, by omega⟩ = e := by simp [c2, hnot1]
      have hce2 : c2 ⟨N + k + 1, hlt⟩ = e := by simp [c2, hnot2]
      rw [hce1, hce2]
      have hmem : (γp.trans seg) (unitGridPt (2 * N) h2N (N + k + 1) hlt.le) ∈
          (c2 ⟨N + k + 1, hlt⟩).source := hc2.mem_left ⟨N + k + 1, hlt⟩
      rw [hce2] at hmem
      exact chartTransSign_self hmem
    rw [htail, mul_one]
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN_eq, Finset.prod_range_succ]
    congr 1
    · rw [← Fin.prod_univ_eq_prod_range g2 (N - 1)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hjN : j.1 + 1 < N := by omega
      have hj2N : j.1 + 1 < 2 * N := by omega
      have hj_lt : j.1 < N := by omega
      simp only [g2, hj2N, ↓reduceDIte]
      have hcj1 : c2 ⟨j.1, by omega⟩ = c ⟨j.1, hj_lt⟩ := by simp [c2, hj_lt]
      have hcj2 : c2 ⟨j.1 + 1, hj2N⟩ = c ⟨j.1 + 1, hjN⟩ := by simp [c2, hjN]
      have hpt_le : (unitGridPt (2 * N) h2N (j.1 + 1) hj2N.le : ℝ) ≤ 1 / 2 := by
        change ((j.1 + 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) ≤ 1 / 2
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN.le
        linarith
      have hpt_val : (γp.trans seg) (unitGridPt (2 * N) h2N (j.1 + 1) hj2N.le) =
          γp (unitGridPt N hN (j.1 + 1) hjN.le) := by
        rw [Path.trans_apply, dite_eq_left hpt_le]
        congr 1; apply Subtype.ext
        change 2 * (((j.1 + 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ)) = ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)
        push_cast; ring
      rw [hcj1, hcj2, hpt_val]
    · have hlt : (N - 1) + 1 < 2 * N := by omega
      simp only [g2, hlt, ↓reduceDIte]
      have hlt1 : N - 1 < N := by omega
      have hnot2 : ¬ (N - 1 + 1 < N) := by omega
      have hc_last : c2 ⟨N - 1, by omega⟩ = c ⟨N - 1, hlt1⟩ := by simp [c2, hlt1]
      have hc_next : c2 ⟨N - 1 + 1, hlt⟩ = e := by simp [c2, hnot2]
      have hpt_half : (unitGridPt (2 * N) h2N (N - 1 + 1) hlt.le : ℝ) = 1 / 2 := by
        change ((N - 1 + 1 : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) = 1 / 2
        have heq : N - 1 + 1 = N := Nat.sub_add_cancel hN
        rw [heq]; push_cast
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hNne]
      have hpt_p : (γp.trans seg) (unitGridPt (2 * N) h2N (N - 1 + 1) hlt.le) = p := by
        have hle : (unitGridPt (2 * N) h2N (N - 1 + 1) hlt.le : ℝ) ≤ 1 / 2 := hpt_half.le
        rw [Path.trans_apply, dite_eq_left hle]
        have h1 : (⟨2 * (unitGridPt (2 * N) h2N (N - 1 + 1) hlt.le : ℝ),
            by linarith [(unitGridPt (2 * N) h2N (N - 1 + 1) hlt.le).2.1], by linarith⟩ :
            unitInterval) = 1 := by
          apply Subtype.ext; change 2 * _ = 1; linarith
        exact (congrArg γp h1).trans γp.target
      rw [hc_last, hc_next, hpt_p]
  let O : SmoothOrientation m M :=
    { chartSign := fun e p => pathTransportSign (PathConnectedSpace.somePath x₀ p) e₀ e
      chartSign_eq_pm_one := fun e _ p _ =>
        pathTransportSign_eq_pm_one (PathConnectedSpace.somePath x₀ p) e₀ e
      chartSign_compat := fun e₁ he₁ e₂ he₂ p hp₁ hp₂ =>
        pathTransportSign_compat_target (PathConnectedSpace.somePath x₀ p) he₁ he₂ hp₁ hp₂
      chartSign_locallyConstant := hloc }
  exact ⟨O, hloc⟩

/-- Every contractible smooth `m`-manifold (in particular `P = ({q}ᶜ : Set Y)` in `MasterReduction.lean`!)
unconditionally admits a locally-constant `SmoothOrientation m M`! -/
theorem exists_locallyConst_smoothOrientation_of_contractible [ContractibleSpace M] :
    ∃ O : SmoothOrientation m M,
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M,
        ∀ p ∈ e.source, ∀ᶠ q in 𝓝 p, O.chartSign e q = O.chartSign e p :=
  exists_locallyConst_smoothOrientation_of_simplyConnected

end SimplyConnectedOrientation

/-! ## Part 2 — Simultaneous `R₀`, `R₁`, and Bottom-End `L₀` Control Map & Wall-Trapped Structure -/

section SimultaneousL0Control

/-- **Upgraded Freedman–Quinn Lemma 7.7.1 with Simultaneous Bottom-End `L₀` Track Control**:
Given ANY `SingleEndProperHCobordism W` PLUS a proper map `G : C(B × unitInterval, W)` and a
closed embedding `ι : C(B, W)` (specifically `B = P`, `ι = cappedBottom U`, and
`G (x, t) = cappedBottom U (L₀ (t, x))` from Layer A's `CappedEndEquivalences U`!), constructs a
SINGLE continuous proper control map `r : W → [0, ∞)` satisfying ALL conclusions of
`ProperControlMap.exists_proper_control_map` PLUS:
`∀ (x : B) (s₁ s₂ : unitInterval), dist (r (G (x, s₁))) (r (G (x, s₂))) < δ (r (G (x, s₁)))`! -/
theorem exists_proper_control_map_with_extra_homotopy
    {W B : Type*} [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
    [SigmaCompactSpace W] [NormalSpace W]
    [TopologicalSpace B]
    (P : SingleEndProperHCobordism W)
    (ι : C(B, W)) (hι : Topology.IsClosedEmbedding ι)
    (G : C(B × unitInterval, W)) (hG_proper : ∀ K : Set W, IsCompact K → IsCompact (G ⁻¹' K))
    (δ : ControlRadius) :
    ∃ r : W → HalfLine,
      Continuous r ∧
      Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₀ (x, s₁))) (r (P.H₀ (x, s₂))) < δ (r (P.H₀ (x, s₁)))) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₁ (x, s₁))) (r (P.H₁ (x, s₂))) < δ (r (P.H₁ (x, s₁)))) ∧
      (∀ (b : B) (s₁ s₂ : unitInterval),
        dist (r (G (b, s₁))) (r (G (b, s₂))) < δ (r (G (b, s₁)))) ∧
      (∀ γ : C(BoundaryS1, W),
        ∃ F : C(ClosedD2, W),
          (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
          ∀ x : ClosedD2, ∃ z : BoundaryS1, dist (r (F x)) (r (γ z)) < δ (r (F x))) := by
  classical
  obtain ⟨t, ht0, ht_strict, ht_tendsto, ht_gap⟩ := exists_control_grid δ 4 (by norm_num)
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by rw [← ht0]; exact ht_strict.monotone (Nat.zero_le n)
  let E : CompactExhaustion W := CompactExhaustion.choice W
  have hcover_E : ∀ S : Set W, IsCompact S → ∃ m : ℕ, S ⊆ interior (E m) := by
    intro S hS
    have hcov : S ⊆ ⋃ m, interior (E m) := by
      intro x _
      obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ m, E m)
      exact mem_iUnion.mpr ⟨m + 1, E.subset_interior_succ m hm⟩
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover _ (fun _ => isOpen_interior) hcov
    let m₀ : ℕ := F.sup id
    refine ⟨m₀, fun x hx => ?_⟩
    rcases mem_iUnion₂.mp (hF hx) with ⟨m, hmF, hxm⟩
    exact interior_mono (E.subset (Finset.le_sup (f := id) hmF)) hxm
  have hM1_emb : ∀ R : ℝ, IsCompact ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 R)) := by
    intro R
    have hpre : P.endHomeo ⁻¹' Metric.closedBall 0 R = P.endHomeo.symm '' Metric.closedBall 0 R := by
      ext u; constructor
      · intro hu; exact ⟨P.endHomeo u, hu, P.endHomeo.symm_apply_apply u⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hpre]
    exact ((isCompact_closedBall (0 : Euc4) R).image P.endHomeo.symm.continuous).image continuous_subtype_val
  have hM1_rad : ∀ K : Set W, IsCompact K → ∀ R : ℝ, ∃ R' : ℝ, R + 1 ≤ R' ∧
      ∀ u : P.M₁, u.1 ∈ K → ‖P.endHomeo u‖ < R' := by
    intro K hK R
    have hK1 : IsCompact ((Subtype.val : P.M₁ → W) ⁻¹' K) :=
      P.isClosed_M₁.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have himg : IsCompact (P.endHomeo '' ((Subtype.val : P.M₁ → W) ⁻¹' K)) :=
      hK1.image P.endHomeo.continuous
    obtain ⟨C, hC⟩ := himg.isBounded.subset_closedBall (0 : Euc4)
    refine ⟨max (R + 1) (C + 1), le_max_left _ _, fun u hu => ?_⟩
    have hle : ‖P.endHomeo u‖ ≤ C := mem_closedBall_zero_iff.mp (hC ⟨u, hu, rfl⟩)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  -- Include BOTH `G '' ((ι ⁻¹' Kprev) ×ˢ univ)` AND `ι '' (Prod.fst '' (G ⁻¹' Kprev))` in `Sfun`!
  let Sfun : ℕ → Set W → ℝ → Set W := fun n Kprev Rprev =>
    E n ∪ Kprev ∪
    (P.H₀ '' (Kprev ×ˢ Set.univ)) ∪
    (P.H₁ '' (Kprev ×ˢ Set.univ)) ∪
    (Prod.fst '' (P.H₀ ⁻¹' Kprev)) ∪
    (Prod.fst '' (P.H₁ ⁻¹' Kprev)) ∪
    ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 Rprev)) ∪
    (G '' ((ι ⁻¹' Kprev) ×ˢ Set.univ)) ∪
    (ι '' (Prod.fst '' (G ⁻¹' Kprev)))
  have hSfun : ∀ n Kprev, IsCompact Kprev → ∀ Rprev, IsCompact (Sfun n Kprev Rprev) := by
    intro n Kprev hKprev Rprev
    have hB_cpt : IsCompact (ι ⁻¹' Kprev) := hι.isCompact_preimage hKprev
    exact ((((((((E.isCompact n).union hKprev).union
      ((hKprev.prod isCompact_univ).image P.H₀.continuous)).union
      ((hKprev.prod isCompact_univ).image P.H₁.continuous)).union
      ((P.H₀_proper Kprev hKprev).image continuous_fst)).union
      ((P.H₁_proper Kprev hKprev).image continuous_fst)).union
      (hM1_emb Rprev)).union
      ((hB_cpt.prod isCompact_univ).image G.continuous)).union
      (((hG_proper Kprev hKprev).image continuous_fst).image ι.continuous)
  let step : ℕ → {p : Set W × ℝ // IsCompact p.1} → {p : Set W × ℝ // IsCompact p.1} := fun n prev =>
    let m := (hcover_E (Sfun n prev.1.1 prev.1.2) (hSfun n prev.1.1 prev.2 prev.1.2)).choose
    let Knext := E m
    have hKnext : IsCompact Knext := E.isCompact m
    let Rnext := (hM1_rad Knext hKnext prev.1.2).choose
    ⟨(Knext, Rnext), hKnext⟩
  let seq : ℕ → {p : Set W × ℝ // IsCompact p.1} :=
    Nat.rec ⟨(∅, 0), isCompact_empty⟩ step
  let K : ℕ → Set W := fun n => (seq n).1.1
  let R : ℕ → ℝ := fun n => (seq n).1.2
  have hK_cpt : ∀ n, IsCompact (K n) := fun n => (seq n).2
  have hK_closed : ∀ n, IsClosed (K n) := fun n => (hK_cpt n).isClosed
  have hK0 : K 0 = ∅ := rfl
  have hR0 : R 0 = 0 := rfl
  have hstep_sub : ∀ n, Sfun n (K n) (R n) ⊆ interior (K (n + 1)) := fun n =>
    (hcover_E (Sfun n (K n) (R n)) (hSfun n (K n) (hK_cpt n) (R n))).choose_spec
  have hR_succ : ∀ n, R n + 1 ≤ R (n + 1) ∧ ∀ u : P.M₁, u.1 ∈ K (n + 1) → ‖P.endHomeo u‖ < R (n + 1) :=
    fun n => (hM1_rad (K (n + 1)) (hK_cpt (n + 1)) (R n)).choose_spec
  have hK_mono_int : ∀ n, K n ⊆ interior (K (n + 1)) := fun n x hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun n =>
    (hK_mono_int n).trans interior_subset
  have hK_cover : (⋃ n, K n) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ n, E n)
    exact ⟨n + 1, interior_subset
      (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hn)))))))))⟩
  have hH0_fwd : ∀ n x s, x ∈ K n → P.H₀ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩)))))))
  have hH1_fwd : ∀ n x s, x ∈ K n → P.H₁ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩))))))
  have hH0_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₀ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩))))))
  have hH1_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₁ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩)))))
  have hM1_ball_in : ∀ n (u : P.M₁), ‖P.endHomeo u‖ ≤ R n → u.1 ∈ interior (K (n + 1)) := fun n u hu =>
    hstep_sub n (Or.inl (Or.inl (Or.inr ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩)))
  have hG_fwd : ∀ n (b : B) s, ι b ∈ K n → G (b, s) ∈ interior (K (n + 1)) := fun n b s hb =>
    hstep_sub n (Or.inl (Or.inr ⟨(b, s), ⟨hb, trivial⟩, rfl⟩))
  have hG_bwd : ∀ n (b : B) s, ι b ∉ interior (K (n + 1)) → G (b, s) ∉ K n := fun n b s hb hmem =>
    hb (hstep_sub n (Or.inr ⟨b, ⟨(b, s), hmem, rfl⟩, rfl⟩))
  have hM1_in_ball : ∀ n (u : P.M₁), u.1 ∈ K n → ‖P.endHomeo u‖ ≤ R n := by
    intro n u hu
    cases n with
    | zero => exact False.elim (by simp [hK0] at hu)
    | succ n => exact ((hR_succ n).2 u hu).le
  -- Urysohn telescoping control map `r : W → HalfLine` (exact FQ Lemma 7.7.1 construction):
  have hurysohn : ∀ n, ∃ φ : C(W, ℝ),
      (∀ x ∈ K n, φ x = 0) ∧
      (∀ x ∈ (interior (K (n + 1)))ᶜ, φ x = 1) ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) := fun n =>
    exists_continuous_zero_one_of_isClosed (hK_closed n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hK_mono_int n))
  let φ : ℕ → C(W, ℝ) := fun n => (hurysohn n).choose
  have hφ0 : ∀ n x, x ∈ K n → φ n x = 0 := fun n => (hurysohn n).choose_spec.1
  have hφ1 : ∀ n x, x ∉ interior (K (n + 1)) → φ n x = 1 := fun n => (hurysohn n).choose_spec.2.1
  have hφI : ∀ n x, φ n x ∈ Set.Icc (0 : ℝ) 1 := fun n => (hurysohn n).choose_spec.2.2
  let term : ℕ → W → ℝ := fun n x => (t (n + 1) - t n) * φ n x
  have hterm_zero : ∀ m x, x ∈ K m → ∀ n, m ≤ n → term n x = 0 := fun m x hx n hmn => by
    simp only [term, hφ0 n x (hK_mono hmn hx), mul_zero]
  have hterm_nonneg : ∀ n x, 0 ≤ term n x := fun n x =>
    mul_nonneg (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n))) (hφI n x).1
  let rVal : W → ℝ := fun x => ∑' n, term n x
  have hrVal_eq_sum : ∀ m x, x ∈ K m → rVal x = ∑ n ∈ Finset.range m, term n x := fun m x hx =>
    tsum_eq_sum fun n hn => hterm_zero m x hx n (not_lt.mp (Finset.mem_range.not.mp hn))
  have hrVal_nonneg : ∀ x, 0 ≤ rVal x := fun x => by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    rw [hrVal_eq_sum m x hm]
    exact Finset.sum_nonneg fun n _ => hterm_nonneg n x
  let r : W → HalfLine := fun x => ⟨rVal x, hrVal_nonneg x⟩
  have hr_le : ∀ m x, x ∈ K m → (r x).1 ≤ t m := by
    intro m x hx; change rVal x ≤ t m; rw [hrVal_eq_sum m x hx]
    calc ∑ n ∈ Finset.range m, (t (n + 1) - t n) * φ n x
        ≤ ∑ n ∈ Finset.range m, (t (n + 1) - t n) * 1 :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (hφI n x).2 (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n)))
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := by simp
      _ = t m - t 0 := Finset.sum_range_sub t m
      _ = t m := by rw [ht0, sub_zero]
  have hr_ge : ∀ m x, x ∉ interior (K m) → t m ≤ (r x).1 := by
    intro m x hx; change t m ≤ rVal x
    obtain ⟨M, hM⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have hleM : m ≤ M := by
      by_contra hlt; push Not at hlt
      exact hx (((hK_mono_int M).trans (interior_mono (hK_mono hlt))) hM)
    rw [hrVal_eq_sum M x hM]
    calc t m = t m - t 0 := by rw [ht0, sub_zero]
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := (Finset.sum_range_sub t m).symm
      _ = ∑ n ∈ Finset.range m, term n x := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : n + 1 ≤ m := Finset.mem_range.mp hn
          simp only [term, hφ1 n x (fun hmem => hx (interior_mono (hK_mono hlt) hmem)), mul_one]
      _ ≤ ∑ n ∈ Finset.range M, term n x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hleM) fun n _ _ => hterm_nonneg n x
  have hr_cont : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have heq : rVal =ᶠ[𝓝 x] fun y => ∑ n ∈ Finset.range (m + 1), term n y := by
      filter_upwards [isOpen_interior.mem_nhds (hK_mono_int m hm)] with y hy
      exact hrVal_eq_sum (m + 1) y (interior_subset hy)
    rw [continuousAt_congr heq]
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul (φ n).continuous).continuousAt
  have hr_proper : Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro C hC
    change r ⁻¹' Cᶜ ∈ Filter.cocompact W
    rw [Filter.mem_cocompact]
    obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall (⟨0, le_rfl⟩ : HalfLine)
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp ht_tendsto (B + 1)).exists
    refine ⟨K m, hK_cpt m, fun x hx hmem => ?_⟩
    have hge : t m ≤ (r x).1 := hr_ge m x (fun hi => hx (interior_subset hi))
    have hle : (r x).1 ≤ B := by
      have h1 : dist (r x) ⟨0, le_rfl⟩ ≤ B := hB hmem
      rw [Subtype.dist_eq, Real.dist_eq] at h1
      simpa [abs_of_nonneg (r x).2] using (show |(r x).1 - 0| ≤ B from h1)
    linarith
  -- Uniform `< δ` track helper for ANY curve `f : unitInterval → W` controlled by a reference point `x₀ : W`:
  have htrack_pair : ∀ (x₀ : W) (f : unitInterval → W),
      (∀ n s, x₀ ∈ K n → f s ∈ interior (K (n + 1))) →
      (∀ n s, x₀ ∉ interior (K (n + 1)) → f s ∉ K n) →
      ∀ (s₁ s₂ : unitInterval),
        dist (r (f s₁)) (r (f s₂)) < δ (r (f s₁)) := by
    intro x₀ f hfwd hbwd s₁ s₂
    have hex : ∃ n, x₀ ∈ K n := mem_iUnion.mp (by rw [hK_cover]; trivial : x₀ ∈ ⋃ n, K n)
    let n₀ := Nat.find hex
    have hn₀_mem : x₀ ∈ K n₀ := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0; have : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, hK0] at hn₀_mem; exact hn₀_mem
    let lo : ℕ := n₀ - 2
    have hhi_idx : n₀ + 1 ≤ lo + 4 := by omega
    have hbounds : ∀ s : unitInterval, t lo ≤ (r (f s)).1 ∧ (r (f s)).1 ≤ t (lo + 4) := by
      intro s; constructor
      · by_cases h2 : 2 ≤ n₀
        · have hnotK : x₀ ∉ K (n₀ - 1) := Nat.find_min hex (by omega)
          have hnotInt : x₀ ∉ interior (K (lo + 1)) := by
            have heq : lo + 1 = n₀ - 1 := by omega
            rw [heq]; exact fun hi => hnotK (interior_subset hi)
          exact hr_ge lo (f s) (fun hi => hbwd lo s hnotInt (interior_subset hi))
        · have hlo0 : lo = 0 := by omega
          rw [hlo0, ht0]; exact (r _).2
      · exact le_trans (hr_le (n₀ + 1) (f s) (interior_subset (hfwd n₀ s hn₀_mem)))
          (ht_strict.monotone hhi_idx)
    have hb1 := hbounds s₁
    have hb2 := hbounds s₂
    have hgap := ht_gap lo (r (f s₁)) hb1.1 hb1.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨r, hr_cont, hr_proper,
    fun x s₁ s₂ => htrack_pair x (fun s => P.H₀ (x, s)) (fun n s => hH0_fwd n x s) (fun n s => hH0_bwd n x s) s₁ s₂,
    fun x s₁ s₂ => htrack_pair x (fun s => P.H₁ (x, s)) (fun n s => hH1_fwd n x s) (fun n s => hH1_bwd n x s) s₁ s₂,
    fun b s₁ s₂ => htrack_pair (ι b) (fun s => G (b, s)) (fun n s => hG_fwd n b s) (fun n s => hG_bwd n b s) s₁ s₂, ?_⟩
  -- Loop filling (reusing the exact verified `ProperControlMap.exists_proper_control_map` argument):
  intro γ
  let z₀ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  have hcomp_r : IsCompact (Set.range fun z : BoundaryS1 => (r (γ z)).1) :=
    isCompact_range (continuous_subtype_val.comp (hr_cont.comp γ.continuous))
  have hne_r : (Set.range fun z : BoundaryS1 => (r (γ z)).1).Nonempty := ⟨(r (γ z₀)).1, mem_range_self z₀⟩
  obtain ⟨_, ⟨zm, rfl⟩, hmin_γ⟩ := hcomp_r.exists_isMinOn hne_r continuousOn_id
  obtain ⟨_, ⟨zM, rfl⟩, hmax_γ⟩ := hcomp_r.exists_isMaxOn hne_r continuousOn_id
  have hex_hi : ∃ n, (r (γ zM)).1 < t n := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zM)).1 + 1)).exists.imp
    fun n hn => by linarith
  let n_hi := Nat.find hex_hi
  have hnhi_gt : (r (γ zM)).1 < t n_hi := Nat.find_spec hex_hi
  have hnhi_pos : 0 < n_hi := by
    by_contra h0
    have heq : n_hi = 0 := Nat.eq_zero_of_not_pos h0
    rw [heq, ht0] at hnhi_gt
    linarith [(r (γ zM)).2]
  have hnhi_prev : t (n_hi - 1) ≤ (r (γ zM)).1 := not_lt.mp (Nat.find_min hex_hi (by omega))
  have hγ_in_hi : ∀ z : BoundaryS1, γ z ∈ K n_hi := by
    intro z
    by_contra hnot
    have hge := hr_ge n_hi (γ z) (fun hi => hnot (interior_subset hi))
    have hle : (r (γ z)).1 ≤ (r (γ zM)).1 := hmax_γ (mem_range_self z)
    linarith
  have hex_lo : ∃ n, (r (γ zm)).1 < t (n + 1) := by
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zm)).1 + 1)).exists
    exact ⟨n, lt_of_lt_of_le (by linarith) (ht_strict.monotone (Nat.le_succ n))⟩
  let n_lo := Nat.find hex_lo
  have hnlo_lt : (r (γ zm)).1 < t (n_lo + 1) := Nat.find_spec hex_lo
  have hnlo_ge : t n_lo ≤ (r (γ zm)).1 := by
    by_cases h0 : n_lo = 0
    · rw [h0, ht0]; exact (r (γ zm)).2
    · have hlt : n_lo - 1 < n_lo := by omega
      have hmin' : ¬ (r (γ zm)).1 < t ((n_lo - 1) + 1) := Nat.find_min hex_lo hlt
      have heq : (n_lo - 1) + 1 = n_lo := by omega
      rw [heq] at hmin'
      exact not_lt.mp hmin'
  have hγ_out_lo : ∀ z : BoundaryS1, 1 ≤ n_lo → γ z ∉ K (n_lo - 1) := by
    intro z h1 hmem
    have hle1 : (r (γ z)).1 ≤ t (n_lo - 1) := hr_le (n_lo - 1) (γ z) hmem
    have hlt2 : t (n_lo - 1) < t n_lo := ht_strict (by omega)
    have hle3 : (r (γ zm)).1 ≤ (r (γ z)).1 := hmin_γ (mem_range_self z)
    linarith
  let γ₁ : C(BoundaryS1, P.M₁) :=
    ⟨fun z => ⟨P.H₁ (γ z, 1), P.H₁_one_mem (γ z)⟩,
     Continuous.subtype_mk (P.H₁.continuous.comp (γ.continuous.prodMk continuous_const)) _⟩
  let γEuc : C(BoundaryS1, Euc4) :=
    ⟨fun z => P.endHomeo (γ₁ z), P.endHomeo.continuous.comp γ₁.continuous⟩
  have hγEuc_hi : ∀ z : BoundaryS1, ‖γEuc z‖ ≤ R (n_hi + 1) := fun z =>
    hM1_in_ball (n_hi + 1) (γ₁ z) (interior_subset (hH1_fwd n_hi (γ z) 1 (hγ_in_hi z)))
  let R_lo : ℝ := if 3 ≤ n_lo then R (n_lo - 3) else 0
  have hγEuc_lo : ∀ z : BoundaryS1, R_lo ≤ ‖γEuc z‖ := by
    intro z
    by_cases h3 : 3 ≤ n_lo
    · simp only [R_lo, h3, ↓reduceIte]
      by_contra hlt
      push Not at hlt
      have hin : (γ₁ z).1 ∈ interior (K (n_lo - 2)) := by
        have heq : (n_lo - 3) + 1 = n_lo - 2 := by omega
        rw [← heq]; exact hM1_ball_in (n_lo - 3) (γ₁ z) hlt.le
      have hnotK : γ z ∉ K (n_lo - 1) := hγ_out_lo z (by omega)
      have hnotInt : γ z ∉ interior (K ((n_lo - 2) + 1)) := by
        have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
        rw [heq]; exact fun hi => hnotK (interior_subset hi)
      exact hH1_bwd (n_lo - 2) (γ z) 1 hnotInt (interior_subset hin)
    · simp only [R_lo, h3, ↓reduceIte]; exact norm_nonneg _
  obtain ⟨Gdisc, hG_bdry, hG_shell⟩ := euc4_shell_loop_extends γEuc hγEuc_lo hγEuc_hi
  let Ffun : ClosedD2 → W := fun x =>
    if hle : ‖(x : Euc2)‖ ≤ 1 / 2 then
      (P.endHomeo.symm (Gdisc ⟨(2 : ℝ) • (x : Euc2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith⟩)).1
    else
      let r0 := ‖(x : Euc2)‖
      have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hle; linarith
      let u : BoundaryS1 := ⟨r0⁻¹ • (x : Euc2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr hr0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]⟩
      let s : unitInterval := ⟨2 - 2 * r0, ⟨by linarith [norm_le_one_of_closedD2 x], by linarith⟩⟩
      P.H₁ (γ u, s)
  have hFcont : Continuous Ffun := by
    let SA : Set ClosedD2 := {x | ‖(x : Euc2)‖ ≤ 1 / 2}
    let SB : Set ClosedD2 := {x | 1 / 2 ≤ ‖(x : Euc2)‖}
    have hA : IsClosed SA := isClosed_le continuous_subtype_val.norm continuous_const
    have hB : IsClosed SB := isClosed_le continuous_const continuous_subtype_val.norm
    have hAB : SA ∪ SB = Set.univ := by
      ext x; simp only [mem_union, mem_univ, iff_true, SA, SB, mem_ofPred_eq]; exact le_total _ _
    let fA : ClosedD2 → W := fun x =>
      (P.endHomeo.symm (Gdisc ⟨if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0, by
        by_cases h : ‖(x : Euc2)‖ ≤ 1 / 2
        · simp only [h, ↓reduceDIte, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        · simp only [h, ↓reduceDIte]; exact mem_closedBall_self zero_le_one⟩)).1
    have hfA_cont : ContinuousOn fA SA := by
      refine (continuous_subtype_val.comp (P.endHomeo.symm.continuous.comp Gdisc.continuous)).comp_continuousOn ?_
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      refine (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr ?_
      intro x hx
      have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
      change (if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0) = (2 : ℝ) • (x : Euc2)
      simp only [hle, ↓reduceDIte]
    have hfA_eq : Set.EqOn Ffun fA SA := fun x hx => by
      have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
      simp only [Ffun, fA, hle, ↓reduceDIte]
    let uB : ClosedD2 → BoundaryS1 := fun x =>
      ⟨if h : (x : Euc2) = 0 then z₀.1 else ‖(x : Euc2)‖⁻¹ • (x : Euc2), by
        by_cases h : (x : Euc2) = 0
        · simp [h]
        · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    let sB : ClosedD2 → unitInterval := fun x =>
      ⟨max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    let fB : ClosedD2 → W := fun x => P.H₁ (γ (uB x), sB x)
    have huB_cont : ContinuousOn uB SB := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hneB : ∀ x ∈ SB, (x : Euc2) ≠ 0 := fun x hx h0 => by
        have : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
        rw [h0, norm_zero] at this; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun x hx => norm_ne_zero_iff.mpr (hneB x hx)).smul continuous_subtype_val.continuousOn).congr
        fun x hx => by simp [uB, hneB x hx]
    have hsB_cont : Continuous sB := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))
    have hfB_cont : ContinuousOn fB SB :=
      P.H₁.continuous.comp_continuousOn ((γ.continuous.comp_continuousOn huB_cont).prodMk hsB_cont.continuousOn)
    have hfB_eq : Set.EqOn Ffun fB SB := by
      intro x hx
      have hr_ge : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
      have hr_le : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
      have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hr_ge; linarith
      by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
      · have heq12 : ‖(x : Euc2)‖ = 1 / 2 := le_antisymm hle hr_ge
        have h2x : (⟨(2 : ℝ) • (x : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩ : ClosedD2) =
            boundaryS1ToD2 (uB x) := by
          ext1; simp [boundaryS1ToD2, uB, hr0, heq12]
        have hs1 : sB x = 1 := by
          ext1; change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 1
          rw [heq12]; norm_num
        simp only [Ffun, hle, ↓reduceDIte, fB, hs1]
        rw [h2x, hG_bdry (uB x)]
        change (P.endHomeo.symm (P.endHomeo (γ₁ (uB x)))).1 = P.H₁ (γ (uB x), 1)
        rw [Homeomorph.symm_apply_apply]
        rfl
      · have hs_eq : sB x = ⟨2 - 2 * ‖(x : Euc2)‖, ⟨by linarith, by linarith⟩⟩ := by
          ext1
          change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 2 - 2 * ‖(x : Euc2)‖
          have h1 : 2 - 2 * ‖(x : Euc2)‖ ≤ 1 := by linarith
          have h0 : 0 ≤ 2 - 2 * ‖(x : Euc2)‖ := by linarith
          rw [min_eq_right h1, max_eq_right h0]
        simp only [Ffun, hle, ↓reduceDIte, fB, hs_eq, uB, hr0]
    rw [← continuousOn_univ, ← hAB]
    exact (hfA_cont.congr hfA_eq).union_of_isClosed (hfB_cont.congr hfB_eq) hA hB
  refine ⟨⟨Ffun, hFcont⟩, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hnotle : ¬ ‖(boundaryS1ToD2 z : Euc2)‖ ≤ 1 / 2 := by
      change ¬ ‖(z : Euc2)‖ ≤ 1 / 2; linarith
    change Ffun (boundaryS1ToD2 z) = γ z
    simp only [Ffun, hnotle, ↓reduceDIte]
    have hr1 : ‖(boundaryS1ToD2 z : Euc2)‖ = 1 := hz1
    have hu_eq : (⟨‖(boundaryS1ToD2 z : Euc2)‖⁻¹ • (boundaryS1ToD2 z : Euc2), by
        have h0 : (boundaryS1ToD2 z : Euc2) ≠ 0 := by
          intro h; rw [h, norm_zero] at hr1; exact zero_ne_one hr1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr h0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩ : BoundaryS1) = z := by
      ext1; change ‖(z : Euc2)‖⁻¹ • (z : Euc2) = (z : Euc2); rw [hz1, inv_one, one_smul]
    have hs0 : (⟨2 - 2 * ‖(boundaryS1ToD2 z : Euc2)‖, by
        constructor <;> linarith [hr1]⟩ : unitInterval) = 0 := by
      ext1; change 2 - 2 * ‖(z : Euc2)‖ = 0; linarith
    rw [hu_eq, hs0, P.H₁_zero]
  · intro x
    have hF_hi : (r (Ffun x)).1 ≤ t (n_hi + 2) := by
      by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
      · simp only [Ffun, hle, ↓reduceDIte]
        set y := Gdisc ⟨(2 : ℝ) • (x : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
        have hy_le : ‖P.endHomeo (P.endHomeo.symm y)‖ ≤ R (n_hi + 1) := by
          rw [Homeomorph.apply_symm_apply]; exact (hG_shell _).2
        have hin : (P.endHomeo.symm y).1 ∈ K (n_hi + 2) :=
          interior_subset (hM1_ball_in (n_hi + 1) (P.endHomeo.symm y) hy_le)
        exact hr_le (n_hi + 2) _ hin
      · simp only [Ffun, hle, ↓reduceDIte]
        exact le_trans (hr_le (n_hi + 1) _ (interior_subset (hH1_fwd n_hi _ _ (hγ_in_hi _))))
          (ht_strict.monotone (Nat.le_succ _))
    have hF_lo : t (n_lo - 3) ≤ (r (Ffun x)).1 := by
      by_cases h3 : 3 ≤ n_lo
      · by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
        · simp only [Ffun, hle, ↓reduceDIte]
          set x2 : ClosedD2 := ⟨(2 : ℝ) • (x : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          set y := Gdisc x2
          have hy_ge : R (n_lo - 3) ≤ ‖P.endHomeo (P.endHomeo.symm y)‖ := by
            rw [Homeomorph.apply_symm_apply]
            have h1 := (hG_shell x2).1
            simpa [R_lo, h3] using h1
          by_cases h4 : 4 ≤ n_lo
          · have hnotK : (P.endHomeo.symm y).1 ∉ K (n_lo - 3) := by
              intro hmem
              have heq : (n_lo - 4) + 1 = n_lo - 3 := by omega
              rw [← heq] at hmem
              have hlt := (hR_succ (n_lo - 4)).2 (P.endHomeo.symm y) hmem
              rw [heq] at hlt
              linarith
            exact hr_ge (n_lo - 3) _ (fun hi => hnotK (interior_subset hi))
          · have h0 : n_lo - 3 = 0 := by omega
            rw [h0, ht0]; exact (r _).2
        · simp only [Ffun, hle, ↓reduceDIte]
          refine le_trans (ht_strict.monotone (by omega : n_lo - 3 ≤ n_lo - 2)) ?_
          refine hr_ge (n_lo - 2) _ fun hi => ?_
          refine hH1_bwd (n_lo - 2) _ _ ?_ (interior_subset hi)
          intro hInt
          have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
          rw [heq] at hInt
          exact hγ_out_lo _ (by omega) (interior_subset hInt)
      · have h0 : n_lo - 3 = 0 := by omega
        rw [h0, ht0]; exact (r _).2
    by_cases hlt_m : (r (Ffun x)).1 < (r (γ zm)).1
    · refine ⟨zm, ?_⟩
      change dist (r (Ffun x)) (r (γ zm)) < δ (r (Ffun x))
      have hidx : n_lo + 1 ≤ (n_lo - 3) + 4 := by omega
      have hF_hi' : (r (Ffun x)).1 ≤ t ((n_lo - 3) + 4) :=
        le_trans (le_trans hlt_m.le hnlo_lt.le) (ht_strict.monotone hidx)
      have hgap := ht_gap (n_lo - 3) (r (Ffun x)) hF_lo hF_hi'
      have hzm_le : (r (γ zm)).1 ≤ t ((n_lo - 3) + 4) :=
        le_trans hnlo_lt.le (ht_strict.monotone hidx)
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · by_cases hgt_M : (r (γ zM)).1 < (r (Ffun x)).1
      · refine ⟨zM, ?_⟩
        change dist (r (Ffun x)) (r (γ zM)) < δ (r (Ffun x))
        have hidx : n_hi + 2 ≤ (n_hi - 1) + 4 := by omega
        have hF_lo' : t (n_hi - 1) ≤ (r (Ffun x)).1 := le_trans hnhi_prev hgt_M.le
        have hF_hi' : (r (Ffun x)).1 ≤ t ((n_hi - 1) + 4) :=
          le_trans hF_hi (ht_strict.monotone hidx)
        have hgap := ht_gap (n_hi - 1) (r (Ffun x)) hF_lo' hF_hi'
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · have hmem_Icc : (r (Ffun x)).1 ∈ Set.Icc (r (γ zm)).1 (r (γ zM)).1 :=
          ⟨not_lt.mp hlt_m, not_lt.mp hgt_M⟩
        have hS1_conn : IsPreconnected (Set.univ : Set BoundaryS1) := by
          let cp : unitInterval → BoundaryS1 := fun u =>
            ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * u.1), Real.sin (2 * Real.pi * u.1)], by
              rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
              simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
          have hcp_cont : Continuous cp := by
            refine Continuous.subtype_mk ?_ _
            refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
            fin_cases i
            · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
            · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
          have hcp_surj : Set.range cp = Set.univ := by
            ext z; simp only [mem_range, mem_univ, iff_true]
            have hz1 : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
              have hsq : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
              rw [EuclideanSpace.norm_sq_eq] at hsq
              simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
            let w : ℂ := ⟨z.1 0, z.1 1⟩
            have hw : ‖w‖ = 1 := by
              rw [Complex.norm_def, Complex.normSq_apply]
              have : w.re * w.re + w.im * w.im = 1 := by simpa [w, sq] using hz1
              rw [this, Real.sqrt_one]
            let θ := Complex.arg w
            have h2pi : 0 < 2 * Real.pi := by positivity
            let t0 : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
            have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte, mem_Icc]
                exact ⟨div_nonneg h h2pi.le, (div_le_one h2pi).mpr (by linarith [Complex.arg_le_pi w, Real.pi_pos])⟩
              · simp only [t0, h, ↓reduceIte, mem_Icc]
                exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg w]) h2pi.le,
                  (div_le_one h2pi).mpr (by linarith)⟩
            refine ⟨⟨t0, ht0⟩, ?_⟩
            have hcos : Real.cos (2 * Real.pi * t0) = z.1 0 := by
              have h1 : Real.cos θ = z.1 0 := by
                have := Complex.cos_arg (show w ≠ 0 by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw)
                simpa [w, hw] using this
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.cos_add_two_pi, h1]
            have hsin : Real.sin (2 * Real.pi * t0) = z.1 1 := by
              have h1 : Real.sin θ = z.1 1 := by
                have := Complex.sin_arg w
                simpa [w, hw] using this
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.sin_add_two_pi, h1]
            ext i; fin_cases i
            · simpa [cp] using hcos
            · simpa [cp] using hsin
          rw [← hcp_surj, ← Set.image_univ]
          exact isPreconnected_univ.image cp hcp_cont.continuousOn
        have hIVT := hS1_conn.intermediate_value (mem_univ zm) (mem_univ zM)
          (continuous_subtype_val.comp (hr_cont.comp γ.continuous)).continuousOn hmem_Icc
        rcases hIVT with ⟨z, _, hz⟩
        refine ⟨z, ?_⟩
        change dist (r (Ffun x)) (r (γ z)) < δ (r (Ffun x))
        have hrz : r (γ z) = r (Ffun x) := Subtype.ext hz
        rw [hrz, dist_self]
        exact δ.pos _

/-- **Simultaneous `R₀`, `R₁`, and `L₀` Proper Control Map on `CappedCylinder U`**:
Directly consumes `D : CappedProperEndData U` AND the proper bottom homotopy
`L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P)` (`IsProperMap L₀`) from Layer A's
`CappedEndEquivalences U`, producing a `ProperControlMapWitness` that ALSO controls `L₀` tracks! -/
theorem exists_proper_control_map_cappedCylinder_with_L0
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) :
    ∃ Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ,
      ∀ (x : P) (t : unitInterval),
        dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
          δ (Wctrl.r (cappedBottom U (L₀ (t, x)))) := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_cappedCylinder hU).locallyCompactSpace
  have : RegularSpace (CappedCylinder U) := inferInstance
  have : NormalSpace (CappedCylinder U) := inferInstance
  let swap : C(P × unitInterval, unitInterval × P) :=
    ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
  let hswap_homeo : (P × unitInterval) ≃ₜ (unitInterval × P) :=
    { toFun := swap
      invFun := fun q => (q.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := swap.continuous
      continuous_invFun := continuous_snd.prodMk continuous_fst }
  let G : C(P × unitInterval, CappedCylinder U) :=
    (cappedBottom U).comp (L₀.toContinuousMap.comp swap)
  have hbot_cl : Topology.IsClosedEmbedding (cappedBottom U) := by
    have hlinv : Function.LeftInverse (fun w : CappedCylinder U => w.1.1) (cappedBottom U) :=
      fun _ => rfl
    have hind : Topology.IsInducing (cappedBottom U) := by
      refine ⟨le_antisymm (continuous_iff_le_induced.mp (cappedBottom U).continuous) ?_⟩
      intro s hs
      refine ⟨(fun w : CappedCylinder U => w.1.1) ⁻¹' s,
        hs.preimage (continuous_fst.comp continuous_subtype_val), ?_⟩
      ext x; rfl
    exact ⟨⟨hind, hlinv.injective⟩, isClosed_range_cappedBottom U⟩
  have hG_proper : ∀ K : Set (CappedCylinder U), IsCompact K → IsCompact (G ⁻¹' K) := fun K hK =>
    ((hbot_cl.isProperMap.comp hL₀_proper).comp hswap_homeo.isProperMap).isCompact_preimage hK
  obtain ⟨r, hr_cont, hr_prop, hH0, hH1, hG, hloop⟩ :=
    exists_proper_control_map_with_extra_homotopy
      (singleEndProperHCobordismOfCapped hU D eU) (cappedBottom U) hbot_cl G hG_proper δ
  refine ⟨{
    r := r
    continuous_r := hr_cont
    proper_r := hr_prop
    track_H₀ := hH0
    track_H₁ := hH1
    loop_fill := hloop }, fun x t => ?_⟩
  have hG1 : G (x, 1) = cappedBottom U x := by
    change cappedBottom U (L₀ (1, x)) = cappedBottom U x
    rw [L₀.apply_one]; rfl
  simpa [G, swap, hG1] using hG x t 1

/-- **UNCONDITIONAL `WallTrappedSelfIndexedStructure` WITH SIMULTANEOUS `L₀` TRACK CONTROL
(`exists_wall_trapped_self_indexed_structure_with_L0_control`)**:
Directly feeds `exists_proper_control_map_cappedCylinder_with_L0` into
`WallTrappedSelfIndex5D.exists_wall_trapped_self_indexed_morse_on_cappedCylinder`, producing a
complete `WallTrappedSelfIndexedStructure hU D eU δ` whose `S.Wctrl.r` UNCONDITIONALLY satisfies
the `hL₀_track` hypothesis of `ControlledSingularHomology5D.isLocallyAcyclic5D_of_handleFiltration_and_cappedEndData`! -/
theorem exists_wall_trapped_self_indexed_structure_with_L0_control
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) :
    ∃ S : WallTrappedSelfIndexedStructure hU D eU δ,
      ∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) := by
  obtain ⟨Wctrl, hL₀_track⟩ :=
    exists_proper_control_map_cappedCylinder_with_L0 hU D eU L₀ hL₀_proper δ
  obtain ⟨r_sm, slabCut, δ_wall, F_self, X_self, critIdx, layer,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ :=
    exists_wall_trapped_self_indexed_morse_on_cappedCylinder hU D eU Wctrl
  exact ⟨{
    Wctrl := Wctrl
    r_sm := r_sm
    slabCut := slabCut
    δ_wall := δ_wall
    F_self := F_self
    X_self := X_self
    critIdx := critIdx
    layer := layer
    r_sm_continuous := h1
    r_sm_smooth_int := h2
    r_sm_close := h3
    r_sm_proper := h4
    slabCut_strictMono := h5
    slabCut_Ioo := h6
    slabCut_step := h7
    slab_compact := h8
    sublevel_compact := h9
    δ_wall_bounds := h10
    F_self_continuous := h11
    F_self_bot := h12
    F_self_top := h13
    F_self_int_bounds := h14
    F_self_smooth_int := h15
    F_self_isMorse := h16
    crit_in_sublevel_finite := h17
    crit_no_wall := h18
    critIdx_unique := h19
    self_indexed := h20
    regular_five_levels := h21
    isClosed_layer := h22
    cover_layers := h23
    isClosedEmbedding_midEmb := h24
    mid_in_interface := h25
    X_self_nn := h26
    X_self_pos := h27
    X_self_walls := h28
    X_self_trapping_Icc := h29
    X_self_trapping_Iic := h30 }, hL₀_track⟩

end SimultaneousL0Control

/-! ## Part 3 — Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness: `Euc 4` admits a genuine locally-constant `SmoothOrientation 4 Euc4`,
and `CappedCylinder (Set.univ : Set Euc4)` admits a simultaneous `L₀`-controlled
`WallTrappedSelfIndexedStructure`! -/
theorem nonvacuity_simplyConnected_orientation_and_L0_control :
    (∃ O : SmoothOrientation 4 Euc4,
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ Euc4,
        ∀ p ∈ e.source, ∀ᶠ q in 𝓝 p, O.chartSign e q = O.chartSign e p) ∧
    (∀ δ : ControlRadius,
      let D : CappedProperEndData (Set.univ : Set Euc4) :=
        { r₀ := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
          R₀ :=
            { toFun := fun p =>
                ⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
                  mul_nonneg p.1.2.1 p.2.1.2.2.1,
                  by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
              continuous_toFun :=
                ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                  (((continuous_subtype_val.comp continuous_fst).mul
                    (continuous_subtype_val.comp
                      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
              map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedBottom])))
              map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
          hR₀_proper := by
            rw [isProperMap_iff_isCompact_preimage]
            refine ⟨by fun_prop, fun K hK => ?_⟩
            have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
              hK.image (continuous_fst.comp continuous_subtype_val)
            have hsub : (fun p : unitInterval × CappedCylinder (Set.univ : Set Euc4) =>
                (⟨(p.2.1.1, ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
                  mul_nonneg p.1.2.1 p.2.1.2.2.1,
                  by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩ :
                  CappedCylinder (Set.univ : Set Euc4))) ⁻¹' K ⊆
                Set.univ ×ˢ ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                  ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
              rintro ⟨t, w⟩ hw
              exact ⟨trivial, ⟨_, hw, rfl⟩⟩
            have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
              let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
                { toFun := fun w => w.1
                  invFun := fun q => ⟨q, Or.inr trivial⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  continuous_toFun := continuous_subtype_val
                  continuous_invFun := continuous_id.subtype_mk _ }
              have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                  ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                  eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
                ext w; constructor
                · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
                · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
              rw [hpre]
              exact (hK1.prod isCompact_univ).image eC.symm.continuous
            refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
              (hK.isClosed.preimage ?_) hsub
            exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
              (((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp
                  (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
          r₁ := ⟨fun w => ⟨w.1.1, trivial⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
          R₁ :=
            { toFun := fun p =>
                ⟨(p.2.1.1, ⟨1 - (p.1 : ℝ) * (1 - (p.2.1.2 : ℝ)),
                  by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2],
                  by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩), Or.inr trivial⟩
              continuous_toFun :=
                ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
                  ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
                    (continuous_const.sub (continuous_subtype_val.comp
                      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _
              map_zero_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [cappedTop])))
              map_one_left := fun w => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp))) }
          hR₁_proper := by
            rw [isProperMap_iff_isCompact_preimage]
            refine ⟨by fun_prop, fun K hK => ?_⟩
            have hK1 : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) :=
              hK.image (continuous_fst.comp continuous_subtype_val)
            let eC : CappedCylinder (Set.univ : Set Euc4) ≃ₜ Euc4 × unitInterval :=
              { toFun := fun w => w.1
                invFun := fun q => ⟨q, Or.inr trivial⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                continuous_toFun := continuous_subtype_val
                continuous_invFun := continuous_id.subtype_mk _ }
            have hprod_cpt : IsCompact ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K)) := by
              have hpre : (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) ⁻¹'
                  ((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) =
                  eC.symm '' (((fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) '' K) ×ˢ Set.univ) := by
                ext w; constructor
                · intro hw; exact ⟨w.1, ⟨hw, trivial⟩, rfl⟩
                · rintro ⟨q, ⟨hq, _⟩, rfl⟩; exact hq
              rw [hpre]
              exact (hK1.prod isCompact_univ).image eC.symm.continuous
            refine (isCompact_univ.prod hprod_cpt).of_isClosed_subset
              (hK.isClosed.preimage ?_) (fun ⟨t, w⟩ hw => ⟨trivial, ⟨_, hw, rfl⟩⟩)
            exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
              ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_const.sub (continuous_subtype_val.comp
                  (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).subtype_mk _)).subtype_mk _ }
      let L₀ : (D.r₀.comp (cappedBottom (Set.univ : Set Euc4))).Homotopy (ContinuousMap.id Euc4) :=
        ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)
      ∃ S : WallTrappedSelfIndexedStructure isOpen_univ D (Homeomorph.Set.univ Euc4) δ,
        ∀ (x : Euc4) (t : unitInterval),
          dist (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) (L₀ (t, x))))
            (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) x)) <
            δ (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) (L₀ (t, x))))) := by
  have : ContractibleSpace Euc4 :=
    { hequiv_unit' := ⟨{
        toFun := ContinuousMap.const Euc4 ()
        invFun := ContinuousMap.const Unit (0 : Euc4)
        left_inv := ⟨{
          toFun := fun p => (p.1 : ℝ) • p.2
          continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
          map_zero_left := fun _ => by simp
          map_one_left := fun _ => by simp }⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩ }
  refine ⟨exists_locallyConst_smoothOrientation_of_contractible, fun δ => ?_⟩
  intro D L₀
  have hL₀_prop : IsProperMap L₀ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨L₀.continuous, fun K hK => ?_⟩
    have hpre : L₀ ⁻¹' K = Set.univ ×ˢ K := by
      ext ⟨t, x⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      rfl
    rw [hpre]
    exact isCompact_univ.prod hK
  exact exists_wall_trapped_self_indexed_structure_with_L0_control
    isOpen_univ D (Homeomorph.Set.univ Euc4) L₀ hL₀_prop δ

end NonVacuity

end Poincare4DModern.Outer
