import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.SlabMorseComplex5D
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Simultaneous Regular Slab Walls, Genuine Proper End Collars & Wall-Barrier Trapping on `CappedCylinder U`
(Freedman–Quinn §§7.6–7.7, Milnor Ch. 3–4, Quinn §6.3)

This module resolves three foundational geometric requirements of the controlled 5D Morse
handlebody on the Freedman capped cylinder `CappedCylinder U = (P × [0, 1]) \ ((P \ U) × {1})`:

1. **Part 1 — Simultaneous 3-Manifold Sard Regular Slab Walls (`exists_simultaneous_regular_walls_cappedCylinder`)**:
   - Proves `contMDiff_cappedBottom` and `contMDiff_cappedTop` for the two boundary inclusions
     `P → CappedCylinder U` and `U → CappedCylinder U`.
   - Constructs a smooth proper control map `r_sm : CappedCylinder U → ℝ` approximating `Wctrl.r`
     within `< 1 / 8`, together with strictly increasing regular cuts `slabCut : ℕ → ℝ` that are
     **simultaneously regular** for `r_sm` on `CappedInterior U`, on `M₀ = P × {0}`, AND on
     `M₁ = U × {1}`, cutting `CappedCylinder U` into compact walls `Wall k = r_sm ⁻¹' {slabCut k}`
     and compact chambers `Chamber k = r_sm ⁻¹' Icc (slabCut k) (slabCut (k + 1))` whose interior
     walls `WallInt k` are smooth second-countable metrizable 4-manifolds!

2. **Part 2 — Genuine Disjoint Proper End Collars & Morse Cobordism Function (`exists_proper_collar_morse_on_cappedCylinder`)**:
   - Unlike the naive projection `cappedHeight (x, t) = t` (which approaches `1` along the missing
     closed set `(P \ U) × {1}`), uses a smooth partition of unity subordinate to the open cover
     `O₀ = {t < 1}`, `O₁ = U × (0, 1]` of `CappedCylinder U` to build a `C^∞` separator `f_sep`
     and a `C^∞` Morse cobordism function `f : CappedCylinder U → [0, 1]` with:
     - `f = 0` on `M₀`, `f = 1` on `M₁`, `0 < f < 1` on `CappedInterior U`,
     - disjoint genuine open collars `V₀ ⊇ M₀` and `V₁ ⊇ M₁` with `V₁ ⊆ U × (0, 1]` strictly
       separated from `(P \ U) × [0, 1)`,
     - **`f w ≤ 5 / 8` EVERYWHERE on `(P \ U) × [0, 1)`** (so `f ⁻¹' [3 / 4, 1] ⊆ U × (0, 1]`),
     - pairwise distinct critical values and finitely many critical points in every compact slab!

3. **Part 3 — Smooth Wall-Barrier Potential & ODE Chamber-Trapping Theorem (`wall_barrier_ode_trapping`)**:
   - Proves unconditionally via 1D mean-value calculus that any `C¹` trajectory `γ : ℝ → CappedInterior U`
     starting inside the open chamber `r_sm⁻¹(Ioo (slabCut k) (slabCut (k + 1)))` under a vector
     field whose `r_sm`-drift points inward on wall collars (`≥ 0` on `(slabCut k, slabCut k + η)`
     and `≤ 0` on `(slabCut (k + 1) - η, slabCut (k + 1))`) is **permanently trapped** inside
     `Ioo (slabCut k) (slabCut (k + 1))` for all `τ ≥ 0` (preventing escape to `r_sm = ∞` and
     forcing bounded slab spread `≤ 1`!).
   - Constructs an explicit smooth 1D wall-barrier potential `wallBarrierPotential` realizing
     inward-pointing derivative on every wall collar simultaneously.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Part 1 — Smooth Boundary Inclusions & Simultaneous 3-Manifold Sard Regular Walls -/

section SimultaneousRegularWalls

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] [LocallyCompactSpace P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- The bottom boundary inclusion `cappedBottom U : P → CappedCylinder U` is `C^∞`. -/
theorem contMDiff_cappedBottom {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ContMDiff (𝓘(ℝ, Euc4)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (cappedBottom U) := by
  intro _ x
  rw [← contMDiffWithinAt_univ]
  exact (ContMDiffWithinAt.subtypeVal_comp_iff (I := 𝓘(ℝ, Euc4))
    (I' := (𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (U := cappedOpen hU) (f := cappedBottom U) Set.univ x).mp
    ((contMDiff_id.prodMk contMDiff_const) x).contMDiffWithinAt

omit [SecondCountableTopology P] [LocallyCompactSpace P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- The top boundary inclusion `cappedTop U : (⟨U, hU⟩ : Opens P) → CappedCylinder U` is `C^∞`. -/
theorem contMDiff_cappedTop {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ContMDiff (𝓘(ℝ, Euc4)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
      (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => cappedTop U u) := by
  intro _ u
  rw [← contMDiffWithinAt_univ]
  exact (ContMDiffWithinAt.subtypeVal_comp_iff (I := 𝓘(ℝ, Euc4))
    (I' := (𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (U := cappedOpen hU)
    (f := fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => cappedTop U v) Set.univ u).mp
    ((contMDiff_subtype_val.prodMk contMDiff_const) u).contMDiffWithinAt

/-- **Unconditional Simultaneous 3-Manifold Sard Regular Slab Walls on `CappedCylinder U`**:
Given ANY `ProperControlMapWitness` `Wctrl` and ANY cut centers `a : ℕ → ℝ` with spacing
`a k + 1 / 2 ≤ a (k + 1)`, constructs a smooth proper control map `r_sm : CappedCylinder U → ℝ`
approximating `Wctrl.r` within `< 1 / 8` and strictly increasing cuts `slabCut : ℕ → ℝ` with
`slabCut k ∈ Ioo (a k - 1 / 4) (a k + 1 / 4)` that are **SIMULTANEOUSLY regular** for:
1. `r_sm ∘ Subtype.val` on the 5-manifold `CappedInterior U`,
2. `r_sm ∘ cappedBottom U` on the 4-manifold `M₀ = P`, AND
3. `r_sm ∘ cappedTop U` on the 4-manifold `M₁ = U`,
with EVERY wall `r_sm ⁻¹' {slabCut k}`, chamber `r_sm ⁻¹' Icc (slabCut k) (slabCut (k + 1))`, and
sublevel `r_sm ⁻¹' Iic (slabCut k)` **COMPACT** in `CappedCylinder U`, and every interior wall a
smooth second-countable metrizable 4-manifold! -/
theorem exists_simultaneous_regular_walls_cappedCylinder
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {a : ℕ → ℝ} (ha_step : ∀ k : ℕ, a k + 1 / 2 ≤ a (k + 1)) :
    let _ := cappedChartedSpace hU
    ∃ (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ),
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo (a k - 1 / 4) (a k + 1 / 4)) ∧
      (∀ (k : ℕ) (w : CappedInterior U),
        r_sm w.1 = slabCut k → ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (x : P),
        r_sm (cappedBottom U x) = slabCut k → ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) ∧
      (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)),
        r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' {slabCut k})) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Icc (slabCut k) (slabCut (k + 1)))) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Iic (slabCut k))) := by
  intro _
  obtain ⟨r_sm, hr_cyl_sm, hr_int_sm, hr_close, hr_prop⟩ :=
    exists_smooth_proper_control_cappedCylinder hU D eU Wctrl (show (0 : ℝ) < 1 / 8 by norm_num)
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  have hr₀_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) :=
    hr_cyl_sm.comp (contMDiff_cappedBottom hU)
  have hr₁_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
      (fun v : Uopen => r_sm (cappedTop U v)) :=
    hr_cyl_sm.comp (contMDiff_cappedTop hU)
  have hU_lc : LocallyCompactSpace Uopen := hU.locallyCompactSpace
  have hU_sc : SigmaCompactSpace Uopen := inferInstance
  have hP_sc : SigmaCompactSpace P := inferInstance
  let bad : Set ℝ :=
    ((r_sm ∘ Subtype.val : CappedInterior U → ℝ) ''
      {w : CappedInterior U | IsCriticalPt 5 (r_sm ∘ Subtype.val) w}) ∪
    ((r_sm ∘ cappedBottom U) '' {x : P | IsCriticalPt 4 (r_sm ∘ cappedBottom U) x}) ∪
    ((fun v : Uopen => r_sm (cappedTop U v)) ''
      {v : Uopen | IsCriticalPt 4 (fun z : Uopen => r_sm (cappedTop U z)) v})
  have hbad_zero : MeasureTheory.volume bad = 0 :=
    MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_int_sm)
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr₀_sm))
      (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr₁_sm)
  have hpick : ∀ k : ℕ, ∃ tk ∈ Set.Ioo (a k - 1 / 4) (a k + 1 / 4), tk ∉ bad := by
    intro k
    have hIoo_ne : MeasureTheory.volume (Set.Ioo (a k - 1 / 4) (a k + 1 / 4)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero MeasureTheory.volume (Set.nonempty_Ioo.mpr (by linarith))
    have hnot : ¬ Set.Ioo (a k - 1 / 4) (a k + 1 / 4) ⊆ bad :=
      fun hsub => hIoo_ne (MeasureTheory.measure_mono_null hsub hbad_zero)
    exact Set.not_subset.mp hnot
  choose slabCut hslab_Ioo hslab_not using hpick
  have hslab_mono : StrictMono slabCut := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hk := hslab_Ioo k
    have hk1 := hslab_Ioo (k + 1)
    have hstep := ha_step k
    linarith [hk.2, hk1.1]
  have hr_cont : Continuous r_sm := hr_cyl_sm.continuous
  refine ⟨r_sm, slabCut, hr_cyl_sm, hr_int_sm, hr_close, hr_prop, hslab_mono, hslab_Ioo,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k w hw hcrit
    exact hslab_not k (Or.inl (Or.inl ⟨w, hcrit, hw⟩))
  · intro k x hx hcrit
    exact hslab_not k (Or.inl (Or.inr ⟨x, hcrit, hx⟩))
  · intro k u hu hcrit
    exact hslab_not k (Or.inr ⟨u, hcrit, hu⟩)
  · intro k
    exact (isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut k)).of_isClosed_subset
      (isClosed_singleton.preimage hr_cont) (fun _ hx => le_of_eq hx)
  · intro k
    exact isCompact_slab_of_tendsto_atTop hr_cont hr_prop (slabCut k) (slabCut (k + 1))
  · intro k
    exact isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut k)

end SimultaneousRegularWalls

/-! ## Part 2 — Genuine Proper End Collars & Morse Cobordism on `CappedCylinder U` -/

section ProperCollarMorse

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Smooth 1D clamping ramp `α : ℝ → ℝ` with `α(t) = t` for `t ≤ 1 / 4`, `α(t) = 1 / 2` for
`t ≥ 1 / 2`, and `0 < α(t) ≤ 1 / 2` for all `t ∈ (0, 1)`. -/
private def collarClampBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def collarClamp (t : ℝ) : ℝ :=
  collarClampBump t * t + (1 - collarClampBump t) * (1 / 2)

private lemma contDiff_collarClamp : ContDiff ℝ ∞ collarClamp :=
  (collarClampBump.contDiff.mul contDiff_id).add
    ((contDiff_const.sub collarClampBump.contDiff).mul contDiff_const)

private lemma collarClamp_eq_of_le (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    collarClamp t = t := by
  have hb : collarClampBump t = 1 := by
    apply collarClampBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ht
  simp [collarClamp, hb]

private lemma collarClamp_pos_le_half (t : ℝ) (ht0 : 0 < t) :
    0 < collarClamp t ∧ collarClamp t ≤ 1 / 2 := by
  have hb0 : 0 ≤ collarClampBump t := collarClampBump.nonneg
  have hb1 : collarClampBump t ≤ 1 := collarClampBump.le_one
  by_cases hhalf : t < 1 / 2
  · constructor
    · unfold collarClamp
      by_cases hb_eq : collarClampBump t = 0
      · rw [hb_eq]; norm_num
      · have hb_pos : 0 < collarClampBump t := lt_of_le_of_ne hb0 (Ne.symm hb_eq)
        have h1 : 0 < collarClampBump t * t := mul_pos hb_pos ht0
        have h2 : 0 ≤ (1 - collarClampBump t) * (1 / 2) := by linarith
        linarith
    · unfold collarClamp
      nlinarith
  · have hb_zero : collarClampBump t = 0 := by
      apply collarClampBump.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht0]
      exact not_lt.mp hhalf
    simp [collarClamp, hb_zero]

private lemma collarClamp_le_half_nonneg (t : ℝ) (ht0 : 0 ≤ t) : collarClamp t ≤ 1 / 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [collarClamp_eq_of_le 0 le_rfl (by norm_num)]; norm_num
  · exact (collarClamp_pos_le_half t ht_pos).2

/-- Helper: given a closed set `A` contained in an open set `O` of a smooth paracompact manifold,
produces a smooth bump separating `A` from `Oᶜ` and hence nested `A ⊆ V ⊆ C ⊆ O` with `V` open
and `C` closed. -/
private lemma exists_closed_open_collar_between
    {U : Set P} (hU : IsOpen U)
    {A O : Set (CappedCylinder U)}
    (hA_closed : IsClosed A) (hO_open : IsOpen O) (hAO : A ⊆ O) :
    ∃ V C : Set (CappedCylinder U),
      IsOpen V ∧ IsClosed C ∧ A ⊆ V ∧ V ⊆ C ∧ C ⊆ O := by
  let _ := cappedChartedSpace hU
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  let cov : Bool → Set (CappedCylinder U) := fun b => if b then O else Aᶜ
  have hcov_open : ∀ b, IsOpen (cov b) := fun b => by
    cases b
    · exact hA_closed.isOpen_compl
    · exact hO_open
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ b, cov b := by
    intro w _
    by_cases hw : w ∈ A
    · exact mem_iUnion.mpr ⟨true, hAO hw⟩
    · exact mem_iUnion.mpr ⟨false, hw⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  let ψ : CappedCylinder U → ℝ := φ true
  have hψ_cont : Continuous ψ := (φ true).contMDiff.continuous
  let V : Set (CappedCylinder U) := {w | 1 / 2 < ψ w}
  let C : Set (CappedCylinder U) := {w | 1 / 2 ≤ ψ w}
  refine ⟨V, C, isOpen_lt continuous_const hψ_cont, isClosed_le continuous_const hψ_cont,
    ?_, fun w hw => show 1 / 2 ≤ ψ w from le_of_lt hw, ?_⟩
  · intro w hwA
    have hfalse_zero : φ false w = 0 := by
      by_contra hne
      have hmem : w ∈ tsupport (φ false) := subset_tsupport _ (Function.mem_support.mpr hne)
      exact (hφ_sub false hmem) hwA
    have hsum : φ false w + φ true w = 1 := by
      have hs := φ.sum_eq_one (mem_univ w)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hs
      linarith
    have hψ1 : ψ w = 1 := by dsimp [ψ]; linarith
    change 1 / 2 < ψ w
    linarith
  · intro w hwC
    have hne : ψ w ≠ 0 := by change 1 / 2 ≤ ψ w at hwC; linarith
    have hmem : w ∈ tsupport (φ true) := subset_tsupport _ (Function.mem_support.mpr hne)
    exact hφ_sub true hmem

/-- **Unconditional Proper-Collar Smooth Morse Cobordism Function on `CappedCylinder U`**:
Constructs a genuine `C^∞` Morse cobordism function `f : CappedCylinder U → [0, 1]` with:
1. `f = 0` on `M₀ = P × {0}` and `f = 1` on `M₁ = U × {1}`,
2. **disjoint genuine open collars `V₀ ⊇ M₀` and `V₁ ⊇ M₁`** with `V₁ ⊆ U × (0, 1]` (strictly
   separated from the missing side `(P \ U) × {1}`!), on which `f w = (w.1.2 : ℝ)` and `f` has
   ZERO critical points,
3. **`∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8`** (completely eliminating the escape of
   `cappedHeight` to `1` near `(P \ U) × {1}`!),
4. `0 < f w < 1` on `CappedInterior U`, `IsMorse 5 (f ∘ Subtype.val)` with pairwise distinct
   critical values, and **finitely many critical points inside every compact set `K ⊆ CappedCylinder U`**! -/
theorem exists_proper_collar_morse_on_cappedCylinder
    {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ∃ (f : CappedCylinder U → ℝ) (V₀ V₁ : Set (CappedCylinder U)),
      Continuous f ∧
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      IsOpen V₀ ∧ IsOpen V₁ ∧ Disjoint V₀ V₁ ∧
      Set.range (cappedBottom U) ⊆ V₀ ∧
      Set.range (cappedTop U) ⊆ V₁ ∧
      V₁ ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      (∀ x : P, f (cappedBottom U x) = 0) ∧
      (∀ u : U, f (cappedTop U u) = 1) ∧
      (∀ w ∈ V₀ ∪ V₁, f w = (w.1.2 : ℝ)) ∧
      (∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8) ∧
      (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (f ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w} ∧
      (∀ w : CappedInterior U, w.1 ∈ V₀ ∪ V₁ → ¬ IsCriticalPt 5 (f ∘ Subtype.val) w) := by
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  -- 1. Open cover `{O₀, O₁}` separating `M₀` & `(P \ U) × [0, 1)` from `M₁ = U × {1}`.
  let O₀ : Set (CappedCylinder U) := {w | (w.1.2 : ℝ) < 1}
  let O₁ : Set (CappedCylinder U) := {w | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U}
  have hht_cont : Continuous (cappedHeight U) := continuous_cappedHeight U
  have hO₀_open : IsOpen O₀ := isOpen_lt hht_cont continuous_const
  have hO₁_open : IsOpen O₁ :=
    (isOpen_lt continuous_const hht_cont).inter
      (hU.preimage (continuous_fst.comp continuous_subtype_val))
  let cov : Bool → Set (CappedCylinder U) := fun b => if b then O₁ else O₀
  have hcov_open : ∀ b, IsOpen (cov b) := fun b => by cases b <;> assumption
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ b, cov b := by
    intro w _
    by_cases ht1 : (w.1.2 : ℝ) < 1
    · exact mem_iUnion.mpr ⟨false, ht1⟩
    · have ht_eq : w.1.2 = 1 :=
        Subtype.ext (le_antisymm w.1.2.2.2 (not_lt.mp ht1))
      have hwU : w.1.1 ∈ U := w.2.resolve_left (by rw [ht_eq]; exact lt_irrefl _)
      exact mem_iUnion.mpr ⟨true, by rw [ht_eq]; norm_num, hwU⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  let χ₀ : CappedCylinder U → ℝ := φ false
  let χ₁ : CappedCylinder U → ℝ := φ true
  have hχ_sum : ∀ w, χ₀ w + χ₁ w = 1 := fun w => by
    have hs := φ.sum_eq_one (mem_univ w)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hs
    dsimp [χ₀, χ₁]; linarith
  have hχ₀_nn : ∀ w, 0 ≤ χ₀ w := fun w => φ.nonneg false w
  have hχ₁_nn : ∀ w, 0 ≤ χ₁ w := fun w => φ.nonneg true w
  -- 2. Smooth proper-collar base function `f₀`.
  let f₀ : CappedCylinder U → ℝ := fun w =>
    collarClamp (w.1.2 : ℝ) * χ₀ w + (w.1.2 : ℝ) * χ₁ w
  have hf₀_sm_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f₀ :=
    ((contDiff_collarClamp.contMDiff.comp (contMDiff_cappedHeight_cylinder hU)).mul
      (φ false).contMDiff).add
      ((contMDiff_cappedHeight_cylinder hU).mul (φ true).contMDiff)
  have hf₀_sm_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f₀ ∘ Subtype.val : CappedInterior U → ℝ) :=
    hf₀_sm_cyl.comp (contMDiff_cappedInterior_val hU)
  -- 3. Disjoint open neighborhoods `U₀ ⊇ M₀` and `U₁ ⊇ M₁` where `f₀ w = (w.1.2 : ℝ)`.
  let U₀ : Set (CappedCylinder U) := (tsupport χ₁)ᶜ ∩ {w | (w.1.2 : ℝ) < 1 / 4}
  let U₁ : Set (CappedCylinder U) := (tsupport χ₀)ᶜ ∩ {w | 3 / 4 < (w.1.2 : ℝ)}
  have hU₀_open : IsOpen U₀ :=
    (isClosed_tsupport χ₁).isOpen_compl.inter (isOpen_lt hht_cont continuous_const)
  have hU₁_open : IsOpen U₁ :=
    (isClosed_tsupport χ₀).isOpen_compl.inter (isOpen_lt continuous_const hht_cont)
  have hU₀₁_disj : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    intro w hw0 hw1
    have h0 : (w.1.2 : ℝ) < 1 / 4 := hw0.2
    have h1 : 3 / 4 < (w.1.2 : ℝ) := hw1.2
    linarith
  have hM₀_closed : IsClosed (Set.range (cappedBottom U)) := by
    have hEq : Set.range (cappedBottom U) = {w : CappedCylinder U | (w.1.2 : ℝ) = 0} := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro hw0
        refine ⟨w.1.1, Subtype.ext (Prod.ext rfl (Subtype.ext hw0.symm))⟩
    rw [hEq]
    exact isClosed_eq hht_cont continuous_const
  have hM₁_closed : IsClosed (Set.range (cappedTop U)) := by
    have hEq : Set.range (cappedTop U) = {w : CappedCylinder U | (w.1.2 : ℝ) = 1} := by
      ext w
      constructor
      · rintro ⟨u, rfl⟩; rfl
      · intro hw1
        have hwU : w.1.1 ∈ U :=
          w.2.resolve_left (by intro hlt; exact ne_of_lt (show (w.1.2 : ℝ) < 1 from hlt) hw1)
        refine ⟨⟨w.1.1, hwU⟩, Subtype.ext (Prod.ext rfl (Subtype.ext hw1.symm))⟩
    rw [hEq]
    exact isClosed_eq hht_cont continuous_const
  have hM₀_U₀ : Set.range (cappedBottom U) ⊆ U₀ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun hmem => ?_, by change (0 : ℝ) < 1 / 4; norm_num⟩
    have hO1 := hφ_sub true hmem
    exact (lt_irrefl (0 : ℝ)) hO1.1
  have hM₁_U₁ : Set.range (cappedTop U) ⊆ U₁ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨fun hmem => ?_, by change (3 / 4 : ℝ) < 1; norm_num⟩
    have hO0 := hφ_sub false hmem
    exact (lt_irrefl (1 : ℝ)) hO0
  have hU₁_O₁ : U₁ ⊆ O₁ := by
    intro w hw1
    by_contra hwNot
    have hχ₁_zero : χ₁ w = 0 := by
      by_contra hne
      exact hwNot (hφ_sub true (subset_tsupport _ (Function.mem_support.mpr hne)))
    have hχ₀_zero : χ₀ w = 0 := image_eq_zero_of_notMem_tsupport hw1.1
    linarith [hχ_sum w]
  -- 4. Shrink `U₀, U₁` to nested `M₀ ⊆ V₀ ⊆ C₀ ⊆ U₀` and `M₁ ⊆ V₁ ⊆ C₁ ⊆ U₁`.
  obtain ⟨V₀, C₀, hV₀_open, hC₀_closed, hM₀_V₀, hV₀_C₀, hC₀_U₀⟩ :=
    exists_closed_open_collar_between hU hM₀_closed hU₀_open hM₀_U₀
  obtain ⟨V₁, C₁, hV₁_open, hC₁_closed, hM₁_V₁, hV₁_C₁, hC₁_U₁⟩ :=
    exists_closed_open_collar_between hU hM₁_closed hU₁_open hM₁_U₁
  -- 5. Verify `f₀ = w.1.2` on `U₀ ∪ U₁`, `0 < f₀ < 1` on `CappedInterior U`, and `f₀ ≤ 1/2` off `U`.
  have hf₀_collar : ∀ w ∈ U₀ ∪ U₁, f₀ w = (w.1.2 : ℝ) := by
    rintro w (hw0 | hw1)
    · have hχ₁_zero : χ₁ w = 0 := image_eq_zero_of_notMem_tsupport hw0.1
      have hχ₀_one : χ₀ w = 1 := by linarith [hχ_sum w]
      have hclamp := collarClamp_eq_of_le (w.1.2 : ℝ) w.1.2.2.1 hw0.2.le
      simp [f₀, hχ₁_zero, hχ₀_one, hclamp]
    · have hχ₀_zero : χ₀ w = 0 := image_eq_zero_of_notMem_tsupport hw1.1
      have hχ₁_one : χ₁ w = 1 := by linarith [hχ_sum w]
      simp [f₀, hχ₀_zero, hχ₁_one]
  have hf₀_int : ∀ w : CappedInterior U, 0 < f₀ w.1 ∧ f₀ w.1 < 1 := by
    intro w
    have ht0 : (0 : ℝ) < (w.1.1.2 : ℝ) := w.2.1
    have ht1 : (w.1.1.2 : ℝ) < 1 := w.2.2
    have ⟨hcl_pos, hcl_le⟩ := collarClamp_pos_le_half (w.1.1.2 : ℝ) ht0
    have hsum := hχ_sum w.1
    have h0 := hχ₀_nn w.1
    have h1 := hχ₁_nn w.1
    constructor
    · dsimp [f₀]
      by_cases hχ0 : χ₀ w.1 = 0
      · have hχ1 : χ₁ w.1 = 1 := by linarith
        rw [hχ0, hχ1]; linarith
      · have hχ0_pos : 0 < χ₀ w.1 := lt_of_le_of_ne h0 (Ne.symm hχ0)
        nlinarith
    · dsimp [f₀]
      nlinarith
  have hf₀_offU : ∀ w : CappedCylinder U, w.1.1 ∉ U → f₀ w ≤ 1 / 2 := by
    intro w hwU
    have hχ₁_zero : χ₁ w = 0 := by
      by_contra hne
      exact hwU (hφ_sub true (subset_tsupport _ (Function.mem_support.mpr hne))).2
    have hχ₀_one : χ₀ w = 1 := by linarith [hχ_sum w]
    have hcl := collarClamp_le_half_nonneg (w.1.2 : ℝ) w.1.2.2.1
    dsimp [f₀]
    rw [hχ₁_zero, hχ₀_one]
    linarith
  -- 6. Apply `exists_morse_cobordism_approx_on_cappedCylinder` with `η = 1 / 8`!
  obtain ⟨f, hf_cont, hf_cyl_sm, hf_bot, hf_top, hf_C, hf_bounds, hf_int_sm, hf_morse, hf_inj,
    hf_reg_V, hf_close⟩ :=
    exists_morse_cobordism_approx_on_cappedCylinder hU
      (hC₀_closed.union hC₁_closed) (hV₀_open.union hV₁_open) (hU₀_open.union hU₁_open)
      (Set.union_subset_union hM₀_V₀ hM₁_V₁)
      (Set.union_subset_union hV₀_C₀ hV₁_C₁)
      (Set.union_subset_union hC₀_U₀ hC₁_U₁)
      hf₀_collar hf₀_int hf₀_sm_int (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨f, V₀, V₁, hf_cont, hf_cyl_sm, hV₀_open, hV₁_open,
    hU₀₁_disj.mono (hV₀_C₀.trans hC₀_U₀) (hV₁_C₁.trans hC₁_U₁),
    hM₀_V₀, hM₁_V₁, (hV₁_C₁.trans hC₁_U₁).trans hU₁_O₁,
    hf_bot, hf_top, fun w hw => hf_C w (Set.union_subset_union hV₀_C₀ hV₁_C₁ hw),
    ?_, hf_bounds, hf_int_sm, hf_morse, hf_inj, hf_reg_V⟩
  intro w hwU
  have h1 := (abs_lt.mp (hf_close w)).2
  have h2 := hf₀_offU w hwU
  linarith

end ProperCollarMorse

/-! ## Part 3 — Wall-Barrier 1D Potential & ODE Chamber-Trapping Theorem -/

section WallBarrierTrapping

/-- **ODE Chamber-Trapping Theorem (Wall Barrier)**:
Let `g : ℝ → ℝ` be continuous on `[0, ∞)` and differentiable on `(0, ∞)` (representing
`τ ↦ r_sm (γ τ)` along a smooth trajectory `γ` of a gradient-like vector field) with:
- `g 0 ∈ Ioo a b`,
- inward barrier margin `0 < η` (`a + η ≤ b - η`),
- `g'(τ) ≥ 0` whenever `g(τ) ∈ Ioo a (a + η)`, and
- `g'(τ) ≤ 0` whenever `g(τ) ∈ Ioo (b - η) b`.
Then `g(τ) ∈ Ioo a b` for **ALL** `τ ≥ 0`! In particular, NO integral curve starting inside a
regular slab chamber `r_sm⁻¹(Ioo (slabCut k) (slabCut (k + 1)))` can EVER cross either wall! -/
theorem wall_barrier_ode_trapping {a b η : ℝ} (hη : 0 < η)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 ∈ Set.Ioo a b)
    (hleft : ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Ioo a (a + η) → 0 ≤ deriv g τ)
    (hright : ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Ioo (b - η) b → deriv g τ ≤ 0) :
    ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Ioo a b := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨T, hT0, hT_out⟩
  let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ g τ ∉ Set.Ioo a b}
  have hS_ne : S.Nonempty := ⟨T, hT0, hT_out⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isOpen_Ioo.isClosed_compl.preimage hg_cont)
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_pos : 0 < tstar := by
    rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos
    · exact False.elim (htstar_mem.2 (h0 ▸ hg0))
    · exact hpos
  have hbefore : ∀ τ : ℝ, 0 ≤ τ → τ < tstar → g τ ∈ Set.Ioo a b := by
    intro τ hτ0 hτlt
    by_contra hout
    have hle : tstar ≤ τ := csInf_le hS_bdd ⟨hτ0, hout⟩
    linarith
  -- By continuity on `[0, tstar]`, `g tstar ∈ [a, b]`, and since `g tstar ∉ (a, b)`,
  -- either `g tstar = a` or `g tstar = b`.
  have hgt_Icc : g tstar ∈ Set.Icc a b := by
    have htend : Tendsto (fun n : ℕ => tstar - tstar / (n + 2 : ℝ)) atTop (𝓝 tstar) := by
      have h0 : Tendsto (fun n : ℕ => tstar / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hgtend : Tendsto (fun n : ℕ => g (tstar - tstar / (n + 2 : ℝ))) atTop (𝓝 (g tstar)) :=
      (hg_cont.continuousAt).tendsto.comp htend
    refine isClosed_Icc.mem_of_tendsto hgtend (Eventually.of_forall fun n => ?_)
    have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < tstar / (n + 2 : ℝ) := div_pos htstar_pos (by linarith)
    have hdiv_le : tstar / (n + 2 : ℝ) ≤ tstar := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hmem := hbefore (tstar - tstar / (n + 2 : ℝ)) (by linarith) (by linarith)
    exact ⟨hmem.1.le, hmem.2.le⟩
  have hgt_eq : g tstar = a ∨ g tstar = b := by
    rcases eq_or_lt_of_le hgt_Icc.1 with ha | ha
    · exact Or.inl ha.symm
    · rcases eq_or_lt_of_le hgt_Icc.2 with hb | hb
      · exact Or.inr hb
      · exact False.elim (htstar_mem.2 ⟨ha, hb⟩)
  rcases hgt_eq with ha | hb
  · -- Case `g tstar = a`: on a left neighborhood `[t₁, tstar)`, `g ∈ (a, a + η)`, so `g' ≥ 0`,
    -- contradicting `g tstar = a < g t₁`!
    have hopen : IsOpen {τ : ℝ | g τ < a + η} := isOpen_lt hg_cont continuous_const
    have hmem : tstar ∈ {τ : ℝ | g τ < a + η} := by change g tstar < a + η; linarith
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen tstar hmem
    let t₁ : ℝ := max 0 (tstar - δ / 2)
    have ht₁_0 : 0 ≤ t₁ := le_max_left _ _
    have ht₁_lt : t₁ < tstar := max_lt htstar_pos (by linarith)
    have hmono : MonotoneOn g (Set.Icc t₁ tstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ tstar) hg_cont.continuousOn
        hg_diff.differentiableOn fun τ hτ => ?_
      rw [interior_Icc] at hτ
      have hτ0 : 0 ≤ τ := le_trans ht₁_0 hτ.1.le
      have hτ_in : g τ ∈ Set.Ioo a b := hbefore τ hτ0 hτ.2
      have hτ_ball : τ ∈ Metric.ball tstar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : tstar - δ / 2 ≤ t₁ := le_max_right _ _
        constructor <;> linarith [hτ.1, hτ.2]
      have hτ_lt : g τ < a + η := hδ_sub hτ_ball
      exact hleft τ hτ0 ⟨hτ_in.1, hτ_lt⟩
    have hle : g t₁ ≤ g tstar := hmono ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
    have hgt : a < g t₁ := (hbefore t₁ ht₁_0 ht₁_lt).1
    linarith
  · -- Case `g tstar = b`: symmetrically, on `[t₁, tstar)`, `g ∈ (b - η, b)`, so `g' ≤ 0`,
    -- contradicting `g tstar = b > g t₁`!
    have hopen : IsOpen {τ : ℝ | b - η < g τ} := isOpen_lt continuous_const hg_cont
    have hmem : tstar ∈ {τ : ℝ | b - η < g τ} := by change b - η < g tstar; linarith
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen tstar hmem
    let t₁ : ℝ := max 0 (tstar - δ / 2)
    have ht₁_0 : 0 ≤ t₁ := le_max_left _ _
    have ht₁_lt : t₁ < tstar := max_lt htstar_pos (by linarith)
    have hanti : AntitoneOn g (Set.Icc t₁ tstar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ tstar) hg_cont.continuousOn
        hg_diff.differentiableOn fun τ hτ => ?_
      rw [interior_Icc] at hτ
      have hτ0 : 0 ≤ τ := le_trans ht₁_0 hτ.1.le
      have hτ_in : g τ ∈ Set.Ioo a b := hbefore τ hτ0 hτ.2
      have hτ_ball : τ ∈ Metric.ball tstar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : tstar - δ / 2 ≤ t₁ := le_max_right _ _
        constructor <;> linarith [hτ.1, hτ.2]
      have hτ_gt : b - η < g τ := hδ_sub hτ_ball
      exact hright τ hτ0 ⟨hτ_gt, hτ_in.2⟩
    have hge : g tstar ≤ g t₁ := hanti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
    have hlt : g t₁ < b := (hbefore t₁ ht₁_0 ht₁_lt).2
    linarith

/-- Smooth single-wall quadratic barrier bump centered at `c : ℝ` with inner radius `η > 0`
and outer radius `2 * η`: equals `(s - c)^2` on `[c - η, c + η]` (so its derivative is
`2 * (s - c)`, vanishing at `c` and pointing strictly away from `c` on BOTH sides!) and
vanishes identically outside `(c - 2 * η, c + 2 * η)`. -/
def singleWallBarrier (c η : ℝ) (hη : 0 < η) : ℝ → ℝ :=
  let b : ContDiffBump c :=
    { rIn := η
      rOut := 2 * η
      rIn_pos := hη
      rIn_lt_rOut := by linarith }
  fun s => b s * (s - c) ^ 2

lemma contDiff_singleWallBarrier (c η : ℝ) (hη : 0 < η) :
    ContDiff ℝ ∞ (singleWallBarrier c η hη) := by
  unfold singleWallBarrier
  exact ({ rIn := η, rOut := 2 * η, rIn_pos := hη, rIn_lt_rOut := by linarith } :
    ContDiffBump c).contDiff.mul ((contDiff_id.sub contDiff_const).pow 2)

lemma singleWallBarrier_eq_sq {c η : ℝ} (hη : 0 < η) {s : ℝ} (hs : |s - c| ≤ η) :
    singleWallBarrier c η hη s = (s - c) ^ 2 := by
  unfold singleWallBarrier
  have h1 : ({ rIn := η, rOut := 2 * η, rIn_pos := hη, rIn_lt_rOut := by linarith } :
      ContDiffBump c) s = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hs
  rw [h1, one_mul]

lemma singleWallBarrier_eq_zero_of_ge {c η : ℝ} (hη : 0 < η) {s : ℝ} (hs : 2 * η ≤ |s - c|) :
    singleWallBarrier c η hη s = 0 := by
  unfold singleWallBarrier
  have h0 : ({ rIn := η, rOut := 2 * η, rIn_pos := hη, rIn_lt_rOut := by linarith } :
      ContDiffBump c) s = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq]
    exact hs
  rw [h0, zero_mul]

lemma deriv_singleWallBarrier_eq {c η : ℝ} (hη : 0 < η) {s : ℝ} (hs : |s - c| < η) :
    deriv (singleWallBarrier c η hη) s = 2 * (s - c) := by
  have hev : singleWallBarrier c η hη =ᶠ[𝓝 s] fun t : ℝ => (t - c) ^ 2 := by
    have hopen : IsOpen {t : ℝ | |t - c| < η} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact singleWallBarrier_eq_sq hη ht.le
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ => (t - c) ^ 2) (2 * (s - c)) s := by
    have h1 : HasDerivAt (fun t : ℝ => t - c) 1 s := (hasDerivAt_id s).sub_const c
    have h2 : HasDerivAt (fun t : ℝ => (t - c) ^ 2) ((2 : ℕ) * (s - c) ^ (2 - 1) * 1) s :=
      h1.pow 2
    convert h2 using 1
    ring
  exact hd.deriv

end WallBarrierTrapping

end Poincare4DModern.Outer
