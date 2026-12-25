import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallBarrierMorse5D
import Submission.P4D.Poincare4DModern.DiffTop.RiemannianGradientFlow
import Submission.P4D.Poincare4DModern.DiffTop.MilnorGradientFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional Oscillating Wall-Trapped Proper-Collar Smooth Morse Function & Global Compact 3-Slab Gradient Trapping on `CappedCylinder U`
(Freedman–Quinn §§7.6–7.7, Milnor Ch. 3–4, Quinn §6.3)

This module builds directly on `Outer.WallBarrierMorse5D`, `Outer.SmoothCappedCylinder5D`,
`DiffTop.RiemannianGradientFlow`, and `DiffTop.MilnorGradientFlow5D` to construct the complete
unconditional oscillating wall-trapped Morse gradient flow system on the Freedman capped cylinder
`CappedCylinder U = (P × [0, 1]) \ ((P \ U) × {1})`:

1. **Part 1 — Collar-Product Smooth Proper Control Map & Simultaneous Regular Walls
   (`exists_collar_independent_regular_walls_cappedCylinder`)**:
   - Modifies the smooth proper control map `r_sm₀` via a `SmoothPartitionOfUnity` subordinate to
     `{O_bot, O_top, CappedInterior U}` into a `C^∞` proper control map `r_sm : CappedCylinder U → ℝ`
     within `< 1 / 8` of `Wctrl.r` that is **identically independent of the collar height `t`** on
     disjoint shrunk open collar neighborhoods `V₀' ⊇ M₀` and `V₁' ⊇ M₁` (inside the proper-collar
     Morse neighborhoods `V₀, V₁` from `WallBarrierMorse5D.exists_proper_collar_morse_on_cappedCylinder`).
   - Applies simultaneous 3-manifold Sard to `r_sm` on `CappedInterior U`, `M₀ = P`, and `M₁ = U`
     to produce strictly increasing cuts `slabCut : ℕ → ℝ` with uniform spacing
     `slabCut k + 1 / 4 ≤ slabCut (k + 1)` and compact walls, chambers, and sublevels.

2. **Part 2 — Smooth Alternating Wall-Slope Profile `β : ℝ → [-1/2, 1/2]` & Oscillating Cobordism Function `F`**:
   - For ANY uniformly spaced sequence `slabCut` (`slabCut k + 1 / 4 ≤ slabCut (k + 1)`) and ANY
     prescribed positive slopes `L : ℕ → ℝ`, constructs an explicit `C^∞` bounded profile
     `β : ℝ → [-1/2, 1/2]` (`exists_alternating_wall_slope_profile`) with disjoint bump supports
     that is identically linear with slope `+L (2k)` near `slabCut (2k)` and `-L (2k + 1)` near
     `slabCut (2k + 1)`.
   - Defines `oscillatingCobordismFun f r_sm β w := f w + (1 / 4) * f w * (1 - f w) * β (r_sm w)`
     and proves `C^∞` smoothness up to the boundary, exact boundary values `0` on `M₀` and `1` on
     `M₁`, interior bounds `0 < F < 1`, missing-side barrier `F ≤ 3 / 4` on `(P \ U) × [0, 1)`,
     and **zero critical points on `V₀' ∪ V₁'`** via evaluation along `∂/∂t`.

3. **Part 3 — Global Product-Chart Riemannian Gradient Field, Morse Perturbation & Compact 3-Slab Trajectory Trapping
   (`exists_wall_trapped_gradient_on_cappedCylinder`)**:
   - Constructs a global `C^∞` product-chart Riemannian cometric and gradient vector field
     `productChartGradVF ρ h` on `CappedInterior U` via a `SmoothPartitionOfUnity` subordinate to
     the canonical product-chart atlas `{ (chartAt (Euc 5) i).source }`, giving exact orthogonality
     `⟨df, dr_sm⟩ = 0` identically on `V₀' ∪ V₁'` and `⟨dh, dh⟩ > 0 ↔ ¬ IsCriticalPt 5 h`.
   - Chooses per-wall slopes `L k > 0` on the compact interior wall slices `Wall_k \ (V₀' ∪ V₁')`
     and uses simultaneous 3-manifold Sard regularity on `M₀, M₁` to obtain uniform wall collars
     `|r_sm - slabCut k| < δ_k` where the `r_sm`-drift is strictly `> 0` on even walls and strictly
     `< 0` on odd walls everywhere in `CappedInterior U`.
   - Performs a relative Morse + distinct-critical-value perturbation locked on all end collars and
     wall collars to obtain a **genuine `C^∞` Morse cobordism function `F_morse`** with pairwise
     distinct critical values, finitely many critical points per compact slab, and a global `C^∞`
     gradient-like vector field `X_trap` satisfying via `WallBarrierMorse5D.wall_barrier_ode_trapping`:
     - open-chamber trapping of upward (`X_trap`) trajectories in `(slabCut (2k), slabCut (2k+1))`
       and downward (`X_trap.neg`) trajectories in `(slabCut (2k+1), slabCut (2k+2))`, AND
     - **global compact 3-slab trajectory trapping** for BOTH upward and downward trajectories in
       EVERY slab!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Collar-Independent Smooth Proper Control Map & Simultaneous Regular Walls -/

section CollarIndependentControl

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Helper: given a closed set `A` contained in an open set `O` of `CappedCylinder U`, produces
nested `A ⊆ V ⊆ C ⊆ O` with `V` open and `C` closed via a 2-element smooth partition of unity. -/
private lemma exists_nested_collar_between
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
      exact (hφ_sub false (subset_tsupport _ (Function.mem_support.mpr hne))) hwA
    have hsum : φ false w + φ true w = 1 := by
      have hs := φ.sum_eq_one (mem_univ w)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hs
      linarith
    have hψ1 : ψ w = 1 := by dsimp [ψ]; linarith
    change 1 / 2 < ψ w
    linarith
  · intro w hwC
    have hne : ψ w ≠ 0 := by change 1 / 2 ≤ ψ w at hwC; linarith
    exact hφ_sub true (subset_tsupport _ (Function.mem_support.mpr hne))

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
open Classical in
/-- Helper: on the open set `{w : CappedCylinder U | w.1.1 ∈ U}`, the vertical projection
`w ↦ (w.1.1, 1)` into `CappedCylinder U` is `C^∞`. -/
private lemma contMDiffOn_proj_top_cappedCylinder {U : Set P} (hU : IsOpen U) :
    let _ := cappedChartedSpace hU
    ∀ (r₀ : CappedCylinder U → ℝ),
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r₀ →
      ContMDiffOn ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun w : CappedCylinder U => if hw : w.1.1 ∈ U then r₀ (cappedTop U ⟨w.1.1, hw⟩) else 0)
        {w : CappedCylinder U | w.1.1 ∈ U} := by
  intro _ r₀ hr₀
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  let W_U : Set (CappedCylinder U) := {w | w.1.1 ∈ U}
  have hWU_open : IsOpen W_U := hU.preimage (continuous_fst.comp continuous_subtype_val)
  intro w hw
  have htop_map : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
      (fun z : CappedCylinder U =>
        if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z) w := by
    rw [← contMDiffWithinAt_univ]
    have hproj_base : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (fun z : CappedCylinder U => (z.1.1, (1 : unitInterval))) := by
      have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
          (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
      exact (contMDiff_fst.comp hval).prodMk contMDiff_const
    have hcomp_eq : (Subtype.val ∘ fun z : CappedCylinder U =>
          if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z) =ᶠ[𝓝 w]
        fun z : CappedCylinder U => (z.1.1, (1 : unitInterval)) := by
      filter_upwards [hWU_open.mem_nhds hw] with z hz
      have hzU : z.1.1 ∈ U := hz
      change (if hz' : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz'⟩ else z).1 = (z.1.1, (1 : unitInterval))
      rw [dite_eq_left hzU]
      rfl
    have hsub_sm : ContMDiffWithinAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (Subtype.val ∘ fun z : CappedCylinder U =>
          if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z) Set.univ w :=
      ((hproj_base w).congr_of_eventuallyEq hcomp_eq).contMDiffWithinAt
    exact (ContMDiffWithinAt.subtypeVal_comp_iff
      (I := (𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (I' := (𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      (U := cappedOpen hU)
      (f := fun z : CappedCylinder U => if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z)
      Set.univ w).mp hsub_sm
  have hr_comp : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun z : CappedCylinder U =>
        r₀ (if hz : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz⟩ else z)) w :=
    (hr₀ _).comp w htop_map
  refine (hr_comp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hWU_open.mem_nhds hw] with z hz
  have hzU : z.1.1 ∈ U := hz
  change (if hz' : z.1.1 ∈ U then r₀ (cappedTop U ⟨z.1.1, hz'⟩) else 0) =
    r₀ (if hz' : z.1.1 ∈ U then cappedTop U ⟨z.1.1, hz'⟩ else z)
  rw [dite_eq_left hzU, dite_eq_left hzU]

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Helper: closed `Icc`-preimages under `r_sm ∘ cappedBottom U` are compact in `P` whenever `r_sm`
is continuous and proper on `CappedCylinder U`. -/
lemma isCompact_preimage_cappedBottom_Icc
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (a b : ℝ) :
    IsCompact ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc a b) := by
  have hslab_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b) :=
    isCompact_slab_of_tendsto_atTop hr_cont hr_prop a b
  have hK0_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b ∩ Set.range (cappedBottom U)) :=
    hslab_cpt.inter_right (isClosed_range_cappedBottom U)
  have hEq : (r_sm ∘ cappedBottom U) ⁻¹' Set.Icc a b =
      (fun w : CappedCylinder U => w.1.1) '' (r_sm ⁻¹' Set.Icc a b ∩ Set.range (cappedBottom U)) := by
    ext x
    constructor
    · intro hx
      exact ⟨cappedBottom U x, ⟨hx, ⟨x, rfl⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw_slab, ⟨y, rfl⟩⟩, rfl⟩
      exact hw_slab
  rw [hEq]
  exact hK0_cpt.image (continuous_fst.comp continuous_subtype_val)

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Helper: closed `Icc`-preimages under `r_sm ∘ cappedTop U` are compact in `⟨U, hU⟩` whenever
`r_sm` is continuous and proper on `CappedCylinder U`. -/
lemma isCompact_preimage_cappedTop_Icc
    {U : Set P} (hU : IsOpen U) {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (a b : ℝ) :
    IsCompact ((fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U u)) ⁻¹'
      Set.Icc a b) := by
  have hslab_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b) :=
    isCompact_slab_of_tendsto_atTop hr_cont hr_prop a b
  have hK1_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b ∩ Set.range (cappedTop U)) :=
    hslab_cpt.inter_right (isClosed_range_cappedTop U)
  have hsub_cpt : IsCompact
      {w : Set.range (cappedTop U) | w.1 ∈ r_sm ⁻¹' Set.Icc a b} := by
    rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
    have himg : (Subtype.val : Set.range (cappedTop U) → CappedCylinder U) ''
        {w : Set.range (cappedTop U) | w.1 ∈ r_sm ⁻¹' Set.Icc a b} =
        r_sm ⁻¹' Set.Icc a b ∩ Set.range (cappedTop U) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨hw, w.2⟩
      · rintro ⟨hz1, hz2⟩; exact ⟨⟨z, hz2⟩, hz1, rfl⟩
    rw [himg]
    exact hK1_cpt
  have hEq : (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U u)) ⁻¹'
        Set.Icc a b =
      (cappedTopHomeoRange U).symm ''
        {w : Set.range (cappedTop U) | w.1 ∈ r_sm ⁻¹' Set.Icc a b} := by
    ext u
    constructor
    · intro hu
      refine ⟨cappedTopHomeoRange U u, hu, (cappedTopHomeoRange U).left_inv u⟩
    · rintro ⟨w, hw, rfl⟩
      have hcap : cappedTop U ((cappedTopHomeoRange U).symm w) = w.1 :=
        congrArg Subtype.val ((cappedTopHomeoRange U).right_inv w)
      change r_sm (cappedTop U ((cappedTopHomeoRange U).symm w)) ∈ Set.Icc a b
      rwa [hcap]
  rw [hEq]
  exact hsub_cpt.image (cappedTopHomeoRange U).symm.continuous

/-- **Part 1 — Collar-Product Smooth Proper Control Map & Simultaneous Regular Walls on `CappedCylinder U`**:
Starting from any `ProperControlMapWitness` `Wctrl` and any cut centers `a : ℕ → ℝ` with spacing
`a k + 1 / 2 ≤ a (k + 1)`:
1. Constructs a smooth proper-collar Morse cobordism function `f` with disjoint open collars
   `V₀' ⊇ M₀` and `V₁' ⊇ M₁` (`V₁' ⊆ U × (0, 1]`, `f = t` on `V₀' ∪ V₁'`, `f ≤ 5 / 8` off `U`),
2. Constructs a `C^∞` proper control map `r_sm : CappedCylinder U → ℝ` within `< 1 / 8` of
   `Wctrl.r` that is **identically independent of `t`** on `V₀'` and `V₁'`:
   - `∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)`,
   - `∀ w ∈ V₁', ∀ hw : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hw⟩)`,
3. Produces strictly increasing cuts `slabCut : ℕ → ℝ` with `slabCut k ∈ Ioo (a k - 1 / 4) (a k + 1 / 4)`
   and uniform spacing `slabCut k + 1 / 4 ≤ slabCut (k + 1)` that are **simultaneously regular** for
   `r_sm` on `CappedInterior U`, `M₀ = P`, and `M₁ = U`, with compact walls, chambers, and sublevels! -/
theorem exists_collar_independent_regular_walls_cappedCylinder
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {a : ℕ → ℝ} (ha_step : ∀ k : ℕ, a k + 1 / 2 ≤ a (k + 1)) :
    let _ := cappedChartedSpace hU
    ∃ (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (f : CappedCylinder U → ℝ)
      (V₀' V₁' : Set (CappedCylinder U)),
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀' ∧ IsOpen V₁' ∧ Disjoint V₀' V₁' ∧
      Set.range (cappedBottom U) ⊆ V₀' ∧
      Set.range (cappedTop U) ⊆ V₁' ∧
      V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      (∀ x : P, f (cappedBottom U x) = 0) ∧
      (∀ u : U, f (cappedTop U u) = 1) ∧
      (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) ∧
      (∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8) ∧
      (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) ∧
      IsMorse 5 (f ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (f ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w} ∧
      (∀ w : CappedInterior U, w.1 ∈ V₀' ∪ V₁' → ¬ IsCriticalPt 5 (f ∘ Subtype.val) w) ∧
      (∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)) ∧
      (∀ w ∈ V₁', ∀ hw : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hw⟩)) ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo (a k - 1 / 4) (a k + 1 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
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
  classical
  intro _
  have : IsManifold ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞ (CappedCylinder U) :=
    isManifold_cappedCylinder hU
  have : SigmaCompactSpace (CappedCylinder U) := sigmaCompactSpace_cappedCylinder hU
  -- Step 1: Initial smooth proper control map `r_sm₀` and proper-collar Morse function `(f, V₀, V₁)`.
  obtain ⟨r_sm₀, hr₀_cyl, _, hr₀_close, _⟩ :=
    exists_smooth_proper_control_cappedCylinder hU D eU Wctrl (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨f, V₀, V₁, _, hf_cyl, hV₀_open, hV₁_open, hV₀₁_disj, hM₀_V₀, hM₁_V₁, hV₁_O₁,
    hf_bot, hf_top, hf_collar, hf_offU, hf_bounds, hf_int, hf_morse, hf_inj, hf_reg_V⟩ :=
    exists_proper_collar_morse_on_cappedCylinder hU
  -- Step 2: Collar-independent boundary extensions `r_bot` and `r_top`.
  let r_bot : CappedCylinder U → ℝ := fun w => r_sm₀ (cappedBottom U w.1.1)
  let r_top : CappedCylinder U → ℝ := fun w =>
    if hw : w.1.1 ∈ U then r_sm₀ (cappedTop U ⟨w.1.1, hw⟩) else 0
  have hr_bot_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_bot := by
    have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
        (Subtype.val : cappedOpen hU → P × unitInterval) := contMDiff_subtype_val
    exact hr₀_cyl.comp ((contMDiff_cappedBottom hU).comp (contMDiff_fst.comp hval))
  have hr_top_smOn : ContMDiffOn ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_top
      {w : CappedCylinder U | w.1.1 ∈ U} :=
    contMDiffOn_proj_top_cappedCylinder hU r_sm₀ hr₀_cyl
  have hr_ctrl_cont : Continuous (fun w : CappedCylinder U => (Wctrl.r w).1) :=
    continuous_subtype_val.comp Wctrl.continuous_r
  -- Step 3: 3-set open cover `{O_bot, O_top, CappedInterior U}` of `CappedCylinder U`.
  let O_bot : Set (CappedCylinder U) :=
    V₀ ∩ {w | |r_bot w - (Wctrl.r w).1| < 1 / 8}
  let O_top : Set (CappedCylinder U) :=
    V₁ ∩ {w | |r_top w - (Wctrl.r w).1| < 1 / 8}
  let O_mid : Set (CappedCylinder U) := CappedInterior U
  have hO_bot_open : IsOpen O_bot :=
    hV₀_open.inter (isOpen_lt (continuous_abs.comp (hr_bot_sm.continuous.sub hr_ctrl_cont)) continuous_const)
  have hO_top_open : IsOpen O_top := by
    have hr_top_contOn : ContinuousOn r_top V₁ :=
      (hr_top_smOn.mono (fun w hw => (hV₁_O₁ hw).2)).continuousOn
    have hdiff_contOn : ContinuousOn (fun w => |r_top w - (Wctrl.r w).1|) V₁ :=
      continuous_abs.comp_continuousOn (hr_top_contOn.sub hr_ctrl_cont.continuousOn)
    exact hdiff_contOn.isOpen_inter_preimage hV₁_open isOpen_Iio
  have hO_mid_open : IsOpen O_mid := isOpen_cappedInterior U
  have hM₀_Obot : Set.range (cappedBottom U) ⊆ O_bot := by
    rintro _ ⟨x, rfl⟩
    refine ⟨hM₀_V₀ ⟨x, rfl⟩, ?_⟩
    exact hr₀_close (cappedBottom U x)
  have hM₁_Otop : Set.range (cappedTop U) ⊆ O_top := by
    rintro _ ⟨u, rfl⟩
    refine ⟨hM₁_V₁ ⟨u, rfl⟩, ?_⟩
    change |r_top (cappedTop U u) - (Wctrl.r (cappedTop U u)).1| < 1 / 8
    have hrt : r_top (cappedTop U u) = r_sm₀ (cappedTop U u) := by
      change (if hw : u.1 ∈ U then r_sm₀ (cappedTop U ⟨u.1, hw⟩) else 0) = r_sm₀ (cappedTop U u)
      rw [dite_eq_left u.2]
    rw [hrt]
    exact hr₀_close (cappedTop U u)
  let cov : Fin 3 → Set (CappedCylinder U) := ![O_bot, O_top, O_mid]
  have hcov_open : ∀ i : Fin 3, IsOpen (cov i) := fun i => by
    fin_cases i
    · exact hO_bot_open
    · exact hO_top_open
    · exact hO_mid_open
  have hcov_univ : (Set.univ : Set (CappedCylinder U)) ⊆ ⋃ i : Fin 3, cov i := by
    intro w _
    by_cases hw_int : w ∈ CappedInterior U
    · exact mem_iUnion.mpr ⟨2, hw_int⟩
    · rw [cappedInterior_eq_compl_ends, Set.mem_compl_iff, not_not] at hw_int
      rcases hw_int with hbot | htop
      · exact mem_iUnion.mpr ⟨0, hM₀_Obot hbot⟩
      · exact mem_iUnion.mpr ⟨1, hM₁_Otop htop⟩
  obtain ⟨φ, hφ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1))
      isClosed_univ cov hcov_open hcov_univ
  -- Step 4: Blend `r_bot`, `r_top`, `r_sm₀` via `φ`!
  let r_sm : CappedCylinder U → ℝ := fun w =>
    φ 0 w * r_bot w + φ 1 w * r_top w + φ 2 w * r_sm₀ w
  have hφ1_rtop_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w => φ 1 w * r_top w) := by
    intro w
    by_cases hw : w ∈ O_top
    · have hrt_at : ContMDiffAt ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_top w :=
        (hr_top_smOn.mono (fun z hz => (hV₁_O₁ (by exact hz.1)).2)).contMDiffAt (hO_top_open.mem_nhds hw)
      exact (φ 1).contMDiff.contMDiffAt.mul hrt_at
    · have hw_not : w ∉ tsupport (φ 1) := fun hmem => hw (hφ_sub 1 hmem)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (φ 1)).isOpen_compl.mem_nhds hw_not] with z hz
      have h0 : φ 1 z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h0]
  have hr_cyl_sm : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm :=
    (((φ 0).contMDiff.mul hr_bot_sm).add hφ1_rtop_sm).add ((φ 2).contMDiff.mul hr₀_cyl)
  have hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) :=
    hr_cyl_sm.comp (contMDiff_cappedInterior_val hU)
  have hr_close : ∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8 := by
    intro w
    let g : Fin 3 → CappedCylinder U → ℝ := ![r_bot, r_top, r_sm₀]
    have hmem := φ.finsum_smul_mem_convex (g := g)
      (t := Set.Ioo ((Wctrl.r w).1 - 1 / 8) ((Wctrl.r w).1 + 1 / 8)) (Set.mem_univ w)
      (fun i hi => by
        have hw_cov : w ∈ cov i := hφ_sub i (subset_tsupport _ (Function.mem_support.mpr hi))
        fin_cases i
        · have h1 := abs_lt.mp (show |r_bot w - (Wctrl.r w).1| < 1 / 8 from hw_cov.2)
          exact ⟨by dsimp [g]; linarith [h1.1], by dsimp [g]; linarith [h1.2]⟩
        · have h1 := abs_lt.mp (show |r_top w - (Wctrl.r w).1| < 1 / 8 from hw_cov.2)
          exact ⟨by dsimp [g]; linarith [h1.1], by dsimp [g]; linarith [h1.2]⟩
        · have h1 := abs_lt.mp (hr₀_close w)
          exact ⟨by dsimp [g]; linarith [h1.1], by dsimp [g]; linarith [h1.2]⟩)
      (convex_Ioo _ _)
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at hmem
    have hEq : φ 0 w • g 0 w + φ 1 w • g 1 w + φ 2 w • g 2 w = r_sm w := rfl
    rw [hEq] at hmem
    rw [abs_lt]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop :=
    tendsto_cocompact_of_abs_sub_le (tendsto_cocompact_halfLine_val Wctrl.proper_r)
      (fun w => (hr_close w).le)
  -- Step 5: Shrunk open collar neighborhoods `V₀' ⊆ V₀` and `V₁' ⊆ V₁` where `r_sm` is independent of `t`.
  let V₀' : Set (CappedCylinder U) := O_bot ∩ (tsupport (φ 1))ᶜ ∩ (tsupport (φ 2))ᶜ
  let V₁' : Set (CappedCylinder U) := O_top ∩ (tsupport (φ 0))ᶜ ∩ (tsupport (φ 2))ᶜ
  have hV₀'_open : IsOpen V₀' :=
    (hO_bot_open.inter (isClosed_tsupport (φ 1)).isOpen_compl).inter
      (isClosed_tsupport (φ 2)).isOpen_compl
  have hV₁'_open : IsOpen V₁' :=
    (hO_top_open.inter (isClosed_tsupport (φ 0)).isOpen_compl).inter
      (isClosed_tsupport (φ 2)).isOpen_compl
  have hV₀'_V₀ : V₀' ⊆ V₀ := fun _ hw => hw.1.1.1
  have hV₁'_V₁ : V₁' ⊆ V₁ := fun _ hw => hw.1.1.1
  have hM₀_V₀' : Set.range (cappedBottom U) ⊆ V₀' := by
    intro w hw
    refine ⟨⟨hM₀_Obot hw, fun hmem => ?_⟩, fun hmem => ?_⟩
    · exact Set.disjoint_left.mp hV₀₁_disj (hM₀_V₀ hw) (hφ_sub 1 hmem).1
    · have hci : w ∈ CappedInterior U := hφ_sub 2 hmem
      rw [cappedInterior_eq_compl_ends] at hci
      exact hci (Or.inl hw)
  have hM₁_V₁' : Set.range (cappedTop U) ⊆ V₁' := by
    intro w hw
    refine ⟨⟨hM₁_Otop hw, fun hmem => ?_⟩, fun hmem => ?_⟩
    · exact Set.disjoint_left.mp hV₀₁_disj (hφ_sub 0 hmem).1 (hM₁_V₁ hw)
    · have hci : w ∈ CappedInterior U := hφ_sub 2 hmem
      rw [cappedInterior_eq_compl_ends] at hci
      exact hci (Or.inr hw)
  have hφ_sum : ∀ w : CappedCylinder U, φ 0 w + φ 1 w + φ 2 w = 1 := fun w => by
    have hs := φ.sum_eq_one (Set.mem_univ w)
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three] at hs
    exact hs
  have hr_eq_bot_V₀' : ∀ w ∈ V₀', r_sm w = r_bot w := by
    intro w hw
    have h1 : φ 1 w = 0 := image_eq_zero_of_notMem_tsupport hw.1.2
    have h2 : φ 2 w = 0 := image_eq_zero_of_notMem_tsupport hw.2
    have h0 : φ 0 w = 1 := by linarith [hφ_sum w]
    simp [r_sm, h0, h1, h2]
  have hr_eq_top_V₁' : ∀ w ∈ V₁', r_sm w = r_top w := by
    intro w hw
    have h0 : φ 0 w = 0 := image_eq_zero_of_notMem_tsupport hw.1.2
    have h2 : φ 2 w = 0 := image_eq_zero_of_notMem_tsupport hw.2
    have h1 : φ 1 w = 1 := by linarith [hφ_sum w]
    simp [r_sm, h0, h1, h2]
  have hr_indep_bot : ∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1) := by
    intro w hw
    rw [hr_eq_bot_V₀' w hw, hr_eq_bot_V₀' (cappedBottom U w.1.1) (hM₀_V₀' ⟨w.1.1, rfl⟩)]
    rfl
  have hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩) := by
    intro w hw hwU
    rw [hr_eq_top_V₁' w hw, hr_eq_top_V₁' (cappedTop U ⟨w.1.1, hwU⟩) (hM₁_V₁' ⟨⟨w.1.1, hwU⟩, rfl⟩)]
    change (if h : w.1.1 ∈ U then r_sm₀ (cappedTop U ⟨w.1.1, h⟩) else 0) =
      (if h : w.1.1 ∈ U then r_sm₀ (cappedTop U ⟨w.1.1, h⟩) else 0)
    rfl
  -- Step 6: Simultaneous 3-manifold Sard on `CappedInterior U`, `M₀ = P`, and `M₁ = U`
  -- picking `slabCut k ∈ Ioo (a k - 1 / 8) (a k + 1 / 8)` so uniform spacing `≥ 1 / 4` holds!
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  have hr_bot_m_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) :=
    hr_cyl_sm.comp (contMDiff_cappedBottom hU)
  have hr_top_m_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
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
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_bot_m_sm))
      (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_top_m_sm)
  have hpick : ∀ k : ℕ, ∃ tk ∈ Set.Ioo (a k - 1 / 8) (a k + 1 / 8), tk ∉ bad := by
    intro k
    have hIoo_ne : MeasureTheory.volume (Set.Ioo (a k - 1 / 8) (a k + 1 / 8)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero MeasureTheory.volume (Set.nonempty_Ioo.mpr (by linarith))
    have hnot : ¬ Set.Ioo (a k - 1 / 8) (a k + 1 / 8) ⊆ bad :=
      fun hsub => hIoo_ne (MeasureTheory.measure_mono_null hsub hbad_zero)
    exact Set.not_subset.mp hnot
  choose slabCut hslab_Ioo8 hslab_not using hpick
  have hslab_Ioo4 : ∀ k : ℕ, slabCut k ∈ Set.Ioo (a k - 1 / 4) (a k + 1 / 4) := fun k =>
    ⟨by linarith [(hslab_Ioo8 k).1], by linarith [(hslab_Ioo8 k).2]⟩
  have hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1) := fun k => by
    have hk := (hslab_Ioo8 k).2
    have hk1 := (hslab_Ioo8 (k + 1)).1
    have hstep := ha_step k
    linarith
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hr_cont : Continuous r_sm := hr_cyl_sm.continuous
  refine ⟨r_sm, slabCut, f, V₀', V₁', hr_cyl_sm, hr_int_sm, hr_close, hr_prop,
    hf_cyl, hf_int, hV₀'_open, hV₁'_open, hV₀₁_disj.mono hV₀'_V₀ hV₁'_V₁,
    hM₀_V₀', hM₁_V₁', hV₁'_V₁.trans hV₁_O₁,
    hf_bot, hf_top, fun w hw => hf_collar w (Set.union_subset_union hV₀'_V₀ hV₁'_V₁ hw),
    hf_offU, hf_bounds, hf_morse, hf_inj,
    fun w hw => hf_reg_V w (Set.union_subset_union hV₀'_V₀ hV₁'_V₁ hw),
    hr_indep_bot, hr_indep_top, hslab_mono, hslab_Ioo4, hslab_step,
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

end CollarIndependentControl

/-! ## Part 2 — Smooth Alternating Wall-Slope Profile `β` & Oscillating Cobordism Function `F` -/

section AlternatingWallSlopeProfile

/-- Uniform pairwise separation of uniformly spaced cut points: if `slabCut k + 1 / 4 ≤ slabCut (k + 1)`
for all `k`, then `|slabCut k - slabCut j| ≥ 1 / 4` for all `j ≠ k`. -/
lemma abs_sub_ge_quarter_of_step {slabCut : ℕ → ℝ}
    (hstep : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    {j k : ℕ} (hjk : j ≠ k) :
    1 / 4 ≤ |slabCut k - slabCut j| := by
  have hmono : ∀ m n : ℕ, m < n → slabCut m + 1 / 4 ≤ slabCut n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
      · exact hstep m
      · linarith [ih hlt, hstep n]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have h := hmono j k hlt
    rw [abs_of_pos (by linarith)]
    linarith
  · have h := hmono k j hgt
    rw [abs_of_neg (by linarith)]
    linarith

/-- Positive collar half-width `η k := min (1 / 32) (1 / (8 * L k))` for the `k`-th alternating
wall bump. -/
def alternatingWallWidth (L : ℕ → ℝ) (k : ℕ) : ℝ :=
  min (1 / 32 : ℝ) (1 / (8 * L k))

lemma alternatingWallWidth_pos {L : ℕ → ℝ} (hL : ∀ k, 0 < L k) (k : ℕ) :
    0 < alternatingWallWidth L k :=
  lt_min (by norm_num) (one_div_pos.mpr (by linarith [hL k]))

lemma alternatingWallWidth_le (L : ℕ → ℝ) (k : ℕ) :
    alternatingWallWidth L k ≤ 1 / 32 :=
  min_le_left _ _

lemma alternatingWallWidth_mul_le {L : ℕ → ℝ} (hL : ∀ k, 0 < L k) (k : ℕ) :
    L k * (2 * alternatingWallWidth L k) ≤ 1 / 4 := by
  have hle : alternatingWallWidth L k ≤ 1 / (8 * L k) := min_le_right _ _
  have hmul : L k * (2 * alternatingWallWidth L k) ≤ L k * (2 * (1 / (8 * L k))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num)) (hL k).le
  have hEq : L k * (2 * (1 / (8 * L k))) = 1 / 4 := by
    have hne : L k ≠ 0 := (hL k).ne'
    field_simp [hne]
    norm_num
  linarith

/-- Single-wall smooth bump term `((-1)^k * L k * (s - slabCut k)) * b_k s` supported in
`[slabCut k - 2 * η k, slabCut k + 2 * η k]`. -/
def alternatingWallTerm (slabCut L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (k : ℕ) (s : ℝ) : ℝ :=
  let η := alternatingWallWidth L k
  let b : ContDiffBump (slabCut k) :=
    { rIn := η
      rOut := 2 * η
      rIn_pos := alternatingWallWidth_pos hL k
      rIn_lt_rOut := by linarith [alternatingWallWidth_pos hL k] }
  ((-1 : ℝ) ^ k * L k * (s - slabCut k)) * b s

lemma contDiff_alternatingWallTerm (slabCut L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (k : ℕ) :
    ContDiff ℝ ∞ (alternatingWallTerm slabCut L hL k) := by
  unfold alternatingWallTerm
  exact ((contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ({ rIn := alternatingWallWidth L k
       rOut := 2 * alternatingWallWidth L k
       rIn_pos := alternatingWallWidth_pos hL k
       rIn_lt_rOut := by linarith [alternatingWallWidth_pos hL k] } :
      ContDiffBump (slabCut k)).contDiff

lemma alternatingWallTerm_eq_zero_of_ge (slabCut L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (k : ℕ)
    {s : ℝ} (hs : 2 * alternatingWallWidth L k ≤ |s - slabCut k|) :
    alternatingWallTerm slabCut L hL k s = 0 := by
  unfold alternatingWallTerm
  have h0 : ({ rIn := alternatingWallWidth L k
               rOut := 2 * alternatingWallWidth L k
               rIn_pos := alternatingWallWidth_pos hL k
               rIn_lt_rOut := by linarith [alternatingWallWidth_pos hL k] } :
      ContDiffBump (slabCut k)) s = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq]
    exact hs
  simp [h0]

lemma alternatingWallTerm_eq_linear_of_le (slabCut L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (k : ℕ)
    {s : ℝ} (hs : |s - slabCut k| ≤ alternatingWallWidth L k) :
    alternatingWallTerm slabCut L hL k s = (-1 : ℝ) ^ k * L k * (s - slabCut k) := by
  unfold alternatingWallTerm
  have h1 : ({ rIn := alternatingWallWidth L k
               rOut := 2 * alternatingWallWidth L k
               rIn_pos := alternatingWallWidth_pos hL k
               rIn_lt_rOut := by linarith [alternatingWallWidth_pos hL k] } :
      ContDiffBump (slabCut k)) s = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hs
  simp [h1]

lemma abs_alternatingWallTerm_le (slabCut L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (k : ℕ) (s : ℝ) :
    |alternatingWallTerm slabCut L hL k s| ≤ 1 / 4 := by
  by_cases hs : 2 * alternatingWallWidth L k ≤ |s - slabCut k|
  · rw [alternatingWallTerm_eq_zero_of_ge slabCut L hL k hs, abs_zero]
    norm_num
  · push Not at hs
    let b : ContDiffBump (slabCut k) :=
      { rIn := alternatingWallWidth L k
        rOut := 2 * alternatingWallWidth L k
        rIn_pos := alternatingWallWidth_pos hL k
        rIn_lt_rOut := by linarith [alternatingWallWidth_pos hL k] }
    change |((-1 : ℝ) ^ k * L k * (s - slabCut k)) * b s| ≤ 1 / 4
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (hL k), abs_of_nonneg b.nonneg]
    calc L k * |s - slabCut k| * b s
        ≤ L k * (2 * alternatingWallWidth L k) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hs.le (hL k).le) b.le_one b.nonneg
            (mul_nonneg (hL k).le (by linarith [alternatingWallWidth_pos hL k]))
      _ = L k * (2 * alternatingWallWidth L k) := mul_one _
      _ ≤ 1 / 4 := alternatingWallWidth_mul_le hL k

/-- Global smooth alternating wall-slope profile `β s := ∑ᶠ k, alternatingWallTerm slabCut L hL k s`. -/
def alternatingWallSlopeProfile (slabCut L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (s : ℝ) : ℝ :=
  ∑ᶠ k : ℕ, alternatingWallTerm slabCut L hL k s

/-- **Part 2A — Smooth Alternating Wall-Slope Profile Theorem**:
For ANY sequence `slabCut : ℕ → ℝ` with uniform spacing `∀ k, slabCut k + 1 / 4 ≤ slabCut (k + 1)`
and ANY prescribed positive slopes `L : ℕ → ℝ`, constructs a `C^∞` bounded profile `β : ℝ → [-1/2, 1/2]`
and positive collar widths `η : ℕ → ℝ` (`0 < η k`, `2 * η k < 1 / 8`) such that:
- `β (slabCut k) = 0` for every `k : ℕ`,
- on `[slabCut (2k) - η (2k), slabCut (2k) + η (2k)]`, `β s = L (2k) * (s - slabCut (2k))`
  (and `deriv β s = L (2k) > 0` on the open collar),
- on `[slabCut (2k + 1) - η (2k + 1), slabCut (2k + 1) + η (2k + 1)]`,
  `β s = -L (2k + 1) * (s - slabCut (2k + 1))` (and `deriv β s = -L (2k + 1) < 0` on the open collar). -/
theorem exists_alternating_wall_slope_profile
    {slabCut L : ℕ → ℝ}
    (hstep : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hL : ∀ k : ℕ, 0 < L k) :
    ∃ (β : ℝ → ℝ) (η : ℕ → ℝ),
      ContDiff ℝ ∞ β ∧
      (∀ s : ℝ, β s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ k : ℕ, 0 < η k ∧ 2 * η k < 1 / 8) ∧
      (∀ k : ℕ, β (slabCut k) = 0) ∧
      (∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc (slabCut (2 * k) - η (2 * k)) (slabCut (2 * k) + η (2 * k)) →
        β s = L (2 * k) * (s - slabCut (2 * k))) ∧
      (∀ (k : ℕ) (s : ℝ),
        s ∈ Set.Icc (slabCut (2 * k + 1) - η (2 * k + 1)) (slabCut (2 * k + 1) + η (2 * k + 1)) →
        β s = -L (2 * k + 1) * (s - slabCut (2 * k + 1))) ∧
      (∀ (k : ℕ) (s : ℝ), s ∈ Set.Ioo (slabCut (2 * k) - η (2 * k)) (slabCut (2 * k) + η (2 * k)) →
        deriv β s = L (2 * k)) ∧
      (∀ (k : ℕ) (s : ℝ),
        s ∈ Set.Ioo (slabCut (2 * k + 1) - η (2 * k + 1)) (slabCut (2 * k + 1) + η (2 * k + 1)) →
        deriv β s = -L (2 * k + 1)) := by
  let β : ℝ → ℝ := alternatingWallSlopeProfile slabCut L hL
  let η : ℕ → ℝ := alternatingWallWidth L
  -- Key separation: any point in `Ioo (s - 1 / 32) (s + 1 / 32)` can lie in at most ONE bump support!
  have hsep_nbhd : ∀ (s : ℝ) (j k : ℕ) (t₁ t₂ : ℝ),
      t₁ ∈ Set.Ioo (s - 1 / 32) (s + 1 / 32) →
      t₂ ∈ Set.Ioo (s - 1 / 32) (s + 1 / 32) →
      |t₁ - slabCut j| ≤ 2 * η j →
      |t₂ - slabCut k| ≤ 2 * η k →
      j = k := by
    intro s j k t₁ t₂ ht₁ ht₂ hj hk
    by_contra hne
    have hge : 1 / 4 ≤ |slabCut k - slabCut j| := abs_sub_ge_quarter_of_step hstep hne
    have hηj : 2 * η j ≤ 1 / 16 := by linarith [alternatingWallWidth_le L j]
    have hηk : 2 * η k ≤ 1 / 16 := by linarith [alternatingWallWidth_le L k]
    have h1 : |t₁ - s| < 1 / 32 := abs_lt.mpr ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have h2 : |t₂ - s| < 1 / 32 := abs_lt.mpr ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have htri : |slabCut k - slabCut j| ≤
        |slabCut k - t₂| + |t₂ - s| + |s - t₁| + |t₁ - slabCut j| := by
      have ha1 := abs_add_le ((slabCut k - t₂) + (t₂ - s) + (s - t₁)) (t₁ - slabCut j)
      have ha2 := abs_add_le ((slabCut k - t₂) + (t₂ - s)) (s - t₁)
      have ha3 := abs_add_le (slabCut k - t₂) (t₂ - s)
      have hsub : (slabCut k - t₂) + (t₂ - s) + (s - t₁) + (t₁ - slabCut j) =
          slabCut k - slabCut j := by ring
      rw [hsub] at ha1
      linarith
    rw [abs_sub_comm (slabCut k) t₂, abs_sub_comm s t₁] at htri
    linarith
  have hβ_single : ∀ (k : ℕ) (s : ℝ), |s - slabCut k| ≤ 2 * η k →
      β s = alternatingWallTerm slabCut L hL k s := by
    intro k s hs
    unfold β alternatingWallSlopeProfile
    refine finsum_eq_single _ k fun j hjk => ?_
    apply alternatingWallTerm_eq_zero_of_ge
    by_contra hlt
    push Not at hlt
    exact hjk (hsep_nbhd s j k s s ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      hlt.le hs)
  have hβ_cd : ContDiff ℝ ∞ β := by
    rw [contDiff_iff_contDiffAt]
    intro s
    let U_s : Set ℝ := Set.Ioo (s - 1 / 32) (s + 1 / 32)
    have hUs_nhd : U_s ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    by_cases hex : ∃ k : ℕ, ∃ t ∈ U_s, |t - slabCut k| ≤ 2 * η k
    · rcases hex with ⟨k, t, htUs, htk⟩
      refine (contDiff_alternatingWallTerm slabCut L hL k).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hUs_nhd] with u hu
      unfold β alternatingWallSlopeProfile
      refine finsum_eq_single _ k fun j hjk => ?_
      apply alternatingWallTerm_eq_zero_of_ge
      by_contra hlt
      push Not at hlt
      exact hjk (hsep_nbhd s j k u t hu htUs hlt.le htk)
    · push Not at hex
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hUs_nhd] with u hu
      unfold β alternatingWallSlopeProfile
      have hzero : ∀ k : ℕ, alternatingWallTerm slabCut L hL k u = 0 := fun k =>
        alternatingWallTerm_eq_zero_of_ge slabCut L hL k (hex k u hu).le
      simp [hzero]
  have hβ_Icc : ∀ s : ℝ, β s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro s
    have habs : |β s| ≤ 1 / 2 := by
      by_cases hex : ∃ k : ℕ, |s - slabCut k| ≤ 2 * η k
      · rcases hex with ⟨k, hk⟩
        rw [hβ_single k s hk]
        exact (abs_alternatingWallTerm_le slabCut L hL k s).trans (by norm_num)
      · push Not at hex
        have hzero : ∀ k : ℕ, alternatingWallTerm slabCut L hL k s = 0 := fun k =>
          alternatingWallTerm_eq_zero_of_ge slabCut L hL k (hex k).le
        have hβ0 : β s = 0 := by unfold β alternatingWallSlopeProfile; simp [hzero]
        rw [hβ0, abs_zero]
        norm_num
    have hle := abs_le.mp habs
    exact ⟨by linarith [hle.1], hle.2⟩
  have hβ_lin : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc (slabCut k - η k) (slabCut k + η k) →
      β s = (-1 : ℝ) ^ k * L k * (s - slabCut k) := by
    intro k s hs
    have habs : |s - slabCut k| ≤ η k := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have habs2 : |s - slabCut k| ≤ 2 * η k := by linarith [alternatingWallWidth_pos hL k]
    rw [hβ_single k s habs2, alternatingWallTerm_eq_linear_of_le slabCut L hL k habs]
  have hβ_deriv_lin : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) →
      deriv β s = (-1 : ℝ) ^ k * L k := by
    intro k s hs
    have hev : β =ᶠ[𝓝 s] fun t : ℝ => (-1 : ℝ) ^ k * L k * (t - slabCut k) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact hβ_lin k t (Ioo_subset_Icc_self ht)
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * L k * (t - slabCut k))
        ((-1 : ℝ) ^ k * L k * 1) s :=
      ((hasDerivAt_id s).sub_const (slabCut k)).const_mul ((-1 : ℝ) ^ k * L k)
    rw [hd.deriv, mul_one]
  refine ⟨β, η, hβ_cd, hβ_Icc,
    fun k => ⟨alternatingWallWidth_pos hL k, by linarith [alternatingWallWidth_le L k]⟩,
    fun k => ?_, ?_, ?_, ?_, ?_⟩
  · have hmem : slabCut k ∈ Set.Icc (slabCut k - η k) (slabCut k + η k) :=
      ⟨by linarith [alternatingWallWidth_pos hL k], by linarith [alternatingWallWidth_pos hL k]⟩
    rw [hβ_lin k (slabCut k) hmem, sub_self, mul_zero]
  · intro k s hs
    rw [hβ_lin (2 * k) s hs, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro k s hs
    rw [hβ_lin (2 * k + 1) s hs, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  · intro k s hs
    rw [hβ_deriv_lin (2 * k) s hs, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro k s hs
    rw [hβ_deriv_lin (2 * k + 1) s hs, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

end AlternatingWallSlopeProfile

/-! ### Part 2B — Oscillating Cobordism Function `F` & Exact Collar Non-Criticality -/

section OscillatingCobordismFunction

variable {P : Type} [MetricSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- The oscillating wall-trapped cobordism function
`F(w) = f(w) + (1 / 4) * f(w) * (1 - f(w)) * β (r_sm w)` on `CappedCylinder U`. -/
def oscillatingCobordismFun {U : Set P} (f r_sm : CappedCylinder U → ℝ) (β : ℝ → ℝ)
    (w : CappedCylinder U) : ℝ :=
  f w + (1 / 4 : ℝ) * f w * (1 - f w) * β (r_sm w)

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma contMDiff_oscillatingCobordismFun_cylinder {U : Set P} (hU : IsOpen U)
    {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf : let _ := cappedChartedSpace hU
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hr : let _ := cappedChartedSpace hU
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm)
    (hβ : ContDiff ℝ ∞ β) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (oscillatingCobordismFun f r_sm β) := by
  intro _
  exact hf.add ((((contMDiff_const.mul hf).mul (contMDiff_const.sub hf)).mul
    (hβ.contMDiff.comp hr)))

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma contMDiff_oscillatingCobordismFun_interior {U : Set P}
    {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hr : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hβ : ContDiff ℝ ∞ β) :
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
      (oscillatingCobordismFun f r_sm β ∘ Subtype.val : CappedInterior U → ℝ) :=
  hf.add ((((contMDiff_const.mul hf).mul (contMDiff_const.sub hf)).mul
    (hβ.contMDiff.comp hr)))

omit [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma oscillatingCobordismFun_bot {U : Set P} {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf_bot : ∀ x : P, f (cappedBottom U x) = 0) (x : P) :
    oscillatingCobordismFun f r_sm β (cappedBottom U x) = 0 := by
  simp [oscillatingCobordismFun, hf_bot x]

omit [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma oscillatingCobordismFun_top {U : Set P} {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf_top : ∀ u : U, f (cappedTop U u) = 1) (u : U) :
    oscillatingCobordismFun f r_sm β (cappedTop U u) = 1 := by
  simp [oscillatingCobordismFun, hf_top u]

omit [MetricSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma oscillatingCobordismFun_int_bounds {U : Set P} {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf_bounds : ∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1)
    (hβ_Icc : ∀ s : ℝ, β s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (w : CappedInterior U) :
    0 < oscillatingCobordismFun f r_sm β w.1 ∧ oscillatingCobordismFun f r_sm β w.1 < 1 := by
  have hy0 : 0 < f w.1 := (hf_bounds w).1
  have hy1 : f w.1 < 1 := (hf_bounds w).2
  have hb := hβ_Icc (r_sm w.1)
  unfold oscillatingCobordismFun
  constructor
  · have hfac : 0 < 1 + (1 / 4 : ℝ) * (1 - f w.1) * β (r_sm w.1) := by nlinarith [hb.1, hb.2]
    nlinarith
  · have hfac : 0 < 1 - (1 / 4 : ℝ) * f w.1 * β (r_sm w.1) := by nlinarith [hb.1, hb.2]
    nlinarith

omit [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma oscillatingCobordismFun_le_of_off_U {U : Set P} {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf_bot : ∀ x : P, f (cappedBottom U x) = 0)
    (hf_top : ∀ u : U, f (cappedTop U u) = 1)
    (hf_bounds : ∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1)
    (hf_offU : ∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8)
    (hβ_Icc : ∀ s : ℝ, β s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {w : CappedCylinder U} (hw : w.1.1 ∉ U) :
    oscillatingCobordismFun f r_sm β w ≤ 21 / 32 := by
  have hf_Icc : 0 ≤ f w ∧ f w ≤ 1 := by
    by_cases hint : w ∈ CappedInterior U
    · exact ⟨(hf_bounds ⟨w, hint⟩).1.le, (hf_bounds ⟨w, hint⟩).2.le⟩
    · rw [cappedInterior_eq_compl_ends, Set.mem_compl_iff, not_not] at hint
      rcases hint with ⟨x, rfl⟩ | ⟨u, rfl⟩
      · rw [hf_bot x]; exact ⟨le_rfl, zero_le_one⟩
      · rw [hf_top u]; exact ⟨zero_le_one, le_rfl⟩
  have hquad : f w * (1 - f w) ≤ 1 / 4 := by nlinarith [sq_nonneg (f w - 1 / 2)]
  have hquad_nn : 0 ≤ f w * (1 - f w) := mul_nonneg hf_Icc.1 (by linarith [hf_Icc.2])
  have hb := (hβ_Icc (r_sm w)).2
  have h58 := hf_offU w hw
  unfold oscillatingCobordismFun
  nlinarith

omit [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma oscillatingCobordismFun_le_three_quarters_off_U {U : Set P}
    {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf_bot : ∀ x : P, f (cappedBottom U x) = 0)
    (hf_top : ∀ u : U, f (cappedTop U u) = 1)
    (hf_bounds : ∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1)
    (hf_offU : ∀ w : CappedCylinder U, w.1.1 ∉ U → f w ≤ 5 / 8)
    (hβ_Icc : ∀ s : ℝ, β s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    {w : CappedCylinder U} (hw : w.1.1 ∉ U) :
    oscillatingCobordismFun f r_sm β w ≤ 3 / 4 :=
  (oscillatingCobordismFun_le_of_off_U hf_bot hf_top hf_bounds hf_offU hβ_Icc hw).trans (by norm_num)

/-- Exact Fréchet derivative formula for `oscillatingCobordismFun f r_sm β` in ANY chart `e` of
`CappedInterior U`. -/
lemma fderiv_oscillatingCobordismFun_chart {U : Set P}
    {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hr : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hβ : ContDiff ℝ ∞ β)
    {e : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U))
    {y : Euc 5} (hy : y ∈ e.target) :
    fderiv ℝ ((oscillatingCobordismFun f r_sm β ∘ Subtype.val) ∘ e.symm) y =
      (1 + (1 / 4 : ℝ) * (1 - 2 * f (e.symm y).1) * β (r_sm (e.symm y).1)) •
        fderiv ℝ ((f ∘ Subtype.val) ∘ e.symm) y +
      ((1 / 4 : ℝ) * f (e.symm y).1 * (1 - f (e.symm y).1) * deriv β (r_sm (e.symm y).1)) •
        fderiv ℝ ((r_sm ∘ Subtype.val) ∘ e.symm) y := by
  let fE : Euc 5 → ℝ := (f ∘ Subtype.val) ∘ e.symm
  let rE : Euc 5 → ℝ := (r_sm ∘ Subtype.val) ∘ e.symm
  have hfE_diff : DifferentiableAt ℝ fE y :=
    ((contDiffOn_comp_chart_symm le_rfl he hf).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
      (by simp)
  have hrE_diff : DifferentiableAt ℝ rE y :=
    ((contDiffOn_comp_chart_symm le_rfl he hr).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
      (by simp)
  have hβ_deriv : HasDerivAt β (deriv β (rE y)) (rE y) :=
    (hβ.differentiable (by simp) (rE y)).hasDerivAt
  have hβr : HasFDerivAt (fun z => β (rE z)) (deriv β (rE y) • fderiv ℝ rE y) y :=
    hβ_deriv.comp_hasFDerivAt y hrE_diff.hasFDerivAt
  have h1sub : HasFDerivAt (fun z => (1 : ℝ) - fE z) (-fderiv ℝ fE y) y := by
    simpa using (hasFDerivAt_const (1 : ℝ) y).fun_sub hfE_diff.hasFDerivAt
  have hprod1 : HasFDerivAt (fun z => ((1 / 4 : ℝ) * fE z) * (1 - fE z))
      (((1 / 4 : ℝ) * fE y) • (-fderiv ℝ fE y) + (1 - fE y) • ((1 / 4 : ℝ) • fderiv ℝ fE y)) y :=
    (hfE_diff.hasFDerivAt.const_mul (1 / 4 : ℝ)).fun_mul h1sub
  have hprod2 := hprod1.fun_mul hβr
  have htot := hfE_diff.hasFDerivAt.fun_add hprod2
  have hfun_eq : ((oscillatingCobordismFun f r_sm β ∘ Subtype.val) ∘ e.symm) =
      fun z => fE z + ((1 / 4 : ℝ) * fE z) * (1 - fE z) * β (rE z) := by
    funext z; rfl
  rw [hfun_eq, htot.fderiv]
  ext v
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
  change fderiv ℝ fE y v +
      (((1 / 4 : ℝ) * fE y * (1 - fE y)) * (deriv β (rE y) * fderiv ℝ rE y v) +
        β (rE y) * ((1 / 4 : ℝ) * fE y * (-fderiv ℝ fE y v) +
          (1 - fE y) * ((1 / 4 : ℝ) * fderiv ℝ fE y v))) =
    (1 + (1 / 4 : ℝ) * (1 - 2 * fE y) * β (rE y)) * fderiv ℝ fE y v +
      ((1 / 4 : ℝ) * fE y * (1 - fE y) * deriv β (rE y)) * fderiv ℝ rE y v
  ring

/-- Helper: adding a vertical `∂/∂t` increment `τ • e₄` leaves the first 4 coordinates of
`euc4ProdRealIsoEuc5.symm` invariant. -/
private lemma euc4ProdRealIsoEuc5_symm_fst_add_e4 (y : Euc 5) (τ : ℝ) :
    (euc4ProdRealIsoEuc5.symm (y + τ • EuclideanSpace.single (4 : Fin 5) (1 : ℝ))).1 =
      (euc4ProdRealIsoEuc5.symm y).1 := by
  ext i
  fin_cases i <;> simp [euc4ProdRealIsoEuc5]

/-- Key product-chart collar identity: in ANY chart `e = mkCappedInteriorChart U eP` of
`CappedInterior U`, at ANY point `w ∈ e.source` with `w.1 ∈ V₀' ∪ V₁'` where `f` equals height
and `r_sm` is `t`-independent:
1. `fderiv ℝ ((f ∘ Subtype.val) ∘ e.symm) (e w) = EuclideanSpace.proj 4`,
2. `eucGrad ((f ∘ Subtype.val) ∘ e.symm) (e w) = EuclideanSpace.single 4 1`,
3. `fderiv ℝ ((r_sm ∘ Subtype.val) ∘ e.symm) (e w) (EuclideanSpace.single 4 1) = 0`. -/
lemma productChart_collar_derivatives {U : Set P}
    {f r_sm : CappedCylinder U → ℝ} {V₀' V₁' : Set (CappedCylinder U)}
    (hV₀'_open : IsOpen V₀') (hV₁'_open : IsOpen V₁')
    (hV₁'_U : V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U})
    (hf_collar : ∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ))
    (hr_indep_bot : ∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1))
    (hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩))
    (hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (eP : OpenPartialHomeomorph P Euc4)
    (heP : eP ∈ atlas Euc4 P)
    {w : CappedInterior U} (hw_src : w ∈ (mkCappedInteriorChart U eP).source)
    (hw_col : w.1 ∈ V₀' ∪ V₁') :
    let e := mkCappedInteriorChart U eP
    fderiv ℝ ((f ∘ Subtype.val) ∘ e.symm) (e w) =
      (EuclideanSpace.proj (4 : Fin 5) : Euc 5 →L[ℝ] ℝ) ∧
    eucGrad ((f ∘ Subtype.val) ∘ e.symm) (e w) = EuclideanSpace.single (4 : Fin 5) (1 : ℝ) ∧
    fderiv ℝ ((r_sm ∘ Subtype.val) ∘ e.symm) (e w) (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) = 0 := by
  intro e
  have he_atlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
    IsManifold.subset_maximalAtlas (⟨eP, heP, rfl⟩ : e ∈ atlas (Euc 5) (CappedInterior U))
  have hw_tgt : e w ∈ e.target := e.map_source hw_src
  have hcol_open : IsOpen (Subtype.val ⁻¹' (V₀' ∪ V₁') : Set (CappedInterior U)) :=
    (hV₀'_open.union hV₁'_open).preimage continuous_subtype_val
  have hnbhd_col : e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' (V₀' ∪ V₁')) ∈ 𝓝 (e w) :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target hcol_open).mem_nhds
      ⟨hw_tgt, by change (e.symm (e w)).1 ∈ V₀' ∪ V₁'; rw [e.left_inv hw_src]; exact hw_col⟩
  have hf_ev : ((f ∘ Subtype.val) ∘ e.symm) =ᶠ[𝓝 (e w)]
      (EuclideanSpace.proj (4 : Fin 5) : Euc 5 →L[ℝ] ℝ) := by
    filter_upwards [hnbhd_col] with y hy
    change f (e.symm y).1 = y 4
    rw [hf_collar (e.symm y).1 hy.2]
    exact mkCappedInteriorChart_symm_height U eP hy.1
  have hfd_f : fderiv ℝ ((f ∘ Subtype.val) ∘ e.symm) (e w) =
      (EuclideanSpace.proj (4 : Fin 5) : Euc 5 →L[ℝ] ℝ) := by
    rw [hf_ev.fderiv_eq, ContinuousLinearMap.fderiv]
  have hgrad_f : eucGrad ((f ∘ Subtype.val) ∘ e.symm) (e w) =
      EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_eucGrad, hfd_f]
    simp [EuclideanSpace.inner_single_left]
  -- Now prove `∂(r_sm)/∂x_4 = 0` at `e w` along the vertical line `τ ↦ e w + τ • e₄`!
  let e4 : Euc 5 := EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
  have hline : HasDerivAt (fun τ : ℝ => e w + τ • e4) e4 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e4).const_add (e w)
  have hrE_diff : DifferentiableAt ℝ ((r_sm ∘ Subtype.val) ∘ e.symm) (e w) :=
    ((contDiffOn_comp_chart_symm le_rfl he_atlas hr_int_sm).contDiffAt
      (e.open_target.mem_nhds hw_tgt)).differentiableAt (by simp)
  have hd_chain : HasDerivAt (fun τ : ℝ => ((r_sm ∘ Subtype.val) ∘ e.symm) (e w + τ • e4))
      (fderiv ℝ ((r_sm ∘ Subtype.val) ∘ e.symm) (e w) e4) 0 := by
    have hrE_fd : HasFDerivAt ((r_sm ∘ Subtype.val) ∘ e.symm)
        (fderiv ℝ ((r_sm ∘ Subtype.val) ∘ e.symm) (e w)) (e w + (0 : ℝ) • e4) := by
      simpa using hrE_diff.hasFDerivAt
    exact hrE_fd.comp_hasDerivAt 0 hline
  have hconst_ev : (fun τ : ℝ => ((r_sm ∘ Subtype.val) ∘ e.symm) (e w + τ • e4)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => r_sm w.1 := by
    have hline_cont : Continuous (fun τ : ℝ => e w + τ • e4) :=
      continuous_const.add (continuous_id.smul continuous_const)
    rcases hw_col with hw0 | hw1
    · have hopen0 : IsOpen (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' V₀')) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target
          (hV₀'_open.preimage continuous_subtype_val)
      have hmem0 : (0 : ℝ) ∈ (fun τ => e w + τ • e4) ⁻¹' (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' V₀')) := by
        simp only [Set.mem_preimage, zero_smul, add_zero]
        exact ⟨hw_tgt, by change (e.symm (e w)).1 ∈ V₀'; rw [e.left_inv hw_src]; exact hw0⟩
      filter_upwards [(hopen0.preimage hline_cont).mem_nhds hmem0] with τ hτ
      change r_sm (e.symm (e w + τ • e4)).1 = r_sm w.1
      rw [hr_indep_bot _ hτ.2, hr_indep_bot _ hw0]
      have hfst : (e.symm (e w + τ • e4)).1.1.1 = w.1.1.1 := by
        have h1 : (e.symm (e w + τ • e4)).1.1.1 =
            eP.symm (euc4ProdRealIsoEuc5.symm (e w + τ • e4)).1 := rfl
        have h2 : (e.symm (e w)).1.1.1 = eP.symm (euc4ProdRealIsoEuc5.symm (e w)).1 := rfl
        rw [h1, euc4ProdRealIsoEuc5_symm_fst_add_e4, ← h2, e.left_inv hw_src]
      rw [hfst]
    · have hopen1 : IsOpen (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' V₁')) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target
          (hV₁'_open.preimage continuous_subtype_val)
      have hmem1 : (0 : ℝ) ∈ (fun τ => e w + τ • e4) ⁻¹' (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' V₁')) := by
        simp only [Set.mem_preimage, zero_smul, add_zero]
        exact ⟨hw_tgt, by change (e.symm (e w)).1 ∈ V₁'; rw [e.left_inv hw_src]; exact hw1⟩
      filter_upwards [(hopen1.preimage hline_cont).mem_nhds hmem1] with τ hτ
      change r_sm (e.symm (e w + τ • e4)).1 = r_sm w.1
      have hwU : w.1.1.1 ∈ U := (hV₁'_U hw1).2
      have hτU : (e.symm (e w + τ • e4)).1.1.1 ∈ U := (hV₁'_U hτ.2).2
      rw [hr_indep_top _ hτ.2 hτU, hr_indep_top _ hw1 hwU]
      have hfst : (e.symm (e w + τ • e4)).1.1.1 = w.1.1.1 := by
        have h1 : (e.symm (e w + τ • e4)).1.1.1 =
            eP.symm (euc4ProdRealIsoEuc5.symm (e w + τ • e4)).1 := rfl
        have h2 : (e.symm (e w)).1.1.1 = eP.symm (euc4ProdRealIsoEuc5.symm (e w)).1 := rfl
        rw [h1, euc4ProdRealIsoEuc5_symm_fst_add_e4, ← h2, e.left_inv hw_src]
      have hsub_eq : (⟨(e.symm (e w + τ • e4)).1.1.1, hτU⟩ : U) = ⟨w.1.1.1, hwU⟩ :=
        Subtype.ext hfst
      rw [hsub_eq]
  have hd_zero : HasDerivAt (fun τ : ℝ => ((r_sm ∘ Subtype.val) ∘ e.symm) (e w + τ • e4)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (r_sm w.1)).congr_of_eventuallyEq hconst_ev
  exact ⟨hfd_f, hgrad_f, hd_chain.unique hd_zero⟩

/-- **Part 2B — Collar Non-Criticality of the Oscillating Cobordism Function `F`**:
At EVERY interior point `w ∈ V₀' ∪ V₁'`, evaluating `dF` along `∂/∂t` yields
`1 + (1 / 4) * (1 - 2 * f w) * β (r_sm w) ≥ 7 / 8 > 0`, so `F` has **ZERO critical points**
anywhere in `V₀' ∪ V₁'`! -/
theorem not_isCriticalPt_oscillatingCobordismFun_collar {U : Set P}
    {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ} {V₀' V₁' : Set (CappedCylinder U)}
    (hV₀'_open : IsOpen V₀') (hV₁'_open : IsOpen V₁')
    (hV₁'_U : V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U})
    (hf_collar : ∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ))
    (hf_bounds : ∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1)
    (hf_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_indep_bot : ∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1))
    (hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩))
    (hβ_cd : ContDiff ℝ ∞ β)
    (hβ_Icc : ∀ s : ℝ, β s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (w : CappedInterior U) (hw_col : w.1 ∈ V₀' ∪ V₁') :
    ¬ IsCriticalPt 5 (oscillatingCobordismFun f r_sm β ∘ Subtype.val : CappedInterior U → ℝ) w := by
  let eP := chartAt Euc4 w.1.1.1
  let e := chartAt (Euc 5) w
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
    IsManifold.chart_mem_maximalAtlas w
  have hw_src : w ∈ e.source := mem_chart_source (Euc 5) w
  have hw_tgt : e w ∈ e.target := e.map_source hw_src
  have hF_sm := contMDiff_oscillatingCobordismFun_interior hf_int_sm hr_int_sm hβ_cd
  rw [isCriticalPt_iff_chart he hw_src ((hF_sm w).of_le (by norm_num))]
  have hfd_F := fderiv_oscillatingCobordismFun_chart hf_int_sm hr_int_sm hβ_cd he hw_tgt
  have ⟨hfd_f, _, hfd_r⟩ := productChart_collar_derivatives hV₀'_open hV₁'_open hV₁'_U
    hf_collar hr_indep_bot hr_indep_top hr_int_sm eP (chart_mem_atlas Euc4 w.1.1.1) hw_src hw_col
  intro h0
  have heval := congrArg (fun L : Euc 5 →L[ℝ] ℝ => L (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)))
    (h0.symm.trans hfd_F)
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul,
    e.left_inv hw_src] at heval
  have he_eq : e = mkCappedInteriorChart U eP := rfl
  rw [he_eq] at heval
  have hf_val : fderiv ℝ ((f ∘ Subtype.val) ∘ (mkCappedInteriorChart U eP).symm)
      (mkCappedInteriorChart U eP w) (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) = 1 := by
    rw [hfd_f]; simp
  rw [hf_val, hfd_r, mul_one, mul_zero, add_zero] at heval
  have hfb := hf_bounds w
  have hβb := hβ_Icc (r_sm w.1)
  have hpos : (7 / 8 : ℝ) ≤ 1 + (1 / 4 : ℝ) * (1 - 2 * f w.1) * β (r_sm w.1) := by
    nlinarith [hfb.1, hfb.2, hβb.1, hβb.2]
  linarith

end OscillatingCobordismFunction

/-! ## Part 3 — Product-Chart Riemannian Gradient Field & Global Compact 3-Slab Trajectory Trapping -/

section ProductChartCometricAndGradient

open Classical

variable {P : Type} [MetricSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Single chart-partition summand of the product-chart Riemannian gradient of `h` on
`CappedInterior U`. -/
private def chartGradTerm {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (h : CappedInterior U → ℝ) (i x : CappedInterior U) :
    TangentSpace (𝓘(ℝ, Euc 5)) x :=
  let e := chartAt (Euc 5) i
  if hx : x ∈ e.source then
    ρ i x • (e.left_inv hx ▸
      (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e.symm (e x)
        (eucGrad (h ∘ e.symm) (e x)) :
        TangentSpace (𝓘(ℝ, Euc 5)) (e.symm (e x))))
  else 0

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private lemma chartGradTerm_eq_zero_of_rho_zero {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (h : CappedInterior U → ℝ) (i x : CappedInterior U) (h0 : ρ i x = 0) :
    chartGradTerm ρ h i x = 0 := by
  unfold chartGradTerm
  dsimp only
  split_ifs
  · rw [h0, zero_smul]
  · rfl

private lemma mfderiv_model_eq_fderiv_euc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x = fderiv ℝ f x := by
  by_cases h : DifferentiableAt ℝ f x
  · have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := mdifferentiableAt_iff_differentiableAt.mpr h
    ext v
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  · have hm : ¬ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x :=
      fun h' => h (mdifferentiableAt_iff_differentiableAt.mp h')
    simp [mfderiv, hm, fderiv_zero_of_not_differentiableAt h]
    rfl

/-- **Global `C^∞` Product-Chart Riemannian Gradient Vector Field** on `CappedInterior U`:
constructed by gluing the Euclidean gradients in the canonical product-chart atlas
`chartAt (Euc 5) i = mkCappedInteriorChart U (chartAt Euc4 i.1.1.1)` via a subordinate
`SmoothPartitionOfUnity` `ρ`! -/
def productChartGradVF {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    (h : CappedInterior U → ℝ)
    (hh : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h) :
    SmoothVectorField 5 (CappedInterior U) where
  toFun := fun x => ∑ᶠ i : CappedInterior U, chartGradTerm ρ h i x
  smooth_chartVec := fun e' he' y hy => by
    classical
    refine ContDiffAt.contDiffWithinAt ?_
    let x : CappedInterior U := e'.symm y
    have hx' : x ∈ e'.source := e'.map_target hy
    obtain ⟨W, hW_nhd, hW_fin⟩ := ρ.locallyFinite x
    obtain ⟨W₀, hW₀_sub, hW₀_open, hxW₀⟩ := _root_.mem_nhds_iff.mp hW_nhd
    let S : Finset (CappedInterior U) := hW_fin.toFinset
    -- Step 1: Each individual summand `i ∈ S` has `ContDiffAt ℝ ∞` chart vector at `y`.
    have hterm_cd : ∀ i : CappedInterior U,
        ContDiffAt ℝ ∞ (chartVec e' (chartGradTerm ρ h i)) y := by
      intro i
      let e := chartAt (Euc 5) i
      have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
        IsManifold.chart_mem_maximalAtlas i
      by_cases hx_tsupp : x ∈ tsupport (ρ i)
      · have hxe : x ∈ e.source := hρ_sub i hx_tsupp
        let V : Set (Euc 5) := e'.target ∩ e'.symm ⁻¹' e.source
        have hV_open : IsOpen V :=
          e'.continuousOn_symm.isOpen_inter_preimage e'.open_target e.open_source
        have hyV : y ∈ V := ⟨hy, hxe⟩
        have htrans_sm : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e '' (e.source ∩ e'.source)) := by
          refine ContMDiffOn.contDiffOn ?_
          exact (contMDiffOn_of_mem_maximalAtlas he').comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun z hz => by
              rcases hz with ⟨w, hw, rfl⟩; exact e.map_source hw.1)
            (fun z hz => by
              rcases hz with ⟨w, hw, rfl⟩
              change e.symm (e w) ∈ e'.source
              rw [e.left_inv hw.1]
              exact hw.2)
        have he_e'_sm : ContDiffOn ℝ ∞ (e ∘ e'.symm) V := by
          refine ContMDiffOn.contDiffOn ?_
          exact (contMDiffOn_of_mem_maximalAtlas he).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he').mono inter_subset_left)
            (fun _ hz => hz.2)
        have hgrad_sm : ContDiffOn ℝ ∞ (eucGrad (h ∘ e.symm)) e.target := by
          have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (h ∘ e.symm)) e.target :=
            (contDiffOn_comp_chart_symm le_rfl he hh).fderiv_of_isOpen e.open_target (by simp)
          exact (InnerProductSpace.toDual ℝ (Euc 5)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn h1
        let g : Euc 5 → Euc 5 := fun z =>
          ρ i (e'.symm z) •
            fderiv ℝ (e' ∘ e.symm) (e (e'.symm z)) (eucGrad (h ∘ e.symm) (e (e'.symm z)))
        have hg_sm : ContDiffAt ℝ ∞ g y := by
          have h1 : ContDiffAt ℝ ∞ ((ρ i) ∘ e'.symm) y :=
            (contDiffOn_comp_chart_symm le_rfl he' (ρ i).contMDiff).contDiffAt
              (e'.open_target.mem_nhds hy)
          have h2 : ContDiffAt ℝ ∞ (e ∘ e'.symm) y := he_e'_sm.contDiffAt (hV_open.mem_nhds hyV)
          have hopen_img : IsOpen (e '' (e.source ∩ e'.source)) :=
            e.isOpen_image_of_subset_source (e.open_source.inter e'.open_source) inter_subset_left
          have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (e' ∘ e.symm)) (e (e'.symm y)) :=
            (htrans_sm.fderiv_of_isOpen hopen_img (by simp)).contDiffAt
              (hopen_img.mem_nhds ⟨x, ⟨hxe, hx'⟩, rfl⟩)
          have h4 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (e' ∘ e.symm) (e (e'.symm z))) y :=
            h3.comp y h2
          have h5 : ContDiffAt ℝ ∞ ((eucGrad (h ∘ e.symm)) ∘ (e ∘ e'.symm)) y :=
            (hgrad_sm.contDiffAt (e.open_target.mem_nhds (e.map_source hxe))).comp y h2
          exact h1.smul (h4.clm_apply h5)
        refine hg_sm.congr_of_eventuallyEq ?_
        filter_upwards [hV_open.mem_nhds hyV] with z hz
        have hze : e'.symm z ∈ e.source := hz.2
        have hz' : e'.symm z ∈ e'.source := e'.map_target hz.1
        have hleft : e.symm (e (e'.symm z)) = e'.symm z := e.left_inv hze
        have hcast : ∀ {w₁ w₂ : CappedInterior U} (hw : w₁ = w₂)
            (u : TangentSpace (𝓘(ℝ, Euc 5)) w₁),
            mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' w₂ (hw ▸ u) =
              mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' w₁ u := by
          intro w₁ w₂ hw; subst hw; intro u; rfl
        change mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' (e'.symm z)
          (chartGradTerm ρ h i (e'.symm z)) = g z
        simp only [chartGradTerm, e, hze, ↓reduceDIte, map_smul]
        rw [hcast hleft]
        have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e.symm (e (e'.symm z)) :=
          ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hze))).mdifferentiableAt (by simp)
        have he'_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e'
            (e.symm (e (e'.symm z))) := by
          rw [hleft]
          exact ((contMDiffOn_of_mem_maximalAtlas he').contMDiffAt
            (e'.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp (e (e'.symm z)) he'_diff hes_diff
        have hmf_eq : (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' (e.symm (e (e'.symm z)))
            (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e.symm (e (e'.symm z))
              (eucGrad (h ∘ e.symm) (e (e'.symm z)))) : Euc 5) =
            fderiv ℝ (e' ∘ e.symm) (e (e'.symm z)) (eucGrad (h ∘ e.symm) (e (e'.symm z))) := by
          have h1 : (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (e' ∘ e.symm) (e (e'.symm z))
              (eucGrad (h ∘ e.symm) (e (e'.symm z))) : Euc 5) =
              (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' (e.symm (e (e'.symm z)))
                (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e.symm (e (e'.symm z))
                  (eucGrad (h ∘ e.symm) (e (e'.symm z)))) : Euc 5) :=
            congrArg (fun L => L (eucGrad (h ∘ e.symm) (e (e'.symm z)))) hcomp
          rw [← h1, mfderiv_model_eq_fderiv_euc]
          rfl
        rw [hmf_eq]
        rfl
      · have hV_open : IsOpen (e'.target ∩ e'.symm ⁻¹' (tsupport (ρ i))ᶜ) :=
          e'.continuousOn_symm.isOpen_inter_preimage e'.open_target
            (isClosed_tsupport (ρ i)).isOpen_compl
        refine (contDiffAt_const (c := (0 : Euc 5))).congr_of_eventuallyEq ?_
        filter_upwards [hV_open.mem_nhds ⟨hy, hx_tsupp⟩] with z hz
        change mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' (e'.symm z)
          (chartGradTerm ρ h i (e'.symm z)) = 0
        rw [chartGradTerm_eq_zero_of_rho_zero ρ h i (e'.symm z)
          (image_eq_zero_of_notMem_tsupport hz.2), map_zero]
    -- Step 2: On `e'.target ∩ e'.symm ⁻¹' W₀`, `chartVec e'` reduces to the finite sum over `S`!
    have hsum_cd : ContDiffAt ℝ ∞
        (fun z => ∑ i ∈ S, chartVec e' (chartGradTerm ρ h i) z) y :=
      ContDiffAt.sum fun i _ => hterm_cd i
    refine hsum_cd.congr_of_eventuallyEq ?_
    have hV_open : IsOpen (e'.target ∩ e'.symm ⁻¹' W₀) :=
      e'.continuousOn_symm.isOpen_inter_preimage e'.open_target hW₀_open
    filter_upwards [hV_open.mem_nhds ⟨hy, hxW₀⟩] with z hz
    have hsupp_sub : Function.support (fun i => chartGradTerm ρ h i (e'.symm z)) ⊆ S := by
      intro i hi
      have hρ_ne : ρ i (e'.symm z) ≠ 0 := fun h0 =>
        hi (chartGradTerm_eq_zero_of_rho_zero ρ h i (e'.symm z) h0)
      exact hW_fin.mem_toFinset.mpr ⟨e'.symm z, hρ_ne, hW₀_sub hz.2⟩
    change mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' (e'.symm z)
        (∑ᶠ i, chartGradTerm ρ h i (e'.symm z)) =
      ∑ i ∈ S, mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e' (e'.symm z)
        (chartGradTerm ρ h i (e'.symm z))
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub, map_sum]

/-- Global `C^∞` product-chart Riemannian cometric pairing `⟨dh₁, dh₂⟩_ρ` on `CappedInterior U`. -/
def productCometric {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    (h₁ : CappedInterior U → ℝ) (hh₁ : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h₁)
    (h₂ : CappedInterior U → ℝ) (x : CappedInterior U) : ℝ :=
  (productChartGradVF ρ hρ_sub h₁ hh₁).lieDeriv h₂ x

/-- Exact single-term Lie derivative formula for `chartGradTerm`. -/
private lemma mfderivReal_chartGradTerm {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (h₁ h₂ : CappedInterior U → ℝ)
    (hh₂ : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h₂)
    (i x : CappedInterior U) :
    mfderivReal 5 h₂ x (chartGradTerm ρ h₁ i x) =
      let e := chartAt (Euc 5) i
      if x ∈ e.source then
        ρ i x * inner ℝ (eucGrad (h₁ ∘ e.symm) (e x)) (eucGrad (h₂ ∘ e.symm) (e x))
      else 0 := by
  let e := chartAt (Euc 5) i
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
    IsManifold.chart_mem_maximalAtlas i
  unfold chartGradTerm
  dsimp only [e]
  split_ifs with hx
  · have hleft : e.symm (e x) = x := e.left_inv hx
    have hcast : ∀ {w₁ w₂ : CappedInterior U} (hw : w₁ = w₂)
        (u : TangentSpace (𝓘(ℝ, Euc 5)) w₁),
        mfderivReal 5 h₂ w₂ (hw ▸ u) = mfderivReal 5 h₂ w₁ u := by
      intro w₁ w₂ hw; subst hw; intro u; rfl
    have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e.symm (e x) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp)
    have hh₂_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) h₂ (e.symm (e x)) :=
      (hh₂ (e.symm (e x))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (e x) hh₂_diff hes_diff
    rw [map_smul, smul_eq_mul, hcast hleft]
    congr 1
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (h₂ ∘ e.symm) (e x)
        (eucGrad (h₁ ∘ e.symm) (e x)) : ℝ) =
        (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) h₂ (e.symm (e x))
          (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e.symm (e x)
            (eucGrad (h₁ ∘ e.symm) (e x))) : ℝ) :=
      congrArg (fun L => L (eucGrad (h₁ ∘ e.symm) (e x))) hcomp
    change (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) h₂ (e.symm (e x))
        (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e.symm (e x)
          (eucGrad (h₁ ∘ e.symm) (e x))) : ℝ) = _
    rw [← h1, mfderiv_model_eq_fderiv_euc]
    change fderiv ℝ (h₂ ∘ e.symm) (e x) (eucGrad (h₁ ∘ e.symm) (e x)) = _
    rw [← inner_eucGrad, real_inner_comm]
  · exact map_zero _

/-- Exact `finsum` representation of `productCometric`. -/
lemma productCometric_eq_finsum {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    {h₁ h₂ : CappedInterior U → ℝ}
    (hh₁ : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h₁)
    (hh₂ : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h₂)
    (x : CappedInterior U) :
    productCometric ρ hρ_sub h₁ hh₁ h₂ x =
      ∑ᶠ i : CappedInterior U,
        let e := chartAt (Euc 5) i
        if x ∈ e.source then
          ρ i x * inner ℝ (eucGrad (h₁ ∘ e.symm) (e x)) (eucGrad (h₂ ∘ e.symm) (e x))
        else 0 := by
  classical
  let S : Finset (CappedInterior U) := (ρ.locallyFinite.point_finite x).toFinset
  have hsupp1 : Function.support (fun i => chartGradTerm ρ h₁ i x) ⊆ S := by
    intro i hi
    have hρ_ne : ρ i x ≠ 0 := fun h0 => hi (chartGradTerm_eq_zero_of_rho_zero ρ h₁ i x h0)
    exact (ρ.locallyFinite.point_finite x).mem_toFinset.mpr hρ_ne
  have hsupp2 : Function.support (fun i =>
      if x ∈ (chartAt (Euc 5) i).source then
        ρ i x * inner ℝ (eucGrad (h₁ ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i x))
          (eucGrad (h₂ ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i x))
      else 0) ⊆ S := by
    intro i hi
    have hρ_ne : ρ i x ≠ 0 := by
      intro h0
      apply hi
      dsimp only
      split_ifs <;> simp [h0]
    exact (ρ.locallyFinite.point_finite x).mem_toFinset.mpr hρ_ne
  unfold productCometric SmoothVectorField.lieDeriv productChartGradVF
  dsimp only
  rw [finsum_eq_sum_of_support_subset _ hsupp1, map_sum,
    finsum_eq_sum_of_support_subset _ hsupp2]
  refine Finset.sum_congr rfl fun i _ => mfderivReal_chartGradTerm ρ h₁ h₂ hh₂ i x

lemma productCometric_self_nonneg {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    {h : CappedInterior U → ℝ} (hh : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h)
    (x : CappedInterior U) :
    0 ≤ productCometric ρ hρ_sub h hh h x := by
  rw [productCometric_eq_finsum ρ hρ_sub hh hh x]
  refine finsum_nonneg fun i => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (ρ.nonneg i x) (real_inner_self_nonneg)
  · exact le_rfl

/-- Strict positivity of the product-chart gradient norm squared is equivalent to regularity! -/
lemma productCometric_self_pos_iff {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    {h : CappedInterior U → ℝ} (hh : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h)
    (x : CappedInterior U) :
    0 < productCometric ρ hρ_sub h hh h x ↔ ¬ IsCriticalPt 5 h x := by
  classical
  constructor
  · intro hpos hcrit
    unfold productCometric SmoothVectorField.lieDeriv at hpos
    rw [(mfderivReal_eq_zero_iff 5 h x).mpr hcrit] at hpos
    simp at hpos
  · intro hreg
    -- Pick `i₀` with `0 < ρ i₀ x` from `∑ᶠ i, ρ i x = 1`.
    have hex : ∃ i₀ : CappedInterior U, ρ i₀ x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum := ρ.sum_eq_one (Set.mem_univ x)
      simp [hall] at hsum
    rcases hex with ⟨i₀, hi₀_ne⟩
    have hi₀_pos : 0 < ρ i₀ x := lt_of_le_of_ne (ρ.nonneg i₀ x) (Ne.symm hi₀_ne)
    let e₀ := chartAt (Euc 5) i₀
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
      IsManifold.chart_mem_maximalAtlas i₀
    have hx_src : x ∈ e₀.source := hρ_sub i₀ (subset_tsupport _ (Function.mem_support.mpr hi₀_ne))
    have hfd_ne : fderiv ℝ (h ∘ e₀.symm) (e₀ x) ≠ 0 := by
      rw [ne_eq, ← isCriticalPt_iff_chart he₀ hx_src ((hh x).of_le (by norm_num))]
      exact hreg
    have hgrad_ne : eucGrad (h ∘ e₀.symm) (e₀ x) ≠ 0 := by
      rwa [ne_eq, eucGrad_eq_zero_iff]
    have hterm_pos : 0 < ρ i₀ x *
        inner ℝ (eucGrad (h ∘ e₀.symm) (e₀ x)) (eucGrad (h ∘ e₀.symm) (e₀ x)) := by
      rw [real_inner_self_eq_norm_sq]
      exact mul_pos hi₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne))
    rw [productCometric_eq_finsum ρ hρ_sub hh hh x]
    let S : Finset (CappedInterior U) := (ρ.locallyFinite.point_finite x).toFinset
    have hi₀_S : i₀ ∈ S := (ρ.locallyFinite.point_finite x).mem_toFinset.mpr hi₀_ne
    have hsupp : Function.support (fun i =>
        if x ∈ (chartAt (Euc 5) i).source then
          ρ i x * inner ℝ (eucGrad (h ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i x))
            (eucGrad (h ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i x))
        else 0) ⊆ S := by
      intro i hi
      have hρ_ne : ρ i x ≠ 0 := fun h0 => hi (by dsimp only; split_ifs <;> simp [h0])
      exact (ρ.locallyFinite.point_finite x).mem_toFinset.mpr hρ_ne
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hle := Finset.single_le_sum
      (f := fun i => if x ∈ (chartAt (Euc 5) i).source then
        ρ i x * inner ℝ (eucGrad (h ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i x))
          (eucGrad (h ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i x))
        else 0)
      (fun i _ => by split_ifs; exact mul_nonneg (ρ.nonneg i x) real_inner_self_nonneg; exact le_rfl)
      hi₀_S
    simp only [e₀, hx_src, ↓reduceIte] at hterm_pos hle
    exact lt_of_lt_of_le hterm_pos hle

/-- **Exact Collar Orthogonality**: `⟨df, dr_sm⟩_ρ = 0` IDENTICALLY on `V₀' ∪ V₁'` because every
chart `chartAt (Euc 5) i` of `CappedInterior U` is a product chart `mkCappedInteriorChart U eP`! -/
lemma productCometric_collar_orthogonal {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    {f r_sm : CappedCylinder U → ℝ} {V₀' V₁' : Set (CappedCylinder U)}
    (hV₀'_open : IsOpen V₀') (hV₁'_open : IsOpen V₁')
    (hV₁'_U : V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U})
    (hf_collar : ∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ))
    (hr_indep_bot : ∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1))
    (hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩))
    (hf_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (w : CappedInterior U) (hw_col : w.1 ∈ V₀' ∪ V₁') :
    productCometric ρ hρ_sub (f ∘ Subtype.val) hf_int_sm (r_sm ∘ Subtype.val) w = 0 := by
  rw [productCometric_eq_finsum ρ hρ_sub hf_int_sm hr_int_sm w]
  have hzero : ∀ i : CappedInterior U,
      (if w ∈ (chartAt (Euc 5) i).source then
        ρ i w * inner ℝ (eucGrad ((f ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
          (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
      else 0) = 0 := by
    intro i
    split_ifs with hw_src
    · have ⟨_, hgrad_f, hfd_r⟩ := productChart_collar_derivatives hV₀'_open hV₁'_open hV₁'_U
        hf_collar hr_indep_bot hr_indep_top hr_int_sm (chartAt Euc4 i.1.1.1)
        (chart_mem_atlas Euc4 i.1.1.1) hw_src hw_col
      rw [chartAt_cappedInterior, hgrad_f, real_inner_comm, inner_eucGrad, hfd_r, mul_zero]
    · rfl
  rw [show (fun i : CappedInterior U =>
      if w ∈ (chartAt (Euc 5) i).source then
        ρ i w * inner ℝ (eucGrad ((f ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
          (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
      else 0) = fun _ => 0 from funext hzero, finsum_zero]

/-- Exact chain-rule formula for the `r_sm`-Lie derivative along `grad_ρ(F)`! -/
lemma productCometric_oscillating_r {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    {f r_sm : CappedCylinder U → ℝ} {β : ℝ → ℝ}
    (hf_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hβ_cd : ContDiff ℝ ∞ β)
    (w : CappedInterior U) :
    productCometric ρ hρ_sub
        (oscillatingCobordismFun f r_sm β ∘ Subtype.val)
        (contMDiff_oscillatingCobordismFun_interior hf_int_sm hr_int_sm hβ_cd)
        (r_sm ∘ Subtype.val) w =
      (1 + (1 / 4 : ℝ) * (1 - 2 * f w.1) * β (r_sm w.1)) *
        productCometric ρ hρ_sub (f ∘ Subtype.val) hf_int_sm (r_sm ∘ Subtype.val) w +
      ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * deriv β (r_sm w.1)) *
        productCometric ρ hρ_sub (r_sm ∘ Subtype.val) hr_int_sm (r_sm ∘ Subtype.val) w := by
  classical
  let F_int : CappedInterior U → ℝ := oscillatingCobordismFun f r_sm β ∘ Subtype.val
  let hF_sm := contMDiff_oscillatingCobordismFun_interior hf_int_sm hr_int_sm hβ_cd
  let A : ℝ := 1 + (1 / 4 : ℝ) * (1 - 2 * f w.1) * β (r_sm w.1)
  let B : ℝ := (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * deriv β (r_sm w.1)
  let S : Finset (CappedInterior U) := (ρ.locallyFinite.point_finite w).toFinset
  rw [productCometric_eq_finsum ρ hρ_sub hF_sm hr_int_sm w,
      productCometric_eq_finsum ρ hρ_sub hf_int_sm hr_int_sm w,
      productCometric_eq_finsum ρ hρ_sub hr_int_sm hr_int_sm w]
  have hfin : ∀ (g : CappedInterior U → ℝ),
      Function.support (fun i =>
        if w ∈ (chartAt (Euc 5) i).source then
          ρ i w * inner ℝ (eucGrad (g ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
            (eucGrad ((r_sm ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm) (chartAt (Euc 5) i w))
        else 0) ⊆ S := fun g i hi =>
    (ρ.locallyFinite.point_finite w).mem_toFinset.mpr fun h0 => hi (by dsimp only; split_ifs <;> simp [h0])
  rw [finsum_eq_sum_of_support_subset _ (hfin F_int),
      finsum_eq_sum_of_support_subset _ (hfin (f ∘ Subtype.val)),
      finsum_eq_sum_of_support_subset _ (hfin (r_sm ∘ Subtype.val)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := chartAt (Euc 5) i
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
    IsManifold.chart_mem_maximalAtlas i
  split_ifs with hw_src
  · have hfd := fderiv_oscillatingCobordismFun_chart hf_int_sm hr_int_sm hβ_cd he (e.map_source hw_src)
    rw [e.left_inv hw_src] at hfd
    have hgrad : eucGrad (F_int ∘ e.symm) (e w) =
        A • eucGrad ((f ∘ Subtype.val) ∘ e.symm) (e w) +
        B • eucGrad ((r_sm ∘ Subtype.val) ∘ e.symm) (e w) := by
      unfold eucGrad
      rw [hfd, map_add, map_smul, map_smul]
    rw [hgrad, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  · ring

/-- Local agreement of `productChartGradVF`: if `h₁ =ᶠ[𝓝 w] h₂`, then
`(productChartGradVF ρ h₁).toFun w = (productChartGradVF ρ h₂).toFun w`! -/
lemma productChartGradVF_eq_of_eventuallyEq {U : Set P}
    (ρ : SmoothPartitionOfUnity (CappedInterior U) (𝓘(ℝ, Euc 5)) (CappedInterior U) Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (chartAt (Euc 5) i).source)
    {h₁ h₂ : CappedInterior U → ℝ}
    (hh₁ : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h₁)
    (hh₂ : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h₂)
    {w : CappedInterior U} (hev : h₁ =ᶠ[𝓝 w] h₂) :
    (productChartGradVF ρ hρ_sub h₁ hh₁).toFun w =
      (productChartGradVF ρ hρ_sub h₂ hh₂).toFun w := by
  unfold productChartGradVF
  dsimp only
  congr 1
  funext i
  unfold chartGradTerm
  let e := chartAt (Euc 5) i
  dsimp only [e]
  split_ifs with hw_src
  · have hev_e : h₁ ∘ e.symm =ᶠ[𝓝 (e w)] h₂ ∘ e.symm := by
      have hcont : ContinuousAt e.symm (e w) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hw_src))
      have h1 : ∀ᶠ y in 𝓝 (e w), h₁ (e.symm y) = h₂ (e.symm y) :=
        hcont.eventually (by rwa [e.left_inv hw_src])
      exact h1
    have hgrad_eq : eucGrad (h₁ ∘ e.symm) (e w) = eucGrad (h₂ ∘ e.symm) (e w) := by
      unfold eucGrad
      rw [hev_e.fderiv_eq]
    rw [hgrad_eq]
  · rfl

end ProductChartCometricAndGradient

/-! ### Closedness of Critical Sets, Slice Regularity & Closed/One-Sided Wall-Barrier ODE Trapping -/

section TrappingAndRegularityHelpers

/-- The critical set `{x : M | IsCriticalPt n g x}` of any `C^∞` function `g` on a smooth
`n`-manifold `M` is closed. -/
lemma isClosed_isCriticalPt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g) :
    IsClosed {x : M | IsCriticalPt n g x} :=
  isClosed_criticalPoints (hg.of_le (by norm_num))

/-- Horizontal slice map `P → CappedInterior U` at fixed height `t₀ ∈ Ioo 0 1` is `C^∞`. -/
private lemma contMDiff_horizontalSlice_bottom
    {P : Type} [MetricSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (t₀ : unitInterval) (ht₀ : 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞
      (fun x : P => (⟨⟨(x, t₀), Or.inl (Subtype.mk_lt_mk.mpr ht₀.2)⟩, ht₀⟩ : CappedInterior U)) := by
  rw [contMDiff_iff]
  refine ⟨((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _, fun x y => ?_⟩
  let eP := chartAt Euc4 x
  let eY := chartAt Euc4 y.1.1.1
  have hcomp : ContDiffOn ℝ ∞ (eY ∘ eP.symm) (eP.symm ≫ₕ eY).source := by
    have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, Euc4)))
      (chart_mem_atlas Euc4 x) (chart_mem_atlas Euc4 y.1.1.1)
    simpa [contDiffPregroupoid, Function.comp_def] using hc.1
  have hcd : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4ProdRealIsoEuc5 ((eY ∘ eP.symm) z, (t₀ : ℝ)))
      (eP.symm ≫ₕ eY).source :=
    euc4ProdRealIsoEuc5.contDiff.comp_contDiffOn (hcomp.prodMk contDiffOn_const)
  refine (hcd.mono ?_).congr ?_
  · intro z hz
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_source,
      Set.mem_inter_iff, Set.mem_preimage] at hz
    refine ⟨hz.1.2, ?_⟩
    change eP.symm z ∈ eY.source
    simpa [mkCappedInteriorChart_source, eY] using hz.2
  · intro z _
    rfl

/-- Regularity on `M₀ = P` propagates to `CappedInterior U` across the `t`-independent collar `V₀'`. -/
lemma not_isCriticalPt_interior_of_bottom_collar
    {P : Type} [MetricSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {V₀' : Set (CappedCylinder U)}
    (hV₀'_open : IsOpen V₀')
    (hr_indep_bot : ∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1))
    (hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {w : CappedInterior U} (hw : w.1 ∈ V₀')
    (hreg₀ : ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) w.1.1.1) :
    ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val : CappedInterior U → ℝ) w := by
  let slice : P → CappedInterior U := fun x =>
    ⟨⟨(x, w.1.1.2), Or.inl (Subtype.mk_lt_mk.mpr w.2.2)⟩, w.2⟩
  have hslice_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ slice :=
    contMDiff_horizontalSlice_bottom w.1.1.2 w.2
  have hslice_w : slice w.1.1.1 = w := Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
  have hev : (r_sm ∘ Subtype.val) ∘ slice =ᶠ[𝓝 w.1.1.1] r_sm ∘ cappedBottom U := by
    have hopen : IsOpen (slice ⁻¹' (Subtype.val ⁻¹' V₀')) :=
      (hV₀'_open.preimage continuous_subtype_val).preimage hslice_sm.continuous
    filter_upwards [hopen.mem_nhds (by change (slice w.1.1.1).1 ∈ V₀'; rwa [hslice_w])] with x hx
    exact hr_indep_bot (slice x).1 hx
  intro hcrit
  apply hreg₀
  rw [← mfderivReal_eq_zero_iff, ← mfderivReal_congr_of_eventuallyEq (n := 4) hev,
    mfderivReal_eq_zero_iff]
  unfold IsCriticalPt at hcrit ⊢
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc4)) (I' := 𝓘(ℝ, Euc 5)) (I'' := 𝓘(ℝ, ℝ))
    w.1.1.1 ((hr_int_sm (slice w.1.1.1)).mdifferentiableAt (by simp))
    ((hslice_sm w.1.1.1).mdifferentiableAt (by simp))
  rw [hcomp, hslice_w, hcrit, ContinuousLinearMap.zero_comp]

/-- Regularity on `M₁ = U` propagates to `CappedInterior U` across the `t`-independent collar `V₁'`. -/
lemma not_isCriticalPt_interior_of_top_collar
    {P : Type} [MetricSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) {r_sm : CappedCylinder U → ℝ} {V₁' : Set (CappedCylinder U)}
    (hV₁'_open : IsOpen V₁')
    (hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩))
    (hr_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {w : CappedInterior U} (hw : w.1 ∈ V₁') (hwU : w.1.1.1 ∈ U)
    (hreg₁ : ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v))
      ⟨w.1.1.1, hwU⟩) :
    ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val : CappedInterior U → ℝ) w := by
  let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
  let slice : Uopen → CappedInterior U := fun v =>
    ⟨⟨(v.1, w.1.1.2), Or.inl (Subtype.mk_lt_mk.mpr w.2.2)⟩, w.2⟩
  have hslice_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ slice :=
    (contMDiff_horizontalSlice_bottom w.1.1.2 w.2).comp contMDiff_subtype_val
  let u₀ : Uopen := ⟨w.1.1.1, hwU⟩
  have hslice_w : slice u₀ = w := Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
  have hev : (r_sm ∘ Subtype.val) ∘ slice =ᶠ[𝓝 u₀]
      fun v : Uopen => r_sm (cappedTop U v) := by
    have hopen : IsOpen (slice ⁻¹' (Subtype.val ⁻¹' V₁')) :=
      (hV₁'_open.preimage continuous_subtype_val).preimage hslice_sm.continuous
    filter_upwards [hopen.mem_nhds (by change (slice u₀).1 ∈ V₁'; rwa [hslice_w])] with v hv
    exact hr_indep_top (slice v).1 hv v.2
  intro hcrit
  apply hreg₁
  change IsCriticalPt 4 (fun v : Uopen => r_sm (cappedTop U v)) u₀
  rw [← mfderivReal_eq_zero_iff, ← mfderivReal_congr_of_eventuallyEq (n := 4) hev,
    mfderivReal_eq_zero_iff]
  unfold IsCriticalPt at hcrit ⊢
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc4)) (I' := 𝓘(ℝ, Euc 5)) (I'' := 𝓘(ℝ, ℝ))
    u₀ ((hr_int_sm (slice u₀)).mdifferentiableAt (by simp))
    ((hslice_sm u₀).mdifferentiableAt (by simp))
  rw [hcomp, hslice_w, hcrit, ContinuousLinearMap.zero_comp]

/-- **Closed-Chamber Wall-Barrier ODE Trapping Theorem**:
If `g 0 ∈ Set.Icc a b` (`a < b`) with strict inward derivatives on collars `Ioo (a - η) (a + η)`
and `Ioo (b - η) (b + η)`, then `g τ ∈ Set.Icc a b` for ALL `τ ≥ 0` (and `g τ ∈ Set.Ioo a b` for
all `τ > 0`)! -/
theorem wall_barrier_ode_trapping_Icc {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 ∈ Set.Icc a b)
    (hleft : ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Ioo (a - η) (a + η) → 0 < deriv g τ)
    (hright : ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Ioo (b - η) (b + η) → deriv g τ < 0) :
    ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Icc a b := by
  have hIoo_step : ∀ t₀ : ℝ, 0 ≤ t₀ → g t₀ ∈ Set.Ioo a b →
      ∀ τ : ℝ, t₀ ≤ τ → g τ ∈ Set.Ioo a b := by
    intro t₀ ht₀ hg_t₀ τ hτ
    let g_shift : ℝ → ℝ := fun s => g (s + t₀)
    have hshift_deriv : ∀ s, deriv g_shift s = deriv g (s + t₀) := fun s => by
      have h1 : HasDerivAt (fun u : ℝ => u + t₀) 1 s := by
        simpa using (hasDerivAt_id s).add_const t₀
      have h2 := (hg_diff (s + t₀)).hasDerivAt.comp s h1
      simpa [g_shift, Function.comp_def] using h2.deriv
    have hres := wall_barrier_ode_trapping hη
      (hg_cont.comp (continuous_id.add continuous_const))
      (hg_diff.comp (differentiable_id.add (differentiable_const t₀)))
      (by simpa [g_shift] using hg_t₀)
      (fun s hs hmem => by
        have hmem' : a < g (s + t₀) ∧ g (s + t₀) < a + η := hmem
        change 0 ≤ deriv g_shift s
        rw [hshift_deriv s]
        exact (hleft (s + t₀) (by linarith) ⟨by linarith [hmem'.1], hmem'.2⟩).le)
      (fun s hs hmem => by
        have hmem' : b - η < g (s + t₀) ∧ g (s + t₀) < b := hmem
        change deriv g_shift s ≤ 0
        rw [hshift_deriv s]
        exact (hright (s + t₀) (by linarith) ⟨hmem'.1, by linarith [hmem'.2]⟩).le)
      (τ - t₀) (by linarith)
    simpa [g_shift, sub_add_cancel] using hres
  rcases eq_or_lt_of_le hg0.1 with ha | ha
  · -- `g 0 = a`: strictly increasing near `0`, immediately enters `Ioo a b`.
    have hopen : IsOpen {s : ℝ | g s ∈ Set.Ioo (a - η) (min b (a + η))} :=
      isOpen_Ioo.preimage hg_cont
    have h0_mem : (0 : ℝ) ∈ {s : ℝ | g s ∈ Set.Ioo (a - η) (min b (a + η))} := by
      change g 0 ∈ Set.Ioo (a - η) (min b (a + η))
      rw [← ha]
      exact ⟨by linarith, lt_min hab (by linarith)⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
    have hmono : StrictMonoOn g (Set.Icc 0 (ε / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (ε / 2)) hg_cont.continuousOn fun s hs => ?_
      rw [interior_Icc] at hs
      have hs_ball : s ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
      have hgs := hε_sub hs_ball
      exact hleft s hs.1.le ⟨hgs.1, lt_of_lt_of_le hgs.2 (min_le_right _ _)⟩
    intro τ hτ0
    rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
    · exact hg0
    · by_cases hle : τ ≤ ε / 2
      · have hgt : g 0 < g τ := hmono ⟨le_rfl, by linarith⟩ ⟨hτ0, hle⟩ hτ_pos
        have hball : τ ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; linarith
        exact ⟨by linarith, le_of_lt (lt_of_lt_of_le (hε_sub hball).2 (min_le_left _ _))⟩
      · have hε2_in : g (ε / 2) ∈ Set.Ioo a b := by
          have hgt : g 0 < g (ε / 2) := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (half_pos hε_pos)
          have hball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]; linarith
          exact ⟨by linarith, lt_of_lt_of_le (hε_sub hball).2 (min_le_left _ _)⟩
        exact Ioo_subset_Icc_self (hIoo_step (ε / 2) (by linarith) hε2_in τ (not_le.mp hle).le)
  · rcases eq_or_lt_of_le hg0.2 with hb | hb
    · -- `g 0 = b`: strictly decreasing near `0`, immediately enters `Ioo a b`.
      have hopen : IsOpen {s : ℝ | g s ∈ Set.Ioo (max a (b - η)) (b + η)} :=
        isOpen_Ioo.preimage hg_cont
      have h0_mem : (0 : ℝ) ∈ {s : ℝ | g s ∈ Set.Ioo (max a (b - η)) (b + η)} := by
        change g 0 ∈ Set.Ioo (max a (b - η)) (b + η)
        rw [hb]
        exact ⟨max_lt hab (by linarith), by linarith⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
      have hanti : StrictAntiOn g (Set.Icc 0 (ε / 2)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 (ε / 2)) hg_cont.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs
        have hs_ball : s ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
        have hgs := hε_sub hs_ball
        exact hright s hs.1.le ⟨lt_of_le_of_lt (le_max_right _ _) hgs.1, hgs.2⟩
      intro τ hτ0
      rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
      · exact hg0
      · by_cases hle : τ ≤ ε / 2
        · have hlt : g τ < g 0 := hanti ⟨le_rfl, by linarith⟩ ⟨hτ0, hle⟩ hτ_pos
          have hball : τ ∈ Metric.ball (0 : ℝ) ε := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; linarith
          exact ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) (hε_sub hball).1), by linarith⟩
        · have hε2_in : g (ε / 2) ∈ Set.Ioo a b := by
            have hlt : g (ε / 2) < g 0 := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (half_pos hε_pos)
            have hball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]; linarith
            exact ⟨lt_of_le_of_lt (le_max_left _ _) (hε_sub hball).1, by linarith⟩
          exact Ioo_subset_Icc_self (hIoo_step (ε / 2) (by linarith) hε2_in τ (not_le.mp hle).le)
    · intro τ hτ0
      exact Ioo_subset_Icc_self (hIoo_step 0 le_rfl ⟨ha, hb⟩ τ hτ0)

/-- **One-Sided Upper-Barrier ODE Trapping Theorem**:
If `g 0 ≤ b` and `deriv g τ < 0` whenever `g τ ∈ Ioo (b - η) (b + η)`, then `g τ ≤ b` for ALL
`τ ≥ 0`! -/
theorem wall_barrier_ode_trapping_Iic {b η : ℝ} (hη : 0 < η)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 ≤ b)
    (hright : ∀ τ : ℝ, 0 ≤ τ → g τ ∈ Set.Ioo (b - η) (b + η) → deriv g τ < 0) :
    ∀ τ : ℝ, 0 ≤ τ → g τ ≤ b := by
  have hlt_case : ∀ t₀ : ℝ, 0 ≤ t₀ → g t₀ < b → ∀ τ : ℝ, t₀ ≤ τ → g τ < b := by
    intro t₀ ht₀ hgt₀
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨T, hTge, hT_out⟩
    let S : Set ℝ := {τ : ℝ | t₀ ≤ τ ∧ b ≤ g τ}
    have hS_ne : S.Nonempty := ⟨T, hTge, hT_out⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ h => h.1⟩
    have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const hg_cont)
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_gt : t₀ < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos
      · exfalso; linarith [h0 ▸ htstar_mem.2]
      · exact hpos
    have hbefore : ∀ τ : ℝ, t₀ ≤ τ → τ < tstar → g τ < b := by
      intro τ hτge hτlt
      by_contra hout
      have hle : tstar ≤ τ := csInf_le hS_bdd ⟨hτge, not_lt.mp hout⟩
      linarith
    have hgt_le : g tstar ≤ b := by
      have htend : Tendsto (fun n : ℕ => tstar - (tstar - t₀) / (n + 2 : ℝ)) atTop (𝓝 tstar) := by
        have h0 : Tendsto (fun n : ℕ => (tstar - t₀) / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      refine isClosed_Iic.mem_of_tendsto ((hg_cont.continuousAt).tendsto.comp htend)
        (Eventually.of_forall fun n => ?_)
      have hdiv_pos : 0 < (tstar - t₀) / (n + 2 : ℝ) :=
        div_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hdiv_le : (tstar - t₀) / (n + 2 : ℝ) ≤ tstar - t₀ := by
        rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (hbefore (tstar - (tstar - t₀) / (n + 2 : ℝ)) (by linarith) (by linarith)).le
    have hgt_eq : g tstar = b := le_antisymm hgt_le htstar_mem.2
    have hopen : IsOpen {τ : ℝ | b - η < g τ} := isOpen_lt continuous_const hg_cont
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen tstar (by change b - η < g tstar; linarith)
    let t₁ : ℝ := max t₀ (tstar - δ / 2)
    have ht₁_ge : t₀ ≤ t₁ := le_max_left _ _
    have ht₁_lt : t₁ < tstar := max_lt htstar_gt (by linarith)
    have hanti : AntitoneOn g (Set.Icc t₁ tstar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ tstar) hg_cont.continuousOn
        hg_diff.differentiableOn fun τ hτ => ?_
      rw [interior_Icc] at hτ
      have hτ_ball : τ ∈ Metric.ball tstar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : tstar - δ / 2 ≤ t₁ := le_max_right _ _
        constructor <;> linarith [hτ.1, hτ.2]
      have hlt_b : g τ < b := hbefore τ (le_trans ht₁_ge hτ.1.le) hτ.2
      exact (hright τ (le_trans ht₀ (le_trans ht₁_ge hτ.1.le))
        ⟨hδ_sub hτ_ball, by linarith⟩).le
    have hge : g tstar ≤ g t₁ := hanti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
    have hlt : g t₁ < b := hbefore t₁ ht₁_ge ht₁_lt
    linarith
  rcases eq_or_lt_of_le hg0 with hb | hlt
  · have hopen : IsOpen {s : ℝ | g s ∈ Set.Ioo (b - η) (b + η)} := isOpen_Ioo.preimage hg_cont
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen 0
      (by change g 0 ∈ Set.Ioo (b - η) (b + η); rw [hb]; exact ⟨by linarith, by linarith⟩)
    have hanti : StrictAntiOn g (Set.Icc 0 (ε / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 (ε / 2)) hg_cont.continuousOn fun s hs => ?_
      rw [interior_Icc] at hs
      have hs_ball : s ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
      exact hright s hs.1.le (hε_sub hs_ball)
    intro τ hτ0
    rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
    · exact hg0
    · by_cases hle : τ ≤ ε / 2
      · exact (lt_of_lt_of_le (hanti ⟨le_rfl, by linarith⟩ ⟨hτ0, hle⟩ hτ_pos) hg0).le
      · have hε2_lt : g (ε / 2) < b := by
          have h1 := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (half_pos hε_pos)
          linarith
        exact (hlt_case (ε / 2) (by linarith) hε2_lt τ (not_le.mp hle).le).le
  · intro τ hτ0
    exact (hlt_case 0 le_rfl hlt τ hτ0).le

end TrappingAndRegularityHelpers

/-! ### Part 3 Main Theorem — Unconditional Oscillating Wall-Trapped Morse Function & Compact 3-Slab Gradient Trapping -/

section MainWallTrappedGradientTheorem

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Helper: if `r_sm` is continuous and proper on `CappedCylinder U` and `V` is an open
neighborhood of `M₀ ∪ M₁`, then `{w : CappedInterior U | a ≤ r_sm w.1 ∧ r_sm w.1 ≤ b ∧ w.1 ∉ V}`
is compact in `CappedInterior U`. -/
private lemma isCompact_interior_slab_diff_collar
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {V : Set (CappedCylinder U)}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hV_open : IsOpen V) (hV_bdry : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V)
    (a b : ℝ) :
    IsCompact {w : CappedInterior U | a ≤ r_sm w.1 ∧ r_sm w.1 ≤ b ∧ w.1 ∉ V} := by
  have hslab_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b) :=
    isCompact_slab_of_tendsto_atTop hr_cont hr_prop a b
  have hdiff_cpt : IsCompact (r_sm ⁻¹' Set.Icc a b \ V) := hslab_cpt.diff hV_open
  rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
  have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
      {w : CappedInterior U | a ≤ r_sm w.1 ∧ r_sm w.1 ≤ b ∧ w.1 ∉ V} =
      r_sm ⁻¹' Set.Icc a b \ V := by
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hz_int : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]
        intro hm
        exact h3 (hV_bdry hm)
      exact ⟨⟨z, hz_int⟩, ⟨h1, h2, h3⟩, rfl⟩
  rw [himg]
  exact hdiff_cpt

/-- Helper: given a continuous `g : X → ℝ` on a compact set `K` with `g x ≠ c` everywhere on `K`,
there exists `δ > 0` (`δ ≤ δ_max`) such that `|g x - c| ≥ δ` on `K`. -/
private lemma exists_pos_gap_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ} (hg : Continuous g) {c δ_max : ℝ}
    (hδ_max : 0 < δ_max) (hne : ∀ x ∈ K, g x ≠ c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_max ∧ ∀ x ∈ K, δ ≤ |g x - c| := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨δ_max, hδ_max, le_rfl, fun _ hx => False.elim hx⟩
  · have hcont : Continuous (fun x => |g x - c|) := continuous_abs.comp (hg.sub continuous_const)
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hpos : 0 < |g x₀ - c| := abs_pos.mpr (sub_ne_zero.mpr (hne x₀ hx₀K))
    refine ⟨min δ_max |g x₀ - c|, lt_min hδ_max hpos, min_le_left _ _, fun x hx => ?_⟩
    exact (min_le_right _ _).trans (hx₀_min hx)

/-- **Part 3 — Unconditional Oscillating Wall-Trapped Smooth Morse Function & Global Compact 3-Slab
Gradient Trapping on `CappedCylinder U`** (Freedman–Quinn §§7.6–7.7, Milnor Ch. 3–4, Quinn §6.3):

Given ONLY a smooth metrizable second-countable locally compact 4-manifold `P`, open `U ⊆ P` with
`eU : U ≃ₜ Euc4`, `D : CappedProperEndData U`, ANY `ProperControlMapWitness` `Wctrl`, and ANY cut
centers `a : ℕ → ℝ` (`a k + 1 / 2 ≤ a (k + 1)`), unconditionally constructs:
- a `C^∞` proper collar-independent control map `r_sm : CappedCylinder U → ℝ` (`< 1 / 8` from `Wctrl.r`),
- strictly increasing simultaneously 3-manifold-regular cuts `slabCut : ℕ → ℝ`
  (`slabCut k ∈ Ioo (a k - 1 / 4) (a k + 1 / 4)`, uniform spacing `≥ 1 / 4`) with compact walls,
  chambers, and sublevels,
- a **genuine `C^∞` proper-collar Morse cobordism function `F_morse : CappedCylinder U → [0, 1]`**
  with `F_morse = 0` on `M₀`, `F_morse = 1` on `M₁`, `0 < F_morse < 1` on `CappedInterior U`,
  `F_morse ≤ 3 / 4` on `(P \ U) × [0, 1)`, pairwise distinct critical values, finitely many critical
  points in every compact sublevel `r_sm ≤ slabCut k`, and **ZERO critical points** on disjoint open
  collars `V₀'' ⊇ M₀`, `V₁'' ⊇ M₁` AND on every wall collar `|r_sm - slabCut k| < δ_wall k`,
- a **globally `C^∞` gradient-like vector field `X_trap : SmoothVectorField 5 (CappedInterior U)`**
  satisfying:
  1. `0 ≤ X_trap.lieDeriv (F_morse ∘ Subtype.val) w` everywhere, and
     `0 < X_trap.lieDeriv (F_morse ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val) w`,
  2. strict alternating wall-collar signs (`0 < X_trap.lieDeriv r_sm` on even wall collars,
     `X_trap.lieDeriv r_sm < 0` on odd wall collars),
  3. **Open-Chamber Trajectory Trapping**:
     - every upward integral curve of `X_trap` starting in `r_sm⁻¹(Ioo (slabCut (2k)) (slabCut (2k+1)))`
       stays inside `r_sm⁻¹(Ioo (slabCut (2k)) (slabCut (2k+1)))` for ALL `τ ≥ 0`,
     - every downward integral curve of `X_trap.neg` starting in `r_sm⁻¹(Ioo (slabCut (2k+1)) (slabCut (2k+2)))`
       stays inside `r_sm⁻¹(Ioo (slabCut (2k+1)) (slabCut (2k+2)))` for ALL `τ ≥ 0`,
  4. **Global Compact 3-Slab Trajectory Trapping (BOTH upward and downward, EVERY slab `m`)**:
     - for every `m ≥ 1`, BOTH upward (`X_trap`) and downward (`X_trap.neg`) integral curves
       starting in `r_sm⁻¹(Icc (slabCut m) (slabCut (m + 1)))` stay in the compact 3-slab window
       `r_sm⁻¹(Icc (slabCut (m - 1)) (slabCut (m + 2)))` for ALL `τ ≥ 0`,
     - for every `m : ℕ` (including `m = 0`), BOTH upward (`X_trap`) and downward (`X_trap.neg`)
       integral curves starting in `r_sm⁻¹(Iic (slabCut (m + 1)))` stay in the compact sublevel
       `r_sm⁻¹(Iic (slabCut (m + 2)))` for ALL `τ ≥ 0`! -/
theorem exists_wall_trapped_gradient_on_cappedCylinder
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {a : ℕ → ℝ} (ha_step : ∀ k : ℕ, a k + 1 / 2 ≤ a (k + 1)) :
    let _ := cappedChartedSpace hU
    ∃ (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (F_morse : CappedCylinder U → ℝ)
      (V₀'' V₁'' : Set (CappedCylinder U))
      (X_trap : SmoothVectorField 5 (CappedInterior U)) (δ_wall : ℕ → ℝ),
      -- Control map & simultaneous regular walls
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo (a k - 1 / 4) (a k + 1 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' {slabCut k})) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Icc (slabCut k) (slabCut (k + 1)))) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Iic (slabCut k))) ∧
      -- Oscillating wall-trapped smooth Morse cobordism function
      ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F_morse ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀'' ∧ IsOpen V₁'' ∧ Disjoint V₀'' V₁'' ∧
      Set.range (cappedBottom U) ⊆ V₀'' ∧
      Set.range (cappedTop U) ⊆ V₁'' ∧
      V₁'' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      (∀ x : P, F_morse (cappedBottom U x) = 0) ∧
      (∀ u : U, F_morse (cappedTop U u) = 1) ∧
      (∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1) ∧
      (∀ w : CappedCylinder U, w.1.1 ∉ U → F_morse w ≤ 3 / 4) ∧
      IsMorse 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (F_morse ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w} ∧
      (∀ w : CappedInterior U, w.1 ∈ V₀'' ∪ V₁'' → ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val) w) ∧
      (∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite) ∧
      -- Global gradient-like property & alternating wall-collar signs
      (∀ k : ℕ, 0 < δ_wall k) ∧
      (∀ w : CappedInterior U, 0 ≤ X_trap.lieDeriv (F_morse ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U,
        0 < X_trap.lieDeriv (F_morse ∘ Subtype.val) w ↔
          ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (w : CappedInterior U),
        |r_sm w.1 - slabCut (2 * k)| < δ_wall (2 * k) →
          0 < X_trap.lieDeriv (r_sm ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (w : CappedInterior U),
        |r_sm w.1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) →
          X_trap.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      -- Open-chamber integral curve trapping (upward & downward)
      (∀ (k : ℕ) (γ : ℝ → CappedInterior U),
        X_trap.IsIntegralCurve γ Set.univ →
        r_sm (γ 0).1 ∈ Set.Ioo (slabCut (2 * k)) (slabCut (2 * k + 1)) →
        ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ∈ Set.Ioo (slabCut (2 * k)) (slabCut (2 * k + 1))) ∧
      (∀ (k : ℕ) (γ : ℝ → CappedInterior U),
        X_trap.neg.IsIntegralCurve γ Set.univ →
        r_sm (γ 0).1 ∈ Set.Ioo (slabCut (2 * k + 1)) (slabCut (2 * k + 2)) →
        ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ∈ Set.Ioo (slabCut (2 * k + 1)) (slabCut (2 * k + 2))) ∧
      -- Global compact 3-slab trajectory trapping (both upward & downward, every slab)
      (∀ (m : ℕ), 1 ≤ m → ∀ (γ : ℝ → CappedInterior U),
        (X_trap.IsIntegralCurve γ Set.univ ∨ X_trap.neg.IsIntegralCurve γ Set.univ) →
        r_sm (γ 0).1 ∈ Set.Icc (slabCut m) (slabCut (m + 1)) →
        ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ∈ Set.Icc (slabCut (m - 1)) (slabCut (m + 2))) ∧
      (∀ (m : ℕ) (γ : ℝ → CappedInterior U),
        (X_trap.IsIntegralCurve γ Set.univ ∨ X_trap.neg.IsIntegralCurve γ Set.univ) →
        r_sm (γ 0).1 ≤ slabCut (m + 1) →
        ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ≤ slabCut (m + 2)) := by
  classical
  intro _
  -- Step 1: Collar-independent control map, proper-collar Morse function, simultaneous regular cuts.
  obtain ⟨r_sm, slabCut, f, V₀', V₁', hr_cyl, hr_int, hr_close, hr_prop,
    hf_cyl, hf_int, hV₀'_open, hV₁'_open, hV₀₁'_disj, hM₀_V₀', hM₁_V₁', hV₁'_O₁,
    hf_bot, hf_top, hf_collar, hf_offU, hf_bounds, _, _, _,
    hr_indep_bot, hr_indep_top, hslab_mono, hslab_Ioo, hslab_step,
    hreg_int, hreg_bot, hreg_top, hwall_cpt, hch_cpt, hsub_cpt⟩ :=
    exists_collar_independent_regular_walls_cappedCylinder hU D eU Wctrl ha_step
  have hr_cont : Continuous r_sm := hr_cyl.continuous
  have hf_cont : Continuous f := hf_cyl.continuous
  -- Step 2: Global smooth partition of unity `ρ` subordinate to the product-chart atlas of `CappedInterior U`.
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Euc 5))
      (M := CappedInterior U) isClosed_univ
      (fun i : CappedInterior U => (chartAt (Euc 5) i).source)
      (fun i => (chartAt (Euc 5) i).open_source)
      (fun w _ => Set.mem_iUnion.mpr ⟨w, mem_chart_source (Euc 5) w⟩)
  let g_fr : CappedInterior U → ℝ := productCometric ρ hρ_sub (f ∘ Subtype.val) hf_int (r_sm ∘ Subtype.val)
  let g_rr : CappedInterior U → ℝ := productCometric ρ hρ_sub (r_sm ∘ Subtype.val) hr_int (r_sm ∘ Subtype.val)
  have hg_fr_cont : Continuous g_fr :=
    ((productChartGradVF ρ hρ_sub (f ∘ Subtype.val) hf_int).contMDiff_lieDeriv hr_int).continuous
  have hg_rr_cont : Continuous g_rr :=
    ((productChartGradVF ρ hρ_sub (r_sm ∘ Subtype.val) hr_int).contMDiff_lieDeriv hr_int).continuous
  -- Step 3: Choose per-wall positive slopes `L k > 0` dominating `|g_fr|` on compact `K_k = Wall_k \ (V₀' ∪ V₁')`.
  have hpick_L : ∀ k : ℕ, ∃ L_k : ℝ, 0 < L_k ∧
      ∀ w : CappedInterior U, r_sm w.1 = slabCut k → w.1 ∉ V₀' ∪ V₁' →
        |g_fr w| < L_k * ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w) := by
    intro k
    let K_k : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k ∧ w.1 ∉ V₀' ∪ V₁'}
    have hKk_cpt : IsCompact K_k :=
      isCompact_interior_slab_diff_collar hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k) (slabCut k)
    rcases K_k.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, zero_lt_one, fun w hrw hnot => ?_⟩
      have hmem : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      rw [hKe] at hmem
      exact False.elim hmem
    · let denom : CappedInterior U → ℝ := fun w => (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w
      have hdenom_cont : Continuous denom :=
        ((continuous_const.mul (hf_cont.comp continuous_subtype_val)).mul
          (continuous_const.sub (hf_cont.comp continuous_subtype_val))).mul hg_rr_cont
      obtain ⟨w_min, hw_min_K, hw_min_le⟩ := hKk_cpt.exists_isMinOn hKne hdenom_cont.continuousOn
      obtain ⟨w_max, _, hw_max_ge⟩ :=
        hKk_cpt.exists_isMaxOn hKne (continuous_abs.comp hg_fr_cont).continuousOn
      have hc_pos : 0 < denom w_min := by
        have hfb := hf_bounds w_min
        have hreq : r_sm w_min.1 = slabCut k := le_antisymm hw_min_K.2.1 hw_min_K.1
        have hgrr_pos : 0 < g_rr w_min :=
          (productCometric_self_pos_iff ρ hρ_sub hr_int w_min).mpr (hreg_int k w_min hreq)
        dsimp [denom]
        have h1 : 0 < f w_min.1 * (1 - f w_min.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2)
        nlinarith
      let c_k : ℝ := denom w_min
      let M_k : ℝ := |g_fr w_max|
      have hMk_nn : 0 ≤ M_k := abs_nonneg _
      let L_k : ℝ := M_k / c_k + 1
      have hLk_pos : 0 < L_k := by dsimp [L_k]; positivity
      refine ⟨L_k, hLk_pos, fun w hrw hnot => ?_⟩
      have hwK : w ∈ K_k := ⟨hrw.ge, hrw.le, hnot⟩
      have h1 : |g_fr w| ≤ M_k := hw_max_ge hwK
      have h2 : c_k ≤ denom w := hw_min_le hwK
      have h3 : L_k * c_k = M_k + c_k := by
        dsimp [L_k]
        rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', one_mul]
      have h4 : L_k * c_k ≤ L_k * denom w := mul_le_mul_of_nonneg_left h2 hLk_pos.le
      change |g_fr w| < L_k * denom w
      linarith
  choose L hL_pos hL_dom using hpick_L
  -- Step 4: Build alternating wall-slope profile `β`, oscillating function `F`, and gradient `X_raw`.
  obtain ⟨β, η, hβ_cd, hβ_Icc, hη_spec, hβ_zero, hβ_even, hβ_odd, hβ'_even, hβ'_odd⟩ :=
    exists_alternating_wall_slope_profile hslab_step hL_pos
  let F : CappedCylinder U → ℝ := oscillatingCobordismFun f r_sm β
  have hF_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F :=
    contMDiff_oscillatingCobordismFun_cylinder hU hf_cyl hr_cyl hβ_cd
  have hF_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ) :=
    contMDiff_oscillatingCobordismFun_interior hf_int hr_int hβ_cd
  let X_raw : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F ∘ Subtype.val) hF_int
  have hXraw_r_cont : Continuous (X_raw.lieDeriv (r_sm ∘ Subtype.val)) :=
    (X_raw.contMDiff_lieDeriv hr_int).continuous
  have hXraw_r_eq : ∀ w : CappedInterior U,
      X_raw.lieDeriv (r_sm ∘ Subtype.val) w =
        (1 + (1 / 4 : ℝ) * (1 - 2 * f w.1) * β (r_sm w.1)) * g_fr w +
        ((1 / 4 : ℝ) * f w.1 * (1 - f w.1) * deriv β (r_sm w.1)) * g_rr w := fun w =>
    productCometric_oscillating_r ρ hρ_sub hf_int hr_int hβ_cd w
  -- Step 5: Obtain uniform positive wall-collar widths `δ_raw k < η k` where `X_raw.lieDeriv r_sm`
  -- has strict alternating sign EVERYWHERE in `CappedInterior U`!
  have hwall_collar : ∀ k : ℕ, ∃ d : ℝ, 0 < d ∧ d ≤ η k / 2 ∧
      ∀ w : CappedInterior U, |r_sm w.1 - slabCut k| < d →
        (Even k → 0 < X_raw.lieDeriv (r_sm ∘ Subtype.val) w) ∧
        (Odd k → X_raw.lieDeriv (r_sm ∘ Subtype.val) w < 0) := by
    intro k
    have hηk_pos : 0 < η k := (hη_spec k).1
    -- Region 1 (Interior away from `V₀' ∪ V₁'`): compact slab `S_int`.
    let S_int : Set (CappedInterior U) :=
      {w : CappedInterior U | slabCut k - η k ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut k + η k ∧
        w.1 ∉ V₀' ∪ V₁'}
    have hSint_cpt : IsCompact S_int :=
      isCompact_interior_slab_diff_collar hr_cont hr_prop (hV₀'_open.union hV₁'_open)
        (Set.union_subset_union hM₀_V₀' hM₁_V₁') (slabCut k - η k) (slabCut k + η k)
    let Bad_int : Set (CappedInterior U) :=
      if Even k then
        S_int ∩ {w : CappedInterior U | X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0}
      else
        S_int ∩ {w : CappedInterior U | 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w}
    have hBad_int_cpt : IsCompact Bad_int := by
      dsimp [Bad_int]
      split_ifs
      · exact hSint_cpt.inter_right (isClosed_le hXraw_r_cont continuous_const)
      · exact hSint_cpt.inter_right (isClosed_le continuous_const hXraw_r_cont)
    have hBad_int_ne : ∀ w ∈ Bad_int, (r_sm ∘ Subtype.val) w ≠ slabCut k := by
      intro w hw hreq
      change r_sm w.1 = slabCut k at hreq
      have hnot_col : w.1 ∉ V₀' ∪ V₁' := by
        dsimp [Bad_int] at hw; split_ifs at hw <;> exact hw.1.2.2
      have hdom := hL_dom k w hreq hnot_col
      have hβ0 : β (r_sm w.1) = 0 := by rw [hreq]; exact hβ_zero k
      have hmem_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
        rw [hreq]; exact ⟨by linarith, by linarith⟩
      dsimp [Bad_int] at hw
      split_ifs at hw with hev
      · rcases hev with ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hreq hmem_Ioo hdom
        have hd : deriv β (r_sm w.1) = L (2 * m) := hβ'_even m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : -|g_fr w| ≤ g_fr w := neg_abs_le _
        have hle0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w ≤ 0 := hw.2
        linarith
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        rcases hodd with ⟨m, rfl⟩
        have hd : deriv β (r_sm w.1) = -L (2 * m + 1) := hβ'_odd m (r_sm w.1) hmem_Ioo
        have hval := hXraw_r_eq w
        rw [hβ0, mul_zero, add_zero, one_mul, hd] at hval
        have habs_le : g_fr w ≤ |g_fr w| := le_abs_self _
        have hge0 : 0 ≤ X_raw.lieDeriv (r_sm ∘ Subtype.val) w := hw.2
        linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_gap⟩ :=
      exists_pos_gap_on_compact hBad_int_cpt (hr_cont.comp continuous_subtype_val)
        (half_pos hηk_pos) hBad_int_ne
    -- Region 2 (Bottom collar `M₀ = P`): compact critical set `Crit₀`.
    have hK₀_cpt : IsCompact ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedBottom_Icc hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    have hr_bot_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) :=
      hr_cyl.comp (contMDiff_cappedBottom hU)
    let Crit₀ : Set P :=
      ((r_sm ∘ cappedBottom U) ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩
        {x : P | IsCriticalPt 4 (r_sm ∘ cappedBottom U) x}
    have hCrit₀_cpt : IsCompact Crit₀ := hK₀_cpt.inter_right (isClosed_isCriticalPt hr_bot_sm)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hδ₂_gap⟩ :=
      exists_pos_gap_on_compact hCrit₀_cpt hr_bot_sm.continuous (half_pos hηk_pos)
        (fun x hx hreq => hreg_bot k x hreq hx.2)
    -- Region 3 (Top collar `M₁ = U`): compact critical set `Crit₁`.
    let Uopen : TopologicalSpace.Opens P := ⟨U, hU⟩
    let r₁ : Uopen → ℝ := fun v => r_sm (cappedTop U v)
    have hr₁_sm : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ r₁ := hr_cyl.comp (contMDiff_cappedTop hU)
    have hK₁_cpt : IsCompact (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) :=
      isCompact_preimage_cappedTop_Icc hU hr_cont hr_prop (slabCut k - η k) (slabCut k + η k)
    let Crit₁ : Set Uopen :=
      (r₁ ⁻¹' Set.Icc (slabCut k - η k) (slabCut k + η k)) ∩ {v : Uopen | IsCriticalPt 4 r₁ v}
    have hCrit₁_cpt : IsCompact Crit₁ := hK₁_cpt.inter_right (isClosed_isCriticalPt hr₁_sm)
    obtain ⟨δ₃, hδ₃_pos, hδ₃_le, hδ₃_gap⟩ :=
      exists_pos_gap_on_compact hCrit₁_cpt hr₁_sm.continuous (half_pos hηk_pos)
        (fun v hv hreq => hreg_top k v hreq hv.2)
    -- Combine `d := min (min δ₁ δ₂) δ₃`!
    let d : ℝ := min (min δ₁ δ₂) δ₃
    have hd_pos : 0 < d := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
    have hd_le : d ≤ η k / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁_le
    refine ⟨d, hd_pos, hd_le, fun w hw_abs => ?_⟩
    have hw_Ioo : r_sm w.1 ∈ Set.Ioo (slabCut k - η k) (slabCut k + η k) := by
      have habs := abs_lt.mp hw_abs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    by_cases hw_col : w.1 ∈ V₀' ∪ V₁'
    · -- Collar point: `g_fr w = 0` identically, and `g_rr w > 0` from boundary Sard regularity!
      have hgfr0 : g_fr w = 0 :=
        productCometric_collar_orthogonal ρ hρ_sub hV₀'_open hV₁'_open hV₁'_O₁
          hf_collar hr_indep_bot hr_indep_top hf_int hr_int w hw_col
      have hreg_w : ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val : CappedInterior U → ℝ) w := by
        rcases hw_col with hw0 | hw1
        · apply not_isCriticalPt_interior_of_bottom_collar hV₀'_open hr_indep_bot hr_int hw0
          intro hcrit₀
          have hr_eq : (r_sm ∘ cappedBottom U) w.1.1.1 = r_sm w.1 := (hr_indep_bot w.1 hw0).symm
          have hmem₀ : w.1.1.1 ∈ Crit₀ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₀⟩
          have hge := hδ₂_gap w.1.1.1 hmem₀
          rw [hr_eq] at hge
          have hd_le2 : d ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        · have hwU : w.1.1.1 ∈ U := (hV₁'_O₁ hw1).2
          apply not_isCriticalPt_interior_of_top_collar hU hV₁'_open hr_indep_top hr_int hw1 hwU
          intro hcrit₁
          have hr_eq : r₁ ⟨w.1.1.1, hwU⟩ = r_sm w.1 := (hr_indep_top w.1 hw1 hwU).symm
          have hmem₁ : (⟨w.1.1.1, hwU⟩ : Uopen) ∈ Crit₁ :=
            ⟨⟨by rw [hr_eq]; linarith [hw_Ioo.1], by rw [hr_eq]; linarith [hw_Ioo.2]⟩, hcrit₁⟩
          have hge := hδ₃_gap ⟨w.1.1.1, hwU⟩ hmem₁
          rw [hr_eq] at hge
          have hd_le3 : d ≤ δ₃ := min_le_right _ _
          linarith
      have hgrr_pos : 0 < g_rr w :=
        (productCometric_self_pos_iff ρ hρ_sub hr_int w).mpr hreg_w
      have hfb := hf_bounds w
      have hprod_pos : 0 < (1 / 4 : ℝ) * f w.1 * (1 - f w.1) * g_rr w := by
        have h1 : 0 < f w.1 * (1 - f w.1) := mul_pos hfb.1 (sub_pos.mpr hfb.2)
        nlinarith
      have hval := hXraw_r_eq w
      rw [hgfr0, mul_zero, zero_add] at hval
      constructor
      · rintro ⟨m, rfl⟩
        have hm2 : m + m = 2 * m := by ring
        rw [hm2] at hw_Ioo
        rw [hval, hβ'_even m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m) := hL_pos (2 * m)
        nlinarith
      · rintro ⟨m, rfl⟩
        rw [hval, hβ'_odd m (r_sm w.1) hw_Ioo]
        have hLm : 0 < L (2 * m + 1) := hL_pos (2 * m + 1)
        nlinarith
    · -- Non-collar point: `w ∈ S_int`, and since `|r_sm w - slabCut k| < d ≤ δ₁`, `w ∉ Bad_int`!
      have hwS : w ∈ S_int := ⟨hw_Ioo.1.le, hw_Ioo.2.le, hw_col⟩
      have hwNotBad : w ∉ Bad_int := fun hbad => by
        have hge : δ₁ ≤ |r_sm w.1 - slabCut k| := hδ₁_gap w hbad
        have hd_le1 : d ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      constructor
      · intro hev
        by_contra hle
        push Not at hle
        apply hwNotBad
        dsimp [Bad_int]
        rw [ite_eq_left hev]
        exact ⟨hwS, hle⟩
      · intro hodd
        have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
        by_contra hge
        push Not at hge
        apply hwNotBad
        dsimp [Bad_int]
        rw [ite_eq_right hnot_ev]
        exact ⟨hwS, hge⟩
  choose δ_raw hδraw_pos hδraw_le hδraw_sign using hwall_collar
  -- Step 6: Relative Morse + distinct-critical-value perturbation locked on end collars & wall collars!
  obtain ⟨V₀_mid, C₀_big, hV₀m_open, hC₀b_closed, hM₀_V₀m, hV₀m_C₀b, hC₀b_V₀'⟩ :=
    exists_nested_collar_between hU (isClosed_range_cappedBottom U) hV₀'_open hM₀_V₀'
  obtain ⟨V₁_mid, C₁_big, hV₁m_open, hC₁b_closed, hM₁_V₁m, hV₁m_C₁b, hC₁b_V₁'⟩ :=
    exists_nested_collar_between hU (isClosed_range_cappedTop U) hV₁'_open hM₁_V₁'
  obtain ⟨V₀'', C₀_small, hV₀''_open, hC₀s_closed, hM₀_V₀'', hV₀''_C₀s, hC₀s_V₀m⟩ :=
    exists_nested_collar_between hU (isClosed_range_cappedBottom U) hV₀m_open hM₀_V₀m
  obtain ⟨V₁'', C₁_small, hV₁''_open, hC₁s_closed, hM₁_V₁'', hV₁''_C₁s, hC₁s_V₁m⟩ :=
    exists_nested_collar_between hU (isClosed_range_cappedTop U) hV₁m_open hM₁_V₁m
  -- Local finiteness of closed wall bands `|r_sm w - slabCut k| ≤ c_k` whenever `c_k ≤ 1 / 16`.
  have hband_locfin : ∀ (c : ℕ → ℝ), (∀ k, c k ≤ 1 / 16) →
      LocallyFinite (fun k : ℕ => {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ c k}) := by
    intro c hc w
    let W_w : Set (CappedInterior U) := {z : CappedInterior U | |r_sm z.1 - r_sm w.1| < 1 / 32}
    have hWw_open : IsOpen W_w :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    refine ⟨W_w, hWw_open.mem_nhds (by change |r_sm w.1 - r_sm w.1| < 1 / 32; norm_num), ?_⟩
    -- At most ONE `k` can meet `W_w`!
    have hsub : {k : ℕ | ({z : CappedInterior U | |r_sm z.1 - slabCut k| ≤ c k} ∩ W_w).Nonempty}.Subsingleton := by
      rintro j ⟨z₁, hz₁_b, hz₁_W⟩ k ⟨z₂, hz₂_b, hz₂_W⟩
      by_contra hne
      have hge := abs_sub_ge_quarter_of_step hslab_step hne
      have htri : |slabCut k - slabCut j| ≤
          |slabCut k - r_sm z₂.1| + |r_sm z₂.1 - r_sm w.1| +
            |r_sm w.1 - r_sm z₁.1| + |r_sm z₁.1 - slabCut j| := by
        have ha1 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) + (r_sm w.1 - r_sm z₁.1))
          (r_sm z₁.1 - slabCut j)
        have ha2 := abs_add_le
          ((slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1))
          (r_sm w.1 - r_sm z₁.1)
        have ha3 := abs_add_le (slabCut k - r_sm z₂.1) (r_sm z₂.1 - r_sm w.1)
        have hEq : (slabCut k - r_sm z₂.1) + (r_sm z₂.1 - r_sm w.1) +
            (r_sm w.1 - r_sm z₁.1) + (r_sm z₁.1 - slabCut j) = slabCut k - slabCut j := by ring
        rw [hEq] at ha1
        linarith
      rw [abs_sub_comm (slabCut k) (r_sm z₂.1), abs_sub_comm (r_sm w.1) (r_sm z₁.1)] at htri
      have h1 : |r_sm z₁.1 - slabCut j| ≤ c j := hz₁_b
      have h2 : |r_sm z₂.1 - slabCut k| ≤ c k := hz₂_b
      have h3 : |r_sm z₁.1 - r_sm w.1| < 1 / 32 := hz₁_W
      have h4 : |r_sm z₂.1 - r_sm w.1| < 1 / 32 := hz₂_W
      linarith [hc j, hc k]
    exact hsub.finite
  have hδraw_lt16 : ∀ k, δ_raw k ≤ 1 / 16 := fun k => by
    have h1 := (hη_spec k).2
    have h2 := hδraw_le k
    linarith
  -- Regular open region `U_reg` where `F` has ZERO critical points.
  let U_reg : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀' ∪ V₁')) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < δ_raw k}
  have hUreg_open : IsOpen U_reg :=
    ((hV₀'_open.union hV₁'_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hF_no_crit_Ureg : ∀ w ∈ U_reg, ¬ IsCriticalPt 5 (F ∘ Subtype.val : CappedInterior U → ℝ) w := by
    rintro w (hw_col | hw_wall)
    · exact not_isCriticalPt_oscillatingCobordismFun_collar hV₀'_open hV₁'_open hV₁'_O₁
        hf_collar hf_bounds hf_int hr_int hr_indep_bot hr_indep_top hβ_cd hβ_Icc w hw_col
    · rcases Set.mem_iUnion.mp hw_wall with ⟨k, hwk⟩
      intro hcrit
      -- If `F` were critical at `w`, then `X_raw.toFun w = 0`, contradicting strict sign on wall collar!
      have hX0 : X_raw.toFun w = 0 := by
        unfold X_raw productChartGradVF
        dsimp only
        have hzero : ∀ i : CappedInterior U, chartGradTerm ρ (F ∘ Subtype.val) i w = 0 := by
          intro i
          unfold chartGradTerm
          dsimp only
          split_ifs with hw_src
          · have hfd0 : fderiv ℝ ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 :=
              (isCriticalPt_iff_chart (IsManifold.chart_mem_maximalAtlas i) hw_src
                ((hF_int w).of_le (by norm_num))).mp hcrit
            have hg0 : eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                (chartAt (Euc 5) i w) = 0 := (eucGrad_eq_zero_iff _ _).mpr hfd0
            have hmf0 : mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (chartAt (Euc 5) i).symm
                (chartAt (Euc 5) i w)
                (eucGrad ((F ∘ Subtype.val) ∘ (chartAt (Euc 5) i).symm)
                  (chartAt (Euc 5) i w)) = 0 :=
              (congrArg (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (chartAt (Euc 5) i).symm
                (chartAt (Euc 5) i w)) hg0).trans (map_zero _)
            rw [hmf0]
            have hcast0 : ∀ {w₁ w₂ : CappedInterior U} (hw : w₁ = w₂),
                (hw ▸ (0 : TangentSpace (𝓘(ℝ, Euc 5)) w₁)) = (0 : TangentSpace (𝓘(ℝ, Euc 5)) w₂) := by
              intro w₁ w₂ hw; subst hw; rfl
            rw [hcast0, smul_zero]
          · rfl
        simp [hzero]
      have hlie0 : X_raw.lieDeriv (r_sm ∘ Subtype.val) w = 0 := by
        unfold SmoothVectorField.lieDeriv
        rw [hX0, map_zero]
      rcases Nat.even_or_odd k with hev | hodd
      · linarith [(hδraw_sign k w hwk).1 hev]
      · linarith [(hδraw_sign k w hwk).2 hodd]
  -- Nested closed lock sets `C_lock_small ⊆ U_lock ⊆ C_lock_big ⊆ U_reg`!
  let C_lock_big : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_big ∪ C₁_big)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4}
  let U_lock : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (V₀_mid ∪ V₁_mid)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4}
  let C_lock_small : Set (CappedInterior U) :=
    (Subtype.val ⁻¹' (C₀_small ∪ C₁_small)) ∪
      ⋃ k : ℕ, {w : CappedInterior U | |r_sm w.1 - slabCut k| ≤ δ_raw k / 2}
  have hClock_big_closed : IsClosed C_lock_big :=
    ((hC₀b_closed.union hC₁b_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => 3 * δ_raw k / 4) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hUlock_open : IsOpen U_lock :=
    ((hV₀m_open.union hV₁m_open).preimage continuous_subtype_val).union
      (isOpen_iUnion fun k => isOpen_lt
        (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const)
  have hClock_small_closed : IsClosed C_lock_small :=
    ((hC₀s_closed.union hC₁s_closed).preimage continuous_subtype_val).union
      ((hband_locfin (fun k => δ_raw k / 2) (fun k => by linarith [hδraw_lt16 k])).isClosed_iUnion
        fun k => isClosed_le
          (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
          continuous_const)
  have hCbig_Ureg : C_lock_big ⊆ U_reg := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀b_V₀' hC₁b_V₁' hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < δ_raw k by
        linarith [hδraw_pos k]⟩)
  have hUlock_Cbig : U_lock ⊆ C_lock_big := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hV₀m_C₀b hV₁m_C₁b hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| ≤ 3 * δ_raw k / 4 from
        le_of_lt hwk'⟩)
  have hCsmall_Ulock : C_lock_small ⊆ U_lock := by
    rintro w (hw | hw)
    · exact Or.inl (Set.union_subset_union hC₀s_V₀m hC₁s_V₁m hw)
    · rcases Set.mem_iUnion.mp hw with ⟨k, hwk⟩
      have hwk' : |r_sm w.1 - slabCut k| ≤ δ_raw k / 2 := hwk
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, show |r_sm w.1 - slabCut k| < 3 * δ_raw k / 4 by
        linarith [hδraw_pos k]⟩)
  -- Step 6a: Relative Morse approximation `g₁` locked on `C_lock_big`.
  let ε₁ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (F w.1 / 4) ((1 - F w.1) / 4))
  have hε₁_cont : Continuous ε₁ :=
    continuous_const.min
      (((hF_int.continuous.div_const 4)).min ((continuous_const.sub hF_int.continuous).div_const 4))
  have hε₁_pos : ∀ w : CappedInterior U, 0 < ε₁ w := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₁, hg₁_sm, hg₁_morse, hg₁_eq, hg₁_close⟩ :=
    exists_morse_approx_manifold hF_int hClock_big_closed hUreg_open hCbig_Ureg
      (fun w hw hc => False.elim (hF_no_crit_Ureg w hw hc)) hε₁_cont hε₁_pos
  have hg₁_bounds : ∀ w : CappedInterior U, 0 < g₁ w ∧ g₁ w < 1 := fun w => by
    have hb : 0 < F w.1 ∧ F w.1 < 1 := oscillatingCobordismFun_int_bounds hf_bounds hβ_Icc w
    have hcl : -(ε₁ w) < g₁ w - F w.1 ∧ g₁ w - F w.1 < ε₁ w := abs_lt.mp (hg₁_close w)
    have hle1 : ε₁ w ≤ F w.1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₁ w ≤ (1 - F w.1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1, hb.1], by linarith [hcl.2, hb.2]⟩
  have hg₁_reg_small : ∀ w ∈ C_lock_small, ¬ IsCriticalPt 5 g₁ w := by
    intro w hw
    have hev : g₁ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [hUlock_open.mem_nhds (hCsmall_Ulock hw)] with z hz
      exact hg₁_eq (hUlock_Cbig hz)
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock hw)))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]
    exact hc
  -- Step 6b: Relative distinct-critical-value perturbation `g₂` locked on `C_lock_small`.
  let ε₂ : CappedInterior U → ℝ := fun w => min (1 / 64 : ℝ) (min (g₁ w / 2) ((1 - g₁ w) / 2))
  have hε₂_cont : Continuous ε₂ :=
    continuous_const.min
      ((hg₁_sm.continuous.div_const 2).min ((continuous_const.sub hg₁_sm.continuous).div_const 2))
  have hε₂_pos : ∀ w : CappedInterior U, 0 < ε₂ w := fun w => by
    have hb := hg₁_bounds w
    exact lt_min (by norm_num) (lt_min (by linarith [hb.1]) (by linarith [hb.2]))
  obtain ⟨g₂, hg₂_sm, hg₂_morse, _, hg₂_eq, hg₂_close, hg₂_inj⟩ :=
    exists_morse_distinct_critical_values_rel hg₁_sm hg₁_morse hClock_small_closed
      hg₁_reg_small hε₂_cont hε₂_pos
  -- Step 7: Extend `g₂` to `F_morse : CappedCylinder U → ℝ` agreeing with `F` on `V₀'' ∪ V₁''` and
  -- on every open wall collar `|r_sm - slabCut k| < δ_raw k / 2`!
  let F_morse : CappedCylinder U → ℝ := fun w =>
    if hw : w ∈ CappedInterior U then g₂ ⟨w, hw⟩ else F w
  have hFmorse_int_eq : (F_morse ∘ Subtype.val : CappedInterior U → ℝ) = g₂ := by
    funext w; simp [F_morse, w.2]
  have hFmorse_eq_F_on_small : ∀ w : CappedInterior U, w ∈ C_lock_small → g₂ w = F w.1 :=
    fun w hw => (hg₂_eq hw).trans (hg₁_eq (hUlock_Cbig (hCsmall_Ulock hw)))
  have hFmorse_eq_F_collar : ∀ w ∈ V₀'' ∪ V₁'', F_morse w = F w := by
    intro w hw
    dsimp [F_morse]
    split_ifs with hint
    · exact hFmorse_eq_F_on_small ⟨w, hint⟩ (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw))
    · rfl
  have hFmorse_cyl : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ F_morse := by
    refine contMDiff_cappedCylinder_of_interior_and_collar hU (hV₀''_open.union hV₁''_open)
      (Set.union_subset_union hM₀_V₀'' hM₁_V₁'') ?_ (by rwa [hFmorse_int_eq])
    exact hF_cyl.contMDiffOn.congr fun w hw => hFmorse_eq_F_collar w hw
  have hFmorse_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
      (F_morse ∘ Subtype.val : CappedInterior U → ℝ) := by
    rwa [hFmorse_int_eq]
  have hFmorse_bounds : ∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1 := by
    intro w
    change 0 < (F_morse ∘ Subtype.val) w ∧ (F_morse ∘ Subtype.val) w < 1
    rw [hFmorse_int_eq]
    have hb := hg₁_bounds w
    have hcl := abs_lt.mp (hg₂_close w)
    have hle1 : ε₂ w ≤ g₁ w / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : ε₂ w ≤ (1 - g₁ w) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hcl.1], by linarith [hcl.2]⟩
  have hFmorse_offU : ∀ w : CappedCylinder U, w.1.1 ∉ U → F_morse w ≤ 3 / 4 := by
    intro w hwU
    have hF21 : F w ≤ 21 / 32 := oscillatingCobordismFun_le_of_off_U hf_bot hf_top hf_bounds hf_offU hβ_Icc hwU
    dsimp [F_morse]
    split_ifs with hint
    · have h1 : g₁ ⟨w, hint⟩ - F w < ε₁ ⟨w, hint⟩ := (abs_lt.mp (hg₁_close ⟨w, hint⟩)).2
      have h2 : g₂ ⟨w, hint⟩ - g₁ ⟨w, hint⟩ < ε₂ ⟨w, hint⟩ := (abs_lt.mp (hg₂_close ⟨w, hint⟩)).2
      have he1 : ε₁ ⟨w, hint⟩ ≤ 1 / 64 := min_le_left _ _
      have he2 : ε₂ ⟨w, hint⟩ ≤ 1 / 64 := min_le_left _ _
      linarith
    · linarith
  have hFmorse_reg_collar : ∀ w : CappedInterior U, w.1 ∈ V₀'' ∪ V₁'' →
      ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) w := by
    intro w hw
    rw [hFmorse_int_eq]
    have hev : g₂ =ᶠ[𝓝 w] (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [((hV₀''_open.union hV₁''_open).preimage continuous_subtype_val).mem_nhds hw]
        with z hz
      exact hFmorse_eq_F_on_small z (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hz))
    have hmf := mfderivReal_congr_of_eventuallyEq (n := 5) hev
    intro hc
    apply hF_no_crit_Ureg w (hCbig_Ureg (hUlock_Cbig (hCsmall_Ulock
      (Or.inl (Set.union_subset_union hV₀''_C₀s hV₁''_C₁s hw)))))
    rw [← mfderivReal_eq_zero_iff, ← hmf, mfderivReal_eq_zero_iff]
    exact hc
  have hFmorse_crit_fin : ∀ k : ℕ,
      {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite := by
    intro k
    have hK_cpt : IsCompact {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      have hdiff_cpt : IsCompact (r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'')) :=
        (hsub_cpt k).diff (hV₀''_open.union hV₁''_open)
      rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
      have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
          {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} =
          r_sm ⁻¹' Set.Iic (slabCut k) \ (V₀'' ∪ V₁'') := by
        ext z
        constructor
        · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          have hz_int : z ∈ CappedInterior U := by
            rw [cappedInterior_eq_compl_ends]
            intro hm; exact h2 (Set.union_subset_union hM₀_V₀'' hM₁_V₁'' hm)
          exact ⟨⟨z, hz_int⟩, ⟨h2, h1⟩, rfl⟩
      rw [himg]
      exact hdiff_cpt
    have hmorse_K : IsManifoldMorseOn 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ)
        {w : CappedInterior U | w.1 ∉ V₀'' ∪ V₁'' ∧ r_sm w.1 ≤ slabCut k} := by
      rw [hFmorse_int_eq]
      exact hg₂_morse.mono (Set.subset_univ _)
    refine (criticalPoints_inter_compact_finite (hFmorse_int.of_le (by norm_num))
      hK_cpt hmorse_K).subset ?_
    rintro w ⟨hc, hrle⟩
    exact ⟨⟨fun hw_col => hFmorse_reg_collar w hw_col hc, hrle⟩, hc⟩
  -- Step 8: Build the wall-trapped gradient vector field `X_trap := grad_ρ(F_morse)`!
  let X_trap : SmoothVectorField 5 (CappedInterior U) :=
    productChartGradVF ρ hρ_sub (F_morse ∘ Subtype.val) hFmorse_int
  let δ_wall : ℕ → ℝ := fun k => δ_raw k / 2
  have hδwall_pos : ∀ k, 0 < δ_wall k := fun k => half_pos (hδraw_pos k)
  have hXtrap_eq_raw_wall : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut k| < δ_wall k →
      X_trap.lieDeriv (r_sm ∘ Subtype.val) w = X_raw.lieDeriv (r_sm ∘ Subtype.val) w := by
    intro k w hwk
    have hopen : IsOpen {z : CappedInterior U | |r_sm z.1 - slabCut k| < δ_wall k} :=
      isOpen_lt (continuous_abs.comp ((hr_cont.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    have hev : (F_morse ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w]
        (F ∘ Subtype.val : CappedInterior U → ℝ) := by
      filter_upwards [hopen.mem_nhds hwk] with z hz
      change (F_morse ∘ Subtype.val) z = F z.1
      rw [hFmorse_int_eq]
      exact hFmorse_eq_F_on_small z (Or.inr (Set.mem_iUnion.mpr ⟨k, le_of_lt hz⟩))
    have hXeq : X_trap.toFun w = X_raw.toFun w :=
      productChartGradVF_eq_of_eventuallyEq ρ hρ_sub hFmorse_int hF_int hev
    unfold SmoothVectorField.lieDeriv
    rw [hXeq]
  have hwall_even : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut (2 * k)| < δ_wall (2 * k) →
      0 < X_trap.lieDeriv (r_sm ∘ Subtype.val) w := by
    intro k w hwk
    rw [hXtrap_eq_raw_wall (2 * k) w hwk]
    exact (hδraw_sign (2 * k) w (lt_trans hwk (half_lt_self (hδraw_pos (2 * k))))).1
      ⟨k, by ring⟩
  have hwall_odd : ∀ (k : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) →
      X_trap.lieDeriv (r_sm ∘ Subtype.val) w < 0 := by
    intro k w hwk
    rw [hXtrap_eq_raw_wall (2 * k + 1) w hwk]
    exact (hδraw_sign (2 * k + 1) w (lt_trans hwk (half_lt_self (hδraw_pos (2 * k + 1))))).2
      ⟨k, rfl⟩
  -- Helper: `r_sm ∘ γ` has exact derivative along global integral curves of `X_trap` and `X_trap.neg`.
  have hcurve_up : ∀ (γ : ℝ → CappedInterior U), X_trap.IsIntegralCurve γ Set.univ →
      Continuous (fun τ => r_sm (γ τ).1) ∧
      Differentiable ℝ (fun τ => r_sm (γ τ).1) ∧
      ∀ τ, deriv (fun s => r_sm (γ s).1) τ = X_trap.lieDeriv (r_sm ∘ Subtype.val) (γ τ) := by
    intro γ hγ
    have hd : ∀ τ, HasDerivAt (fun s => r_sm (γ s).1)
        (X_trap.lieDeriv (r_sm ∘ Subtype.val) (γ τ)) τ :=
      fun τ => hγ.hasDerivAt_comp isOpen_univ hr_int (Set.mem_univ τ)
    exact ⟨(hr_cont.comp continuous_subtype_val).comp (continuousOn_univ.mp hγ.1),
      fun τ => (hd τ).differentiableAt, fun τ => (hd τ).deriv⟩
  have hcurve_dn : ∀ (γ : ℝ → CappedInterior U), X_trap.neg.IsIntegralCurve γ Set.univ →
      Continuous (fun τ => r_sm (γ τ).1) ∧
      Differentiable ℝ (fun τ => r_sm (γ τ).1) ∧
      ∀ τ, deriv (fun s => r_sm (γ s).1) τ = -X_trap.lieDeriv (r_sm ∘ Subtype.val) (γ τ) := by
    intro γ hγ
    have hd : ∀ τ, HasDerivAt (fun s => r_sm (γ s).1)
        (X_trap.neg.lieDeriv (r_sm ∘ Subtype.val) (γ τ)) τ :=
      fun τ => hγ.hasDerivAt_comp isOpen_univ hr_int (Set.mem_univ τ)
    have hneg_lie : ∀ w, X_trap.neg.lieDeriv (r_sm ∘ Subtype.val) w =
        -X_trap.lieDeriv (r_sm ∘ Subtype.val) w := fun w => by
      unfold SmoothVectorField.neg
      rw [SmoothVectorField.lieDeriv_smul]
      ring
    exact ⟨(hr_cont.comp continuous_subtype_val).comp (continuousOn_univ.mp hγ.1),
      fun τ => (hd τ).differentiableAt, fun τ => by rw [(hd τ).deriv, hneg_lie]⟩
  -- Step 9: Assemble all verified properties!
  have hV₀''_V₀' : V₀'' ⊆ V₀' := (hV₀''_C₀s.trans hC₀s_V₀m).trans (hV₀m_C₀b.trans hC₀b_V₀')
  have hV₁''_V₁' : V₁'' ⊆ V₁' := (hV₁''_C₁s.trans hC₁s_V₁m).trans (hV₁m_C₁b.trans hC₁b_V₁')
  refine ⟨r_sm, slabCut, F_morse, V₀'', V₁'', X_trap, δ_wall,
    hr_cyl, hr_int, hr_close, hr_prop, hslab_mono, hslab_Ioo, hslab_step,
    hwall_cpt, hch_cpt, hsub_cpt,
    hFmorse_cyl, hFmorse_int, hV₀''_open, hV₁''_open, hV₀₁'_disj.mono hV₀''_V₀' hV₁''_V₁',
    hM₀_V₀'', hM₁_V₁'', hV₁''_V₁'.trans hV₁'_O₁,
    fun x => by rw [hFmorse_eq_F_collar _ (Or.inl (hM₀_V₀'' ⟨x, rfl⟩))]; exact oscillatingCobordismFun_bot hf_bot x,
    fun u => by rw [hFmorse_eq_F_collar _ (Or.inr (hM₁_V₁'' ⟨u, rfl⟩))]; exact oscillatingCobordismFun_top hf_top u,
    hFmorse_bounds, hFmorse_offU,
    by rwa [hFmorse_int_eq], by rwa [hFmorse_int_eq], hFmorse_reg_collar, hFmorse_crit_fin,
    hδwall_pos,
    fun w => productCometric_self_nonneg ρ hρ_sub hFmorse_int w,
    fun w => productCometric_self_pos_iff ρ hρ_sub hFmorse_int w,
    hwall_even, hwall_odd, ?_, ?_, ?_, ?_⟩
  · -- Open-chamber upward trapping in `(slabCut (2k), slabCut (2k + 1))`
    intro k γ hγ h0
    obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hγ
    refine wall_barrier_ode_trapping (lt_min (hδwall_pos (2 * k)) (hδwall_pos (2 * k + 1)))
      hcont hdiff h0 (fun τ _ hmem => ?_) (fun τ _ hmem => ?_)
    · rw [hderiv τ]
      have habs : |r_sm (γ τ).1 - slabCut (2 * k)| < δ_wall (2 * k) := by
        rw [abs_lt]
        exact ⟨by linarith [hmem.1, hδwall_pos (2 * k)],
          lt_of_lt_of_le (by linarith [hmem.2]) (min_le_left _ _)⟩
      exact (hwall_even k (γ τ) habs).le
    · rw [hderiv τ]
      have habs : |r_sm (γ τ).1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) := by
        rw [abs_lt]
        exact ⟨by linarith [hmem.1, min_le_right (δ_wall (2 * k)) (δ_wall (2 * k + 1))],
          by linarith [hmem.2, hδwall_pos (2 * k + 1)]⟩
      exact (hwall_odd k (γ τ) habs).le
  · -- Open-chamber downward trapping in `(slabCut (2k + 1), slabCut (2k + 2))`
    intro k γ hγ h0
    obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hγ
    refine wall_barrier_ode_trapping (lt_min (hδwall_pos (2 * k + 1)) (hδwall_pos (2 * k + 2)))
      hcont hdiff h0 (fun τ _ hmem => ?_) (fun τ _ hmem => ?_)
    · rw [hderiv τ]
      have habs : |r_sm (γ τ).1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) := by
        rw [abs_lt]
        exact ⟨by linarith [hmem.1, hδwall_pos (2 * k + 1)],
          lt_of_lt_of_le (by linarith [hmem.2]) (min_le_left _ _)⟩
      linarith [hwall_odd k (γ τ) habs]
    · rw [hderiv τ]
      have habs : |r_sm (γ τ).1 - slabCut (2 * (k + 1))| < δ_wall (2 * (k + 1)) := by
        have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [h2, abs_lt]
        exact ⟨by linarith [hmem.1, min_le_right (δ_wall (2 * k + 1)) (δ_wall (2 * k + 2))],
          by linarith [hmem.2, hδwall_pos (2 * k + 2)]⟩
      linarith [hwall_even (k + 1) (γ τ) habs]
  · -- Global compact 3-slab trapping for EVERY `m ≥ 1` (both upward and downward!)
    intro m hm γ hγ h0 τ hτ0
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- `m = k + k = 2 * k` with `k ≥ 1`
      have hk1 : 1 ≤ k := by omega
      have hmk : k + k = 2 * k := by ring
      rw [hmk] at h0 ⊢
      rcases hγ with hup | hdn
      · -- Upward: trapped even tighter inside `[slabCut (2k), slabCut (2k + 1)]`!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have htrap := wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k < 2 * k + 1))
          (lt_min (hδwall_pos (2 * k)) (hδwall_pos (2 * k + 1)))
          hcont hdiff h0
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * k)| < δ_wall (2 * k) :=
              abs_lt.mpr ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k)) (δ_wall (2 * k + 1))],
                by linarith [hs.2, min_le_left (δ_wall (2 * k)) (δ_wall (2 * k + 1))]⟩
            exact hwall_even k (γ s) habs)
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) :=
              abs_lt.mpr ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k)) (δ_wall (2 * k + 1))],
                by linarith [hs.2, min_le_right (δ_wall (2 * k)) (δ_wall (2 * k + 1))]⟩
            exact hwall_odd k (γ s) habs)
          τ hτ0
        exact ⟨le_trans (hslab_mono (by omega : 2 * k - 1 < 2 * k)).le htrap.1,
          le_trans htrap.2 (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le⟩
      · -- Downward: trapped in `[slabCut (2k - 1), slabCut (2k + 2)]` (`2k - 1` odd, `2k + 2` even)!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have h0_big : r_sm (γ 0).1 ∈ Set.Icc (slabCut (2 * k - 1)) (slabCut (2 * k + 2)) :=
          ⟨le_trans (hslab_mono (by omega : 2 * k - 1 < 2 * k)).le h0.1,
           le_trans h0.2 (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le⟩
        have hodd_idx : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
        have heven_idx : 2 * (k + 1) = 2 * k + 2 := by ring
        refine wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k - 1 < 2 * k + 2))
          (lt_min (hδwall_pos (2 * k - 1)) (hδwall_pos (2 * k + 2)))
          hcont hdiff h0_big
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k - 1) + 1)| < δ_wall (2 * (k - 1) + 1) := by
              rw [hodd_idx, abs_lt]
              exact ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))],
                by linarith [hs.2, min_le_left (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))]⟩
            linarith [hwall_odd (k - 1) (γ s) habs])
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| < δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_lt]
              exact ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))],
                by linarith [hs.2, min_le_right (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
    · -- `m = 2 * k + 1`
      rcases hγ with hup | hdn
      · -- Upward: trapped in `[slabCut (2k), slabCut (2k + 3)]` (`2k` even, `2k + 3` odd)!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have hsub_idx : 2 * k + 1 - 1 = 2 * k := by omega
        have hadd_idx : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
        rw [hsub_idx, hadd_idx]
        have h0_big : r_sm (γ 0).1 ∈ Set.Icc (slabCut (2 * k)) (slabCut (2 * (k + 1) + 1)) :=
          ⟨le_trans (hslab_mono (by omega : 2 * k < 2 * k + 1)).le h0.1,
           le_trans h0.2 (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * (k + 1) + 1)).le⟩
        refine wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k < 2 * (k + 1) + 1))
          (lt_min (hδwall_pos (2 * k)) (hδwall_pos (2 * (k + 1) + 1)))
          hcont hdiff h0_big
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * k)| < δ_wall (2 * k) :=
              abs_lt.mpr ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))],
                by linarith [hs.2, min_le_left (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))]⟩
            exact hwall_even k (γ s) habs)
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1) + 1)| < δ_wall (2 * (k + 1) + 1) :=
              abs_lt.mpr ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))],
                by linarith [hs.2, min_le_right (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))]⟩
            exact hwall_odd (k + 1) (γ s) habs)
          τ hτ0
      · -- Downward: trapped even tighter inside `[slabCut (2k + 1), slabCut (2k + 2)]`!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have heven_idx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        have htrap := wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k + 1 < 2 * k + 1 + 1))
          (lt_min (hδwall_pos (2 * k + 1)) (hδwall_pos (2 * k + 1 + 1)))
          hcont hdiff h0
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * k + 1)| < δ_wall (2 * k + 1) :=
              abs_lt.mpr ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))],
                by linarith [hs.2, min_le_left (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))]⟩
            linarith [hwall_odd k (γ s) habs])
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| < δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_lt]
              exact ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))],
                by linarith [hs.2, min_le_right (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
        exact ⟨le_trans (hslab_mono (by omega : 2 * k + 1 - 1 < 2 * k + 1)).le htrap.1,
          le_trans htrap.2 (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * k + 1 + 2)).le⟩
  · -- Global compact sublevel trapping `r_sm ≤ slabCut (m + 1) → r_sm ≤ slabCut (m + 2)` for ALL `m : ℕ`!
    intro m γ hγ h0 τ hτ0
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hmk : k + k = 2 * k := by ring
      rw [hmk] at h0 ⊢
      rcases hγ with hup | hdn
      · -- Upward: odd wall `2k + 1` already blocks upward escape!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have hle := wall_barrier_ode_trapping_Iic (hδwall_pos (2 * k + 1)) hcont hdiff h0
          (fun s _ hs => by
            rw [hderiv s]
            exact hwall_odd k (γ s) (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
          τ hτ0
        exact hle.trans (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le
      · -- Downward: even wall `2k + 2` blocks downward escape!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have h0' : r_sm (γ 0).1 ≤ slabCut (2 * k + 2) :=
          h0.trans (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le
        have heven_idx : 2 * (k + 1) = 2 * k + 2 := by ring
        exact wall_barrier_ode_trapping_Iic (hδwall_pos (2 * k + 2)) hcont hdiff h0'
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| < δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_lt]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
    · rcases hγ with hup | hdn
      · -- Upward: odd wall `2k + 3 = (2k + 1) + 2` blocks upward escape!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have h0' : r_sm (γ 0).1 ≤ slabCut (2 * (k + 1) + 1) :=
          h0.trans (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * (k + 1) + 1)).le
        have hodd_idx : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
        rw [hodd_idx]
        exact wall_barrier_ode_trapping_Iic (hδwall_pos (2 * (k + 1) + 1)) hcont hdiff h0'
          (fun s _ hs => by
            rw [hderiv s]
            exact hwall_odd (k + 1) (γ s) (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
          τ hτ0
      · -- Downward: even wall `2k + 2 = (2k + 1) + 1` already blocks downward escape!
        obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have heven_idx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        have hle := wall_barrier_ode_trapping_Iic (hδwall_pos (2 * k + 1 + 1)) hcont hdiff h0
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| < δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_lt]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
        exact hle.trans (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * k + 1 + 2)).le

end MainWallTrappedGradientTheorem

end Poincare4DModern.Outer
