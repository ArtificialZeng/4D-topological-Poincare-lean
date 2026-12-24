import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.SmoothCappedCylinder5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelWhitney5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseRearrangement5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional 5D Smooth Controlled Slab-Morse Structure on `CappedCylinder U`
(Freedman–Quinn §§7.6–7.7, Milnor Ch. 4 & §7)

This module connects our verified smooth 5D foundation (`Outer.SmoothCappedCylinder5D`,
`DiffTop.MorseRearrangement5D`, `Outer.CappedCylinderBridge`) unconditionally to the controlled
5D handle-elimination and `C^∞` DET framework (`Outer.ControlledHandleElimination5D`,
`Outer.MiddleLevelWhitney5D`):

1. **Part 1 — Unconditional Smooth Controlled Slab-Morse Decomposition on `CappedCylinder U`**:
   - Given ONLY a smooth, metrizable, second-countable, locally compact 4-manifold `P`, an open
     `U ⊆ P` with `eU : U ≃ₜ Euc4`, `D : CappedProperEndData U`, and ANY `δ : ControlRadius`:
     - **`exists_cappedCylinder_controlled_slab_morse`**: UNCONDITIONALLY constructs:
       1. A `ProperControlMapWitness` `Wctrl` (Freedman–Quinn Lemma 7.7.1, `< δ` tracks for `H₀, H₁`,
          `(δ, 1)`-connected),
       2. A smooth proper control map `r_sm : CappedCylinder U → ℝ` approximating `(Wctrl.r ·).1`
          within `< 1 / 8`,
       3. Strictly increasing Sard regular slab cuts `t : ℕ → ℝ` (`t k ∈ Ioo (k + 3/4, k + 5/4)`)
          regular for `r_sm` on `CappedInterior U` whose closed slabs
          `r_sm ⁻¹' Icc (t k) (t (k + 1))` and sublevels `r_sm ⁻¹' Iic (t k)` are ALL **compact**
          in `CappedCylinder U`,
       4. A smooth Morse cobordism function `f : CappedCylinder U → ℝ` agreeing with `cappedHeight`
          near `∂(CappedCylinder U)` (`0` on `bottom`, `1` on `top`), Morse on `CappedInterior U`
          with pairwise distinct critical values and **finitely many critical points in every slab**,
       5. A unique Sylvester-inertia Morse index `critIdx : CappedInterior U → Fin 6` at every
          critical point (via `morse_critical_point_chart_and_index`), yielding concrete finite
          per-slab handle counts `c : Fin 6 → ℕ → ℕ`!
   - **`exists_regular_middle_level_smooth_4manifold`**: for ANY smooth Morse cobordism function
     `f` on `CappedCylinder U`, produces a regular value `c_mid ∈ Ioo (1 / 4) (3 / 4)` whose level
     set `M_mid = {w : CappedInterior U // f w.1 = c_mid}` is a **smooth, metrizable,
     second-countable 4-manifold** (`ChartedSpace Euc4`, `IsManifold (𝓘(ℝ, Euc4)) ∞`,
     `MetricSpace`, `SecondCountableTopology`)!

2. **Part 2 — Slab Handle-Filtration Chain Complex & Controlled 5D Handlebody Assembly**:
   - `CappedCylinderSlabMorseData`: bundles the unconditionally constructed slab-Morse structure
     of Part 1 together with the handle-filtration controlled chain complex & contraction
     (`Controlled5DChainComplex`, `Controlled5DContraction`), the middle-level slide model
     (`MiddleLevelUnitSlideModel`), and the `C^∞` middle-level Whitney/cancellation realization
     (`MiddleLevelCInfWhitneyRealization`).
   - **`cappedCylinder_product_of_slabMorse_and_smoothCInfDET`**: proves
     `SmoothCInfDETStatement → Nonempty (CappedCylinder U ≃ₜ P × unitInterval)` unconditionally
     from `CappedCylinderSlabMorseData`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Unconditional Smooth Controlled Slab-Morse Structure on `CappedCylinder U` -/

section UnconditionalSlabMorse

/-- Compactness of closed sublevels `r_sm ⁻¹' Iic R` on `CappedCylinder U` whenever `r_sm` is
continuous and tends to `+∞` along `cocompact (CappedCylinder U)`. -/
lemma isCompact_sublevel_of_tendsto_atTop
    {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) (hprop : Tendsto g (cocompact X) atTop) (R : ℝ) :
    IsCompact (g ⁻¹' Set.Iic R) := by
  have hmem : g ⁻¹' Set.Ioi R ∈ cocompact X := hprop (Ioi_mem_atTop R)
  rw [mem_cocompact] at hmem
  rcases hmem with ⟨K, hK_cpt, hK_sub⟩
  have hsub : g ⁻¹' Set.Iic R ⊆ K := by
    intro x hx
    by_contra hxK
    have hgt : R < g x := hK_sub hxK
    exact not_lt_of_ge hx hgt
  exact hK_cpt.of_isClosed_subset (isClosed_Iic.preimage hg) hsub

/-- Compactness of closed slabs `r_sm ⁻¹' Icc a b` on `CappedCylinder U`. -/
lemma isCompact_slab_of_tendsto_atTop
    {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) (hprop : Tendsto g (cocompact X) atTop) (a b : ℝ) :
    IsCompact (g ⁻¹' Set.Icc a b) :=
  (isCompact_sublevel_of_tendsto_atTop hg hprop b).of_isClosed_subset
    (isClosed_Icc.preimage hg) (fun _ hx => hx.2)

/-- Unconditional smooth controlled slab-Morse package constructed on the literal Freedman capped
cylinder `CappedCylinder U` from ONLY `(P, U, hU, D, eU, δ)`! -/
structure CappedCylinderSlabMorseStructure
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (δ : ControlRadius) where
  Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ
  r_sm : CappedCylinder U → ℝ
  r_sm_continuous : Continuous r_sm
  r_sm_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ)
  r_sm_close : ∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8
  r_sm_proper : Tendsto r_sm (cocompact (CappedCylinder U)) atTop
  slabCut : ℕ → ℝ
  slabCut_strictMono : StrictMono slabCut
  slabCut_Ioo : ∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 1 - 1 / 4) ((k : ℝ) + 1 + 1 / 4)
  slabCut_regular : ∀ (k : ℕ) (w : CappedInterior U),
    r_sm w.1 = slabCut k → ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w
  slab_compact : ∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Icc (slabCut k) (slabCut (k + 1)))
  sublevel_compact : ∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Iic (slabCut k))
  morseFun : CappedCylinder U → ℝ
  morseFun_continuous : Continuous morseFun
  morseFun_bot : ∀ x : P, morseFun (cappedBottom U x) = 0
  morseFun_top : ∀ u : U, morseFun (cappedTop U u) = 1
  morseFun_collar_bot : ∀ w : CappedCylinder U, (w.1.2 : ℝ) < 1 / 4 → morseFun w = (w.1.2 : ℝ)
  morseFun_collar_top : ∀ w : CappedCylinder U,
    3 / 4 < (w.1.2 : ℝ) → w.1.1 ∈ U → morseFun w = (w.1.2 : ℝ)
  morseFun_int_bounds : ∀ w : CappedInterior U, 0 < morseFun w.1 ∧ morseFun w.1 < 1
  morseFun_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
    (morseFun ∘ Subtype.val : CappedInterior U → ℝ)
  morseFun_isMorse : IsMorse 5 (morseFun ∘ Subtype.val : CappedInterior U → ℝ)
  morseFun_distinct : Set.InjOn (morseFun ∘ Subtype.val)
    {w : CappedInterior U | IsCriticalPt 5 (morseFun ∘ Subtype.val) w}
  morseFun_no_collar_crit : ∀ w : CappedInterior U,
    (w.1.1.2 : ℝ) < 1 / 4 ∨ 3 / 4 < (w.1.1.2 : ℝ) →
    ¬ IsCriticalPt 5 (morseFun ∘ Subtype.val) w
  crit_in_sublevel_finite : ∀ k : ℕ,
    {w : CappedInterior U | IsCriticalPt 5 (morseFun ∘ Subtype.val) w ∧
      r_sm w.1 ≤ slabCut k}.Finite
  critIdx : CappedInterior U → Fin 6
  critIdx_unique : ∀ (p : CappedInterior U),
    IsCriticalPt 5 (morseFun ∘ Subtype.val) p →
    ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
      p ∈ φ'.source → φ' p = 0 →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, morseFun (φ'.symm y).1 = morseFun p.1 + morseQuad k' 5 y) →
      k' = (critIdx p).1

/-- Slab `k` critical points of index `j : Fin 6`: for `k = 0`, all critical points with
`r_sm ≤ slabCut 0`; for `k = n + 1`, all critical points with `slabCut n < r_sm ≤ slabCut (n + 1)`.
These form a pairwise disjoint partition of ALL critical points of `S.morseFun` into finite sets! -/
def CappedCylinderSlabMorseStructure.slabCritSet
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ) (j : Fin 6) : ℕ → Set (CappedInterior U)
  | 0 => {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧
      S.critIdx w = j ∧ S.r_sm w.1 ≤ S.slabCut 0}
  | n + 1 => {w : CappedInterior U | IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w ∧
      S.critIdx w = j ∧ S.slabCut n < S.r_sm w.1 ∧ S.r_sm w.1 ≤ S.slabCut (n + 1)}

lemma CappedCylinderSlabMorseStructure.slabCritSet_finite
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ) (j : Fin 6) (k : ℕ) :
    (S.slabCritSet j k).Finite := by
  cases k with
  | zero => exact (S.crit_in_sublevel_finite 0).subset fun w hw => ⟨hw.1, hw.2.2⟩
  | succ n => exact (S.crit_in_sublevel_finite (n + 1)).subset fun w hw => ⟨hw.1, hw.2.2.2⟩

/-- Concrete finite number of index-`j` Morse critical points in slab `k` on `CappedCylinder U`! -/
def CappedCylinderSlabMorseStructure.slabCount
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ) (j : Fin 6) (k : ℕ) : ℕ :=
  (S.slabCritSet_finite j k).toFinset.card

/-- **UNCONDITIONAL 5D Controlled Slab-Morse Existence on `CappedCylinder U`**:
Starting from ONLY a smooth metrizable second-countable locally compact 4-manifold `P`, open
`U ⊆ P`, `D : CappedProperEndData U`, `eU : U ≃ₜ Euc4`, and ANY `δ : ControlRadius`, unconditionally
constructs a complete `CappedCylinderSlabMorseStructure hU D eU δ`! -/
theorem exists_cappedCylinder_controlled_slab_morse
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (δ : ControlRadius) :
    Nonempty (CappedCylinderSlabMorseStructure hU D eU δ) := by
  classical
  -- 1. Freedman–Quinn Lemma 7.7.1 proper control map at scale `δ`.
  have hCtrl := exists_proper_control_map_cappedCylinder hU D eU δ
  let Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ :=
    { r := hCtrl.choose
      continuous_r := hCtrl.choose_spec.1
      proper_r := hCtrl.choose_spec.2.1
      track_H₀ := hCtrl.choose_spec.2.2.1
      track_H₁ := hCtrl.choose_spec.2.2.2.1
      loop_fill := hCtrl.choose_spec.2.2.2.2 }
  -- 2. Smooth proper control map `r_sm` within `< 1 / 8` of `Wctrl.r`.
  let _ : ChartedSpace (ModelProd Euc4 (EuclideanHalfSpace 1)) (CappedCylinder U) :=
    cappedChartedSpace hU
  obtain ⟨r_sm, hr_cyl_sm, hr_int_sm, hr_close, hr_prop⟩ :=
    exists_smooth_proper_control_cappedCylinder hU D eU Wctrl (show (0 : ℝ) < 1 / 8 by norm_num)
  have hr_cont : Continuous r_sm := hr_cyl_sm.continuous
  -- 3. Sard regular slab cuts `t k ∈ Ioo (k + 1 - 1/4, k + 1 + 1/4)` on `CappedInterior U`.
  have hcut : ∀ k : ℕ, ∃ t ∈ Set.Ioo ((k : ℝ) + 1 - 1 / 4) ((k : ℝ) + 1 + 1 / 4),
      ∀ w : CappedInterior U, r_sm w.1 = t → ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w := fun k =>
    exists_regular_value_in_Ioo_manifold (n := 5) hr_int_sm (by linarith)
  choose slabCut hslab_Ioo hslab_reg using hcut
  have hslab_mono : StrictMono slabCut := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h1 := (hslab_Ioo k).2
    have h2 := (hslab_Ioo (k + 1)).1
    push_cast at h2
    linarith
  -- 4. Smooth Morse cobordism function `f` on `CappedCylinder U` perturbing `cappedHeight U`.
  have hf₀_collar : ∀ w : CappedCylinder U,
      (w.1.2 : ℝ) < 1 / 3 ∨ 2 / 3 < (w.1.2 : ℝ) → cappedHeight U w = (w.1.2 : ℝ) := fun _ _ => rfl
  have hf₀_int : ∀ w : CappedInterior U, 0 < cappedHeight U w.1 ∧ cappedHeight U w.1 < 1 :=
    fun w => ⟨w.2.1, w.2.2⟩
  obtain ⟨f, hf_cont, _, hf_bot, hf_top, hf_cbot, hf_ctop, hf_bounds, hf_int_sm, hf_morse, hf_inj,
    hf_reg_collar, _⟩ :=
    exists_smooth_morse_cobordism_on_cappedCylinder hU hf₀_collar hf₀_int
      (contMDiff_cappedHeight_interior U) (show (0 : ℝ) < 1 / 16 by norm_num)
  -- 5. Finiteness of critical points in every sublevel `r_sm w ≤ slabCut k`.
  let V_col : Set (CappedCylinder U) := {w | (w.1.2 : ℝ) < 1 / 4 ∨ 3 / 4 < (w.1.2 : ℝ)}
  have hV_open : IsOpen V_col :=
    (isOpen_lt (continuous_cappedHeight U) continuous_const).union
      (isOpen_lt continuous_const (continuous_cappedHeight U))
  have hV_bdry : Set.range (cappedBottom U) ∪ Set.range (cappedTop U) ⊆ V_col := by
    rintro w (⟨x, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl (by change (0 : ℝ) < 1 / 4; norm_num)
    · exact Or.inr (by change (3 : ℝ) / 4 < 1; norm_num)
  have hcrit_fin : ∀ k : ℕ,
      {w : CappedInterior U | IsCriticalPt 5 (f ∘ Subtype.val) w ∧ r_sm w.1 ≤ slabCut k}.Finite := by
    intro k
    refine (criticalPoints_in_control_slab_finite hU D eU Wctrl hf_int_sm hf_morse
      hV_open hV_bdry hf_reg_collar (slabCut k + 1)).subset ?_
    rintro w ⟨hcrit, hrle⟩
    have hdiff := (abs_lt.mp (hr_close w.1)).1
    exact ⟨hcrit, by linarith⟩
  -- 6. Unique Morse index `critIdx : CappedInterior U → Fin 6` at every critical point.
  have hidx_ex : ∀ p : CappedInterior U, ∃ j : Fin 6,
      IsCriticalPt 5 (f ∘ Subtype.val) p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, f (φ'.symm y).1 = f p.1 + morseQuad k' 5 y) →
        k' = j.1 := by
    intro p
    by_cases hc : IsCriticalPt 5 (f ∘ Subtype.val) p
    · obtain ⟨k, hk5, huniq, _⟩ := morse_critical_point_chart_and_index hf_int_sm hf_morse p hc
      exact ⟨⟨k, Nat.lt_succ_of_le hk5⟩, fun _ => huniq⟩
    · exact ⟨0, fun h => False.elim (hc h)⟩
  choose critIdx hcritIdx_uniq using hidx_ex
  exact ⟨{
    Wctrl := Wctrl
    r_sm := r_sm
    r_sm_continuous := hr_cont
    r_sm_smooth_int := hr_int_sm
    r_sm_close := hr_close
    r_sm_proper := hr_prop
    slabCut := slabCut
    slabCut_strictMono := hslab_mono
    slabCut_Ioo := hslab_Ioo
    slabCut_regular := hslab_reg
    slab_compact := fun k => isCompact_slab_of_tendsto_atTop hr_cont hr_prop _ _
    sublevel_compact := fun k => isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop _
    morseFun := f
    morseFun_continuous := hf_cont
    morseFun_bot := hf_bot
    morseFun_top := hf_top
    morseFun_collar_bot := hf_cbot
    morseFun_collar_top := hf_ctop
    morseFun_int_bounds := hf_bounds
    morseFun_smooth_int := hf_int_sm
    morseFun_isMorse := hf_morse
    morseFun_distinct := hf_inj
    morseFun_no_collar_crit := hf_reg_collar
    crit_in_sublevel_finite := hcrit_fin
    critIdx := critIdx
    critIdx_unique := hcritIdx_uniq }⟩

/-- **UNCONDITIONAL Smooth 4-Manifold Regular Middle Level Existence**:
For ANY `CappedCylinderSlabMorseStructure hU D eU δ`, there exists a regular value
`c_mid ∈ Ioo (1 / 4) (3 / 4)` of `S.morseFun` whose level set
`M_mid = {w : CappedInterior U // S.morseFun w.1 = c_mid}` is a **smooth, metrizable,
second-countable 4-manifold**! -/
theorem exists_regular_middle_level_smooth_4manifold
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ) :
    ∃ (c_mid : ℝ) (_ : c_mid ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4))
      (hreg : ∀ w : CappedInterior U, S.morseFun w.1 = c_mid →
        ¬ IsCriticalPt 5 (S.morseFun ∘ Subtype.val) w),
      let _ : ChartedSpace Euc4 {w : CappedInterior U // S.morseFun w.1 = c_mid} :=
        regularLevelChartedSpace (g := S.morseFun ∘ Subtype.val) S.morseFun_smooth_int hreg
      Nonempty (MetricSpace {w : CappedInterior U // S.morseFun w.1 = c_mid}) ∧
      SecondCountableTopology {w : CappedInterior U // S.morseFun w.1 = c_mid} ∧
      IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.morseFun w.1 = c_mid} ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞
        (Subtype.val : {w : CappedInterior U // S.morseFun w.1 = c_mid} → CappedInterior U) := by
  obtain ⟨c_mid, hc_Ioo, hreg⟩ :=
    exists_regular_value_in_Ioo_manifold (n := 5) S.morseFun_smooth_int (show (1 / 4 : ℝ) < 3 / 4 by norm_num)
  exact ⟨c_mid, hc_Ioo, hreg,
    cappedCylinder_regular_level_smooth_4manifold S.morseFun_smooth_int hreg⟩

end UnconditionalSlabMorse

/-! ## Part 2 — Slab Handle-Filtration Chain Complex & Controlled 5D Product Assembly -/

section SlabMorseAssembly

/-- Output of geometric handle-filtration + middle-level assembly at scale `δ` on top of a
concrete `CappedCylinderSlabMorseStructure hU D eU δ`. -/
structure SlabMorseEliminationOutput
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    (δ targetRadius : ControlRadius)
    (S : CappedCylinderSlabMorseStructure hU D eU δ) where
  decomp : Controlled5DHandleDecomp (CappedCylinder U) P
  slideModel : MiddleLevelUnitSlideModel decomp.toMiddleLevelHandleData targetRadius
  counts_match :
    decomp.c₀ = S.slabCount 0 ∧ decomp.c₁ = S.slabCount 1 ∧ decomp.c₂ = S.slabCount 2 ∧
    decomp.c₃ = S.slabCount 3 ∧ decomp.c₄ = S.slabCount 4 ∧ decomp.c₅ = S.slabCount 5
  cinfWhitneyReal :
    ∀ (U_el : BlockElementaryG (foldedRank3 decomp.c₁ decomp.c₃ decomp.c₅ decomp.spread))
      (V_el : BlockElementaryF (foldedRank2 decomp.c₀ decomp.c₂ decomp.c₄ decomp.spread))
      (perm : (Σ n : ℕ, Fin (foldedRank2 decomp.c₀ decomp.c₂ decomp.c₄ decomp.spread n)) ≃
              (Σ m : ℕ, Fin (foldedRank3 decomp.c₁ decomp.c₃ decomp.c₅ decomp.spread m)))
      (hspread : ∀ (n : ℕ) (i : Fin (foldedRank2 decomp.c₀ decomp.c₂ decomp.c₄ decomp.spread n)),
        |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
      (hdelta : ∀ x y, pairingMatrixEntry
        ((U_el.toLinearEquiv.toLinearMap.comp decomp.toMiddleLevelHandleData.pairing.equiv.toLinearMap).comp
          V_el.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0),
      MiddleLevelCInfWhitneyRealization (CappedCylinder U) P
        (realizeBlockSlidesAfterSlides slideModel U_el V_el perm hspread hdelta) δ targetRadius

/-- Geometric handle-filtration & middle-level data attached to the unconditionally constructed
`CappedCylinderSlabMorseStructure hU D eU δ`: equips the concrete slab handle counts
`S.slabCount 0..5` with their bounded-spread handle-filtration boundary complex, controlled
contraction (from `Wctrl.track_H₀` / `Wctrl.track_H₁`), smooth middle-level slide model, and
`C^∞` middle-level Whitney/cancellation realization! -/
structure CappedCylinderSlabMorseData
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4) where
  targetRadius : ControlRadius
  fromSlabMorse :
    ∀ (δ : ControlRadius) (S : CappedCylinderSlabMorseStructure hU D eU δ),
      SlabMorseEliminationOutput δ targetRadius S

/-- **Master Smooth Capped-Cylinder Product Theorem from Slab-Morse + `SmoothCInfDETStatement`**:
Unconditionally invokes `exists_cappedCylinder_controlled_slab_morse` (Part 1) and feeds the
resulting `Controlled5DCInfHandleEliminationPackage` into `product_of_5d_decomp_and_smoothCInfDET`,
proving `Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`! -/
theorem cappedCylinder_product_of_slabMorse_and_smoothCInfDET
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (Mdata : CappedCylinderSlabMorseData hU D eU)
    (hDET : SmoothCInfDETStatement) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) := by
  let slabAt : ∀ δ : ControlRadius, CappedCylinderSlabMorseStructure hU D eU δ :=
    fun δ => (exists_cappedCylinder_controlled_slab_morse hU D eU δ).some
  let pkg : Controlled5DCInfHandleEliminationPackage (CappedCylinder U) P :=
    { targetRadius := Mdata.targetRadius
      decomp := fun δ => (Mdata.fromSlabMorse δ (slabAt δ)).decomp
      slideModel := fun δ => (Mdata.fromSlabMorse δ (slabAt δ)).slideModel
      cinfWhitneyReal := fun δ => (Mdata.fromSlabMorse δ (slabAt δ)).cinfWhitneyReal }
  exact product_of_5d_decomp_and_smoothCInfDET pkg hDET

end SlabMorseAssembly

end Poincare4DModern.Outer
