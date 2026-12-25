import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseFlow5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D
import Submission.P4D.Poincare4DModern.Outer.GeometricHandleComplex5D
import Submission.P4D.Poincare4DModern.Outer.HandleHomologyAndSlides5D
import Submission.P4D.Poincare4DModern.Outer.SlabMorseComplex5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional Global Wall-Trapped Self-Indexing & Bounded-Spread Handle Complex on `CappedCylinder U`
(Freedman–Quinn §§7.6–7.7, Milnor Ch. 3–4, Quinn §6.3)

This module connects `Outer.WallTrappedMorseFlow5D` (unconditional oscillating wall-trapped Morse
function & compact 3-slab gradient trapping on `CappedCylinder U`), `DiffTop.MilnorCollarTwist5D`
(4D collar twisting & Milnor Theorem 4.8), `Outer.GeometricHandleComplex5D`,
`Outer.HandleHomologyAndSlides5D`, and `Outer.SlabMorseComplex5D` in three self-contained parts:

1. **Part 1 — Locally Finite Compact-Support Limits, Wall-Barrier Stability & Wall-Trapped
   Normalized Tubes**:
   - `exists_locally_finite_limit_of_morse_sequence` & `exists_locally_finite_limit_of_vf_sequence`:
     eventual-constancy limits of locally finite compact-support sequences of `C^∞` Morse functions
     and `SmoothVectorField`s, preserving `ContMDiff ∞`, `IsMorse`, `{IsCriticalPt}`, Morse charts,
     and continuous `CappedCylinder U` boundary extensions.
   - `HasAlternatingWallSigns` & `wall_barrier_preserved_of_small_vf_perturbation`:
     strict alternating wall-collar signs (`X.lieDeriv r_sm > 0` on even walls, `< 0` on odd walls)
     are preserved under any sufficiently small compactly supported smooth vector field perturbation,
     inducing exact finite-interval and infinite-time 3-slab compact ODE trapping!
   - `exists_wall_trapped_normalized_tube_in_3slab_block`:
     constructs compact single-critical-point trajectory tubes `T_p ⊆ interior B_m` and globally
     `C^∞` flow-invariant bumps `ρ_p` without requiring global compactness of `g⁻¹([a, b])`!

2. **Part 2 — Unconditional Global Wall-Trapped Self-Indexing on `CappedCylinder U`**:
   - Small wall-sign-preserving collar twisting (`exists_small_wall_preserving_separating_flow`) and
     wall-trapped adjacent-swap downward/upward shifts (`exists_wall_trapped_downward_swap_step`,
     `move_single_crit_down_wallTrapped`, `move_single_crit_up_wallTrapped`) preserving both the
     Morse function's boundary extension AND a global wall-trapped gradient vector field `X`!
   - **`exists_wall_trapped_self_indexed_morse_on_cappedCylinder`** (UNCONDITIONAL, ZERO external
     oracles): executes the 12-pass (`UP 5→0`, then `DOWN 0→5`) locally finite self-indexing on
     `CappedCylinder U` to produce:
     - global continuous `F_self : CappedCylinder U → ℝ` (`-1/2` on `M₀`, `11/2` on `M₁`), `C^∞`
       Morse on `CappedInterior U`,
     - exact preservation of critical points & Morse indices `critIdx : CappedInterior U → Fin 6`,
     - self-indexing `F_self w.1 ∈ Ioo ((critIdx w : ℝ) - 1/4) ((critIdx w : ℝ) + 1/4)`,
     - all five intermediate levels `1/2, 3/2, 5/2, 7/2, 9/2` regular smooth metrizable
       second-countable 4-manifolds,
     - `midEmb : M_{5/2} ↪ CappedCylinder U` a `Topology.IsClosedEmbedding` into
       `(layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5)`, AND
     - global wall-trapped gradient vector field `X_self` for `F_self` trapping trajectories in
       compact 3-slab blocks!

3. **Part 3 — Bounded-Spread Handle-Chain Complex (`spread ≤ s`, specifically `s = 2`) &
   `Controlled5DHandleDecomp` Assembly**:
   - `mkBoundedSpreadBoundary`, `mkBoundedSpreadHandleComplex`, `mkSpreadTwoHandleComplex`:
     generalizes `HandleHomologyAndSlides5D.mkChamberHandleComplex` to arbitrary spread `s`
     (especially `s = 2`, matching 3-slab trapping `|m - n| ≤ 2`).
   - `WallTrappedSelfIndexedStructure` & `mkControlled5DHandleDecomp_of_wallTrappedSelfIndexed`:
     assembles a genuine `Controlled5DHandleDecomp (CappedCylinder U) P` with exact `slabCount`
     matching directly from the unconditional wall-trapped self-indexed Morse structure!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open DirectSum Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators NNReal

/-! ## Part 1 — Locally Finite Compact-Support Sequences, Wall-Barrier Stability & Wall-Trapped Normalized Tubes -/

section LocallyFiniteLimits

/-- **Eventual-Constancy Helper for Locally Finite Families of Supports**:
Given a locally finite family `K : ℕ → Set X` on any topological space `X`, at every point `x : X`
there exist an open neighborhood `U` of `x` and a threshold `N : ℕ` such that `U` is disjoint from
`K k` for all `k ≥ N`. -/
lemma exists_open_nhds_disjoint_tail_of_locallyFinite
    {X : Type*} [TopologicalSpace X]
    {K : ℕ → Set X} (hK_lf : LocallyFinite K) (x : X) :
    ∃ (N : ℕ) (U : Set X), IsOpen U ∧ x ∈ U ∧ ∀ k ≥ N, ∀ y ∈ U, y ∉ K k := by
  classical
  obtain ⟨V, hVx, hfin⟩ := hK_lf x
  obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.mp hVx
  let S : Finset ℕ := hfin.toFinset
  let N : ℕ := S.sup id + 1
  refine ⟨N, U, hU_open, hxU, fun k hk y hy hyK => ?_⟩
  have hkS : k ∈ S := hfin.mem_toFinset.mpr ⟨y, hyK, hUV hy⟩
  have hle : k ≤ S.sup id := Finset.le_sup (f := id) hkS
  omega

/-- **Locally Finite Limit of Compact-Support `C^∞` Morse Function Sequences**:
Given a smooth Hausdorff `n`-manifold `M`, a sequence of `C^∞` Morse functions `g : ℕ → M → ℝ`, and
compact sets `K : ℕ → Set M` with `LocallyFinite K` and `∀ k, ∀ x ∉ K k, g (k + 1) x = g k x`,
the eventual-constancy limit `g_∞ : M → ℝ` satisfies:
1. Near every `x : M`, `∃ N U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, g_∞ y = g N y ∧ ∀ k ≥ N, g k y = g N y`,
2. `ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g_∞` and `IsMorse n g_∞`,
3. If every `g k` has the same critical set as `g 0`, then `{IsCriticalPt n g_∞} = {IsCriticalPt n (g 0)}`,
4. Any `C^∞` Morse chart `(φ, idx)` at `p` for `g N` (where `g_∞ =ᶠ[𝓝 p] g N`) restricts to a `C^∞`
   Morse chart at `p` for `g_∞` of the exact same index `idx`! -/
theorem exists_locally_finite_limit_of_morse_sequence
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (g : ℕ → M → ℝ) (K : ℕ → Set M)
    (hg_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (g k))
    (hg_morse : ∀ k, IsMorse n (g k))
    (_hK_cpt : ∀ k, IsCompact (K k))
    (hK_lf : LocallyFinite K)
    (hg_out : ∀ k, ∀ x ∉ K k, g (k + 1) x = g k x) :
    ∃ g_inf : M → ℝ,
      (∀ x : M, ∃ (N : ℕ) (U : Set M), IsOpen U ∧ x ∈ U ∧
        (∀ y ∈ U, g_inf y = g N y) ∧ (∀ k ≥ N, ∀ y ∈ U, g k y = g N y)) ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g_inf ∧
      IsMorse n g_inf ∧
      ((∀ k : ℕ, {x : M | IsCriticalPt n (g k) x} = {x : M | IsCriticalPt n (g 0) x}) →
        {x : M | IsCriticalPt n g_inf x} = {x : M | IsCriticalPt n (g 0) x}) ∧
      (∀ (p : M) (idx : ℕ),
        (∀ k : ℕ, ∃ φ : OpenPartialHomeomorph M (Euc n),
          p ∈ φ.source ∧ φ p = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, g k (φ.symm y) = g k p + morseQuad idx n y) →
        ∃ φ' : OpenPartialHomeomorph M (Euc n),
          p ∈ φ'.source ∧ φ' p = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ' φ'.source ∧
          ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ'.symm φ'.target ∧
          ∀ y ∈ φ'.target, g_inf (φ'.symm y) = g_inf p + morseQuad idx n y) := by
  classical
  have hpick : ∀ x : M, ∃ (N : ℕ) (U : Set M), IsOpen U ∧ x ∈ U ∧ ∀ k ≥ N, ∀ y ∈ U, y ∉ K k :=
    exists_open_nhds_disjoint_tail_of_locallyFinite hK_lf
  choose N_of U_of hU_open hx_U hU_disj using hpick
  have hstable : ∀ (x y : M), y ∈ U_of x → ∀ k ≥ N_of x, g k y = g (N_of x) y := by
    intro x y hy k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, hg_out (N_of x + d) y (hU_disj x (N_of x + d) (by omega) y hy), ih (by omega)]
  let g_inf : M → ℝ := fun x => g (N_of x) x
  have hloc : ∀ x : M, ∃ (N : ℕ) (U : Set M), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, g_inf y = g N y) ∧ (∀ k ≥ N, ∀ y ∈ U, g k y = g N y) := by
    intro x
    refine ⟨N_of x, U_of x, hU_open x, hx_U x, fun y hy => ?_, fun k hk y hy => hstable x y hy k hk⟩
    let Mmax : ℕ := max (N_of x) (N_of y)
    have h1 : g Mmax y = g (N_of x) y := hstable x y hy Mmax (le_max_left _ _)
    have h2 : g Mmax y = g (N_of y) y := hstable y y (hx_U y) Mmax (le_max_right _ _)
    change g (N_of y) y = g (N_of x) y
    linarith
  have hg_inf_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g_inf := by
    intro x
    obtain ⟨N, U, hU_op, hxU, hEq, _⟩ := hloc x
    refine (hg_sm N x).congr_of_eventuallyEq ?_
    filter_upwards [hU_op.mem_nhds hxU] with y hy
    exact hEq y hy
  have hg_inf_morse : IsMorse n g_inf := by
    intro x _ hcx
    obtain ⟨N, U, hU_op, hxU, hEq, _⟩ := hloc x
    have hev : g_inf =ᶠ[𝓝 x] g N := by
      filter_upwards [hU_op.mem_nhds hxU] with y hy; exact hEq y hy
    rw [isNondegenerateCrit_congr_of_eventuallyEq hev]
    apply hg_morse N x (Set.mem_univ x)
    rwa [← isCriticalPt_congr_of_eventuallyEq hev]
  have hcrit_pres : (∀ k : ℕ, {x : M | IsCriticalPt n (g k) x} = {x : M | IsCriticalPt n (g 0) x}) →
      {x : M | IsCriticalPt n g_inf x} = {x : M | IsCriticalPt n (g 0) x} := by
    intro hall
    ext x
    simp only [Set.mem_ofPred_eq]
    obtain ⟨N, U, hU_op, hxU, hEq, _⟩ := hloc x
    have hev : g_inf =ᶠ[𝓝 x] g N := by
      filter_upwards [hU_op.mem_nhds hxU] with y hy; exact hEq y hy
    rw [isCriticalPt_congr_of_eventuallyEq hev]
    exact Set.ext_iff.mp (hall N) x
  have hchart_pres : ∀ (p : M) (idx : ℕ),
      (∀ k : ℕ, ∃ φ : OpenPartialHomeomorph M (Euc n),
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g k (φ.symm y) = g k p + morseQuad idx n y) →
      ∃ φ' : OpenPartialHomeomorph M (Euc n),
        p ∈ φ'.source ∧ φ' p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ' φ'.source ∧
        ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ φ'.symm φ'.target ∧
        ∀ y ∈ φ'.target, g_inf (φ'.symm y) = g_inf p + morseQuad idx n y := by
    intro p idx hcharts
    obtain ⟨N, U, hU_op, hpU, hEq, _⟩ := hloc p
    obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ := hcharts N
    let V : Set M := φ.source ∩ U
    have hV_open : IsOpen V := φ.open_source.inter hU_op
    let φ' : OpenPartialHomeomorph M (Euc n) := φ.restrOpen V hV_open
    have hsrc : φ'.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
    have hp_src' : p ∈ φ'.source := by rw [hsrc]; exact ⟨hp_src, hpU⟩
    have hsrc_sub : φ'.source ⊆ φ.source := by rw [hsrc]; exact Set.inter_subset_left
    have htgt_sub : φ'.target ⊆ φ.target := fun _ hy => hy.1
    refine ⟨φ', hp_src', hφp, hφ_sm.mono hsrc_sub, hφs_sm.mono htgt_sub, fun y hy => ?_⟩
    have hmemV : φ'.symm y ∈ V := by rw [← hsrc]; exact φ'.map_target hy
    change g_inf (φ.symm y) = g_inf p + morseQuad idx n y
    rw [hEq (φ.symm y) hmemV.2, hEq p hpU, hquad y (htgt_sub hy)]
  exact ⟨g_inf, hloc, hg_inf_sm, hg_inf_morse, hcrit_pres, hchart_pres⟩

/-- **Locally Finite Limit of Compact-Support `SmoothVectorField` Sequences**:
Given a sequence `X : ℕ → SmoothVectorField n M` and a locally finite family `K : ℕ → Set M` with
`∀ k, ∀ x ∉ K k, (X (k + 1)).toFun x = (X k).toFun x`, constructs a global `SmoothVectorField n M`
`X_inf` agreeing locally on an open neighborhood of every point `x : M` with `X N`! -/
theorem exists_locally_finite_limit_of_vf_sequence
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (X : ℕ → SmoothVectorField n M) (K : ℕ → Set M)
    (hK_lf : LocallyFinite K)
    (hX_out : ∀ k, ∀ x ∉ K k, (X (k + 1)).toFun x = (X k).toFun x) :
    ∃ X_inf : SmoothVectorField n M,
      ∀ x : M, ∃ (N : ℕ) (U : Set M), IsOpen U ∧ x ∈ U ∧
        (∀ y ∈ U, X_inf.toFun y = (X N).toFun y) ∧
        (∀ k ≥ N, ∀ y ∈ U, (X k).toFun y = (X N).toFun y) := by
  classical
  have hpick := exists_open_nhds_disjoint_tail_of_locallyFinite hK_lf
  choose N_of U_of hU_open hx_U hU_disj using hpick
  have hstable : ∀ (x y : M), y ∈ U_of x → ∀ k ≥ N_of x, (X k).toFun y = (X (N_of x)).toFun y := by
    intro x y hy k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, hX_out (N_of x + d) y (hU_disj x (N_of x + d) (by omega) y hy), ih (by omega)]
  let toF : ∀ x : M, TangentSpace (𝓘(ℝ, Euc n)) x := fun x => (X (N_of x)).toFun x
  have hloc : ∀ x : M, ∃ (N : ℕ) (U : Set M), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, toF y = (X N).toFun y) ∧ (∀ k ≥ N, ∀ y ∈ U, (X k).toFun y = (X N).toFun y) := by
    intro x
    refine ⟨N_of x, U_of x, hU_open x, hx_U x, fun y hy => ?_, fun k hk y hy => hstable x y hy k hk⟩
    let Mmax : ℕ := max (N_of x) (N_of y)
    have h1 : (X Mmax).toFun y = (X (N_of x)).toFun y := hstable x y hy Mmax (le_max_left _ _)
    have h2 : (X Mmax).toFun y = (X (N_of y)).toFun y := hstable y y (hx_U y) Mmax (le_max_right _ _)
    change (X (N_of y)).toFun y = (X (N_of x)).toFun y
    rw [← h2, h1]
  let X_inf : SmoothVectorField n M :=
    { toFun := toF
      smooth_chartVec := fun e he => by
        intro y hy
        obtain ⟨N, U, hU_op, hyU, hEq, _⟩ := hloc (e.symm y)
        have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
          e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_op
        have hev : chartVec e toF =ᶠ[𝓝 y] chartVec e (X N).toFun := by
          filter_upwards [hopen_tgt.mem_nhds ⟨hy, hyU⟩] with z hz
          unfold chartVec
          rw [hEq (e.symm z) hz.2]
        exact (((X N).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy) |>.congr_of_eventuallyEq
          hev).contDiffWithinAt }
  exact ⟨X_inf, hloc⟩

/-- **Continuous Boundary Extension on `CappedCylinder U` for Locally Finite Interior Limits**:
If `g_inf : CappedInterior U → ℝ` agrees locally with a sequence `g k` whose compact modification
supports `K k ⊆ CappedInterior U` are locally finite **in `CappedCylinder U`**, and `F₀` is a
continuous extension of `g 0` to `CappedCylinder U`, then `g_inf` extends to a globally continuous
`F_inf : CappedCylinder U → ℝ` agreeing with `F₀` on an open neighborhood of `M₀ ∪ M₁`! -/
theorem exists_continuous_cappedCylinder_extension_of_locallyFinite
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P}
    {F₀ : CappedCylinder U → ℝ} (hF₀_cont : Continuous F₀)
    {g : ℕ → CappedInterior U → ℝ} (hg0 : ∀ w : CappedInterior U, g 0 w = F₀ w.1)
    {g_inf : CappedInterior U → ℝ}
    (hginf_cont : Continuous g_inf)
    {K : ℕ → Set (CappedInterior U)}
    (hK_cpt : ∀ k, IsCompact (K k))
    (hK_lf_cyl : LocallyFinite (fun k => (Subtype.val : CappedInterior U → CappedCylinder U) '' K k))
    (hg_out : ∀ k, ∀ w ∉ K k, g (k + 1) w = g k w)
    (hginf_loc : ∀ w : CappedInterior U, ∃ N : ℕ, g_inf w = g N w) :
    ∃ F_inf : CappedCylinder U → ℝ,
      Continuous F_inf ∧
      (∀ w : CappedInterior U, F_inf w.1 = g_inf w) ∧
      (∀ z : CappedCylinder U, z ∉ CappedInterior U →
        ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, F_inf y = F₀ y) := by
  classical
  let K_cyl : ℕ → Set (CappedCylinder U) := fun k => Subtype.val '' K k
  have hKcyl_cpt : ∀ k, IsCompact (K_cyl k) := fun k => (hK_cpt k).image continuous_subtype_val
  let F_inf : CappedCylinder U → ℝ := fun z =>
    if hz : z ∈ CappedInterior U then g_inf ⟨z, hz⟩ else F₀ z
  have hFinf_int : ∀ w : CappedInterior U, F_inf w.1 = g_inf w := fun w => by
    dsimp only [F_inf]; exact dite_eq_left w.2
  have hFinf_eq_F0_outside : ∀ z : CappedCylinder U, (∀ k : ℕ, z ∉ K_cyl k) → F_inf z = F₀ z := by
    intro z hz
    by_cases hint : z ∈ CappedInterior U
    · rw [show F_inf z = g_inf ⟨z, hint⟩ by dsimp only [F_inf]; exact dite_eq_left hint]
      obtain ⟨N, hN⟩ := hginf_loc ⟨z, hint⟩
      rw [hN]
      have hconst : ∀ k : ℕ, g k ⟨z, hint⟩ = g 0 ⟨z, hint⟩ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [hg_out k ⟨z, hint⟩ (fun hmem => hz k ⟨⟨z, hint⟩, hmem, rfl⟩), ih]
      rw [hconst N, hg0 ⟨z, hint⟩]
    · dsimp only [F_inf]; exact dite_eq_right hint
  have hbdry : ∀ z : CappedCylinder U, z ∉ CappedInterior U →
      ∃ V : Set (CappedCylinder U), IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, F_inf y = F₀ y := by
    intro z hz
    obtain ⟨W, hWz, hfin⟩ := hK_lf_cyl z
    obtain ⟨W₀, hW₀W, hW₀_open, hzW₀⟩ := _root_.mem_nhds_iff.mp hWz
    let Bad : Set (CappedCylinder U) := ⋃ k ∈ hfin.toFinset, K_cyl k
    have hBad_closed : IsClosed Bad :=
      (Finset.finite_toSet _).isClosed_biUnion fun k _ => (hKcyl_cpt k).isClosed
    let V : Set (CappedCylinder U) := W₀ \ Bad
    have hV_open : IsOpen V := hW₀_open.sdiff hBad_closed
    have hzV : z ∈ V := by
      refine ⟨hzW₀, fun hbad => ?_⟩
      rcases Set.mem_iUnion₂.mp hbad with ⟨k, _, ⟨w, _, rfl⟩⟩
      exact hz w.2
    refine ⟨V, hV_open, hzV, fun y hy => hFinf_eq_F0_outside y fun k hyk => ?_⟩
    have hk_fin : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨y, hyk, hW₀W hy.1⟩
    exact hy.2 (Set.mem_iUnion₂.mpr ⟨k, hk_fin, hyk⟩)
  have hFinf_cont : Continuous F_inf := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z ∈ CappedInterior U
    · have hcont_on : ContinuousOn F_inf (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (CappedInterior U).domRestrict F_inf = g_inf := funext fun w => hFinf_int w
        rw [hEq]; exact hginf_cont
      exact hcont_on.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
    · obtain ⟨V, hV_open, hzV, hV_eq⟩ := hbdry z hint
      exact hF₀_cont.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨V, hV_open.mem_nhds hzV, fun y hy => (hV_eq y hy).symm⟩)
  exact ⟨F_inf, hFinf_cont, hFinf_int, hbdry⟩

end LocallyFiniteLimits

/-! ## Part 1B — Alternating Wall Signs, Perturbation Stability & Wall-Window Trapping -/

section WallBarrierStabilityAndWindows

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Strict alternating wall-collar signs for a smooth vector field `X` on `CappedInterior U`
relative to `(r_sm, slabCut, δ_wall)` with polarity `s : Bool` (`s = true` means even walls `> 0`,
odd walls `< 0`; `s = false` flips signs, matching `X.neg` cleanly under duality!). -/
def HasAlternatingWallSigns {U : Set P}
    (r_sm : CappedCylinder U → ℝ) (slabCut δ_wall : ℕ → ℝ) (s : Bool)
    (X : SmoothVectorField 5 (CappedInterior U)) : Prop :=
  (∀ (k : ℕ) (w : CappedInterior U),
    |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
      if s then 0 < X.lieDeriv (r_sm ∘ Subtype.val) w
      else X.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
  (∀ (k : ℕ) (w : CappedInterior U),
    |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
      if s then X.lieDeriv (r_sm ∘ Subtype.val) w < 0
      else 0 < X.lieDeriv (r_sm ∘ Subtype.val) w)

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
lemma HasAlternatingWallSigns.neg {U : Set P}
    {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ} {s : Bool}
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX : HasAlternatingWallSigns r_sm slabCut δ_wall s X) :
    HasAlternatingWallSigns r_sm slabCut δ_wall (!s) X.neg := by
  have hneg : ∀ w, X.neg.lieDeriv (r_sm ∘ Subtype.val) w = -X.lieDeriv (r_sm ∘ Subtype.val) w := by
    intro w; unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  constructor
  · intro k w hw
    have h1 := hX.1 k w hw
    rw [hneg w]
    cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith
  · intro k w hw
    have h1 := hX.2 k w hw
    rw [hneg w]
    cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Explicit sign of `X.lieDeriv (r_sm ∘ Subtype.val)` on wall `j` (either strictly `> 0` or `< 0`). -/
lemma HasAlternatingWallSigns.wall_sign {U : Set P}
    {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ} {s : Bool}
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX : HasAlternatingWallSigns r_sm slabCut δ_wall s X) (j : ℕ) :
    (∀ w : CappedInterior U, |r_sm w.1 - slabCut j| ≤ δ_wall j → 0 < X.lieDeriv (r_sm ∘ Subtype.val) w) ∨
    (∀ w : CappedInterior U, |r_sm w.1 - slabCut j| ≤ δ_wall j → X.lieDeriv (r_sm ∘ Subtype.val) w < 0) := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2]
    cases s
    · right; intro w hw; simpa using hX.1 k w hw
    · left; intro w hw; simpa using hX.1 k w hw
  · cases s
    · left; intro w hw; simpa using hX.2 k w hw
    · right; intro w hw; simpa using hX.2 k w hw

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Between any two consecutive walls `j` and `j + 1`, ONE wall pushes strictly right (`> 0`) and
the OTHER pushes strictly left (`< 0`). -/
lemma HasAlternatingWallSigns.exists_pos_in_pair {U : Set P}
    {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ} {s : Bool}
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX : HasAlternatingWallSigns r_sm slabCut δ_wall s X) (j : ℕ) :
    ∃ i : ℕ, (i = j ∨ i = j + 1) ∧
      ∀ w : CappedInterior U, |r_sm w.1 - slabCut i| ≤ δ_wall i → 0 < X.lieDeriv (r_sm ∘ Subtype.val) w := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2]
    cases s
    · refine ⟨2 * k + 1, Or.inr rfl, fun w hw => by simpa using hX.2 k w hw⟩
    · refine ⟨2 * k, Or.inl rfl, fun w hw => by simpa using hX.1 k w hw⟩
  · cases s
    · refine ⟨2 * k + 1, Or.inl rfl, fun w hw => by simpa using hX.2 k w hw⟩
    · refine ⟨2 * (k + 1), Or.inr (by ring), fun w hw => by simpa using hX.1 (k + 1) w hw⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
lemma HasAlternatingWallSigns.exists_neg_in_pair {U : Set P}
    {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ} {s : Bool}
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX : HasAlternatingWallSigns r_sm slabCut δ_wall s X) (j : ℕ) :
    ∃ i : ℕ, (i = j ∨ i = j + 1) ∧
      ∀ w : CappedInterior U, |r_sm w.1 - slabCut i| ≤ δ_wall i → X.lieDeriv (r_sm ∘ Subtype.val) w < 0 := by
  obtain ⟨i, hi, hpos⟩ := hX.neg.exists_pos_in_pair j
  refine ⟨i, hi, fun w hw => ?_⟩
  have h1 := hpos w hw
  unfold SmoothVectorField.neg at h1
  rw [SmoothVectorField.lieDeriv_smul] at h1
  linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Wall-Barrier Stability under Small Compactly Supported Vector-Field Perturbations**:
If `X_base` satisfies `HasAlternatingWallSigns r_sm slabCut δ_wall s X_base` (with uniformly
spaced `slabCut` and `δ_wall k ≤ 1 / 16`), then for ANY compact `K_supp ⊆ CappedInterior U` there
exists a uniform tolerance `ε > 0` such that for ANY smooth vector field `Y` vanishing outside
`K_supp` with `∀ w ∈ K_supp, |Y.lieDeriv (r_sm ∘ Subtype.val) w| < ε`, the perturbed vector field
`X_base.add Y` STILL satisfies `HasAlternatingWallSigns r_sm slabCut δ_wall s (X_base.add Y)`! -/
theorem wall_barrier_preserved_of_small_vf_perturbation
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {s : Bool} {X_base : SmoothVectorField 5 (CappedInterior U)}
    (hX_base : HasAlternatingWallSigns r_sm slabCut δ_wall s X_base)
    {K_supp : Set (CappedInterior U)} (hK_cpt : IsCompact K_supp) :
    ∃ ε > 0, ∀ Y : SmoothVectorField 5 (CappedInterior U),
      (∀ w ∉ K_supp, Y.toFun w = 0) →
      (∀ w ∈ K_supp, |Y.lieDeriv (r_sm ∘ Subtype.val) w| < ε) →
      HasAlternatingWallSigns r_sm slabCut δ_wall s (X_base.add Y) := by
  classical
  have hslab_unbdd : ∀ n : ℕ, slabCut 0 + (n : ℝ) * (1 / 4) ≤ slabCut n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => push_cast; linarith [hslab_step k]
  -- Find `N_max : ℕ` above all `r_sm` values on compact `K_supp`.
  have hN_ex : ∃ N_max : ℕ, ∀ w ∈ K_supp, r_sm w.1 + 1 ≤ slabCut N_max := by
    rcases K_supp.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ h => h.elim⟩
    · obtain ⟨w_max, _, hw_max⟩ := hK_cpt.exists_isMaxOn hKne hr_int.continuous.continuousOn
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * (r_sm w_max.1 + 1 - slabCut 0) + 1)
      refine ⟨N, fun w hw => ?_⟩
      have h1 : r_sm w.1 ≤ r_sm w_max.1 := hw_max hw
      linarith [hslab_unbdd N]
  obtain ⟨N_max, hN_max⟩ := hN_ex
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  -- For each `j < N_max`, compute a strict lower bound `m j > 0` for `|X_base.lieDeriv r_sm|` on
  -- the compact intersection `K_supp ∩ {w | |r_sm w.1 - slabCut j| ≤ δ_wall j}`!
  have hmin_each : ∀ j : ℕ, ∃ m_j > 0, ∀ w ∈ K_supp,
      |r_sm w.1 - slabCut j| ≤ δ_wall j → m_j ≤ |X_base.lieDeriv (r_sm ∘ Subtype.val) w| := by
    intro j
    let C_j : Set (CappedInterior U) := K_supp ∩ {w | |r_sm w.1 - slabCut j| ≤ δ_wall j}
    have hCj_cpt : IsCompact C_j :=
      hK_cpt.inter_right (isClosed_le (continuous_abs.comp (hr_int.continuous.sub continuous_const)) continuous_const)
    rcases C_j.eq_empty_or_nonempty with hCe | hCne
    · refine ⟨1, zero_lt_one, fun w hwK hwW => ?_⟩
      have hmem : w ∈ C_j := ⟨hwK, hwW⟩
      rw [hCe] at hmem; exact hmem.elim
    · have hcont : Continuous (fun w => |X_base.lieDeriv (r_sm ∘ Subtype.val) w|) :=
        continuous_abs.comp (X_base.contMDiff_lieDeriv hr_int).continuous
      obtain ⟨w₀, hw₀C, hw₀_min⟩ := hCj_cpt.exists_isMinOn hCne hcont.continuousOn
      have hpos : 0 < |X_base.lieDeriv (r_sm ∘ Subtype.val) w₀| := by
        rcases hX_base.wall_sign j with hgt | hlt
        · exact abs_pos.mpr (hgt w₀ hw₀C.2).ne'
        · exact abs_pos.mpr (hlt w₀ hw₀C.2).ne
      exact ⟨|X_base.lieDeriv (r_sm ∘ Subtype.val) w₀|, hpos, fun w hwK hwW => hw₀_min ⟨hwK, hwW⟩⟩
  choose m_of hm_pos hm_le using hmin_each
  let S : Finset ℕ := Finset.range (N_max + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨j₀, _, hj₀_min⟩ := S.exists_min_image m_of hS_ne
  refine ⟨m_of j₀, hm_pos j₀, fun Y hY_van hY_lt => ?_⟩
  have hpert_j : ∀ (j : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut j| ≤ δ_wall j →
      |Y.lieDeriv (r_sm ∘ Subtype.val) w| < |X_base.lieDeriv (r_sm ∘ Subtype.val) w| ∨
        Y.lieDeriv (r_sm ∘ Subtype.val) w = 0 := by
    intro j w hwW
    by_cases hwK : w ∈ K_supp
    · left
      have hj_lt : j < N_max + 1 := by
        by_contra hge; push Not at hge
        have h1 : slabCut N_max ≤ slabCut j := hslab_mono.monotone (by omega)
        have h2 : r_sm w.1 + 1 ≤ slabCut N_max := hN_max w hwK
        have h3 := (abs_le.mp hwW).1
        linarith [hδ_le j]
      have h1 : m_of j₀ ≤ m_of j := hj₀_min j (Finset.mem_range.mpr hj_lt)
      have h2 : m_of j ≤ |X_base.lieDeriv (r_sm ∘ Subtype.val) w| := hm_le j w hwK hwW
      linarith [hY_lt w hwK]
    · right
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (Y.toFun w) = 0
      rw [hY_van w hwK, map_zero]
  constructor
  · intro k w hwW
    rw [SmoothVectorField.lieDeriv_add]
    have hbase := hX_base.1 k w hwW
    rcases hpert_j (2 * k) w hwW with hlt | h0
    · cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at hbase ⊢
      · rw [abs_of_neg hbase] at hlt; linarith [(abs_lt.mp hlt).2]
      · rw [abs_of_pos hbase] at hlt; linarith [(abs_lt.mp hlt).1]
    · rw [h0, add_zero]; exact hbase
  · intro k w hwW
    rw [SmoothVectorField.lieDeriv_add]
    have hbase := hX_base.2 k w hwW
    rcases hpert_j (2 * k + 1) w hwW with hlt | h0
    · cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at hbase ⊢
      · rw [abs_of_pos hbase] at hlt; linarith [(abs_lt.mp hlt).1]
      · rw [abs_of_neg hbase] at hlt; linarith [(abs_lt.mp hlt).2]
    · rw [h0, add_zero]; exact hbase

/-- Lower-endpoint expansion for wall windows: `none ↦ none`, `some 0 ↦ none`, `some (j + 1) ↦ some j`. -/
def expandLo : Option ℕ → Option ℕ
  | none => none
  | some 0 => none
  | some (j + 1) => some j

/-- Open wall window `(slabCut j, slabCut hi)` if `lo = some j`, or `(-∞, slabCut hi)` if `lo = none`. -/
def openWallWindow {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (lo : Option ℕ) (hi : ℕ) : Set (CappedInterior U) :=
  match lo with
  | none => {w | r_sm w.1 < slabCut hi}
  | some j => {w | slabCut j < r_sm w.1 ∧ r_sm w.1 < slabCut hi}

/-- Closed wall window `[slabCut j, slabCut hi]` if `lo = some j`, or `(-∞, slabCut hi]` if `lo = none`. -/
def closedWallWindow {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (lo : Option ℕ) (hi : ℕ) : Set (CappedInterior U) :=
  match lo with
  | none => {w | r_sm w.1 ≤ slabCut hi}
  | some j => {w | slabCut j ≤ r_sm w.1 ∧ r_sm w.1 ≤ slabCut hi}

/-- Open slab `m`: `(-∞, slabCut 0)` for `m = 0`, and `(slabCut (m - 1), slabCut m)` for `m ≥ 1`. -/
def slabLo (m : ℕ) : Option ℕ := if m = 0 then none else some (m - 1)

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma isOpen_openWallWindow {U : Set P} {r_sm : CappedCylinder U → ℝ} (hr_cont : Continuous r_sm)
    (slabCut : ℕ → ℝ) (lo : Option ℕ) (hi : ℕ) :
    IsOpen (openWallWindow r_sm slabCut lo hi) := by
  cases lo with
  | none => exact isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const
  | some j =>
    exact (isOpen_lt continuous_const (hr_cont.comp continuous_subtype_val)).inter
      (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const)

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma isClosed_closedWallWindow {U : Set P} {r_sm : CappedCylinder U → ℝ} (hr_cont : Continuous r_sm)
    (slabCut : ℕ → ℝ) (lo : Option ℕ) (hi : ℕ) :
    IsClosed (closedWallWindow r_sm slabCut lo hi) := by
  cases lo with
  | none => exact isClosed_le (hr_cont.comp continuous_subtype_val) continuous_const
  | some j =>
    exact (isClosed_le continuous_const (hr_cont.comp continuous_subtype_val)).inter
      (isClosed_le (hr_cont.comp continuous_subtype_val) continuous_const)

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma openWallWindow_subset_closed {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (lo : Option ℕ) (hi : ℕ) :
    openWallWindow r_sm slabCut lo hi ⊆ closedWallWindow r_sm slabCut lo hi := by
  cases lo with
  | none => exact fun _ hw => show r_sm _ ≤ slabCut hi from le_of_lt hw
  | some j => exact fun _ hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma openWallWindow_subset_expand {U : Set P} (r_sm : CappedCylinder U → ℝ) {slabCut : ℕ → ℝ}
    (hmono : StrictMono slabCut) (lo : Option ℕ) (hi : ℕ) :
    openWallWindow r_sm slabCut lo hi ⊆ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) := by
  have hhi : slabCut hi < slabCut (hi + 1) := hmono (Nat.lt_succ_self hi)
  cases lo with
  | none => exact fun _ hw => lt_trans hw hhi
  | some j =>
    cases j with
    | zero => exact fun _ hw => lt_trans hw.2 hhi
    | succ r =>
      have hlo : slabCut r < slabCut (r + 1) := hmono (Nat.lt_succ_self r)
      exact fun _ hw => ⟨lt_trans hlo hw.1, lt_trans hw.2 hhi⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Compactness of any closed height slab `{a ≤ F ≤ b}` intersected with `closedWallWindow lo hi`
inside `CappedInterior U`, whenever `F : CappedCylinder U → ℝ` is continuous with `F = A_bot` on
`M₀`, `F = B_top` on `M₁`, and `A_bot < a ≤ b < B_top`! -/
lemma isCompact_closedWallWindow_height_slab {U : Set P}
    {r_sm : CappedCylinder U → ℝ} (hr_cont : Continuous r_sm)
    (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    {slabCut : ℕ → ℝ} {F : CappedCylinder U → ℝ} (hF_cont : Continuous F)
    {A_bot B_top : ℝ}
    (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u))
    (lo : Option ℕ) (hi : ℕ) {a b : ℝ} (ha : A_bot < a) (hb : b < B_top) :
    IsCompact {w : CappedInterior U |
      w ∈ closedWallWindow r_sm slabCut lo hi ∧ a ≤ F w.1 ∧ F w.1 ≤ b} := by
  let K_cyl : Set (CappedCylinder U) :=
    r_sm ⁻¹' Set.Iic (slabCut hi) ∩ {z | a ≤ F z ∧ F z ≤ b}
  have hKcyl_cpt : IsCompact K_cyl :=
    (isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut hi)).inter_right
      ((isClosed_le continuous_const hF_cont).inter (isClosed_le hF_cont continuous_const))
  have hKcyl_int : K_cyl ⊆ CappedInterior U := by
    intro z hz
    rw [cappedInterior_eq_compl_ends]
    rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
    · rcases hF_bot x with h | h <;> linarith [hz.2.1, hz.2.2]
    · rcases hF_top u with h | h <;> linarith [hz.2.1, hz.2.2]
  have hS_full : IsCompact {w : CappedInterior U | r_sm w.1 ≤ slabCut hi ∧ a ≤ F w.1 ∧ F w.1 ≤ b} := by
    rw [Topology.IsInducing.subtypeVal'.isCompact_iff]
    have himg : (Subtype.val : CappedInterior U → CappedCylinder U) ''
        {w : CappedInterior U | r_sm w.1 ≤ slabCut hi ∧ a ≤ F w.1 ∧ F w.1 ≤ b} = K_cyl := by
      ext z
      constructor
      · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨h1, h2, h3⟩
      · intro hz; exact ⟨⟨z, hKcyl_int hz⟩, ⟨hz.1, hz.2.1, hz.2.2⟩, rfl⟩
    rw [himg]; exact hKcyl_cpt
  refine hS_full.of_isClosed_subset
    ((isClosed_closedWallWindow hr_cont slabCut lo hi).inter
      ((isClosed_le continuous_const (hF_cont.comp continuous_subtype_val)).inter
        (isClosed_le (hF_cont.comp continuous_subtype_val) continuous_const))) ?_
  intro w ⟨hwW, h1, h2⟩
  cases lo with
  | none => exact ⟨hwW, h1, h2⟩
  | some j => exact ⟨hwW.2, h1, h2⟩

/-- 5D specialization of `neg_vf_flow_props` avoiding `4 + 1` vs `5` typeclass synthesis friction. -/
private lemma neg_vf_flow_props_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {X : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ))
    (hΦ_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ τ x)) (X.lieDeriv g (Φ t x)) t) :
    let Φ_neg : ℝ → M → M := fun t x => Φ (-t) x
    (∀ x, Φ_neg 0 x = x) ∧
    (∀ s t x, Φ_neg s (Φ_neg t x) = Φ_neg (s + t) x) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_neg) ∧
    (∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ_neg τ x)) (X.neg.lieDeriv g (Φ_neg t x)) t) := by
  intro Φ_neg
  have hneg_lie : ∀ (g : M → ℝ) (x : M), X.neg.lieDeriv g x = -(X.lieDeriv g x) := fun g x => by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  refine ⟨fun x => by simp [Φ_neg, hΦ0],
    fun s t x => by dsimp only [Φ_neg]; rw [hΦ_add]; congr 1; ring,
    hΦ_sm.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun g hg t x => ?_⟩
  have h1 := (hΦ_deriv g hg (-t) x).comp t (hasDerivAt_neg t)
  simpa [Φ_neg, Function.comp_def, hneg_lie] using h1

/-- 5D specialization of `neg_vf_lieDeriv_neg`: `X.neg.lieDeriv (-g) x = X.lieDeriv g x`. -/
private lemma neg_vf_lieDeriv_neg_5d
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    (X : SmoothVectorField 5 M) {g : M → ℝ}
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    X.neg.lieDeriv (fun y => -g y) x = X.lieDeriv g x := by
  have hneg_lie : X.neg.lieDeriv (fun y => -g y) x = -(X.lieDeriv (fun y => -g y) x) := by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  rw [hneg_lie]
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := g) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hg x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) = fderiv ℝ (fun t : ℝ => -t) (g x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
  have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ g) x (X.toFun x) : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
        ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ) :=
    congrArg (fun L => (L (X.toFun x) : ℝ)) hcomp
  have h2 : fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal 5 g x (X.toFun x)) =
      -(mfderivReal 5 g x (X.toFun x)) := by
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) (g x) := (hasDerivAt_id (g x)).neg
    rw [hd.hasFDerivAt.fderiv]; simp
  have hmf : mfderivReal 5 (fun y => -g y) x (X.toFun x) =
      -(mfderivReal 5 g x (X.toFun x)) :=
    h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ)) hneg_d).trans h2)
  change -(mfderivReal 5 (fun y => -g y) x (X.toFun x)) = mfderivReal 5 g x (X.toFun x)
  rw [hmf, neg_neg]

/-- **1D Finite-Interval Right Wall Barrier**: if `h` is continuous on `[0, T]` (`0 ≤ T`), has
`h 0 < b`, and whenever `t ∈ [0, T]` with `h t ∈ (b - η, b + η)` has `HasDerivAt h d t` with `d < 0`,
then `∀ t ∈ [0, T], h t < b`! -/
lemma wall_barrier_right_Icc {b η T : ℝ} (hη : 0 < η) (_hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc 0 T))
    (h0 : h 0 < b)
    (hright : ∀ t ∈ Set.Icc 0 T, h t ∈ Set.Ioo (b - η) (b + η) → ∃ d < 0, HasDerivAt h d t) :
    ∀ t ∈ Set.Icc 0 T, h t < b := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨t₀, ht₀, hge⟩
  let S : Set ℝ := Set.Icc 0 T ∩ {t | b ≤ h t}
  have hS_cpt : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      (hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      (fun _ ht => ht.1)
  obtain ⟨t_star, ht_star, hmin⟩ := hS_cpt.exists_isMinOn ⟨t₀, ht₀, hge⟩ continuousOn_id
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_star.1.1 fun hEq => by
    have h1 : b ≤ h t_star := ht_star.2
    rw [← hEq] at h1; linarith
  have hbefore : ∀ s ∈ Set.Ico 0 t_star, h s < b := fun s hs => by
    by_contra hnot; push Not at hnot
    exact not_le_of_gt hs.2 (hmin ⟨⟨hs.1, hs.2.le.trans ht_star.1.2⟩, hnot⟩)
  have hval_eq : h t_star = b := by
    refine le_antisymm ?_ ht_star.2
    by_contra hgt; push Not at hgt
    have hcont_at : ContinuousWithinAt h (Set.Icc 0 T) t_star := hh_cont t_star ht_star.1
    have hev := hcont_at.eventually (Ioi_mem_nhds hgt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε_pos, hε_sub⟩
    let s : ℝ := max 0 (t_star - ε / 2)
    have hs_lt : s < t_star := max_lt ht_pos (by linarith)
    have hs_ge0 : 0 ≤ s := le_max_left _ _
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs_ge0, hs_lt.le.trans ht_star.1.2⟩
    have hs_dist : dist s t_star < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : t_star - ε / 2 ≤ s := le_max_right _ _
      linarith
    have hgt_s : b < h s := hε_sub hs_dist hs_Icc
    linarith [hbefore s ⟨hs_ge0, hs_lt⟩]
  -- Near `t_star`, `h s ∈ Ioo (b - η) (b + η)`, so `h` is strictly decreasing on `[t₁, t_star]`, contradiction!
  have hcont_at : ContinuousWithinAt h (Set.Icc 0 T) t_star := hh_cont t_star ht_star.1
  have hev := hcont_at.eventually (Ioo_mem_nhds (by linarith [hval_eq] : b - η < h t_star)
    (by linarith [hval_eq] : h t_star < b + η))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε_pos, hε_sub⟩
  let t₁ : ℝ := max 0 (t_star - ε / 2)
  have ht₁_ge0 : 0 ≤ t₁ := le_max_left _ _
  have ht₁_lt : t₁ < t_star := max_lt ht_pos (by linarith)
  have hanti : AntitoneOn h (Set.Icc t₁ t_star) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t_star)
      (hh_cont.mono (by exact fun s hs => ⟨ht₁_ge0.trans hs.1, hs.2.trans ht_star.1.2⟩)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨ht₁_ge0.trans hs.1.le, hs.2.le.trans ht_star.1.2⟩
      have hs_dist : dist s t_star < ε := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
        have : t_star - ε / 2 ≤ t₁ := le_max_right _ _
        linarith [hs.1]
      obtain ⟨_, _, hd⟩ := hright s hs_Icc (hε_sub hs_dist hs_Icc)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨ht₁_ge0.trans hs.1.le, hs.2.le.trans ht_star.1.2⟩
      have hs_dist : dist s t_star < ε := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
        have : t_star - ε / 2 ≤ t₁ := le_max_right _ _
        linarith [hs.1]
      obtain ⟨d, hd_neg, hd⟩ := hright s hs_Icc (hε_sub hs_dist hs_Icc)
      rw [hd.deriv]; exact hd_neg.le
  have hle := hanti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
  have hlt := hbefore t₁ ⟨ht₁_ge0, ht₁_lt⟩
  linarith

/-- **1D Finite-Interval Left Wall Barrier**: dual of `wall_barrier_right_Icc` via `-h`. -/
lemma wall_barrier_left_Icc {a η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc 0 T))
    (h0 : a < h 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, h t ∈ Set.Ioo (a - η) (a + η) → ∃ d > 0, HasDerivAt h d t) :
    ∀ t ∈ Set.Icc 0 T, a < h t := by
  have hneg := wall_barrier_right_Icc (b := -a) (η := η) (T := T) hη hT hh_cont.neg
    (show -h 0 < -a by linarith) (fun t ht hmem => by
      have hm : -a - η < -h t ∧ -h t < -a + η := hmem
      obtain ⟨d, hd_pos, hd⟩ := hleft t ht ⟨by linarith [hm.2], by linarith [hm.1]⟩
      exact ⟨-d, by linarith, hd.neg⟩)
  intro t ht
  have h1 : -h t < -a := hneg t ht
  linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Clean non-dependent clopen core for finite-time trapping inside an open `r_sm`-interval
`(a_L, b_R)` (or `(-∞, b_R)` when `a_L_opt = none`) under a normalized flow on `W`! -/
private lemma wall_window_trapping_core
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {b_R η_R : ℝ} (hηR_pos : 0 < η_R)
    (hR_neg : ∀ w ∈ W, |r_sm w.1 - b_R| ≤ η_R → X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0)
    (a_L_opt : Option (ℝ × ℝ))
    (hL_pos : ∀ a_L η_L, a_L_opt = some (a_L, η_L) →
      0 < η_L ∧ ∀ w ∈ W, |r_sm w.1 - a_L| ≤ η_L → 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w)
    {a_lo b_hi : ℝ}
    (hK_W : ∀ w : CappedInterior U,
      r_sm w.1 ≤ b_R → (∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L ≤ r_sm w.1) →
      a_lo ≤ g w → g w ≤ b_hi → w ∈ W)
    {z : CappedInterior U}
    (hz_R : r_sm z.1 < b_R)
    (hz_L : ∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L < r_sm z.1)
    (hz_lo : a_lo ≤ g z) {T : ℝ} (hT0 : 0 ≤ T) (hT_hi : g z + T ≤ b_hi) :
    ∀ t ∈ Set.Icc 0 T,
      r_sm (Φ_norm t z).1 < b_R ∧
      (∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L < r_sm (Φ_norm t z).1) ∧
      g (Φ_norm t z) = g z + t ∧
      Φ_norm t z ∈ W := by
  classical
  have hflow_cont : Continuous (fun t : ℝ => Φ_norm t z) :=
    hΦ_cont.comp (continuous_id.prodMk continuous_const)
  let P_open : Set (CappedInterior U) :=
    match a_L_opt with
    | none => {w | r_sm w.1 < b_R}
    | some (a_L, _) => {w | a_L < r_sm w.1 ∧ r_sm w.1 < b_R}
  have hPopen_isOpen : IsOpen P_open := by
    cases a_L_opt with
    | none => exact isOpen_lt hr_int.continuous continuous_const
    | some p => exact (isOpen_lt continuous_const hr_int.continuous).inter (isOpen_lt hr_int.continuous continuous_const)
  have hPopen_iff : ∀ w, w ∈ P_open ↔
      r_sm w.1 < b_R ∧ ∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L < r_sm w.1 := by
    intro w
    cases a_L_opt with
    | none =>
      simp only [P_open, Set.mem_ofPred_eq, reduceCtorEq, false_implies, implies_true, and_true]
    | some p =>
      rcases p with ⟨a₀, η₀⟩
      simp only [P_open, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun a η ⟨ha, _⟩ => ha ▸ h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1 a₀ η₀ ⟨rfl, rfl⟩, h2⟩
  have hz_Popen : z ∈ P_open := (hPopen_iff z).mpr ⟨hz_R, hz_L⟩
  have hmain : ∀ t ∈ Set.Icc 0 T, Φ_norm t z ∈ P_open ∧ g (Φ_norm t z) = g z + t := by
    by_contra hnot
    let Good : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, Φ_norm s z ∈ P_open ∧ g (Φ_norm s z) = g z + s}
    have h0_Good : (0 : ℝ) ∈ Good := ⟨⟨le_rfl, hT0⟩, fun s hs => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0; rw [hΦ0, add_zero]; exact ⟨hz_Popen, rfl⟩⟩
    have hGood_bdd : BddAbove Good := ⟨T, fun t ht => ht.1.2⟩
    let t_star : ℝ := sSup Good
    have ht_star_Icc : t_star ∈ Set.Icc 0 T :=
      ⟨le_csSup hGood_bdd h0_Good, csSup_le ⟨0, h0_Good⟩ fun t ht => ht.1.2⟩
    have hbefore : ∀ s ∈ Set.Ico 0 t_star, Φ_norm s z ∈ P_open ∧ g (Φ_norm s z) = g z + s := by
      intro s hs
      obtain ⟨t', ht'_G, hst'⟩ := exists_lt_of_lt_csSup ⟨0, h0_Good⟩ hs.2
      exact ht'_G.2 s ⟨hs.1, hst'.le⟩
    have hg_star : g (Φ_norm t_star z) = g z + t_star := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, hΦ0, add_zero]
      · have hlim1 : Tendsto (fun s => g (Φ_norm s z)) (𝓝[<] t_star) (𝓝 (g (Φ_norm t_star z))) :=
          (hg.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun s => g z + s) (𝓝[<] t_star) (𝓝 (g z + t_star)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : (fun s => g (Φ_norm s z)) =ᶠ[𝓝[<] t_star] fun s => g z + s := by
          filter_upwards [Ioo_mem_nhdsLT hpos] with s hs; exact (hbefore s ⟨hs.1.le, hs.2⟩).2
        exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
    have hstar_R_le : r_sm (Φ_norm t_star z).1 ≤ b_R := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, hΦ0]; exact hz_R.le
      · have hlim : Tendsto (fun s => r_sm (Φ_norm s z).1) (𝓝[<] t_star) (𝓝 (r_sm (Φ_norm t_star z).1)) :=
          (hr_int.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
        exact ((hPopen_iff _).mp (hbefore s ⟨hs.1.le, hs.2⟩).1).1.le
    have hstar_L_ge : ∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L ≤ r_sm (Φ_norm t_star z).1 := by
      intro a_L η_L hEq
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, hΦ0]; exact (hz_L a_L η_L hEq).le
      · have hlim : Tendsto (fun s => r_sm (Φ_norm s z).1) (𝓝[<] t_star) (𝓝 (r_sm (Φ_norm t_star z).1)) :=
          (hr_int.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
        exact (((hPopen_iff _).mp (hbefore s ⟨hs.1.le, hs.2⟩).1).2 a_L η_L hEq).le
    have hstar_W : Φ_norm t_star z ∈ W :=
      hK_W _ hstar_R_le hstar_L_ge (by rw [hg_star]; linarith [ht_star_Icc.1]) (by rw [hg_star]; linarith [ht_star_Icc.2])
    have hstar_Popen : Φ_norm t_star z ∈ P_open := by
      rw [hPopen_iff]
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, hΦ0]; exact ⟨hz_R, hz_L⟩
      · refine ⟨lt_of_le_of_ne hstar_R_le fun hEq => ?_, fun a_L η_L hOpt => lt_of_le_of_ne (hstar_L_ge a_L η_L hOpt) fun hEq => ?_⟩
        · let U_R : Set (CappedInterior U) := W ∩ {w | |r_sm w.1 - b_R| < η_R}
          have hUR_open : IsOpen U_R :=
            hW_open.inter (isOpen_lt (continuous_abs.comp (hr_int.continuous.sub continuous_const)) continuous_const)
          have hstar_UR : Φ_norm t_star z ∈ U_R :=
            ⟨hstar_W, by change |r_sm (Φ_norm t_star z).1 - b_R| < η_R; rw [hEq, sub_self, abs_zero]; exact hηR_pos⟩
          obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
            (hflow_cont.continuousAt.eventually (hUR_open.mem_nhds hstar_UR))
          let t₁ : ℝ := max 0 (t_star - ε / 2)
          have ht₁_lt : t₁ < t_star := max_lt hpos (by linarith)
          have ht₁_ge0 : 0 ≤ t₁ := le_max_left _ _
          have hanti : AntitoneOn (fun s => r_sm (Φ_norm s z).1) (Set.Icc t₁ t_star) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t_star)
              (hr_int.continuous.comp hflow_cont).continuousOn
              (fun s _ => (hΦ_deriv (r_sm ∘ Subtype.val) hr_int s z).differentiableAt.differentiableWithinAt) ?_
            intro s hs; rw [interior_Icc] at hs
            have hs_ball : s ∈ Metric.ball t_star ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hs.2])]
              have : t_star - ε / 2 ≤ t₁ := le_max_right _ _; linarith [hs.1]
            change deriv (fun τ => (r_sm ∘ Subtype.val) (Φ_norm τ z)) s ≤ 0
            rw [(hΦ_deriv (r_sm ∘ Subtype.val) hr_int s z).deriv]
            exact (hR_neg _ (hε_sub hs_ball).1 (hε_sub hs_ball).2.le).le
          have h1 := hanti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
          have h2 := ((hPopen_iff _).mp (hbefore t₁ ⟨ht₁_ge0, ht₁_lt⟩).1).1
          linarith
        · obtain ⟨hηL_pos, hL_gt⟩ := hL_pos a_L η_L hOpt
          let U_L : Set (CappedInterior U) := W ∩ {w | |r_sm w.1 - a_L| < η_L}
          have hUL_open : IsOpen U_L :=
            hW_open.inter (isOpen_lt (continuous_abs.comp (hr_int.continuous.sub continuous_const)) continuous_const)
          have hstar_UL : Φ_norm t_star z ∈ U_L :=
            ⟨hstar_W, by change |r_sm (Φ_norm t_star z).1 - a_L| < η_L; rw [← hEq, sub_self, abs_zero]; exact hηL_pos⟩
          obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
            (hflow_cont.continuousAt.eventually (hUL_open.mem_nhds hstar_UL))
          let t₁ : ℝ := max 0 (t_star - ε / 2)
          have ht₁_lt : t₁ < t_star := max_lt hpos (by linarith)
          have ht₁_ge0 : 0 ≤ t₁ := le_max_left _ _
          have hmono_L : MonotoneOn (fun s => r_sm (Φ_norm s z).1) (Set.Icc t₁ t_star) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t_star)
              (hr_int.continuous.comp hflow_cont).continuousOn
              (fun s _ => (hΦ_deriv (r_sm ∘ Subtype.val) hr_int s z).differentiableAt.differentiableWithinAt) ?_
            intro s hs; rw [interior_Icc] at hs
            have hs_ball : s ∈ Metric.ball t_star ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hs.2])]
              have : t_star - ε / 2 ≤ t₁ := le_max_right _ _; linarith [hs.1]
            change 0 ≤ deriv (fun τ => (r_sm ∘ Subtype.val) (Φ_norm τ z)) s
            rw [(hΦ_deriv (r_sm ∘ Subtype.val) hr_int s z).deriv]
            exact (hL_gt _ (hε_sub hs_ball).1 (hε_sub hs_ball).2.le).le
          have h1 := hmono_L ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
          have h2 := ((hPopen_iff _).mp (hbefore t₁ ⟨ht₁_ge0, ht₁_lt⟩).1).2 a_L η_L hOpt
          linarith
    have hstar_Good : t_star ∈ Good := ⟨ht_star_Icc, fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ⟨hstar_Popen, hg_star⟩
      · exact hbefore s ⟨hs.1, hlt⟩⟩
    rcases eq_or_lt_of_le ht_star_Icc.2 with hT_eq | ht_star_lt
    · apply hnot; intro t ht; exact hstar_Good.2 t ⟨ht.1, by linarith [ht.2]⟩
    · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually ((hW_open.inter hPopen_isOpen).mem_nhds ⟨hstar_W, hstar_Popen⟩))
      let t_next : ℝ := min T (t_star + ε / 2)
      have ht_next_gt : t_star < t_next := lt_min ht_star_lt (by linarith)
      have ht_next_Good : t_next ∈ Good := by
        refine ⟨⟨ht_star_Icc.1.trans ht_next_gt.le, min_le_left _ _⟩, fun s hs => ?_⟩
        by_cases hle : s ≤ t_star
        · exact hstar_Good.2 s ⟨hs.1, hle⟩
        · push Not at hle
          have hs_ball : s ∈ Metric.ball t_star ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            have : t_next ≤ t_star + ε / 2 := min_le_right _ _; linarith [hs.2]
          refine ⟨(hε_sub hs_ball).2, ?_⟩
          let h_aux : ℝ → ℝ := fun u => g (Φ_norm u z) - u
          have hh_d : ∀ u ∈ Metric.ball t_star ε, HasDerivAt h_aux 0 u := fun u hu => by
            have h1 := (hΦ_deriv g hg u z).sub (hasDerivAt_id u)
            rw [hXn_g _ (hε_sub hu).1, sub_self] at h1; exact h1
          have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t_star ε)
            (fun u hu => (hh_d u hu).differentiableAt.differentiableWithinAt)
            (fun u hu => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hh_d u hu).hasFDerivAt.fderiv]; ext; simp)
            hs_ball (Metric.mem_ball_self hε_pos)
          dsimp only [h_aux] at hc; linarith [hg_star]
      exact not_lt_of_ge (le_csSup hGood_bdd ht_next_Good) ht_next_gt
  intro t ht
  obtain ⟨hP, hlin⟩ := hmain t ht
  obtain ⟨hR, hL⟩ := (hPopen_iff _).mp hP
  exact ⟨hR, hL, hlin, hK_W _ hR.le (fun a η h => (hL a η h).le)
    (by rw [hlin]; linarith [ht.1]) (by rw [hlin]; linarith [ht.2])⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Finite-Time Normalized Wall-Window Trapping (Forward Time)**:
If `X_norm` has global flow `Φ_norm`, `W` is open, `X_norm.lieDeriv g = 1` on `W`,
`closedWallWindow (expandLo lo) (hi + 1) ∩ {a_lo ≤ g ≤ b_hi} ⊆ W`, AND on every wall collar
inside `W` we have `X_norm.lieDeriv r_sm` with the strict alternating wall signs `s`, THEN for
EVERY `z ∈ openWallWindow lo hi` with `g z ∈ [a_lo, b_hi]` and EVERY `T ≥ 0` with `g z + T ≤ b_hi`:
`∀ t ∈ Icc 0 T, Φ_norm t z ∈ openWallWindow (expandLo lo) (hi + 1) ∧ g (Φ_norm t z) = g z + t ∧ Φ_norm t z ∈ W`! -/
theorem wall_window_trapping_normalized_forward
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {s : Bool}
    (hXn_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w
        else X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w))
    {lo : Option ℕ} {hi : ℕ} {a_lo b_hi : ℝ}
    (hK_W : {w : CappedInterior U |
      w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧ a_lo ≤ g w ∧ g w ≤ b_hi} ⊆ W)
    {z : CappedInterior U} (hz_win : z ∈ openWallWindow r_sm slabCut lo hi)
    (hz_lo : a_lo ≤ g z) {T : ℝ} (hT0 : 0 ≤ T) (hT_hi : g z + T ≤ b_hi) :
    ∀ t ∈ Set.Icc 0 T,
      Φ_norm t z ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      g (Φ_norm t z) = g z + t ∧
      Φ_norm t z ∈ W := by
  classical
  have hR_ex : ∃ i_R : ℕ, (i_R = hi ∨ i_R = hi + 1) ∧
      ∀ w ∈ W, |r_sm w.1 - slabCut i_R| ≤ δ_wall i_R → X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0 := by
    rcases Nat.even_or_odd hi with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2 : k + k = 2 * k := by ring
      rw [h2]; cases s
      · exact ⟨2 * k, Or.inl rfl, fun w hw hwall => by simpa using hXn_walls.1 k w hw hwall⟩
      · exact ⟨2 * k + 1, Or.inr rfl, fun w hw hwall => by simpa using hXn_walls.2 k w hw hwall⟩
    · cases s
      · exact ⟨2 * (k + 1), Or.inr (by ring), fun w hw hwall => by simpa using hXn_walls.1 (k + 1) w hw hwall⟩
      · exact ⟨2 * k + 1, Or.inl rfl, fun w hw hwall => by simpa using hXn_walls.2 k w hw hwall⟩
  obtain ⟨i_R, hiR_or, hiR_neg⟩ := hR_ex
  have hiR_le : slabCut i_R ≤ slabCut (hi + 1) := by
    rcases hiR_or with rfl | rfl
    · exact (hslab_mono (Nat.lt_succ_self _)).le
    · exact le_rfl
  have hz_lt_R : r_sm z.1 < slabCut i_R := by
    have hz_hi : r_sm z.1 < slabCut hi := by cases lo <;> [exact hz_win; exact hz_win.2]
    rcases hiR_or with rfl | rfl
    · exact hz_hi
    · exact lt_trans hz_hi (hslab_mono (Nat.lt_succ_self hi))
  cases lo with
  | none =>
    have hcore := wall_window_trapping_core hr_int hg hΦ0 hΦ_cont hΦ_deriv hW_open hXn_g
      (hδ_pos i_R) hiR_neg none (fun _ _ h => by cases h)
      (fun w hwR _ ha hb => hK_W ⟨le_trans hwR hiR_le, ha, hb⟩)
      hz_lt_R (fun _ _ h => by cases h) hz_lo hT0 hT_hi
    intro t ht; obtain ⟨hR, _, hlin, hW⟩ := hcore t ht
    exact ⟨lt_of_lt_of_le hR hiR_le, hlin, hW⟩
  | some j =>
    cases j with
    | zero =>
      have hcore := wall_window_trapping_core hr_int hg hΦ0 hΦ_cont hΦ_deriv hW_open hXn_g
        (hδ_pos i_R) hiR_neg none (fun _ _ h => by cases h)
        (fun w hwR _ ha hb => hK_W ⟨le_trans hwR hiR_le, ha, hb⟩)
        hz_lt_R (fun _ _ h => by cases h) hz_lo hT0 hT_hi
      intro t ht; obtain ⟨hR, _, hlin, hW⟩ := hcore t ht
      exact ⟨lt_of_lt_of_le hR hiR_le, hlin, hW⟩
    | succ r =>
      have hL_ex : ∃ i_L : ℕ, slabCut r ≤ slabCut i_L ∧ slabCut i_L < r_sm z.1 ∧
          ∀ w ∈ W, |r_sm w.1 - slabCut i_L| ≤ δ_wall i_L → 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w := by
        have hz_gt : slabCut (r + 1) < r_sm z.1 := hz_win.1
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h2 : k + k = 2 * k := by ring
          rw [h2] at hz_gt ⊢; cases s
          · exact ⟨2 * k + 1, (hslab_mono (Nat.lt_succ_self _)).le, hz_gt,
              fun w hw hwall => by simpa using hXn_walls.2 k w hw hwall⟩
          · exact ⟨2 * k, le_rfl, lt_trans (hslab_mono (Nat.lt_succ_self _)) hz_gt,
              fun w hw hwall => by simpa using hXn_walls.1 k w hw hwall⟩
        · cases s
          · exact ⟨2 * k + 1, le_rfl, lt_trans (hslab_mono (Nat.lt_succ_self _)) hz_gt,
              fun w hw hwall => by simpa using hXn_walls.2 k w hw hwall⟩
          · refine ⟨2 * (k + 1), (hslab_mono (by omega : 2 * k + 1 < 2 * (k + 1))).le, ?_,
              fun w hw hwall => by simpa using hXn_walls.1 (k + 1) w hw hwall⟩
            have hEq : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
            rw [hEq]; exact hz_gt
      obtain ⟨i_L, hiL_ge, hz_gt_L, hiL_pos⟩ := hL_ex
      have hcore := wall_window_trapping_core hr_int hg hΦ0 hΦ_cont hΦ_deriv hW_open hXn_g
        (hδ_pos i_R) hiR_neg (some (slabCut i_L, δ_wall i_L))
        (fun a η h => by injection h with h'; injection h' with ha hη; rw [← ha, ← hη]; exact ⟨hδ_pos i_L, hiL_pos⟩)
        (fun w hwR hwL ha hb => hK_W ⟨⟨le_trans hiL_ge (hwL _ _ rfl), le_trans hwR hiR_le⟩, ha, hb⟩)
        hz_lt_R (fun a η h => by injection h with h'; injection h' with ha _; rw [← ha]; exact hz_gt_L)
        hz_lo hT0 hT_hi
      intro t ht; obtain ⟨hR, hL, hlin, hW⟩ := hcore t ht
      exact ⟨⟨lt_of_le_of_lt hiL_ge (hL _ _ rfl), lt_of_lt_of_le hR hiR_le⟩, hlin, hW⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Finite-Time Normalized Wall-Window Trapping (Backward Time)**: dual of
`wall_window_trapping_normalized_forward` via `(-g, X_norm.neg, !s)`! -/
theorem wall_window_trapping_normalized_backward
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_add : ∀ s t x, Φ_norm s (Φ_norm t x) = Φ_norm (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {s : Bool}
    (hXn_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w
        else X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w))
    {lo : Option ℕ} {hi : ℕ} {a_lo b_hi : ℝ}
    (hK_W : {w : CappedInterior U |
      w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧ a_lo ≤ g w ∧ g w ≤ b_hi} ⊆ W)
    {z : CappedInterior U} (hz_win : z ∈ openWallWindow r_sm slabCut lo hi)
    (hz_hi : g z ≤ b_hi) {T : ℝ} (hT0 : 0 ≤ T) (hT_lo : a_lo ≤ g z - T) :
    ∀ t ∈ Set.Icc (-T) 0,
      Φ_norm t z ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      g (Φ_norm t z) = g z + t ∧
      Φ_norm t z ∈ W := by
  obtain ⟨hΦneg0, _, hΦneg_sm, hΦneg_deriv⟩ :=
    neg_vf_flow_props_5d hΦ0 hΦ_add hΦ_sm hΦ_deriv
  have hneg_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if !s then 0 < X_norm.neg.lieDeriv (r_sm ∘ Subtype.val) w
        else X_norm.neg.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if !s then X_norm.neg.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_norm.neg.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hnl : ∀ w, X_norm.neg.lieDeriv (r_sm ∘ Subtype.val) w = -X_norm.lieDeriv (r_sm ∘ Subtype.val) w := by
      intro w; unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
    constructor
    · intro k w hw hwall; rw [hnl w]; have h1 := hXn_walls.1 k w hw hwall
      cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith
    · intro k w hw hwall; rw [hnl w]; have h1 := hXn_walls.2 k w hw hwall
      cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith
  have hfwd := wall_window_trapping_normalized_forward hr_int hslab_mono hδ_pos hg.neg
    (X_norm := X_norm.neg) (Φ_norm := fun t x => Φ_norm (-t) x)
    hΦneg0 hΦneg_sm.continuous hΦneg_deriv hW_open
    (fun w hw => by rw [neg_vf_lieDeriv_neg_5d X_norm hg w]; exact hXn_g w hw)
    hneg_walls (a_lo := -b_hi) (b_hi := -a_lo)
    (fun w ⟨hwW, h1, h2⟩ => hK_W ⟨hwW, by linarith, by linarith⟩)
    hz_win (by linarith) hT0 (by linarith)
  intro t ht
  have hres := hfwd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [neg_neg] at hres
  exact ⟨hres.1, by linarith [hres.2.1], hres.2.2⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Global Infinite-Time 3-Slab Compact ODE Trapping from `HasAlternatingWallSigns`**:
Recovers the exact global 3-slab trapping properties of `WallTrappedMorseFlow5D` for ANY smooth
vector field `X` satisfying `HasAlternatingWallSigns r_sm slabCut δ_wall true X`! -/
theorem wall_trapping_3slab_of_alternatingSigns
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX : HasAlternatingWallSigns r_sm slabCut δ_wall true X) :
    (∀ (m : ℕ), 1 ≤ m → ∀ (γ : ℝ → CappedInterior U),
      (X.IsIntegralCurve γ Set.univ ∨ X.neg.IsIntegralCurve γ Set.univ) →
      r_sm (γ 0).1 ∈ Set.Icc (slabCut m) (slabCut (m + 1)) →
      ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ∈ Set.Icc (slabCut (m - 1)) (slabCut (m + 2))) ∧
    (∀ (m : ℕ) (γ : ℝ → CappedInterior U),
      (X.IsIntegralCurve γ Set.univ ∨ X.neg.IsIntegralCurve γ Set.univ) →
      r_sm (γ 0).1 ≤ slabCut (m + 1) →
      ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ≤ slabCut (m + 2)) := by
  have hcurve_up : ∀ (γ : ℝ → CappedInterior U), X.IsIntegralCurve γ Set.univ →
      Continuous (fun τ => r_sm (γ τ).1) ∧
      Differentiable ℝ (fun τ => r_sm (γ τ).1) ∧
      ∀ τ, deriv (fun s => r_sm (γ s).1) τ = X.lieDeriv (r_sm ∘ Subtype.val) (γ τ) := by
    intro γ hγ
    have hd : ∀ τ, HasDerivAt (fun s => r_sm (γ s).1) (X.lieDeriv (r_sm ∘ Subtype.val) (γ τ)) τ :=
      fun τ => hγ.hasDerivAt_comp isOpen_univ hr_int (Set.mem_univ τ)
    exact ⟨hr_int.continuous.comp (continuousOn_univ.mp hγ.1),
      fun τ => (hd τ).differentiableAt, fun τ => (hd τ).deriv⟩
  have hcurve_dn : ∀ (γ : ℝ → CappedInterior U), X.neg.IsIntegralCurve γ Set.univ →
      Continuous (fun τ => r_sm (γ τ).1) ∧
      Differentiable ℝ (fun τ => r_sm (γ τ).1) ∧
      ∀ τ, deriv (fun s => r_sm (γ s).1) τ = -X.lieDeriv (r_sm ∘ Subtype.val) (γ τ) := by
    intro γ hγ
    have hd : ∀ τ, HasDerivAt (fun s => r_sm (γ s).1) (X.neg.lieDeriv (r_sm ∘ Subtype.val) (γ τ)) τ :=
      fun τ => hγ.hasDerivAt_comp isOpen_univ hr_int (Set.mem_univ τ)
    have hnl : ∀ w, X.neg.lieDeriv (r_sm ∘ Subtype.val) w = -X.lieDeriv (r_sm ∘ Subtype.val) w := by
      intro w; unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
    exact ⟨hr_int.continuous.comp (continuousOn_univ.mp hγ.1),
      fun τ => (hd τ).differentiableAt, fun τ => by rw [(hd τ).deriv, hnl]⟩
  have hwall_even : ∀ k w, |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
      0 < X.lieDeriv (r_sm ∘ Subtype.val) w := fun k w hw => by simpa using hX.1 k w hw
  have hwall_odd : ∀ k w, |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
      X.lieDeriv (r_sm ∘ Subtype.val) w < 0 := fun k w hw => by simpa using hX.2 k w hw
  constructor
  · intro m hm γ hγ h0 τ hτ0
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hmk : k + k = 2 * k := by ring
      rw [hmk] at h0 ⊢
      rcases hγ with hup | hdn
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have htrap := wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k < 2 * k + 1))
          (lt_min (hδ_pos (2 * k)) (hδ_pos (2 * k + 1))) hcont hdiff h0
          (fun s _ hs => by
            rw [hderiv s]
            exact hwall_even k (γ s) (abs_le.mpr ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k)) (δ_wall (2 * k + 1))],
              by linarith [hs.2, min_le_left (δ_wall (2 * k)) (δ_wall (2 * k + 1))]⟩))
          (fun s _ hs => by
            rw [hderiv s]
            exact hwall_odd k (γ s) (abs_le.mpr ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k)) (δ_wall (2 * k + 1))],
              by linarith [hs.2, min_le_right (δ_wall (2 * k)) (δ_wall (2 * k + 1))]⟩))
          τ hτ0
        exact ⟨le_trans (hslab_mono (by omega : 2 * k - 1 < 2 * k)).le htrap.1,
          le_trans htrap.2 (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le⟩
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have h0_big : r_sm (γ 0).1 ∈ Set.Icc (slabCut (2 * k - 1)) (slabCut (2 * k + 2)) :=
          ⟨le_trans (hslab_mono (by omega : 2 * k - 1 < 2 * k)).le h0.1,
           le_trans h0.2 (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le⟩
        have hodd_idx : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
        have heven_idx : 2 * (k + 1) = 2 * k + 2 := by ring
        refine wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k - 1 < 2 * k + 2))
          (lt_min (hδ_pos (2 * k - 1)) (hδ_pos (2 * k + 2))) hcont hdiff h0_big
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k - 1) + 1)| ≤ δ_wall (2 * (k - 1) + 1) := by
              rw [hodd_idx, abs_le]
              exact ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))],
                by linarith [hs.2, min_le_left (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))]⟩
            linarith [hwall_odd (k - 1) (γ s) habs])
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| ≤ δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_le]
              exact ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))],
                by linarith [hs.2, min_le_right (δ_wall (2 * k - 1)) (δ_wall (2 * k + 2))]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
    · rcases hγ with hup | hdn
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have hsub_idx : 2 * k + 1 - 1 = 2 * k := by omega
        have hadd_idx : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
        rw [hsub_idx, hadd_idx]
        have h0_big : r_sm (γ 0).1 ∈ Set.Icc (slabCut (2 * k)) (slabCut (2 * (k + 1) + 1)) :=
          ⟨le_trans (hslab_mono (by omega : 2 * k < 2 * k + 1)).le h0.1,
           le_trans h0.2 (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * (k + 1) + 1)).le⟩
        refine wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k < 2 * (k + 1) + 1))
          (lt_min (hδ_pos (2 * k)) (hδ_pos (2 * (k + 1) + 1))) hcont hdiff h0_big
          (fun s _ hs => by
            rw [hderiv s]
            exact hwall_even k (γ s) (abs_le.mpr ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))],
              by linarith [hs.2, min_le_left (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))]⟩))
          (fun s _ hs => by
            rw [hderiv s]
            exact hwall_odd (k + 1) (γ s) (abs_le.mpr ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))],
              by linarith [hs.2, min_le_right (δ_wall (2 * k)) (δ_wall (2 * (k + 1) + 1))]⟩))
          τ hτ0
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have heven_idx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        have htrap := wall_barrier_ode_trapping_Icc
          (hslab_mono (by omega : 2 * k + 1 < 2 * k + 1 + 1))
          (lt_min (hδ_pos (2 * k + 1)) (hδ_pos (2 * k + 1 + 1))) hcont hdiff h0
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) :=
              abs_le.mpr ⟨by linarith [hs.1, min_le_left (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))],
                by linarith [hs.2, min_le_left (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))]⟩
            linarith [hwall_odd k (γ s) habs])
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| ≤ δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_le]
              exact ⟨by linarith [hs.1, min_le_right (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))],
                by linarith [hs.2, min_le_right (δ_wall (2 * k + 1)) (δ_wall (2 * k + 1 + 1))]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
        exact ⟨le_trans (hslab_mono (by omega : 2 * k + 1 - 1 < 2 * k + 1)).le htrap.1,
          le_trans htrap.2 (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * k + 1 + 2)).le⟩
  · intro m γ hγ h0 τ hτ0
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hmk : k + k = 2 * k := by ring
      rw [hmk] at h0 ⊢
      rcases hγ with hup | hdn
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have hle := wall_barrier_ode_trapping_Iic (hδ_pos (2 * k + 1)) hcont hdiff h0
          (fun s _ hs => by rw [hderiv s]; exact hwall_odd k (γ s) (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
          τ hτ0
        exact hle.trans (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have h0' : r_sm (γ 0).1 ≤ slabCut (2 * k + 2) := h0.trans (hslab_mono (by omega : 2 * k + 1 < 2 * k + 2)).le
        have heven_idx : 2 * (k + 1) = 2 * k + 2 := by ring
        exact wall_barrier_ode_trapping_Iic (hδ_pos (2 * k + 2)) hcont hdiff h0'
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| ≤ δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
    · rcases hγ with hup | hdn
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_up γ hup
        have h0' : r_sm (γ 0).1 ≤ slabCut (2 * (k + 1) + 1) :=
          h0.trans (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * (k + 1) + 1)).le
        have hodd_idx : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
        rw [hodd_idx]
        exact wall_barrier_ode_trapping_Iic (hδ_pos (2 * (k + 1) + 1)) hcont hdiff h0'
          (fun s _ hs => by
            rw [hderiv s]
            exact hwall_odd (k + 1) (γ s) (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
          τ hτ0
      · obtain ⟨hcont, hdiff, hderiv⟩ := hcurve_dn γ hdn
        have heven_idx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        have hle := wall_barrier_ode_trapping_Iic (hδ_pos (2 * k + 1 + 1)) hcont hdiff h0
          (fun s _ hs => by
            rw [hderiv s]
            have habs : |r_sm (γ s).1 - slabCut (2 * (k + 1))| ≤ δ_wall (2 * (k + 1)) := by
              rw [heven_idx, abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
            linarith [hwall_even (k + 1) (γ s) habs])
          τ hτ0
        exact hle.trans (hslab_mono (by omega : 2 * k + 1 + 1 < 2 * k + 1 + 2)).le

end WallBarrierStabilityAndWindows

/-! ## Part 1C — Wall-Trapped Normalized Tubes & Single-Critical-Point Invariant Bumps in 3-Slab Blocks -/

section WallTrappedTubes

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Compactly supported canonical Morse gradient-like vector field `X_morse` inside a 5D Morse chart. -/
private lemma exists_morse_chart_vf_5d
    {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k 5 y)
    {R : ℝ} (hR_pos : 0 < R) (hcbR : Metric.closedBall (0 : Euc 5) R ⊆ φ.target) :
    ∃ (X_morse : SmoothVectorField 5 M) (χ_m : M → ℝ),
      IsCompact (φ.symm '' Metric.closedBall (0 : Euc 5) R) ∧
      (∀ x ∉ φ.symm '' Metric.closedBall (0 : Euc 5) R, X_morse.toFun x = 0) ∧
      (∀ x, χ_m x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (9 * R / 10), χ_m x = 1) ∧
      (∀ x, 0 ≤ X_morse.lieDeriv f x) ∧
      (∀ x ∈ φ.source, X_morse.lieDeriv f x = χ_m x * (2 * ‖φ x‖ ^ 2)) ∧
      (∀ x ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (9 * R / 10), x ≠ p → 0 < X_morse.lieDeriv f x) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10),
        chartVec φ X_morse.toFun y = morseGradVec k 5 y) ∧
      (∀ (g_loc : Euc 5 → ℝ), ContDiff ℝ ∞ g_loc →
        (∀ y : Euc 5, fderiv ℝ g_loc y (morseGradVec k 5 y) = 0) →
        ∀ (x : M), x ∈ φ.source → mfderivReal 5 (fun z => g_loc (φ z)) x (X_morse.toFun x) = 0) := by
  obtain ⟨χ_m, hχm_sm, hχm_Icc, hχm_one, hχm_van, hKm_cpt, hKm_sub⟩ :=
    chartBump φ hφ_sm (0 : Euc 5) (by positivity : 0 < 9 * R / 10) (by linarith) hcbR
  have hmorseGrad_sm : ContDiff ℝ ∞ (morseGradVec k 5) := by
    let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc 5 :=
      (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
    refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    by_cases hi : i.1 < k
    · simpa [hi] using (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ).contDiff.neg
    · simpa [hi] using (EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ).contDiff
  let X_morse := SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm (morseGradVec k 5)
    hmorseGrad_sm χ_m hχm_sm (φ.symm '' Metric.closedBall (0 : Euc 5) R) hKm_cpt.isClosed hKm_sub hχm_van
  have hXm_van : ∀ x ∉ φ.symm '' Metric.closedBall (0 : Euc 5) R, X_morse.toFun x = 0 := fun x hx =>
    SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx
  have hXm_lie_src : ∀ x ∈ φ.source, X_morse.lieDeriv f x = χ_m x * (2 * ‖φ x‖ ^ 2) := fun x hx => by
    dsimp only [X_morse]
    rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hf hx]
    have hfe : f ∘ φ.symm =ᶠ[𝓝 (φ x)] fun z => f p + morseQuad k 5 z := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz; exact hquad z hz
    rw [hfe.fderiv_eq]
    have hq_diff : DifferentiableAt ℝ (morseQuad k 5) (φ x) := by
      have hEq : morseQuad k 5 = fun z => posNormSq k 5 z - negNormSq k 5 z :=
        funext (morseQuad_eq_pos_sub_neg k 5)
      rw [hEq]
      exact ((hasFDerivAt_posNormSq k 5 (φ x)).sub (hasFDerivAt_negNormSq k 5 (φ x))).differentiableAt
    rw [(hq_diff.hasFDerivAt.const_add (f p)).fderiv, fderiv_morseQuad_morseGradVec]
  have hXm_nn : ∀ x : M, 0 ≤ X_morse.lieDeriv f x := fun x => by
    by_cases hx : x ∈ φ.source
    · rw [hXm_lie_src x hx]; exact mul_nonneg (hχm_Icc x).1 (by positivity)
    · change 0 ≤ mfderivReal 5 f x (X_morse.toFun x)
      rw [hXm_van x (fun h => hx (hKm_sub h)), map_zero]
  have hXm_pos : ∀ x ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (9 * R / 10),
      x ≠ p → 0 < X_morse.lieDeriv f x := by
    rintro _ ⟨y, hy, rfl⟩ hxp
    have hyt : y ∈ φ.target := hcbR (Metric.closedBall_subset_closedBall (by linarith) hy)
    rw [hXm_lie_src _ (φ.map_target hyt), hχm_one _ ⟨y, hy, rfl⟩, one_mul, φ.right_inv hyt]
    have hy0 : y ≠ 0 := fun h0 => hxp (by rw [h0, ← hφp, φ.left_inv hp_src])
    have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    positivity
  have hXm_inv : ∀ (g_loc : Euc 5 → ℝ), ContDiff ℝ ∞ g_loc →
      (∀ y : Euc 5, fderiv ℝ g_loc y (morseGradVec k 5 y) = 0) →
      ∀ (x : M), x ∈ φ.source → mfderivReal 5 (fun z => g_loc (φ z)) x (X_morse.toFun x) = 0 := by
    intro g_loc hg_cd hg_inv x hx
    have hleft : φ.symm (φ x) = x := φ.left_inv hx
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc 5)) w₁),
        mfderivReal 5 (fun z => g_loc (φ z)) w₂ (h ▸ u) = mfderivReal 5 (fun z => g_loc (φ z)) w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    unfold X_morse SmoothVectorField.pushforwardChart; dsimp only
    simp only [hx, ↓reduceDIte, map_smul, smul_eq_mul]
    rw [hcast hleft]
    have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm (φ x) :=
      (hφs_sm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
    have hg_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g_loc (φ z)) (φ.symm (φ x)) := by
      rw [hleft]
      exact (hg_cd.contMDiff.contMDiffAt.comp x (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hx))).mdifferentiableAt (by simp)
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((fun z => g_loc (φ z)) ∘ φ.symm) (φ x)
        (morseGradVec k 5 (φ x)) : ℝ) =
        mfderivReal 5 (fun z => g_loc (φ z)) (φ.symm (φ x))
          (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm (φ x) (morseGradVec k 5 (φ x))) :=
      congrArg (fun L => L (morseGradVec k 5 (φ x))) (mfderiv_comp (φ x) hg_diff hφs_diff)
    have hev : ((fun z => g_loc (φ z)) ∘ φ.symm) =ᶠ[𝓝 (φ x)] g_loc := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz
      change g_loc (φ (φ.symm z)) = g_loc z; rw [φ.right_inv hz]
    have h2 : mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((fun z => g_loc (φ z)) ∘ φ.symm) (φ x) =
        fderiv ℝ g_loc (φ x) := by
      have hm : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g_loc (φ x) := hg_cd.contMDiff.mdifferentiableAt (by simp)
      rw [hev.mfderiv_eq]; ext w
      simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
    have h1' : mfderivReal 5 (fun z => g_loc (φ z)) (φ.symm (φ x))
        (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm (φ x) (morseGradVec k 5 (φ x))) =
        fderiv ℝ g_loc (φ x) (morseGradVec k 5 (φ x)) := by rw [← h1, h2]; rfl
    rw [h1', hg_inv (φ x), mul_zero]
  have hXm_chartVec : ∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10),
      chartVec φ X_morse.toFun y = morseGradVec k 5 y := by
    intro y hy
    have hyt : y ∈ φ.target := hcbR (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hx : φ.symm y ∈ φ.source := φ.map_target hyt
    have hright_y : φ (φ.symm y) = y := φ.right_inv hyt
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc 5)) w₁),
        mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ w₂ (h ▸ u) = mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    unfold chartVec X_morse SmoothVectorField.pushforwardChart; dsimp only
    simp only [hx, ↓reduceDIte, hχm_one _ ⟨y, hy, rfl⟩, one_smul]
    rw [hcast (φ.left_inv hx)]
    have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm (φ (φ.symm y)) :=
      (hφs_sm.contMDiffAt (φ.open_target.mem_nhds (by rw [hright_y]; exact hyt))).mdifferentiableAt (by simp)
    have hφ_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ (φ.symm (φ (φ.symm y))) :=
      (hφ_sm.contMDiffAt (φ.open_source.mem_nhds (by rwa [φ.left_inv hx]))).mdifferentiableAt (by simp)
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (φ ∘ φ.symm)
        (φ (φ.symm y)) (morseGradVec k 5 (φ (φ.symm y))) : Euc 5) =
        (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ (φ.symm (φ (φ.symm y)))
          (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm (φ (φ.symm y))
            (morseGradVec k 5 (φ (φ.symm y)))) : Euc 5) :=
      congrArg (fun L => L (morseGradVec k 5 (φ (φ.symm y)))) (mfderiv_comp _ hφ_diff hφs_diff)
    have hid : φ ∘ φ.symm =ᶠ[𝓝 y] id := by
      filter_upwards [φ.open_target.mem_nhds hyt] with z hz; exact φ.right_inv hz
    have h2 : mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (φ ∘ φ.symm) y = ContinuousLinearMap.id ℝ (Euc 5) := by
      rw [hid.mfderiv_eq]; exact mfderiv_id
    change (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ (φ.symm (φ (φ.symm y)))
      (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm (φ (φ.symm y))
        (morseGradVec k 5 (φ (φ.symm y)))) : Euc 5) = morseGradVec k 5 y
    rw [← h1, hright_y, h2]; rfl
  exact ⟨X_morse, χ_m, hKm_cpt, hXm_van, hχm_Icc, hχm_one, hXm_nn, hXm_lie_src, hXm_pos, hXm_chartVec, hXm_inv⟩

/-- Compact hyperbolic Morse cylinder `C_p` and flow-invariant bump `ρ_mid` around a 5D Morse critical point. -/
private lemma morse_cylinder_pack_local
    {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p : M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    {R δ ε_hyp : ℝ} (hR_pos : 0 < R) (hδ_pos : 0 < δ) (hε_pos : 0 < ε_hyp)
    (hcbR : Metric.closedBall (0 : Euc 5) R ⊆ φ.target)
    (hε_lt : ε_hyp < δ ^ 2) (h3δ_R : 3 * δ < (8 * R / 10) ^ 2)
    {X_morse : SmoothVectorField 5 M}
    (hXm_inv : ∀ (g_loc : Euc 5 → ℝ), ContDiff ℝ ∞ g_loc →
      (∀ y : Euc 5, fderiv ℝ g_loc y (morseGradVec k 5 y) = 0) →
      ∀ (x : M), x ∈ φ.source → mfderivReal 5 (fun z => g_loc (φ z)) x (X_morse.toFun x) = 0) :
    let C_p : Set M := φ.symm '' {y : Euc 5 | ‖y‖ ≤ R ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
      morseHyperbolicProd k 5 y ≤ ε_hyp}
    ∃ ρ_mid : M → ℝ,
      IsCompact C_p ∧ p ∈ C_p ∧
      C_p ⊆ φ.symm '' Metric.closedBall (0 : Euc 5) (8 * R / 10) ∧
      (∀ x ∈ C_p, |g x - g p| ≤ 2 * δ) ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |g x - g p| < 2 * δ} ∧
      (∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, |g x - g p| < 2 * δ → x ∉ C_p → ρ_mid x = 0) ∧
      (ρ_mid =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      (∀ x, |g x - g p| < 2 * δ → mfderivReal 5 ρ_mid x (X_morse.toFun x) = 0) := by
  classical
  intro C_p
  have hquad_cont : Continuous (morseQuad k 5) := by
    have hEq : morseQuad k 5 = fun y => posNormSq k 5 y - negNormSq k 5 y :=
      funext (morseQuad_eq_pos_sub_neg k 5)
    rw [hEq]; exact ((contDiff_posNormSq k 5).sub (contDiff_negNormSq k 5)).continuous
  have hnorm_lt : ∀ y : Euc 5, |morseQuad k 5 y| ≤ 2 * δ → morseHyperbolicProd k 5 y ≤ ε_hyp →
      ‖y‖ ^ 2 < 3 * δ := by
    intro y hq hh
    have hsum := negNormSq_add_posNormSq k 5 y
    have hdiff := morseQuad_eq_pos_sub_neg k 5 y
    have hq_sq : (morseQuad k 5 y) ^ 2 ≤ (2 * δ) ^ 2 := by have habs := abs_le.mp hq; nlinarith
    have hsq : (‖y‖ ^ 2) ^ 2 < (3 * δ) ^ 2 := by
      have hid : (negNormSq k 5 y + posNormSq k 5 y) ^ 2 =
          (posNormSq k 5 y - negNormSq k 5 y) ^ 2 + 4 * (negNormSq k 5 y * posNormSq k 5 y) := by ring
      have hH : negNormSq k 5 y * posNormSq k 5 y ≤ ε_hyp := hh
      rw [← hsum, hid, ← hdiff]; nlinarith [sq_nonneg δ, hq_sq, hH, hε_lt]
    nlinarith [sq_nonneg ‖y‖]
  have hCp_cpt : IsCompact C_p := by
    have hcl : IsClosed {y : Euc 5 | |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} :=
      (isClosed_le (continuous_abs.comp hquad_cont) continuous_const).inter
        (isClosed_le (contDiff_morseHyperbolicProd k 5).continuous continuous_const)
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R ∧
        |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.inter hcl) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R ∧ |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R ∧
        |morseQuad k 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k 5 y ≤ ε_hyp} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_p]; rw [hEq]
    exact hsub.image_of_continuousOn (hφs_sm.continuousOn.mono (by exact fun _ hy => hcbR hy.1))
  have hp_Cp : p ∈ C_p := by
    refine ⟨0, ⟨by simp [hR_pos.le], ?_, ?_⟩, by rw [← hφp, φ.left_inv hp_src]⟩
    · simp [morseQuad]; positivity
    · simp [morseHyperbolicProd, negNormSq, posNormSq]; exact hε_pos.le
  have hCp_ball8 : C_p ⊆ φ.symm '' Metric.closedBall (0 : Euc 5) (8 * R / 10) := by
    rintro _ ⟨y, ⟨_, hq, hh⟩, rfl⟩
    have h1 := hnorm_lt y hq hh
    exact ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using (by nlinarith [norm_nonneg y, h3δ_R] : ‖y‖ ≤ 8 * R / 10), rfl⟩
  have hCp_band : ∀ x ∈ C_p, |g x - g p| ≤ 2 * δ := by
    rintro _ ⟨y, ⟨hyR, hq, _⟩, rfl⟩
    rw [hquad y (hcbR (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR))]; simpa using hq
  let b_hyp : ContDiffBump (0 : ℝ) :=
    { rIn := ε_hyp / 2, rOut := ε_hyp, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ρ_mid : M → ℝ := fun x =>
    if x ∈ φ.source ∧ ‖φ x‖ < R then b_hyp (morseHyperbolicProd k 5 (φ x)) else 0
  have hUmid_open : IsOpen {x : M | |g x - g p| < 2 * δ} :=
    isOpen_lt (continuous_abs.comp (hg.continuous.sub continuous_const)) continuous_const
  have hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [ρ_mid]; split_ifs
    · exact ⟨b_hyp.nonneg, b_hyp.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hρmid_van : ∀ x, |g x - g p| < 2 * δ → x ∉ C_p → ρ_mid x = 0 := by
    intro x hgx hxCp
    dsimp only [ρ_mid]; split_ifs with h
    · apply b_hyp.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs]
      have hnn : 0 ≤ morseHyperbolicProd k 5 (φ x) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [abs_of_nonneg hnn]
      by_contra hlt; push Not at hlt
      have hq : |morseQuad k 5 (φ x)| ≤ 2 * δ := by
        have h1 := hquad (φ x) (φ.map_source h.1); rw [φ.left_inv h.1] at h1
        have hmq : morseQuad k 5 (φ x) = g x - g p := by linarith
        rw [hmq]; exact hgx.le
      exact hxCp ⟨φ x, ⟨h.2.le, hq, hlt.le⟩, φ.left_inv h.1⟩
    · rfl
  have hCp_open_ball : ∀ x ∈ C_p, x ∈ φ.source ∧ ‖φ x‖ < R := by
    rintro _ ⟨y, ⟨hyR, hq, hh⟩, rfl⟩
    have hyt : y ∈ φ.target := hcbR (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
    have h1 := hnorm_lt y hq hh
    exact ⟨φ.map_target hyt, by rw [φ.right_inv hyt]; nlinarith [norm_nonneg y, h3δ_R]⟩
  have hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |g x - g p| < 2 * δ} := by
    intro x hgx
    by_cases hxCp : x ∈ C_p
    · have hcond := hCp_open_ball x hxCp
      let B : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) R
      have hB_open : IsOpen B := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      have hev : ρ_mid =ᶠ[𝓝 x] fun z => b_hyp (morseHyperbolicProd k 5 (φ z)) := by
        filter_upwards [hB_open.mem_nhds ⟨hcond.1, by simpa [Metric.mem_ball, dist_zero_right] using hcond.2⟩] with z hz
        simp [ρ_mid, hz.1, show ‖φ z‖ < R by simpa [Metric.mem_ball, dist_zero_right] using hz.2]
      exact (((b_hyp.contDiff.comp (contDiff_morseHyperbolicProd k 5)).contMDiff.contMDiffAt.comp x
        (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hcond.1))).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hev : ρ_mid =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hgx, hxCp⟩] with z hz
        exact hρmid_van z hz.1 hz.2
      exact (contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hρmid_one_p : ρ_mid =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    let B_p : Set M := φ.source ∩ φ ⁻¹' (Metric.ball (0 : Euc 5) R ∩
      {y : Euc 5 | morseHyperbolicProd k 5 y < ε_hyp / 2})
    have hBp_open : IsOpen B_p :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source
        (Metric.isOpen_ball.inter (isOpen_lt (contDiff_morseHyperbolicProd k 5).continuous continuous_const))
    have hp_Bp : p ∈ B_p := ⟨hp_src, by simp [Metric.mem_ball, hφp, hR_pos],
      by simp [hφp, morseHyperbolicProd, negNormSq, posNormSq]; positivity⟩
    filter_upwards [hBp_open.mem_nhds hp_Bp] with z hz
    simp only [ρ_mid, hz.1, show ‖φ z‖ < R by simpa [Metric.mem_ball, dist_zero_right] using hz.2.1, and_self, ↓reduceIte]
    apply b_hyp.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact hz.2.2.le
  have hρmid_inv : ∀ x, |g x - g p| < 2 * δ → mfderivReal 5 ρ_mid x (X_morse.toFun x) = 0 := by
    intro x hgx
    by_cases hxCp : x ∈ C_p
    · have hcond := hCp_open_ball x hxCp
      let B : Set M := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) R
      have hB_open : IsOpen B := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
      have hev : ρ_mid =ᶠ[𝓝 x] fun z => b_hyp (morseHyperbolicProd k 5 (φ z)) := by
        filter_upwards [hB_open.mem_nhds ⟨hcond.1, by simpa [Metric.mem_ball, dist_zero_right] using hcond.2⟩] with z hz
        simp [ρ_mid, hz.1, show ‖φ z‖ < R by simpa [Metric.mem_ball, dist_zero_right] using hz.2]
      rw [mfderivReal_congr_of_eventuallyEq hev]
      exact hXm_inv (fun y => b_hyp (morseHyperbolicProd k 5 y))
        (b_hyp.contDiff.comp (contDiff_morseHyperbolicProd k 5))
        (fun y => (morse_hyperbolic_bump_invariant k 5 b_hyp.contDiff y).2) x hcond.1
    · have hev : ρ_mid =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hgx, hxCp⟩] with z hz
        exact hρmid_van z hz.1 hz.2
      rw [mfderivReal_congr_of_eventuallyEq hev]; unfold mfderivReal; rw [mfderiv_const]; simp
  exact ⟨ρ_mid, hCp_cpt, hp_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one_p, hρmid_inv⟩

/-- Generalized one-sided normalized half-tube & invariant bump builder (no global slab compactness
needed — only trajectory retention inside `W_up`!). -/
private lemma exists_half_tube_from_normalized_vf_local
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} {δ η b₀ : ℝ}
    (hδ_pos : 0 < δ) (_hη_pos : 0 < η) (hδ_η : δ ≤ η / 4) (hδ_b₀ : f p + 2 * δ < b₀)
    {C_p : Set M} (hCp_cpt : IsCompact C_p)
    {ρ_mid : M → ℝ}
    (hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |f x - f p| < 2 * δ})
    (hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1)
    (hρmid_van_mid : ∀ x, |f x - f p| < 2 * δ → x ∉ C_p → ρ_mid x = 0)
    {X_morse : SmoothVectorField 5 M}
    (hXm_inv : ∀ x, |f x - f p| < 2 * δ → mfderivReal 5 ρ_mid x (X_morse.toFun x) = 0)
    {X_up : SmoothVectorField 5 M} {W_up W₀_up : Set M}
    (hWup_open : IsOpen W_up) (hW₀up_open : IsOpen W₀_up)
    (hK₀_sub : C_p ∩ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ f p + δ} ⊆ W₀_up ∩ W_up)
    (hXup_f : ∀ x ∈ W_up, X_up.lieDeriv f x = 1)
    (hXup_col : ∀ x ∈ W₀_up, X_up.toFun x = (X_morse.lieDeriv f x)⁻¹ • X_morse.toFun x)
    {Φ_up : ℝ → M → M}
    (hΦup0 : ∀ x, Φ_up 0 x = x)
    (hΦup_add : ∀ s t x, Φ_up s (Φ_up t x) = Φ_up (s + t) x)
    (hΦup_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_up))
    (hΦup_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ_up τ x)) (X_up.lieDeriv g (Φ_up t x)) t)
    (hflow_in_W : ∀ z ∈ C_p, f p + 9 * δ / 16 ≤ f z → f z ≤ f p + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) (b₀ - (f p + 3 * δ / 4) + δ / 16), Φ_up t z ∈ W_up) :
    let a_up : ℝ := f p + 3 * δ / 4
    ∃ (T_up : Set M) (ρ_up : M → ℝ) (ε₁ : ℝ),
      IsCompact T_up ∧
      T_up ⊆ W_up ∧
      T_up ⊆ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2} ∧
      (∀ x ∈ T_up, ∃ z ∈ C_p, f p + 9 * δ / 16 ≤ f z ∧ f z ≤ f p + 15 * δ / 16 ∧
        ∃ t ∈ Set.Icc (-(δ / 16)) (b₀ - a_up + δ / 16), Φ_up t z = x) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_up ∧
      (∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_up, ρ_up x = 0) ∧
      (∀ x ∈ T_up, X_up.lieDeriv f x = 1) ∧
      (∀ x ∈ T_up, f x ∈ Set.Ioo a_up b₀ → X_up.lieDeriv ρ_up x = 0) ∧
      0 < ε₁ ∧ ε₁ < δ / 8 ∧
      (∀ x : M, f x ∈ Set.Ioo (a_up - ε₁) (a_up + ε₁) → ρ_up x = ρ_mid x) := by
  classical
  intro a_up
  let U_mid : Set M := {x : M | |f x - f p| < 2 * δ}
  have hUmid_open : IsOpen U_mid :=
    isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const
  let η_up : ℝ := δ / 16
  have hηup_pos : 0 < η_up := by positivity
  let b_up_cut : ContDiffBump a_up :=
    { rIn := δ / 8, rOut := 3 * δ / 16, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ρ₀_up : M → ℝ := fun x => b_up_cut (f x) * ρ_mid x
  let A₀_up : Set M := C_p ∩ {x : M | f p + 9 * δ / 16 ≤ f x ∧ f x ≤ f p + 15 * δ / 16}
  have hA₀up_cpt : IsCompact A₀_up :=
    hCp_cpt.inter_right ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const))
  have hρ₀up_eq_mid : ∀ x : M, |f x - a_up| ≤ δ / 8 → ρ₀_up x = ρ_mid x := fun x hx => by
    have hb1 : b_up_cut (f x) = 1 := b_up_cut.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [Real.dist_eq]))
    simp [ρ₀_up, hb1]
  have hρ₀up_van : ∀ x ∉ A₀_up, ρ₀_up x = 0 := by
    intro x hx
    by_cases hfx : f p + 9 * δ / 16 ≤ f x ∧ f x ≤ f p + 15 * δ / 16
    · have hxmid : |f x - f p| < 2 * δ := by rw [abs_of_pos (by linarith [hfx.1])]; linarith [hfx.2]
      simp [ρ₀_up, hρmid_van_mid x hxmid (fun h => hx ⟨h, hfx⟩)]
    · have h0 : b_up_cut (f x) = 0 := by
        apply b_up_cut.zero_of_le_dist; rw [Real.dist_eq]
        rw [not_and_or, not_le, not_le] at hfx
        change 3 * δ / 16 ≤ |f x - (f p + 3 * δ / 4)|
        rcases hfx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [ρ₀_up, h0]
  have hρ₀up_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ₀_up := by
    intro x
    by_cases hx : x ∈ A₀_up
    · have hxmid : x ∈ U_mid := by
        change |f x - f p| < 2 * δ; rw [abs_of_pos (by linarith [hx.2.1])]; linarith [hx.2.2]
      exact (b_up_cut.contDiff.contMDiff.comp hf x).mul (hρmid_sm.contMDiffAt (hUmid_open.mem_nhds hxmid))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hA₀up_cpt.isClosed.isOpen_compl.mem_nhds hx] with z hz; exact hρ₀up_van z hz
  have hρ₀up_Icc : ∀ x, ρ₀_up x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg b_up_cut.nonneg (hρmid_Icc x).1,
     (mul_le_mul_of_nonneg_right b_up_cut.le_one (hρmid_Icc x).1).trans (by simpa using (hρmid_Icc x).2)⟩
  have hlin_in_W : ∀ (z : M) (t_lo t_hi : ℝ), t_lo ≤ 0 → 0 ≤ t_hi → t_lo < t_hi →
      (∀ τ ∈ Set.Icc t_lo t_hi, Φ_up τ z ∈ W_up) →
      ∀ t ∈ Set.Icc t_lo t_hi, f (Φ_up t z) = f z + t := by
    intro z t_lo t_hi hlo0 h0hi hlt hstay t ht
    let g : ℝ → ℝ := fun s => f (Φ_up s z) - s
    have hg_deriv : ∀ s ∈ Set.Icc t_lo t_hi, HasDerivAt g 0 s := fun s hs => by
      have h1 := (hΦup_deriv f hf s z).sub (hasDerivAt_id s)
      rw [hXup_f (Φ_up s z) (hstay s hs), sub_self] at h1; exact h1
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc t_lo t_hi)
      (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hg_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)]; ext; simp)
      ht ⟨hlo0, h0hi⟩
    dsimp only [g] at hconst; rw [hΦup0, sub_zero] at hconst; linarith
  let T_up : Set M := (Function.uncurry Φ_up) '' (Set.Icc (-η_up) (b₀ - a_up + η_up) ×ˢ A₀_up)
  have hTup_cpt : IsCompact T_up := (isCompact_Icc.prod hA₀up_cpt).image hΦup_sm.continuous
  have hTup_W : T_up ⊆ W_up := by rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩; exact hflow_in_W z hz.1 hz.2.1 hz.2.2 t ht
  have hTup_sub_K : T_up ⊆ {x : M | f p + δ / 2 ≤ f x ∧ f x ≤ b₀ + η / 2} := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    have hfl := hlin_in_W z (-η_up) (b₀ - a_up + η_up) (by linarith) (by dsimp [a_up, η_up]; linarith)
      (by dsimp [a_up, η_up]; linarith) (hflow_in_W z hz.1 hz.2.1 hz.2.2) t ht
    change f p + δ / 2 ≤ f (Φ_up t z) ∧ f (Φ_up t z) ≤ b₀ + η / 2
    rw [hfl]; dsimp [a_up, η_up] at ht ⊢; exact ⟨by linarith [ht.1, hz.2.1], by linarith [ht.2, hz.2.2, hδ_η]⟩
  let mid_up : ℝ := (a_up + b₀) / 2
  let χ_up : ContDiffBump mid_up :=
    { rIn := (b₀ - a_up) / 2 + η_up / 2, rOut := (b₀ - a_up) / 2 + η_up,
      rIn_pos := by dsimp [a_up, η_up]; linarith, rIn_lt_rOut := by dsimp [η_up]; linarith }
  have hχup_one : ∀ t ∈ Set.Icc (a_up - η_up / 2) (b₀ + η_up / 2), χ_up t = 1 := fun t ht => by
    apply χ_up.one_of_mem_closedBall; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((b₀ - a_up) / 2 + η_up / 2) ≤ t - (a_up + b₀) / 2 ∧
      t - (a_up + b₀) / 2 ≤ (b₀ - a_up) / 2 + η_up / 2
    constructor <;> linarith [ht.1, ht.2]
  have hχup_zero : ∀ t, t ∉ Set.Icc (a_up - η_up) (b₀ + η_up) → χ_up t = 0 := fun t ht => by
    apply χ_up.zero_of_le_dist; rw [Real.dist_eq]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    change (b₀ - a_up) / 2 + η_up ≤ |t - (a_up + b₀) / 2|
    rcases ht with hlt | hgt
    · dsimp only [a_up, η_up] at hlt ⊢; rw [abs_of_neg (by linarith)]; linarith
    · dsimp only [a_up, η_up] at hgt ⊢; rw [abs_of_pos (by linarith)]; linarith
  let ρ_up : M → ℝ := fun x => χ_up (f x) * ρ₀_up (Φ_up (a_up - f x) x)
  have hρup_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_up :=
    (χ_up.contDiff.contMDiff.comp hf).mul
      (hρ₀up_sm.comp (hΦup_sm.comp ((contMDiff_const.sub hf).prodMk contMDiff_id)))
  have hρup_Icc : ∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg χ_up.nonneg (hρ₀up_Icc _).1,
     (mul_le_mul_of_nonneg_right χ_up.le_one (hρ₀up_Icc _).1).trans (by simpa using (hρ₀up_Icc _).2)⟩
  have hρup_van : ∀ x ∉ T_up, ρ_up x = 0 := by
    intro x hxT
    by_cases hfx : f x ∈ Set.Icc (a_up - η_up) (b₀ + η_up)
    · have hz_not : Φ_up (a_up - f x) x ∉ A₀_up := by
        intro hzA; apply hxT
        refine ⟨(f x - a_up, Φ_up (a_up - f x) x), ⟨⟨by linarith [hfx.1], by linarith [hfx.2]⟩, hzA⟩, ?_⟩
        change Φ_up (f x - a_up) (Φ_up (a_up - f x) x) = x
        rw [hΦup_add, show (f x - a_up) + (a_up - f x) = 0 by ring, hΦup0]
      simp [ρ_up, hρ₀up_van _ hz_not]
    · simp [ρ_up, hχup_zero (f x) hfx]
  have hρup_inv : ∀ x ∈ T_up, f x ∈ Set.Ioo a_up b₀ → X_up.lieDeriv ρ_up x = 0 := by
    intro x hxT hfx
    have hflow_cont : Continuous (fun τ : ℝ => Φ_up τ x) :=
      hΦup_sm.continuous.comp (continuous_id.prodMk continuous_const)
    have hW_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), Φ_up τ x ∈ W_up :=
      hflow_cont.continuousAt.eventually (by dsimp only; rw [hΦup0]; exact hWup_open.mem_nhds (hTup_W hxT))
    have hf_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), f (Φ_up τ x) ∈ Set.Ioo a_up b₀ :=
      (hf.continuous.comp hflow_cont).continuousAt.eventually
        (by dsimp only [Function.comp_apply]; rw [hΦup0]; exact isOpen_Ioo.mem_nhds hfx)
    obtain ⟨r_ev, hrev_pos, hrev_sub⟩ := Metric.mem_nhds_iff.mp (hW_ev.and hf_ev)
    have hf_lin : ∀ τ ∈ Set.Ioo (-r_ev) r_ev, f (Φ_up τ x) = f x + τ := by
      intro τ hτ
      let g : ℝ → ℝ := fun s => f (Φ_up s x) - s
      have hg_deriv : ∀ s ∈ Set.Ioo (-r_ev) r_ev, HasDerivAt g 0 s := fun s hs => by
        have h1 := (hΦup_deriv f hf s x).sub (hasDerivAt_id s)
        rw [hXup_f (Φ_up s x) (hrev_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs)).1, sub_self] at h1
        exact h1
      have hg_const := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_ev) r_ev)
        (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [fderivWithin_of_isOpen isOpen_Ioo hs, (hg_deriv s hs).hasFDerivAt.fderiv]; ext; simp)
        hτ ⟨by linarith, hrev_pos⟩
      dsimp only [g] at hg_const; rw [hΦup0, sub_zero] at hg_const; linarith
    have hρ_const : (fun τ => ρ_up (Φ_up τ x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ρ_up x := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-r_ev) r_ev from ⟨by linarith, hrev_pos⟩)] with τ hτ
      have hτ_f : f (Φ_up τ x) ∈ Set.Ioo a_up b₀ :=
        (hrev_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hτ)).2
      dsimp only [ρ_up]
      rw [hχup_one _ ⟨by linarith [hτ_f.1], by linarith [hτ_f.2]⟩,
        hχup_one _ ⟨by linarith [hfx.1], by linarith [hfx.2]⟩, one_mul, one_mul, hf_lin τ hτ, hΦup_add]
      congr 2; ring
    have hd1 : HasDerivAt (fun τ => ρ_up (Φ_up τ x)) (X_up.lieDeriv ρ_up x) 0 := by
      simpa [hΦup0] using hΦup_deriv ρ_up hρup_sm 0 x
    exact hd1.unique ((hasDerivAt_const (0 : ℝ) (ρ_up x)).congr_of_eventuallyEq hρ_const)
  -- Seam matching on `(a_up - ε₁, a_up + ε₁)` via generalized tube lemma.
  let S_a : Set M := C_p ∩ {x : M | f x = a_up}
  have hSa_cpt : IsCompact S_a := hCp_cpt.inter_right (isClosed_eq hf.continuous continuous_const)
  have hSa_sub : S_a ⊆ W₀_up ∩ W_up ∩ U_mid := by
    intro x ⟨hxCp, hfx⟩
    refine ⟨hK₀_sub ⟨hxCp, by rw [hfx]; dsimp [a_up]; linarith, by rw [hfx]; dsimp [a_up]; linarith⟩, ?_⟩
    change |f x - f p| < 2 * δ; rw [hfx]; dsimp [a_up]
    rw [show f p + 3 * δ / 4 - f p = 3 * δ / 4 by ring, abs_of_pos (by positivity)]; linarith
  have hpre_open : IsOpen ((Function.uncurry Φ_up) ⁻¹' (W₀_up ∩ W_up ∩ U_mid)) :=
    ((hW₀up_open.inter hWup_open).inter hUmid_open).preimage hΦup_sm.continuous
  have h0_Sa_pre : ({(0 : ℝ)} : Set ℝ) ×ˢ S_a ⊆ (Function.uncurry Φ_up) ⁻¹' (W₀_up ∩ W_up ∩ U_mid) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩; rw [Set.mem_singleton_iff] at ht; subst ht
    change Φ_up 0 z ∈ W₀_up ∩ W_up ∩ U_mid; rw [hΦup0]; exact hSa_sub hz
  obtain ⟨U_t, U_z, hUt_open, hUz_open, h0Ut, hSaUz, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hSa_cpt hpre_open h0_Sa_pre
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp hUt_open 0 (h0Ut rfl)
  let r_t' : ℝ := min r_t (η_up / 2)
  have hrt'_pos : 0 < r_t' := lt_min hrt_pos (half_pos hηup_pos)
  have hcp_gap : ∃ ε₂ > 0, ∀ x ∈ C_p, |f x - a_up| < ε₂ → x ∈ U_z := by
    let D_bad : Set M := C_p \ U_z
    have hDbad_cpt : IsCompact D_bad := hCp_cpt.diff hUz_open
    rcases D_bad.eq_empty_or_nonempty with hDe | hDne
    · exact ⟨1, zero_lt_one, fun x hxCp _ => by by_contra hnot; have : x ∈ D_bad := ⟨hxCp, hnot⟩; rw [hDe] at this; exact this⟩
    · obtain ⟨x_min, hx_min_D, hx_min_le⟩ :=
        hDbad_cpt.exists_isMinOn hDne (continuous_abs.comp (hf.continuous.sub continuous_const)).continuousOn
      exact ⟨|f x_min - a_up|, abs_pos.mpr (sub_ne_zero.mpr fun hEq => hx_min_D.2 (hSaUz ⟨hx_min_D.1, hEq⟩)),
        fun x hxCp hlt => by by_contra hnot; exact not_le_of_gt hlt (hx_min_le ⟨hxCp, hnot⟩)⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := hcp_gap
  let ε₁ : ℝ := min (min (r_t' / 2) (η_up / 2)) ε₂
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min (half_pos hrt'_pos) (half_pos hηup_pos)) hε₂_pos
  have hε₁_rt' : ε₁ < r_t' := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hrt'_pos)
  have hε₁_ηup : ε₁ ≤ η_up / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_ε₂ : ε₁ ≤ ε₂ := min_le_right _ _
  have hε₁_δ8 : ε₁ < δ / 8 := by dsimp [η_up] at hε₁_ηup; linarith
  have hρ₀_const_along : ∀ (z : M), z ∈ U_z → |f z - a_up| < ε₁ →
      ∀ s : ℝ, |s| < r_t' → ρ₀_up (Φ_up s z) = ρ₀_up z := by
    intro z hzUz hfz s hs
    have hstay_rt' : ∀ τ ∈ Set.Ioo (-r_t') r_t', Φ_up τ z ∈ W₀_up ∩ W_up ∩ U_mid := fun τ hτ =>
      hprod_sub (show (τ, z) ∈ U_t ×ˢ U_z from
        ⟨hrt_sub (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact lt_of_lt_of_le (abs_lt.mpr hτ) (min_le_left _ _)), hzUz⟩)
    have hf_lin_rt' : ∀ τ ∈ Set.Ioo (-r_t') r_t', f (Φ_up τ z) = f z + τ := by
      intro τ hτ
      let g : ℝ → ℝ := fun u => f (Φ_up u z) - u
      have hg_d : ∀ u ∈ Set.Ioo (-r_t') r_t', HasDerivAt g 0 u := fun u hu => by
        have h1 := (hΦup_deriv f hf u z).sub (hasDerivAt_id u)
        rw [hXup_f _ (hstay_rt' u hu).1.2, sub_self] at h1; exact h1
      have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_t') r_t')
        (fun u hu => (hg_d u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [fderivWithin_of_isOpen isOpen_Ioo hu, (hg_d u hu).hasFDerivAt.fderiv]; ext; simp)
        hτ ⟨by linarith, hrt'_pos⟩
      dsimp only [g] at hc; rw [hΦup0, sub_zero] at hc; linarith
    have hderiv0 : ∀ τ ∈ Set.Ioo (-r_t') r_t', HasDerivAt (fun u => ρ₀_up (Φ_up u z)) 0 τ := by
      intro τ hτ
      have hΦτ := hstay_rt' τ hτ
      have hΦτ_band : |f (Φ_up τ z) - a_up| < δ / 8 := by
        rw [hf_lin_rt' τ hτ]
        have h1 := abs_lt.mp hfz
        have h2 := abs_lt.mp (lt_of_lt_of_le (abs_lt.mpr hτ) (min_le_right _ _))
        rw [abs_lt]; dsimp [η_up] at hε₁_ηup h2; constructor <;> linarith
      have hev_mid : ρ₀_up =ᶠ[𝓝 (Φ_up τ z)] ρ_mid := by
        filter_upwards [(isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const).mem_nhds hΦτ_band] with w hw
        exact hρ₀up_eq_mid w hw.le
      have hlie0 : X_up.lieDeriv ρ₀_up (Φ_up τ z) = 0 := by
        change mfderivReal 5 ρ₀_up (Φ_up τ z) (X_up.toFun (Φ_up τ z)) = 0
        rw [mfderivReal_congr_of_eventuallyEq hev_mid, hXup_col _ hΦτ.1.1, map_smul, smul_eq_mul,
          hXm_inv _ hΦτ.2, mul_zero]
      have hd := hΦup_deriv ρ₀_up hρ₀up_sm τ z
      rwa [hlie0] at hd
    have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo (-r_t') r_t')
      (fun u hu => (hderiv0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [fderivWithin_of_isOpen isOpen_Ioo hu, (hderiv0 u hu).hasFDerivAt.fderiv]; ext; simp)
      (abs_lt.mp hs) ⟨by linarith, hrt'_pos⟩
    simpa [hΦup0] using hc
  have hseam : ∀ x : M, f x ∈ Set.Ioo (a_up - ε₁) (a_up + ε₁) → ρ_up x = ρ_mid x := by
    intro x hx
    have habs : |f x - a_up| < ε₁ := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hχ1 : χ_up (f x) = 1 := hχup_one (f x)
      ⟨by dsimp [a_up, η_up] at hx hε₁_ηup ⊢; linarith [hx.1],
       by dsimp [a_up, η_up] at hx hε₁_ηup ⊢; linarith [hx.2]⟩
    dsimp only [ρ_up]; rw [hχ1, one_mul]
    by_cases hxUz : x ∈ U_z
    · rw [hρ₀_const_along x hxUz habs (a_up - f x) (by rw [abs_sub_comm]; exact lt_trans habs hε₁_rt')]
      exact hρ₀up_eq_mid x (by linarith [habs])
    · have hxCp : x ∉ C_p := fun h => hxUz (hε₂_sub x h (lt_of_lt_of_le habs hε₁_ε₂))
      have hx_mid : |f x - f p| < 2 * δ := by
        rw [abs_lt]; dsimp [a_up] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hρmid_van_mid x hx_mid hxCp]
      by_contra hne
      have hmem_A : Φ_up (a_up - f x) x ∈ A₀_up := by
        by_contra hnot; exact hne (hρ₀up_van _ hnot)
      have hfl : f (Φ_up (a_up - f x) x) = a_up := by
        have hstay_z : ∀ τ ∈ Set.Icc (-η_up) (b₀ - a_up + η_up), Φ_up τ (Φ_up (a_up - f x) x) ∈ W_up :=
          hflow_in_W _ hmem_A.1 hmem_A.2.1 hmem_A.2.2
        have hlin := hlin_in_W (Φ_up (a_up - f x) x) (-η_up) (b₀ - a_up + η_up)
          (by linarith) (by dsimp [a_up, η_up]; linarith) (by dsimp [a_up, η_up]; linarith) hstay_z
          (f x - a_up) ⟨by dsimp [a_up, η_up] at hx hε₁_ηup ⊢; linarith [hx.1],
            by dsimp [a_up, η_up] at hx hε₁_ηup ⊢; linarith [hx.2]⟩
        rw [hΦup_add, show (f x - a_up) + (a_up - f x) = 0 by ring, hΦup0] at hlin
        linarith
      have hy_Uz : Φ_up (a_up - f x) x ∈ U_z := hSaUz ⟨hmem_A.1, hfl⟩
      have hback := hρ₀_const_along (Φ_up (a_up - f x) x) hy_Uz (by rw [hfl, sub_self, abs_zero]; exact hε₁_pos)
        (f x - a_up) (lt_trans habs hε₁_rt')
      rw [hΦup_add, show (f x - a_up) + (a_up - f x) = 0 by ring, hΦup0] at hback
      rw [← hback, hρ₀up_eq_mid x (by linarith [habs]), hρmid_van_mid x hx_mid hxCp] at hne
      exact hne rfl
  refine ⟨T_up, ρ_up, ε₁, hTup_cpt, hTup_W, hTup_sub_K, ?_, hρup_sm, hρup_Icc, hρup_van,
    fun x hx => hXup_f x (hTup_W hx), hρup_inv, hε₁_pos, hε₁_δ8, hseam⟩
  rintro x ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
  exact ⟨z, hz.1, hz.2.1, hz.2.2, t, ht, rfl⟩

/-- **3-Piece Seam-Gluing with a SINGLE Global Vector Field `X_glob`**:
Glues `(T_dn, ρ_dn)`, `(C_p, ρ_mid)`, and `(T_up, ρ_up)` into one compact tube `T_r = T_dn ∪ C_p ∪ T_up`
and one globally `C^∞` bump `ρ : M → [0, 1]` whose Lie derivative along the **SINGLE** global vector
field `X_glob` vanishes everywhere on `T_r ∩ {a₀ < g < b₀}`! -/
private lemma glue_milnor_tube_and_bump_single_vf
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_glob : SmoothVectorField 5 M}
    {p : M} {a₀ b₀ η δ : ℝ}
    (_hδ_pos : 0 < δ) (_hη_pos : 0 < η) (_hδ_a₀ : a₀ < g p - 2 * δ) (_hδ_b₀ : g p + 2 * δ < b₀)
    {C_p : Set M} (hCp_cpt : IsCompact C_p) (hp_Cp : p ∈ C_p)
    (hCp_sub : C_p ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    {ρ_mid : M → ℝ}
    (hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {x : M | |g x - g p| < 2 * δ})
    (hρmid_Icc : ∀ x, ρ_mid x ∈ Set.Icc (0 : ℝ) 1)
    (hρmid_van_mid : ∀ x, |g x - g p| < 2 * δ → x ∉ C_p → ρ_mid x = 0)
    (hρmid_one_p : ρ_mid =ᶠ[𝓝 p] fun _ => (1 : ℝ))
    (hXglob_mid_inv : ∀ x ∈ C_p, |g x - g p| < 2 * δ → mfderivReal 5 ρ_mid x (X_glob.toFun x) = 0)
    {T_up : Set M} {ρ_up : M → ℝ} {ε_up : ℝ}
    (hTup_cpt : IsCompact T_up) (hTup_sub : T_up ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    (hρup_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_up)
    (hρup_Icc : ∀ x, ρ_up x ∈ Set.Icc (0 : ℝ) 1)
    (hρup_van : ∀ x ∉ T_up, ρ_up x = 0)
    (hXglob_up_inv : ∀ x ∈ T_up, g x ∈ Set.Ioo (g p + 3 * δ / 4) b₀ → X_glob.lieDeriv ρ_up x = 0)
    (hεup_pos : 0 < ε_up) (hεup_δ8 : ε_up < δ / 8)
    (hseam_up : ∀ x : M, g x ∈ Set.Ioo (g p + 3 * δ / 4 - ε_up) (g p + 3 * δ / 4 + ε_up) → ρ_up x = ρ_mid x)
    {T_dn : Set M} {ρ_dn : M → ℝ} {ε_dn : ℝ}
    (hTdn_cpt : IsCompact T_dn) (hTdn_sub : T_dn ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η})
    (hρdn_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_dn)
    (hρdn_Icc : ∀ x, ρ_dn x ∈ Set.Icc (0 : ℝ) 1)
    (hρdn_van : ∀ x ∉ T_dn, ρ_dn x = 0)
    (hXglob_dn_inv : ∀ x ∈ T_dn, g x ∈ Set.Ioo a₀ (g p - 3 * δ / 4) → X_glob.lieDeriv ρ_dn x = 0)
    (hεdn_pos : 0 < ε_dn) (hεdn_δ8 : ε_dn < δ / 8)
    (hseam_dn : ∀ x : M, g x ∈ Set.Ioo (g p - 3 * δ / 4 - ε_dn) (g p - 3 * δ / 4 + ε_dn) → ρ_dn x = ρ_mid x) :
    let T_r : Set M := T_dn ∪ C_p ∪ T_up
    ∃ ρ : M → ℝ,
      IsCompact T_r ∧
      T_r ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} ∧
      p ∈ T_r ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∉ T_r, ρ x = 0) ∧
      (ρ =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      (∀ x : M, g x ∈ Set.Ioo a₀ b₀ → X_glob.lieDeriv ρ x = 0) := by
  classical
  intro T_r
  let a_dn : ℝ := g p - 3 * δ / 4
  let a_up : ℝ := g p + 3 * δ / 4
  have hTr_cpt : IsCompact T_r := (hTdn_cpt.union hCp_cpt).union hTup_cpt
  have hTr_sub : T_r ⊆ {x : M | a₀ - η ≤ g x ∧ g x ≤ b₀ + η} :=
    Set.union_subset (Set.union_subset hTdn_sub hCp_sub) hTup_sub
  let ρ : M → ℝ := fun x =>
    if g x < a_dn then ρ_dn x else if g x ≤ a_up then ρ_mid x else ρ_up x
  let O_dn : Set M := {x : M | g x < a_dn + ε_dn}
  let O_mid : Set M := {x : M | a_dn - ε_dn < g x ∧ g x < a_up + ε_up}
  let O_up : Set M := {x : M | a_up - ε_up < g x}
  have hOdn_open : IsOpen O_dn := isOpen_lt hg.continuous continuous_const
  have hOmid_open : IsOpen O_mid :=
    (isOpen_lt continuous_const hg.continuous).inter (isOpen_lt hg.continuous continuous_const)
  have hOup_open : IsOpen O_up := isOpen_lt continuous_const hg.continuous
  have hUmid_open : IsOpen {x : M | |g x - g p| < 2 * δ} :=
    isOpen_lt (continuous_abs.comp (hg.continuous.sub continuous_const)) continuous_const
  have hOmid_sub_Umid : O_mid ⊆ {x : M | |g x - g p| < 2 * δ} := fun x hx => by
    change |g x - g p| < 2 * δ; rw [abs_lt]
    exact ⟨by have h1 : g p - 3 * δ / 4 - ε_dn < g x := hx.1; linarith,
      by have h2 : g x < g p + 3 * δ / 4 + ε_up := hx.2; linarith⟩
  have hρ_on_Odn : ∀ x ∈ O_dn, ρ x = ρ_dn x := by
    intro x hx; have hx' : g x < g p - 3 * δ / 4 + ε_dn := hx
    dsimp only [ρ]; split_ifs with h1 h2
    · rfl
    · dsimp [a_dn] at h1; exact (hseam_dn x ⟨by linarith, hx'⟩).symm
    · exfalso; dsimp [a_dn, a_up] at h2; linarith
  have hρ_on_Omid : ∀ x ∈ O_mid, ρ x = ρ_mid x := by
    intro x hx; have hx1 : g p - 3 * δ / 4 - ε_dn < g x := hx.1; have hx2 : g x < g p + 3 * δ / 4 + ε_up := hx.2
    dsimp only [ρ]; split_ifs with h1 h2
    · dsimp [a_dn] at h1; exact hseam_dn x ⟨hx1, by linarith⟩
    · rfl
    · dsimp [a_up] at h2; exact hseam_up x ⟨by linarith, hx2⟩
  have hρ_on_Oup : ∀ x ∈ O_up, ρ x = ρ_up x := by
    intro x hx; have hx' : g p + 3 * δ / 4 - ε_up < g x := hx
    dsimp only [ρ]; split_ifs with h1 h2
    · exfalso; dsimp [a_dn] at h1; linarith
    · dsimp [a_up] at h2; exact (hseam_up x ⟨hx', by linarith⟩).symm
    · rfl
  have hρ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ := by
    intro x
    by_cases h1 : g x < a_dn
    · refine (hρdn_sm x).congr_of_eventuallyEq ?_
      filter_upwards [hOdn_open.mem_nhds (by change g x < a_dn + ε_dn; linarith)] with z hz; exact hρ_on_Odn z hz
    · by_cases h2 : g x ≤ a_up
      · have hxO : x ∈ O_mid := ⟨by linarith, by linarith⟩
        refine (hρmid_sm.contMDiffAt (hUmid_open.mem_nhds (hOmid_sub_Umid hxO))).congr_of_eventuallyEq ?_
        filter_upwards [hOmid_open.mem_nhds hxO] with z hz; exact hρ_on_Omid z hz
      · refine (hρup_sm x).congr_of_eventuallyEq ?_
        filter_upwards [hOup_open.mem_nhds (by change a_up - ε_up < g x; linarith)] with z hz; exact hρ_on_Oup z hz
  have hρ_Icc : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [ρ]; split_ifs
    · exact hρdn_Icc x
    · exact hρmid_Icc x
    · exact hρup_Icc x
  have hρ_van : ∀ x ∉ T_r, ρ x = 0 := by
    intro x hx; dsimp only [ρ]; split_ifs with h1 h2
    · exact hρdn_van x (fun h => hx (Or.inl (Or.inl h)))
    · exact hρmid_van_mid x (abs_lt.mpr ⟨by dsimp [a_dn] at h1; linarith, by dsimp [a_up] at h2; linarith⟩)
        (fun h => hx (Or.inl (Or.inr h)))
    · exact hρup_van x (fun h => hx (Or.inr h))
  have hρ_one_p : ρ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    filter_upwards [hOmid_open.mem_nhds ⟨by dsimp [a_dn]; linarith, by dsimp [a_up]; linarith⟩, hρmid_one_p] with z hz h1
    rw [hρ_on_Omid z hz, h1]
  have hρ_inv : ∀ x : M, g x ∈ Set.Ioo a₀ b₀ → X_glob.lieDeriv ρ x = 0 := by
    intro x hgx
    by_cases h1 : g x < a_dn
    · have hρ_ev : ρ =ᶠ[𝓝 x] ρ_dn := by
        filter_upwards [hOdn_open.mem_nhds (by change g x < a_dn + ε_dn; linarith)] with z hz; exact hρ_on_Odn z hz
      by_cases hxT : x ∈ T_dn
      · change mfderivReal 5 ρ x (X_glob.toFun x) = 0
        rw [mfderivReal_congr_of_eventuallyEq hρ_ev]; exact hXglob_dn_inv x hxT ⟨hgx.1, h1⟩
      · have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hρ_ev, hTdn_cpt.isClosed.isOpen_compl.mem_nhds hxT] with z hz1 hz2
          rw [hz1, hρdn_van z hz2]
        change mfderivReal 5 ρ x (X_glob.toFun x) = 0
        rw [mfderivReal_congr_of_eventuallyEq h0]; unfold mfderivReal; rw [mfderiv_const]; simp
    · by_cases h2 : g x ≤ a_up
      · have hxO : x ∈ O_mid := ⟨by linarith, by linarith⟩
        have hρ_ev : ρ =ᶠ[𝓝 x] ρ_mid := by
          filter_upwards [hOmid_open.mem_nhds hxO] with z hz; exact hρ_on_Omid z hz
        by_cases hxCp : x ∈ C_p
        · change mfderivReal 5 ρ x (X_glob.toFun x) = 0
          rw [mfderivReal_congr_of_eventuallyEq hρ_ev]; exact hXglob_mid_inv x hxCp (hOmid_sub_Umid hxO)
        · have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hρ_ev, (hUmid_open.sdiff hCp_cpt.isClosed).mem_nhds ⟨hOmid_sub_Umid hxO, hxCp⟩] with z hz1 hz2
            rw [hz1, hρmid_van_mid z hz2.1 hz2.2]
          change mfderivReal 5 ρ x (X_glob.toFun x) = 0
          rw [mfderivReal_congr_of_eventuallyEq h0]; unfold mfderivReal; rw [mfderiv_const]; simp
      · have hρ_ev : ρ =ᶠ[𝓝 x] ρ_up := by
          filter_upwards [hOup_open.mem_nhds (by change a_up - ε_up < g x; linarith)] with z hz; exact hρ_on_Oup z hz
        by_cases hxT : x ∈ T_up
        · change mfderivReal 5 ρ x (X_glob.toFun x) = 0
          rw [mfderivReal_congr_of_eventuallyEq hρ_ev]; exact hXglob_up_inv x hxT ⟨lt_of_not_ge h2, hgx.2⟩
        · have h0 : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hρ_ev, hTup_cpt.isClosed.isOpen_compl.mem_nhds hxT] with z hz1 hz2
            rw [hz1, hρup_van z hz2]
          change mfderivReal 5 ρ x (X_glob.toFun x) = 0
          rw [mfderivReal_congr_of_eventuallyEq h0]; unfold mfderivReal; rw [mfderiv_const]; simp
  exact ⟨ρ, hTr_cpt, hTr_sub, Or.inl (Or.inr hp_Cp), hρ_sm, hρ_Icc, hρ_van, hρ_one_p, hρ_inv⟩

/-- **Scalar Normalization of a Global Gradient-Like Vector Field `X` on a Compact Regular Set `K_reg`**:
Given a global `X` with `X.lieDeriv g > 0` on compact `K_reg`, constructs a compactly supported
`X_norm` that equals `(X.lieDeriv g)⁻¹ • X` identically on an open neighborhood `W ⊇ K_reg` —
preserving exact collinearity AND exact wall-collar signs everywhere on `W`! -/
private lemma exists_compact_scalar_normalization_vf
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    (X : SmoothVectorField 5 M)
    {K_reg U_ext : Set M} (hK_cpt : IsCompact K_reg) (hU_open : IsOpen U_ext)
    (hK_sub : K_reg ⊆ U_ext)
    (hX_pos : ∀ x ∈ K_reg, 0 < X.lieDeriv g x) :
    ∃ (X_norm : SmoothVectorField 5 M) (W K_supp : Set M),
      IsOpen W ∧ K_reg ⊆ W ∧ W ⊆ U_ext ∧
      IsCompact K_supp ∧ K_supp ⊆ U_ext ∧
      (∀ x ∉ K_supp, X_norm.toFun x = 0) ∧
      (∀ x ∈ W, X_norm.toFun x = (X.lieDeriv g x)⁻¹ • X.toFun x) ∧
      (∀ x ∈ W, X_norm.lieDeriv g x = 1) ∧
      (∀ x ∈ W, 0 < X.lieDeriv g x) := by
  classical
  let V : Set M := U_ext ∩ {x : M | 0 < X.lieDeriv g x}
  have hV_open : IsOpen V := hU_open.inter (isOpen_lt continuous_const (X.contMDiff_lieDeriv hg).continuous)
  have hK_V : K_reg ⊆ V := fun x hx => ⟨hK_sub hx, hX_pos x hx⟩
  obtain ⟨χ, W, K_supp, hW_open, hK_W, _, hKsupp_cpt, hKsupp_V, hχ_sm, _, hχ_one, hχ_van⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hK_cpt hV_open hK_V
  let scale : M → ℝ := fun x => if x ∈ V then χ x * (X.lieDeriv g x)⁻¹ else 0
  have hscale_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ scale := by
    intro x
    by_cases hx : x ∈ K_supp
    · have hxV : x ∈ V := hKsupp_V hx
      have hinv : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => (X.lieDeriv g z)⁻¹) x :=
        (contDiffAt_inv (𝕜 := ℝ) hxV.2.ne').contMDiffAt.comp x ((X.contMDiff_lieDeriv hg) x)
      refine ((hχ_sm x).mul hinv).congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds hxV] with z hz; simp only [scale, hz, ↓reduceIte]; rfl
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hx] with z hz
      simp only [scale, hχ_van z hz, zero_mul, ite_self]
  let X_norm : SmoothVectorField 5 M := X.smul scale hscale_sm
  have hW_V : W ⊆ V := fun x hx => by
    by_contra hnot
    have h0 : χ x = 0 := hχ_van x fun hK => hnot (hKsupp_V hK)
    linarith [hχ_one x hx]
  refine ⟨X_norm, W, K_supp, hW_open, hK_W, hW_V.trans Set.inter_subset_left,
    hKsupp_cpt, hKsupp_V.trans Set.inter_subset_left,
    fun x hx => by
      change scale x • X.toFun x = 0
      have h0 : scale x = 0 := by dsimp only [scale]; split_ifs <;> simp [hχ_van x hx]
      rw [h0, zero_smul],
    fun x hx => by
      change scale x • X.toFun x = _
      have h1 : scale x = (X.lieDeriv g x)⁻¹ := by
        dsimp only [scale]; rw [ite_eq_left (hW_V hx), hχ_one x hx, one_mul]
      rw [h1],
    fun x hx => by
      change mfderivReal 5 g x (scale x • X.toFun x) = 1
      have h1 : scale x = (X.lieDeriv g x)⁻¹ := by
        dsimp only [scale]; rw [ite_eq_left (hW_V hx), hχ_one x hx, one_mul]
      rw [h1, map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ (hW_V hx).2.ne',
    fun x hx => (hW_V hx).2⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Wall-Trapped Single-Critical-Point Normalized Trajectory Tube in a 3-Slab Block**:
Starting from ANY wall-trapped Morse function `g` (extending continuously to `F` with `A_bot` on
`M₀`, `B_top` on `M₁`) and wall-trapped gradient `X` on `CappedInterior U`, a critical point
`p ∈ openWallWindow r_sm slabCut lo₀ hi₀` (outside all wall collars), and a height window
`[a₀ - η, b₀ + η] ⊂ (A_bot, B_top)` containing **ONLY `p`** among critical points in the 3-slab
block `B_m := closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)`:
- modifies `X` ONLY inside a tiny Morse ball around `p` (disjoint from all wall collars!) into a
  global wall-trapped gradient `X_new` (preserving `HasAlternatingWallSigns` and `X_new.lieDeriv g`),
- builds a compact trajectory tube `T_p ⊆ openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)`
  (`interior B_m`!) and a globally `C^∞` bump `ρ_p : CappedInterior U → [0, 1]` invariant along
  **`X_new`** everywhere on `{a₀ < g < b₀}`, WITHOUT requiring `g⁻¹([a₀ - η, b₀ + η])` to be
  globally compact! -/
theorem exists_wall_trapped_normalized_tube_in_3slab_block
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k, 0 < δ_wall k) (hδ_le : ∀ k, δ_wall k ≤ 1 / 16)
    {F : CappedCylinder U → ℝ} (hF_cont : Continuous F)
    {A_bot B_top : ℝ}
    (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u))
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    {s : Bool} {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    {lo₀ : Option ℕ} {hi₀ : ℕ}
    {p : CappedInterior U} {k : ℕ} {φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hp_win : p ∈ openWallWindow r_sm slabCut lo₀ hi₀)
    (hp_no_wall : ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    {a₀ b₀ η : ℝ} (hη_pos : 0 < η) (ha₀_A : A_bot < a₀ - η) (ha₀_lt : a₀ < g p)
    (hb₀_gt : g p < b₀) (hb₀_B : b₀ + η < B_top)
    (honly_crit : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1),
      a₀ - η ≤ g w → g w ≤ b₀ + η → IsCriticalPt 5 g w → w = p) :
    ∃ (X_new : SmoothVectorField 5 (CappedInterior U)) (K_x T_p : Set (CappedInterior U))
      (ρ_p : CappedInterior U → ℝ),
      IsCompact K_x ∧ K_x ⊆ openWallWindow r_sm slabCut lo₀ hi₀ ∧
      (∀ w ∉ K_x, X_new.toFun w = X.toFun w) ∧
      (∀ w, 0 ≤ X_new.lieDeriv g w) ∧
      (∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall s X_new ∧
      IsCompact T_p ∧
      T_p ⊆ openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1) ∧
      T_p ⊆ {w | a₀ - η ≤ g w ∧ g w ≤ b₀ + η} ∧
      p ∈ T_p ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_p ∧
      (∀ w, ρ_p w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_p, ρ_p w = 0) ∧
      (ρ_p =ᶠ[𝓝 p] fun _ => (1 : ℝ)) ∧
      (∀ w : CappedInterior U, g w ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ_p w = 0) := by
  classical
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun j => by linarith [hslab_step j]
  -- Step 1: Open neighborhood `U_nw ⊆ openWallWindow lo₀ hi₀` of `p` avoiding ALL wall collars & height boundary.
  let O_win : Set (CappedInterior U) := openWallWindow r_sm slabCut lo₀ hi₀
  have hOwin_open : IsOpen O_win := isOpen_openWallWindow hr_cont slabCut lo₀ hi₀
  let U_nw : Set (CappedInterior U) :=
    O_win ∩ {w | a₀ - η < g w ∧ g w < b₀ + η} ∩
      ⋂ j ∈ Finset.range (hi₀ + 1), {w | δ_wall j < |r_sm w.1 - slabCut j|}
  have hUnw_open : IsOpen U_nw :=
    (hOwin_open.inter ((isOpen_lt continuous_const hg.continuous).inter
      (isOpen_lt hg.continuous continuous_const))).inter
      (isOpen_biInter_finset fun j _ =>
        isOpen_lt continuous_const (continuous_abs.comp (hr_int.continuous.sub continuous_const)))
  have hp_Unw : p ∈ U_nw :=
    ⟨⟨hp_win, by linarith, by linarith⟩, Set.mem_iInter₂.mpr fun j _ => hp_no_wall j⟩
  have hUnw_no_wall : ∀ (j : ℕ) (w : CappedInterior U), w ∈ U_nw → δ_wall j < |r_sm w.1 - slabCut j| := by
    intro j w hw
    by_cases hj : j < hi₀ + 1
    · exact Set.mem_iInter₂.mp hw.2 j (Finset.mem_range.mpr hj)
    · have hge : hi₀ + 1 ≤ j := not_lt.mp hj
      have hw_hi : r_sm w.1 < slabCut hi₀ := by
        have h1 : w ∈ O_win := hw.1.1
        cases lo₀ with
        | none => exact h1
        | some r => exact h1.2
      have hcut_ge : slabCut hi₀ + 1 / 4 ≤ slabCut j :=
        le_trans (hslab_step hi₀) (hslab_mono.monotone hge)
      rw [abs_of_neg (by linarith)]
      linarith [hδ_le j]
  -- Pick Morse ball radius `R > 0` with `φ.symm '' closedBall 0 R ⊆ U_nw`.
  have h0_tgt : (0 : Euc 5) ∈ φ.target := by rw [← hφp]; exact φ.map_source hp_src
  have hopen_t : IsOpen (φ.target ∩ φ.symm ⁻¹' U_nw) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hUnw_open
  obtain ⟨r_raw, hrraw_pos, hrraw_sub⟩ := Metric.isOpen_iff.mp hopen_t 0
    ⟨h0_tgt, by change φ.symm 0 ∈ U_nw; rw [← hφp, φ.left_inv hp_src]; exact hp_Unw⟩
  let R : ℝ := r_raw / 2
  have hR_pos : 0 < R := half_pos hrraw_pos
  have hcbR : Metric.closedBall (0 : Euc 5) R ⊆ φ.target := fun y hy =>
    (hrraw_sub (Metric.closedBall_subset_ball (by dsimp [R]; linarith) hy)).1
  have hKx_Unw : φ.symm '' Metric.closedBall (0 : Euc 5) R ⊆ U_nw := by
    rintro _ ⟨y, hy, rfl⟩; exact (hrraw_sub (Metric.closedBall_subset_ball (by dsimp [R]; linarith) hy)).2
  let K_x : Set (CappedInterior U) := φ.symm '' Metric.closedBall (0 : Euc 5) R
  -- Step 2: Build canonical `X_morse` on `K_x` and blend with `X` into global `X_new`!
  obtain ⟨X_morse, χ_m, hKx_cpt, _, _, hχm_one, hXm_nn, hXm_lie, _, _, hXm_inv⟩ :=
    exists_morse_chart_vf_5d hg hp_src hφp hφ_sm hφs_sm hquad hR_pos hcbR
  obtain ⟨χ_b, hχb_sm, hχb_Icc, hχb_one, hχb_van, _, _⟩ :=
    chartBump φ hφ_sm (0 : Euc 5) (r₁ := 85 * R / 100) (r₂ := 9 * R / 10)
      (by positivity) (by linarith)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbR)
  have hχb_van_Kx : ∀ w ∉ K_x, χ_b w = 0 := fun w hw =>
    hχb_van w fun ⟨y, hy, hyw⟩ => hw ⟨y, Metric.closedBall_subset_closedBall (by linarith) hy, hyw⟩
  let X_new : SmoothVectorField 5 (CappedInterior U) :=
    (X.smul (fun w => 1 - χ_b w) (contMDiff_const.sub hχb_sm)).add (X_morse.smul χ_b hχb_sm)
  have hXnew_out : ∀ w ∉ K_x, X_new.toFun w = X.toFun w := fun w hw => by
    change (1 - χ_b w) • X.toFun w + χ_b w • X_morse.toFun w = X.toFun w
    rw [hχb_van_Kx w hw, sub_zero, one_smul, zero_smul, add_zero]
  have hXnew_eq_morse : ∀ w ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (85 * R / 100),
      X_new.toFun w = X_morse.toFun w := fun w hw => by
    change (1 - χ_b w) • X.toFun w + χ_b w • X_morse.toFun w = X_morse.toFun w
    rw [hχb_one w hw, sub_self, zero_smul, one_smul, zero_add]
  have hXnew_lie : ∀ w, X_new.lieDeriv g w = (1 - χ_b w) * X.lieDeriv g w + χ_b w * X_morse.lieDeriv g w := fun w => by
    dsimp only [X_new]; rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]
  have hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv g w := fun w => by
    rw [hXnew_lie w]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hχb_Icc w).2) (hX_nn w))
      (mul_nonneg (hχb_Icc w).1 (hXm_nn w))
  have hXnew_pos : ∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := by
    intro w
    constructor
    · intro hpos hcrit
      rw [← mfderivReal_eq_zero_iff 5] at hcrit
      have h0 : X_new.lieDeriv g w = 0 := by change mfderivReal 5 g w (X_new.toFun w) = 0; rw [hcrit]; rfl
      linarith
    · intro hreg
      have hXp : 0 < X.lieDeriv g w := (hX_pos w).mpr hreg
      rw [hXnew_lie w]
      by_cases hχ : χ_b w = 0
      · rw [hχ, sub_zero, one_mul, zero_mul, add_zero]; exact hXp
      · have hw9 : w ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (9 * R / 10) := by
          by_contra hnot; exact hχ (hχb_van w hnot)
        rcases hw9 with ⟨y, hy9, rfl⟩
        have hyt : y ∈ φ.target := hcbR (Metric.closedBall_subset_closedBall (by linarith) hy9)
        have hne_p : φ.symm y ≠ p := fun hEq => by
          apply hreg; rw [hEq]
          have h0 : X_morse.lieDeriv g p = 0 := by rw [hXm_lie p hp_src, hφp, norm_zero]; simp
          have h1 : ¬ (0 < X.lieDeriv g p) → IsCriticalPt 5 g p := fun h => by
            by_contra hn; exact h ((hX_pos p).mpr hn)
          -- Directly prove `IsCriticalPt 5 g p` from the Morse chart `hquad`!
          rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ hφ_sm hφs_sm) hp_src ((hg p).of_le (by norm_num))]
          have hev : g ∘ φ.symm =ᶠ[𝓝 (φ p)] fun z => g p + morseQuad k 5 z := by
            filter_upwards [φ.open_target.mem_nhds (φ.map_source hp_src)] with z hz; exact hquad z hz
          rw [hev.fderiv_eq, hφp]
          have hEq' : (fun z : Euc 5 => g p + morseQuad k 5 z) = fun z => g p + (posNormSq k 5 z - negNormSq k 5 z) :=
            funext fun z => by rw [morseQuad_eq_pos_sub_neg]
          rw [hEq']
          have hd := ((hasFDerivAt_posNormSq k 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq k 5 (0 : Euc 5))).const_add (g p)
          have h0_clm : (∑ i ∈ Finset.filter (fun j : Fin 5 => k ≤ j.1) Finset.univ,
              (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
              (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < k) Finset.univ,
              (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) = (0 : Euc 5 →L[ℝ] ℝ) := by simp
          rw [h0_clm] at hd; exact hd.fderiv
        have hXm_p : 0 < X_morse.lieDeriv g (φ.symm y) := by
          rw [hXm_lie _ (φ.map_target hyt), hχm_one _ ⟨y, hy9, rfl⟩, one_mul, φ.right_inv hyt]
          have hy0 : y ≠ 0 := fun h0 => hne_p (by rw [h0, ← hφp, φ.left_inv hp_src])
          have : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          positivity
        have hχ_pos : 0 < χ_b (φ.symm y) := lt_of_le_of_ne (hχb_Icc _).1 (Ne.symm hχ)
        have h1 : 0 ≤ (1 - χ_b (φ.symm y)) * X.lieDeriv g (φ.symm y) :=
          mul_nonneg (sub_nonneg.mpr (hχb_Icc _).2) hXp.le
        have h2 : 0 < χ_b (φ.symm y) * X_morse.lieDeriv g (φ.symm y) := mul_pos hχ_pos hXm_p
        linarith
  have hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new := by
    have hwall_eq : ∀ (j : ℕ) (w : CappedInterior U), |r_sm w.1 - slabCut j| ≤ δ_wall j →
        X_new.lieDeriv (r_sm ∘ Subtype.val) w = X.lieDeriv (r_sm ∘ Subtype.val) w := by
      intro j w hw
      have hnot : w ∉ K_x := fun hK => not_lt_of_ge hw (hUnw_no_wall j w (hKx_Unw hK))
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_new.toFun w) = _
      rw [hXnew_out w hnot]; rfl
    exact ⟨fun j w hw => by rw [hwall_eq (2 * j) w hw]; exact hX_walls.1 j w hw,
      fun j w hw => by rw [hwall_eq (2 * j + 1) w hw]; exact hX_walls.2 j w hw⟩
  -- Step 3: Build compact hyperbolic cylinder `C_p ⊆ φ.symm '' closedBall 0 (8*R/10)` and `ρ_mid`!
  let δ : ℝ := min (min ((g p - a₀) / 4) ((b₀ - g p) / 4)) (min (η / 4) ((8 * R / 10) ^ 2 / 16))
  have hδ_pos' : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by positivity) (by positivity))
  have hδ_a₀ : a₀ < g p - 2 * δ := by
    have : δ ≤ (g p - a₀) / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hδ_b₀ : g p + 2 * δ < b₀ := by
    have : δ ≤ (b₀ - g p) / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hδ_η : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3δ_R : 3 * δ < (8 * R / 10) ^ 2 := by
    have : δ ≤ (8 * R / 10) ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    have : 0 < (8 * R / 10) ^ 2 := by positivity
    linarith
  let ε_hyp : ℝ := δ ^ 2 / 2
  let C_p : Set (CappedInterior U) := φ.symm '' {y : Euc 5 | ‖y‖ ≤ R ∧ |morseQuad k 5 y| ≤ 2 * δ ∧
    morseHyperbolicProd k 5 y ≤ ε_hyp}
  obtain ⟨ρ_mid, hCp_cpt, hp_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
    morse_cylinder_pack_local hg hp_src hφp hφ_sm hφs_sm hquad (R := R) (δ := δ) (ε_hyp := ε_hyp)
      hR_pos hδ_pos' (by positivity) hcbR
      (by dsimp [ε_hyp]; linarith [sq_pos_of_pos hδ_pos']) h3δ_R hXm_inv
  have hCp_ball85 : C_p ⊆ φ.symm '' Metric.closedBall (0 : Euc 5) (85 * R / 100) :=
    hCp_ball8.trans (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)))
  have hCp_win : C_p ⊆ O_win := fun w hw =>
    (hKx_Unw (hCp_ball85.trans (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))) hw)).1.1
  have hXnew_walls_W : ∀ (X_n : SmoothVectorField 5 (CappedInterior U)) (W : Set (CappedInterior U)),
      (∀ w ∈ W, X_n.toFun w = (X_new.lieDeriv g w)⁻¹ • X_new.toFun w) →
      (∀ w ∈ W, 0 < X_new.lieDeriv g w) →
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X_n.lieDeriv (r_sm ∘ Subtype.val) w else X_n.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X_n.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X_n.lieDeriv (r_sm ∘ Subtype.val) w) := by
    intro X_n W hcol hpos
    have hlie : ∀ w ∈ W, X_n.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_new.lieDeriv g w)⁻¹ * X_new.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_n.toFun w) = _
      rw [hcol w hw, map_smul, smul_eq_mul]; rfl
    constructor
    · intro j w hw hwall; rw [hlie w hw]
      have hinv : 0 < (X_new.lieDeriv g w)⁻¹ := inv_pos.mpr (hpos w hw)
      have h1 := hXnew_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hlie w hw]
      have hinv : 0 < (X_new.lieDeriv g w)⁻¹ := inv_pos.mpr (hpos w hw)
      have h1 := hXnew_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  -- Step 4: Upper half-tube `(T_up, ρ_up)` via scalar normalization of `X_new` + finite-time wall trapping!
  let B3 : Set (CappedInterior U) := closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let O3 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let K_up : Set (CappedInterior U) := {w | w ∈ B3 ∧ g p + δ / 2 ≤ g w ∧ g w ≤ b₀ + η / 2}
  have hKup_cpt : IsCompact K_up := by
    have hEq : K_up = {w | w ∈ B3 ∧ g p + δ / 2 ≤ F w.1 ∧ F w.1 ≤ b₀ + η / 2} := by
      ext w; simp only [Set.mem_ofPred_eq, K_up, hFg]
    rw [hEq]
    exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _
      (by linarith) (by linarith)
  have hKup_pos : ∀ w ∈ K_up, 0 < X_new.lieDeriv g w := fun w hw =>
    (hXnew_pos w).mpr fun hc => by
      have hwp := honly_crit w hw.1 (by linarith [hw.2.1]) (by linarith [hw.2.2]) hc
      subst hwp; linarith [hw.2.1]
  obtain ⟨X_up, W_up, K_supp_up, hWup_open, hKup_Wup, _, hKsup_cpt, _, hXup_van, hXup_col, hXup_g, hXup_pos⟩ :=
    exists_compact_scalar_normalization_vf hg X_new hKup_cpt isOpen_univ (Set.subset_univ _) hKup_pos
  obtain ⟨Φ_up, hΦup0, hΦup_add, _, hΦup_sm, hΦup_curve, hΦup_deriv⟩ :=
    X_up.exists_global_smooth_flow_compact_support hKsup_cpt hXup_van
  let W₀_up : Set (CappedInterior U) := W_up ∩ (φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) (85 * R / 100))
  have hW₀up_open : IsOpen W₀_up :=
    hWup_open.inter (φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball)
  have hK₀up_sub : C_p ∩ {w | g p + δ / 2 ≤ g w ∧ g w ≤ g p + δ} ⊆ W₀_up ∩ W_up := by
    intro w ⟨hwCp, hlo, hhi⟩
    have hwW : w ∈ W_up := hKup_Wup ⟨openWallWindow_subset_closed _ _ _ _
      (openWallWindow_subset_expand r_sm hslab_mono _ _ (hCp_win hwCp)), hlo, by linarith⟩
    rcases hCp_ball8 hwCp with ⟨y, hy8, rfl⟩
    have hyt : y ∈ φ.target := hcbR (Metric.closedBall_subset_closedBall (by linarith) hy8)
    have hy85 : y ∈ Metric.ball (0 : Euc 5) (85 * R / 100) := Metric.closedBall_subset_ball (by linarith) hy8
    exact ⟨⟨hwW, φ.map_target hyt, by change φ (φ.symm y) ∈ Metric.ball (0 : Euc 5) (85 * R / 100); rwa [φ.right_inv hyt]⟩, hwW⟩
  have hXup_morse_col : ∀ w ∈ W₀_up, X_up.toFun w = (X_morse.lieDeriv g w)⁻¹ • X_morse.toFun w := by
    intro w hw
    have hw85 : w ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (85 * R / 100) :=
      ⟨φ w, Metric.ball_subset_closedBall hw.2.2, φ.left_inv hw.2.1⟩
    rw [hXup_col w hw.1]
    have hEq := hXnew_eq_morse w hw85
    have hlie : X_new.lieDeriv g w = X_morse.lieDeriv g w := by
      change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
    rw [hlie, hEq]
  have hflow_up_O3 : ∀ z ∈ C_p, g p + 9 * δ / 16 ≤ g z → g z ≤ g p + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) (b₀ - (g p + 3 * δ / 4) + δ / 16), Φ_up t z ∈ O3 ∧ Φ_up t z ∈ W_up := by
    intro z hzCp hlo hhi t ht
    by_cases ht0 : 0 ≤ t
    · have h1 := wall_window_trapping_normalized_forward hr_int hslab_mono hδ_pos hg hΦup0 hΦup_sm.continuous
        hΦup_deriv hWup_open hXup_g (hXnew_walls_W X_up W_up hXup_col hXup_pos) hKup_Wup (hCp_win hzCp)
        (by linarith) ht0 (by linarith [ht.2, hδ_η]) t ⟨ht0, le_rfl⟩
      exact ⟨h1.1, h1.2.2⟩
    · have h1 := wall_window_trapping_normalized_backward hr_int hslab_mono hδ_pos hg hΦup0 hΦup_add hΦup_sm
        hΦup_deriv hWup_open hXup_g (hXnew_walls_W X_up W_up hXup_col hXup_pos) hKup_Wup (hCp_win hzCp)
        (by linarith) (by linarith : 0 ≤ -t) (by linarith [ht.1]) t ⟨by linarith, by linarith⟩
      exact ⟨h1.1, h1.2.2⟩
  obtain ⟨T_up, ρ_up, ε_up, hTup_cpt, hTup_W, hTup_band, hTup_mem, hρup_sm, hρup_Icc, hρup_van,
      _, hρup_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
    exists_half_tube_from_normalized_vf_local hg hδ_pos' hη_pos hδ_η hδ_b₀ hCp_cpt hρmid_sm hρmid_Icc
      hρmid_van hρmid_inv hWup_open hW₀up_open hK₀up_sub hXup_g hXup_morse_col hΦup0 hΦup_add hΦup_sm hΦup_deriv
      (fun z hz hlo hhi t ht => (hflow_up_O3 z hz hlo hhi t ht).2)
  have hTup_O3 : T_up ⊆ O3 := fun x hx => by
    obtain ⟨z, hzCp, hlo, hhi, t, ht, rfl⟩ := hTup_mem x hx
    exact (hflow_up_O3 z hzCp hlo hhi t ht).1
  have hXnew_up_inv : ∀ w ∈ T_up, g w ∈ Set.Ioo (g p + 3 * δ / 4) b₀ → X_new.lieDeriv ρ_up w = 0 := by
    intro w hw hgw
    have h1 := hρup_inv w hw hgw
    change mfderivReal 5 ρ_up w (X_up.toFun w) = 0 at h1
    rw [hXup_col w (hTup_W hw), map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (hXup_pos w (hTup_W hw)).ne')
  -- Step 5: Lower half-tube `(T_dn, ρ_dn)` via scalar normalization of `X_new` + duality `-g, X_dn.neg`!
  let K_dn : Set (CappedInterior U) := {w | w ∈ B3 ∧ a₀ - η / 2 ≤ g w ∧ g w ≤ g p - δ / 2}
  have hKdn_cpt : IsCompact K_dn := by
    have hEq : K_dn = {w | w ∈ B3 ∧ a₀ - η / 2 ≤ F w.1 ∧ F w.1 ≤ g p - δ / 2} := by
      ext w; simp only [Set.mem_ofPred_eq, K_dn, hFg]
    rw [hEq]
    exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _
      (by linarith) (by linarith)
  have hKdn_pos : ∀ w ∈ K_dn, 0 < X_new.lieDeriv g w := fun w hw =>
    (hXnew_pos w).mpr fun hc => by
      have hwp := honly_crit w hw.1 (by linarith [hw.2.1]) (by linarith [hw.2.2]) hc
      subst hwp; linarith [hw.2.2]
  obtain ⟨X_dn, W_dn, K_supp_dn, hWdn_open, hKdn_Wdn, _, hKsdn_cpt, _, hXdn_van, hXdn_col, hXdn_g, hXdn_pos⟩ :=
    exists_compact_scalar_normalization_vf hg X_new hKdn_cpt isOpen_univ (Set.subset_univ _) hKdn_pos
  obtain ⟨Φ_dn, hΦdn0, hΦdn_add, _, hΦdn_sm, _, hΦdn_deriv⟩ :=
    X_dn.exists_global_smooth_flow_compact_support hKsdn_cpt hXdn_van
  obtain ⟨hΦneg0, hΦneg_add, hΦneg_sm, hΦneg_deriv⟩ :=
    neg_vf_flow_props_5d hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
  let W₀_dn : Set (CappedInterior U) := W_dn ∩ (φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) (85 * R / 100))
  have hW₀dn_open : IsOpen W₀_dn :=
    hWdn_open.inter (φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball)
  have hK₀dn_sub : C_p ∩ {w | (-g p) + δ / 2 ≤ -g w ∧ -g w ≤ (-g p) + δ} ⊆ W₀_dn ∩ W_dn := by
    intro w ⟨hwCp, hlo, hhi⟩
    have hwW : w ∈ W_dn := hKdn_Wdn ⟨openWallWindow_subset_closed _ _ _ _
      (openWallWindow_subset_expand r_sm hslab_mono _ _ (hCp_win hwCp)), by linarith, by linarith⟩
    rcases hCp_ball8 hwCp with ⟨y, hy8, rfl⟩
    have hyt : y ∈ φ.target := hcbR (Metric.closedBall_subset_closedBall (by linarith) hy8)
    exact ⟨⟨hwW, φ.map_target hyt, by change φ (φ.symm y) ∈ Metric.ball (0 : Euc 5) (85 * R / 100); rw [φ.right_inv hyt]; exact Metric.closedBall_subset_ball (by linarith) hy8⟩, hwW⟩
  have hXdn_morse_col : ∀ w ∈ W₀_dn,
      X_dn.neg.toFun w = (X_morse.neg.lieDeriv (fun z => -g z) w)⁻¹ • X_morse.neg.toFun w := by
    intro w hw
    have hw85 : w ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (85 * R / 100) :=
      ⟨φ w, Metric.ball_subset_closedBall hw.2.2, φ.left_inv hw.2.1⟩
    rw [neg_vf_lieDeriv_neg_5d X_morse hg w]
    change (-1 : ℝ) • X_dn.toFun w = (X_morse.lieDeriv g w)⁻¹ • ((-1 : ℝ) • X_morse.toFun w)
    rw [hXdn_col w hw.1]
    have hEq := hXnew_eq_morse w hw85
    have hlie : X_new.lieDeriv g w = X_morse.lieDeriv g w := by
      change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
    rw [hlie, hEq, smul_comm]
  have hflow_dn_O3 : ∀ z ∈ C_p, (-g p) + 9 * δ / 16 ≤ -g z → -g z ≤ (-g p) + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) ((-a₀) - ((-g p) + 3 * δ / 4) + δ / 16), Φ_dn (-t) z ∈ O3 ∧ Φ_dn (-t) z ∈ W_dn := by
    intro z hzCp hlo hhi t ht
    by_cases ht0 : 0 ≤ t
    · have h1 := wall_window_trapping_normalized_backward hr_int hslab_mono hδ_pos hg hΦdn0 hΦdn_add hΦdn_sm
        hΦdn_deriv hWdn_open hXdn_g (hXnew_walls_W X_dn W_dn hXdn_col hXdn_pos) hKdn_Wdn (hCp_win hzCp)
        (by linarith) ht0 (by linarith [ht.2, hδ_η]) (-t) ⟨le_rfl, by linarith⟩
      exact ⟨h1.1, h1.2.2⟩
    · have h1 := wall_window_trapping_normalized_forward hr_int hslab_mono hδ_pos hg hΦdn0 hΦdn_sm.continuous
        hΦdn_deriv hWdn_open hXdn_g (hXnew_walls_W X_dn W_dn hXdn_col hXdn_pos) hKdn_Wdn (hCp_win hzCp)
        (by linarith) (by linarith : 0 ≤ -t) (by linarith [ht.1]) (-t) ⟨by linarith, le_rfl⟩
      exact ⟨h1.1, h1.2.2⟩
  have hUmid_neg_eq : {w : CappedInterior U | |(-g w) - (-g p)| < 2 * δ} = {w | |g w - g p| < 2 * δ} := by
    ext w; simp only [Set.mem_ofPred_eq]; rw [show (-g w) - (-g p) = -(g w - g p) by ring, abs_neg]
  obtain ⟨T_dn, ρ_dn, ε_dn, hTdn_cpt, hTdn_W, hTdn_band, hTdn_mem, hρdn_sm, hρdn_Icc, hρdn_van,
      _, hρdn_inv_neg, hεdn_pos, hεdn_δ8, hseam_dn_neg⟩ :=
    exists_half_tube_from_normalized_vf_local (f := fun w => -g w) hg.neg (p := p) (b₀ := -a₀)
      hδ_pos' hη_pos hδ_η (by linarith) hCp_cpt (by rwa [hUmid_neg_eq]) hρmid_Icc
      (fun w hw => hρmid_van w (by rwa [show (-g w) - (-g p) = -(g w - g p) by ring, abs_neg] at hw))
      (X_morse := X_morse.neg)
      (fun w hw => by
        change mfderivReal 5 ρ_mid w ((-1 : ℝ) • X_morse.toFun w) = 0
        rw [map_smul, smul_eq_mul, hρmid_inv w (by rwa [show (-g w) - (-g p) = -(g w - g p) by ring, abs_neg] at hw), mul_zero])
      (X_up := X_dn.neg) hWdn_open hW₀dn_open hK₀dn_sub
      (fun w hw => by rw [neg_vf_lieDeriv_neg_5d X_dn hg w]; exact hXdn_g w hw)
      hXdn_morse_col hΦneg0 hΦneg_add hΦneg_sm hΦneg_deriv
      (fun z hz hlo hhi t ht => (hflow_dn_O3 z hz hlo hhi t ht).2)
  have hTdn_O3 : T_dn ⊆ O3 := fun x hx => by
    obtain ⟨z, hzCp, hlo, hhi, t, ht, rfl⟩ := hTdn_mem x hx
    exact (hflow_dn_O3 z hzCp hlo hhi t ht).1
  have hXnew_dn_inv : ∀ w ∈ T_dn, g w ∈ Set.Ioo a₀ (g p - 3 * δ / 4) → X_new.lieDeriv ρ_dn w = 0 := by
    intro w hw hgw
    have h1 := hρdn_inv_neg w hw ⟨by linarith [hgw.2], by linarith [hgw.1]⟩
    unfold SmoothVectorField.neg at h1; rw [SmoothVectorField.lieDeriv_smul] at h1
    have h2 : X_dn.lieDeriv ρ_dn w = 0 := by linarith
    change mfderivReal 5 ρ_dn w (X_dn.toFun w) = 0 at h2
    rw [hXdn_col w (hTdn_W hw), map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero (hXdn_pos w (hTdn_W hw)).ne')
  -- Step 6: Glue `(T_dn, C_p, T_up)` into `(T_p, ρ_p)` invariant along `X_new`!
  obtain ⟨ρ_p, hTp_cpt, hTp_band, hp_Tp, hρp_sm, hρp_Icc, hρp_van, hρp_one, hρp_inv⟩ :=
    glue_milnor_tube_and_bump_single_vf hg (X_glob := X_new) hδ_pos' hη_pos hδ_a₀ hδ_b₀
      hCp_cpt hp_Cp (fun w hw => ⟨by linarith [(abs_le.mp (hCp_band w hw)).1], by linarith [(abs_le.mp (hCp_band w hw)).2]⟩)
      hρmid_sm hρmid_Icc hρmid_van hρmid_one
      (fun w hwCp hgw => by rw [hXnew_eq_morse w (hCp_ball85 hwCp)]; exact hρmid_inv w hgw)
      hTup_cpt (fun w hw => ⟨by linarith [(hTup_band hw).1], by linarith [(hTup_band hw).2]⟩)
      hρup_sm hρup_Icc hρup_van hXnew_up_inv hεup_pos hεup_δ8 hseam_up
      hTdn_cpt (fun w hw => ⟨by linarith [(hTdn_band hw).2], by linarith [(hTdn_band hw).1]⟩)
      hρdn_sm hρdn_Icc hρdn_van hXnew_dn_inv hεdn_pos hεdn_δ8
      (fun w hgw => hseam_dn_neg w ⟨by linarith [hgw.2], by linarith [hgw.1]⟩)
  exact ⟨X_new, K_x, T_dn ∪ C_p ∪ T_up, ρ_p,
    hKx_cpt, fun w hw => (hKx_Unw hw).1.1, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
    hTp_cpt, Set.union_subset (Set.union_subset hTdn_O3 (hCp_win.trans (openWallWindow_subset_expand r_sm hslab_mono _ _))) hTup_O3,
    hTp_band, hp_Tp, hρp_sm, hρp_Icc, hρp_van, hρp_one, hρp_inv⟩

end WallTrappedTubes

/-! ## Part 2 — Unconditional Global Wall-Trapped Self-Indexing on `CappedCylinder U` -/

/-! ### Part 2A — Small Wall-Sign-Preserving Collar Twisting in Compact 5-Slab Blocks -/

section SmallWallPreservingCollarTwist

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- 5D-specialized wrapper for `exists_smooth_regular_flowbox_chart` (avoids `4 + 1` vs `5`
`ChartedSpace` synthesis issues on `CappedInterior U`). -/
private lemma exists_smooth_regular_flowbox_chart_5d
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {f : M → ℝ} (hf_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hreg : ¬ IsCriticalPt 5 f p) :
    ∃ ψ : OpenPartialHomeomorph M (Euc 5),
      p ∈ ψ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ ψ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last 4) :=
  @exists_smooth_regular_flowbox_chart 4 M _ ‹ChartedSpace (Euc 5) M›
    ‹IsManifold (𝓘(ℝ, Euc 5)) ∞ M› f hf_sm p hreg

/-- Local linear-height lemma along a normalized flow `Φ` on any `uIcc 0 t` where the trajectory
stays inside `W` (`X.lieDeriv f = 1` on `W`). -/
private lemma flow_height_linear_in_W_5d
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    {X : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ τ x)) (X.lieDeriv g (Φ t x)) t)
    {W : Set M} (hX_f : ∀ x ∈ W, X.lieDeriv f x = 1)
    {x : M} {t : ℝ} (hstay : ∀ τ ∈ Set.uIcc 0 t, Φ τ x ∈ W) :
    f (Φ t x) = f x + t := by
  rcases lt_trichotomy 0 t with hpos | rfl | hneg
  · let h_aux : ℝ → ℝ := fun s => f (Φ s x) - s
    have hh_d : ∀ s ∈ Set.Icc 0 t, HasDerivAt h_aux 0 s := fun s hs => by
      have h1 := (hΦ_deriv f hf s x).sub (hasDerivAt_id s)
      rw [hX_f (Φ s x) (hstay s (Set.uIcc_of_le hpos.le ▸ hs)), sub_self] at h1
      exact h1
    have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 t)
      (fun s hs => (hh_d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hh_d s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hpos s hs)]
        ext; simp)
      ⟨hpos.le, le_rfl⟩ ⟨le_rfl, hpos.le⟩
    dsimp only [h_aux] at hc; rw [hΦ0, sub_zero] at hc; linarith
  · rw [hΦ0, add_zero]
  · let h_aux : ℝ → ℝ := fun s => f (Φ s x) - s
    have hh_d : ∀ s ∈ Set.Icc t 0, HasDerivAt h_aux 0 s := fun s hs => by
      have h1 := (hΦ_deriv f hf s x).sub (hasDerivAt_id s)
      rw [hX_f (Φ s x) (hstay s (Set.uIcc_of_ge hneg.le ▸ hs)), sub_self] at h1
      exact h1
    have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc t 0)
      (fun s hs => (hh_d s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hh_d s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hneg s hs)]
        ext; simp)
      ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩
    dsimp only [h_aux] at hc; rw [hΦ0, sub_zero] at hc; linarith

/-- Local flow agreement across an open height band `Ioo p_lo q_hi` WITHOUT requiring global
compactness or global `{a ≤ f ≤ b} ⊆ W`: requires ONLY `∀ τ ∈ uIcc 0 t, Φ₁ τ x ∈ W`! -/
private lemma flow_eq_of_vf_eq_on_Ioo_local_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    {X₁ X₂ : SmoothVectorField 5 M} {Φ₁ Φ₂ : ℝ → M → M}
    (hΦ₁0 : ∀ x, Φ₁ 0 x = x) (hΦ₂0 : ∀ x, Φ₂ 0 x = x)
    (hΦ₁_cont : Continuous (Function.uncurry Φ₁))
    (hΦ₁_curve : ∀ x, X₁.IsIntegralCurve (fun t => Φ₁ t x) Set.univ)
    (hΦ₂_curve : ∀ x, X₂.IsIntegralCurve (fun t => Φ₂ t x) Set.univ)
    (hΦ₁_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ₁ τ x)) (X₁.lieDeriv g (Φ₁ t x)) t)
    {W : Set M} (hW_open : IsOpen W)
    (hX₁_f : ∀ x ∈ W, X₁.lieDeriv f x = 1)
    {p_lo q_hi : ℝ}
    (hXeq : ∀ x ∈ W, f x ∈ Set.Ioo p_lo q_hi → X₂.toFun x = X₁.toFun x)
    {x : M} (hfx : f x ∈ Set.Ioo p_lo q_hi) {t : ℝ} (ht : f x + t ∈ Set.Ioo p_lo q_hi)
    (hstay : ∀ τ ∈ Set.uIcc 0 t, Φ₁ τ x ∈ W) :
    Φ₂ t x = Φ₁ t x := by
  have hflow_cont : Continuous (fun τ : ℝ => Φ₁ τ x) :=
    hΦ₁_cont.comp (continuous_id.prodMk continuous_const)
  have hpre_open : IsOpen ((fun τ => Φ₁ τ x) ⁻¹' W) := hW_open.preimage hflow_cont
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ :=
    isCompact_uIcc.exists_thickening_subset_open hpre_open hstay
  let s_lo : ℝ := min 0 t - min (ε₁ / 2) ((min (f x) (f x + t) - p_lo) / 2)
  let s_hi : ℝ := max 0 t + min (ε₁ / 2) ((q_hi - max (f x) (f x + t)) / 2)
  have hgap_lo : 0 < min (ε₁ / 2) ((min (f x) (f x + t) - p_lo) / 2) :=
    lt_min (half_pos hε₁_pos) (by have : p_lo < min (f x) (f x + t) := lt_min hfx.1 ht.1; linarith)
  have hgap_hi : 0 < min (ε₁ / 2) ((q_hi - max (f x) (f x + t)) / 2) :=
    lt_min (half_pos hε₁_pos) (by have : max (f x) (f x + t) < q_hi := max_lt hfx.2 ht.2; linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo s_lo s_hi :=
    ⟨by dsimp [s_lo]; linarith [min_le_left (0 : ℝ) t], by dsimp [s_hi]; linarith [le_max_left (0 : ℝ) t]⟩
  have ht_mem : t ∈ Set.Ioo s_lo s_hi :=
    ⟨by dsimp [s_lo]; linarith [min_le_right (0 : ℝ) t], by dsimp [s_hi]; linarith [le_max_right (0 : ℝ) t]⟩
  have hIoo_W : ∀ τ ∈ Set.Ioo s_lo s_hi, Φ₁ τ x ∈ W := by
    intro τ hτ
    refine hε₁_sub ?_
    rw [Metric.mem_thickening_iff]
    by_cases h1 : τ < min 0 t
    · refine ⟨min 0 t, ⟨le_rfl, min_le_max⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (ε₁ / 2) ((min (f x) (f x + t) - p_lo) / 2) ≤ ε₁ / 2 := min_le_left _ _
      dsimp [s_lo] at hτ; linarith [hτ.1, hε₁_pos]
    · by_cases h2 : max 0 t < τ
      · refine ⟨max 0 t, ⟨min_le_max, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : min (ε₁ / 2) ((q_hi - max (f x) (f x + t)) / 2) ≤ ε₁ / 2 := min_le_left _ _
        dsimp [s_hi] at hτ; linarith [hτ.2, hε₁_pos]
      · refine ⟨τ, ⟨not_lt.mp h1, not_lt.mp h2⟩, by simp [hε₁_pos]⟩
  have h1_curve_X₂ : X₂.IsIntegralCurve (fun τ => Φ₁ τ x) (Set.Ioo s_lo s_hi) := by
    refine ⟨(hΦ₁_curve x).1.mono (Set.subset_univ _), fun τ hτ e' he' hmem => ?_⟩
    have hτW : Φ₁ τ x ∈ W := hIoo_W τ hτ
    have hfτ : f (Φ₁ τ x) = f x + τ := flow_height_linear_in_W_5d hf hΦ₁0 hΦ₁_deriv hX₁_f
      (fun u hu => hIoo_W u (ordConnected_Ioo.uIcc_subset h0_mem hτ hu))
    have hfτ_Ioo : f (Φ₁ τ x) ∈ Set.Ioo p_lo q_hi := by
      rw [hfτ]
      have hl : min (ε₁ / 2) ((min (f x) (f x + t) - p_lo) / 2) ≤ (min (f x) (f x + t) - p_lo) / 2 :=
        min_le_right _ _
      have hr : min (ε₁ / 2) ((q_hi - max (f x) (f x + t)) / 2) ≤ (q_hi - max (f x) (f x + t)) / 2 :=
        min_le_right _ _
      have hmin_le : min (f x) (f x + t) = f x + min 0 t := by
        rcases le_total 0 t with h0t | ht0
        · rw [min_eq_left h0t, min_eq_left (by linarith), add_zero]
        · rw [min_eq_right ht0, min_eq_right (by linarith)]
      have hmax_le : max (f x) (f x + t) = f x + max 0 t := by
        rcases le_total 0 t with h0t | ht0
        · rw [max_eq_right h0t, max_eq_right (by linarith)]
        · rw [max_eq_left ht0, max_eq_left (by linarith), add_zero]
      dsimp [s_lo, s_hi] at hτ
      exact ⟨by linarith [hτ.1, hfx.1, ht.1], by linarith [hτ.2, hfx.2, ht.2]⟩
    have hd := (hΦ₁_curve x).2 τ (Set.mem_univ τ) e' he' hmem
    have hcv : chartVec e' X₂.toFun (e' (Φ₁ τ x)) = chartVec e' X₁.toFun (e' (Φ₁ τ x)) := by
      unfold chartVec; rw [e'.left_inv hmem, hXeq _ hτW hfτ_Ioo]
    rwa [hcv]
  have h2_curve_X₂ : X₂.IsIntegralCurve (fun τ => Φ₂ τ x) (Set.Ioo s_lo s_hi) :=
    ⟨(hΦ₂_curve x).1.mono (Set.subset_univ _), fun τ _ => (hΦ₂_curve x).2 τ (Set.mem_univ τ)⟩
  exact X₂.integralCurve_unique_of_Ioo h0_mem h2_curve_X₂ h1_curve_X₂
    (by rw [hΦ₂0, hΦ₁0]) t ht_mem

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Combined forward+backward finite-time wall-window trapping for normalized flows. -/
private lemma wall_window_trapping_normalized_uIcc
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_add : ∀ s t x, Φ_norm s (Φ_norm t x) = Φ_norm (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {s : Bool}
    (hXn_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w
        else X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w))
    {lo : Option ℕ} {hi : ℕ} {a_lo b_hi : ℝ}
    (hK_W : {w : CappedInterior U | w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      a_lo ≤ g w ∧ g w ≤ b_hi} ⊆ W)
    {z : CappedInterior U} (hz_win : z ∈ openWallWindow r_sm slabCut lo hi)
    (hgz_Icc : a_lo ≤ g z ∧ g z ≤ b_hi)
    {t : ℝ} (hgt_Icc : a_lo ≤ g z + t ∧ g z + t ≤ b_hi) :
    ∀ τ ∈ Set.uIcc 0 t,
      Φ_norm τ z ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W := by
  intro τ hτ
  by_cases ht0 : 0 ≤ t
  · rw [Set.uIcc_of_le ht0] at hτ
    exact wall_window_trapping_normalized_forward hr_int hslab_mono hδ_pos hg hΦ0 hΦ_sm.continuous
      hΦ_deriv hW_open hXn_g hXn_walls hK_W hz_win hgz_Icc.1 ht0 hgt_Icc.2 τ hτ
  · push Not at ht0
    rw [Set.uIcc_of_ge ht0.le] at hτ
    exact wall_window_trapping_normalized_backward hr_int hslab_mono hδ_pos hg hΦ0 hΦ_add hΦ_sm
      hΦ_deriv hW_open hXn_g hXn_walls hK_W hz_win hgz_Icc.2 (by linarith : 0 ≤ -t)
      (by linarith [hgt_Icc.1]) τ ⟨by linarith [hτ.1], hτ.2⟩

set_option maxHeartbeats 800000 in
/-- **Local Small-Norm Collar Twisting with `v`-Independent Control-Derivative Bound (`C_pert`)**:
Strengthens `MilnorCollarTwist5D.exists_collar_twist_normalized_vf` in THREE essential ways:
1. Requires NO global `{a ≤ f ≤ b} ⊆ W` (only local `hflow_box` on `closedBall u₀ (2 * ρ) × [-2*r_ht, 2*r_ht]`!),
2. Guarantees `K_supp_box ⊆ O_supp` (so the perturbation stays inside any prescribed open wall window `O5`!),
3. Produces a **`v`-independent constant `C_pert > 0`** such that for EVERY `v : Euc 4`,
   `∀ x, |Y_twist.lieDeriv r_ctrl x| ≤ C_pert * ‖v‖`! -/
private theorem exists_small_collar_twist_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {f r_ctrl : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    (hr_ctrl : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ r_ctrl)
    {X_base : SmoothVectorField 5 M} {K_base : Set M}
    (hKbase_cpt : IsCompact K_base)
    (hXbase_van : ∀ x ∉ K_base, X_base.toFun x = 0)
    {Φ_base : ℝ → M → M}
    (hΦb0 : ∀ x, Φ_base 0 x = x)
    (hΦb_add : ∀ s t x, Φ_base s (Φ_base t x) = Φ_base (s + t) x)
    (hΦb_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_base))
    (hΦb_curve : ∀ x, X_base.IsIntegralCurve (fun t => Φ_base t x) Set.univ)
    (hΦb_deriv : ∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g →
      ∀ t x, HasDerivAt (fun τ => g (Φ_base τ x)) (X_base.lieDeriv g (Φ_base t x)) t)
    {c r_ht : ℝ} (hr_pos : 0 < r_ht)
    {W O_supp : Set M} (hW_open : IsOpen W) (hOsupp_open : IsOpen O_supp)
    (hXb_f : ∀ x ∈ W, X_base.lieDeriv f x = 1)
    {ψ : OpenPartialHomeomorph M (Euc 5)}
    (hψ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ ψ.source)
    (hψs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ.symm ψ.target)
    (hψ_f : ∀ y ∈ ψ.target, f (ψ.symm y) = y (Fin.last 4))
    (u₀ : Euc 4) {ρ : ℝ} (hρ : 0 < ρ)
    (hu_tgt : ∀ u ∈ Metric.closedBall u₀ (2 * ρ), joinLastEuc 4 (u, c) ∈ ψ.target)
    (hflow_box : ∀ u ∈ Metric.closedBall u₀ (2 * ρ), ∀ s ∈ Set.Icc (-2 * r_ht) (2 * r_ht),
      Φ_base s (ψ.symm (joinLastEuc 4 (u, c))) ∈ W ∧
      Φ_base s (ψ.symm (joinLastEuc 4 (u, c))) ∈ O_supp) :
    ∃ (C_pert : ℝ) (K_supp_box : Set M),
      0 < C_pert ∧ IsCompact K_supp_box ∧ K_supp_box ⊆ O_supp ∧
      (∀ x ∈ K_supp_box, f x ∈ Set.Ioo (c - 3 * r_ht / 2) (c + 3 * r_ht / 2)) ∧
      ∀ v : Euc 4,
        ∃ (Y_twist : SmoothVectorField 5 M) (Φ_new : ℝ → M → M) (W_sp : SmoothCompactVF 4),
          (∀ x ∉ K_supp_box, Y_twist.toFun x = 0) ∧
          (∀ x : M, f x ∉ Set.Ioo (c - r_ht / 2) (c + r_ht / 2) → Y_twist.toFun x = 0) ∧
          (∀ x : M, Y_twist.lieDeriv f x = 0) ∧
          (∀ x : M, |Y_twist.lieDeriv r_ctrl x| ≤ C_pert * ‖v‖) ∧
          (∀ x, Φ_new 0 x = x) ∧
          (∀ s t x, Φ_new s (Φ_new t x) = Φ_new (s + t) x) ∧
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_new) ∧
          (∀ x, (X_base.add Y_twist).IsIntegralCurve (fun t => Φ_new t x) Set.univ) ∧
          (∀ (g : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g →
            ∀ t x, HasDerivAt (fun τ => g (Φ_new τ x)) ((X_base.add Y_twist).lieDeriv g (Φ_new t x)) t) ∧
          (∀ s u, ‖W_sp.flow s u - u‖ ≤ |s| * ‖v‖) ∧
          (∀ s, ∀ u ∉ Metric.closedBall u₀ (3 * ρ / 2), W_sp.flow s u = u) ∧
          (‖v‖ < ρ / 2 → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.closedBall u₀ (ρ / 2),
            W_sp.flow s u = u + s • v) ∧
          (∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
            Φ_new (2 * r_ht) (Φ_base (-r_ht) (ψ.symm (joinLastEuc 4 (u, c)))) =
              Φ_base r_ht (ψ.symm (joinLastEuc 4 (W_sp.flow 1 u, c)))) ∧
          (∀ z : M, f z = c - r_ht →
            (∀ τ ∈ Set.Ioo (-(r_ht / 2)) (2 * r_ht + r_ht / 2), Φ_base τ z ∈ W) →
            (∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
              z ≠ Φ_base (-r_ht) (ψ.symm (joinLastEuc 4 (u, c)))) →
            Φ_new (2 * r_ht) z = Φ_base (2 * r_ht) z) := by
  classical
  -- Step 1: Local flow-aligned product chart `e_box` via open `O_inv` (NO global `hslab_W`!)
  let projC : M → M := fun x => Φ_base (c - f x) x
  have hprojC_sm : ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ projC :=
    hΦb_sm.comp ((contMDiff_const.sub hf).prodMk contMDiff_id)
  let I_open : Set ℝ := Set.Ioo (c - 2 * r_ht) (c + 2 * r_ht)
  let O_inv : Set M := {x : M | f x ∈ I_open ∧ ∀ τ ∈ Set.uIcc 0 (c - f x), Φ_base τ x ∈ W}
  have hOinv_open : IsOpen O_inv := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hpre_open : IsOpen ((Function.uncurry Φ_base) ⁻¹' W) := hW_open.preimage hΦb_sm.continuous
    have hprod_pre : Set.uIcc 0 (c - f x) ×ˢ ({x} : Set M) ⊆ (Function.uncurry Φ_base) ⁻¹' W := by
      rintro ⟨τ, z⟩ ⟨hτ, hz⟩
      rw [Set.mem_singleton_iff] at hz; subst hz; exact hx.2 τ hτ
    obtain ⟨U_τ, U_x, hUτ_open, hUx_open, hI_Uτ, hx_Ux, hprod_sub⟩ :=
      generalized_tube_lemma isCompact_uIcc isCompact_singleton hpre_open hprod_pre
    obtain ⟨ε, hε_pos, hε_sub⟩ := isCompact_uIcc.exists_thickening_subset_open hUτ_open hI_Uτ
    let V : Set M := U_x ∩ {z | f z ∈ I_open} ∩ {z | |f z - f x| < ε}
    have hV_open : IsOpen V :=
      (hUx_open.inter (isOpen_Ioo.preimage hf.continuous)).inter
        (isOpen_lt (continuous_abs.comp (hf.continuous.sub continuous_const)) continuous_const)
    have hxV : x ∈ V := ⟨⟨hx_Ux rfl, hx.1⟩, by change |f x - f x| < ε; simp [hε_pos]⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hxV) fun z hz => ⟨hz.1.2, fun τ hτ => ?_⟩
    have hτ_thick : τ ∈ Metric.thickening ε (Set.uIcc 0 (c - f x)) := by
      rw [Metric.mem_thickening_iff]
      have habs : |f z - f x| < ε := hz.2
      by_cases h1 : τ < min 0 (c - f x)
      · refine ⟨min 0 (c - f x), ⟨le_rfl, min_le_max⟩, ?_⟩
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have hlo : min 0 (c - f z) ≤ τ := hτ.1
        have h2 : (c - f x) - ε < c - f z := by linarith [(abs_lt.mp habs).2]
        rcases le_total 0 (c - f z) with h0z | hz0
        · rw [min_eq_left h0z] at hlo; linarith [min_le_left (0 : ℝ) (c - f x)]
        · rw [min_eq_right hz0] at hlo; linarith [min_le_right (0 : ℝ) (c - f x)]
      · by_cases h2 : max 0 (c - f x) < τ
        · refine ⟨max 0 (c - f x), ⟨min_le_max, le_rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have hhi : τ ≤ max 0 (c - f z) := hτ.2
          have h3 : c - f z < (c - f x) + ε := by linarith [(abs_lt.mp habs).1]
          rcases le_total 0 (c - f z) with h0z | hz0
          · rw [max_eq_right h0z] at hhi; linarith [le_max_right (0 : ℝ) (c - f x)]
          · rw [max_eq_left hz0] at hhi; linarith [le_max_left (0 : ℝ) (c - f x)]
        · exact ⟨τ, ⟨not_lt.mp h1, not_lt.mp h2⟩, by simp [hε_pos]⟩
    exact hprod_sub (show (τ, z) ∈ U_τ ×ˢ U_x from ⟨hε_sub hτ_thick, hz.1.1⟩)
  let tgt : Set (Euc 5) := splitLastEuc 4 ⁻¹' (Metric.ball u₀ (2 * ρ) ×ˢ I_open)
  have htgt_open : IsOpen tgt := (Metric.isOpen_ball.prod isOpen_Ioo).preimage (splitLastEuc 4).continuous
  let src : Set M :=
    O_inv ∩ (projC ⁻¹' (ψ.source ∩ ψ ⁻¹' (splitLastEuc 4 ⁻¹' (Metric.ball u₀ (2 * ρ) ×ˢ Set.univ))))
  have hsrc_open : IsOpen src :=
    hOinv_open.inter
      ((ψ.continuousOn.isOpen_inter_preimage ψ.open_source
        ((Metric.isOpen_ball.prod isOpen_univ).preimage (splitLastEuc 4).continuous)).preimage
          hprojC_sm.continuous)
  let toF : M → Euc 5 := fun x => joinLastEuc 4 ((splitLastEuc 4 (ψ (projC x))).1, f x)
  let invF : Euc 5 → M := fun y =>
    Φ_base ((splitLastEuc 4 y).2 - c) (ψ.symm (joinLastEuc 4 ((splitLastEuc 4 y).1, c)))
  have hmap_src : Set.MapsTo toF src tgt := by
    intro x hx
    change splitLastEuc 4 (joinLastEuc 4 ((splitLastEuc 4 (ψ (projC x))).1, f x)) ∈
      Metric.ball u₀ (2 * ρ) ×ˢ I_open
    rw [splitLastEuc_joinLastEuc]; exact ⟨hx.2.2.1, hx.1.1⟩
  have hinv_props : ∀ y ∈ tgt,
      f (invF y) = (splitLastEuc 4 y).2 ∧
      invF y ∈ O_inv ∧
      projC (invF y) = ψ.symm (joinLastEuc 4 ((splitLastEuc 4 y).1, c)) := by
    intro y hy
    have hu : (splitLastEuc 4 y).1 ∈ Metric.closedBall u₀ (2 * ρ) := Metric.ball_subset_closedBall hy.1
    have ht : (splitLastEuc 4 y).2 ∈ I_open := hy.2
    let z₀ : M := ψ.symm (joinLastEuc 4 ((splitLastEuc 4 y).1, c))
    have hfz₀ : f z₀ = c := by rw [hψ_f _ (hu_tgt _ hu), joinLastEuc_last]
    have hs₀_Icc : (splitLastEuc 4 y).2 - c ∈ Set.Icc (-2 * r_ht) (2 * r_ht) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hstay₀ : ∀ τ ∈ Set.uIcc 0 ((splitLastEuc 4 y).2 - c), Φ_base τ z₀ ∈ W := fun τ hτ =>
      (hflow_box _ hu τ (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hs₀_Icc hτ)).1
    have hfx : f (invF y) = (splitLastEuc 4 y).2 := by
      have h1 := flow_height_linear_in_W_5d hf hΦb0 hΦb_deriv hXb_f hstay₀
      rw [hfz₀] at h1; linarith
    have hinv_Oinv : invF y ∈ O_inv := by
      refine ⟨by rw [hfx]; exact ht, fun τ hτ => ?_⟩
      change Φ_base τ (Φ_base ((splitLastEuc 4 y).2 - c) z₀) ∈ W
      rw [hΦb_add]
      have hτ_sum : τ + ((splitLastEuc 4 y).2 - c) ∈ Set.Icc (-2 * r_ht) (2 * r_ht) := by
        rw [hfx] at hτ
        have hsub : τ ∈ Set.uIcc 0 (c - (splitLastEuc 4 y).2) := hτ
        rcases le_total 0 (c - (splitLastEuc 4 y).2) with h0 | h0
        · rw [Set.uIcc_of_le h0] at hsub; exact ⟨by linarith [hsub.1, ht.1], by linarith [hsub.2]⟩
        · rw [Set.uIcc_of_ge h0] at hsub; exact ⟨by linarith [hsub.1], by linarith [hsub.2, ht.2]⟩
      exact (hflow_box _ hu _ hτ_sum).1
    have hproj_eq : projC (invF y) = z₀ := by
      change Φ_base (c - f (invF y)) (Φ_base ((splitLastEuc 4 y).2 - c) z₀) = z₀
      rw [hfx, hΦb_add, show (c - (splitLastEuc 4 y).2) + ((splitLastEuc 4 y).2 - c) = 0 by ring, hΦb0]
    exact ⟨hfx, hinv_Oinv, hproj_eq⟩
  have hmap_tgt : Set.MapsTo invF tgt src := by
    intro y hy
    obtain ⟨_, hO, hproj⟩ := hinv_props y hy
    have hjoin_tgt := hu_tgt _ (Metric.ball_subset_closedBall hy.1)
    refine ⟨hO, ?_, ?_⟩
    · rw [hproj]; exact ψ.map_target hjoin_tgt
    · change splitLastEuc 4 (ψ (projC (invF y))) ∈ Metric.ball u₀ (2 * ρ) ×ˢ Set.univ
      rw [hproj, ψ.right_inv hjoin_tgt, splitLastEuc_joinLastEuc]; exact ⟨hy.1, trivial⟩
  have hleft : Set.LeftInvOn invF toF src := by
    intro x hx
    have hfproj : f (projC x) = c := by
      have h1 := flow_height_linear_in_W_5d hf hΦb0 hΦb_deriv hXb_f hx.1.2
      linarith
    have hsnd_c : (splitLastEuc 4 (ψ (projC x))).2 = c := by
      rw [splitLastEuc_snd]
      have h1 := hψ_f (ψ (projC x)) (ψ.map_source hx.2.1)
      rw [ψ.left_inv hx.2.1, hfproj] at h1; exact h1.symm
    have hjoin_eq : joinLastEuc 4 ((splitLastEuc 4 (ψ (projC x))).1, c) = ψ (projC x) := by
      rw [← hsnd_c, Prod.mk.eta, joinLastEuc_splitLastEuc]
    dsimp only [invF, toF]; rw [splitLastEuc_joinLastEuc]; dsimp only
    rw [hjoin_eq, ψ.left_inv hx.2.1]
    change Φ_base (f x - c) (Φ_base (c - f x) x) = x
    rw [hΦb_add, show (f x - c) + (c - f x) = 0 by ring, hΦb0]
  have hright : Set.RightInvOn invF toF tgt := by
    intro y hy
    obtain ⟨hfx, _, hproj⟩ := hinv_props y hy
    have hjoin_tgt := hu_tgt _ (Metric.ball_subset_closedBall hy.1)
    dsimp only [toF]; rw [hproj, hfx, ψ.right_inv hjoin_tgt, splitLastEuc_joinLastEuc]
    exact joinLastEuc_splitLastEuc 4 y
  have htoF_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ toF src := by
    intro x hx
    have h1 : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (ψ ∘ projC) x :=
      (hψ_sm.contMDiffAt (ψ.open_source.mem_nhds hx.2.1)).comp x (hprojC_sm x)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞
        (fun z => joinLastEuc 4 ((splitLastEuc 4 (ψ (projC z))).1, 0)) x :=
      (((joinLastEuc 4).contDiff.comp
        ((contDiff_fst.comp (splitLastEuc 4).contDiff).prodMk contDiff_const)).contMDiff.contMDiffAt).comp x h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞
        (fun z => f z • joinLastEuc 4 (0, 1)) x := (hf x).smul contMDiffAt_const
    have htoF_eq : toF = fun z =>
        joinLastEuc 4 ((splitLastEuc 4 (ψ (projC z))).1, 0) + f z • joinLastEuc 4 (0, 1) := by
      funext z; dsimp only [toF]; rw [← map_smul, ← map_add]; congr 1; ext <;> simp
    rw [htoF_eq]; exact (h2.add h3).contMDiffWithinAt
  have hinvF_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ invF tgt := by
    intro y hy
    have hjoin_tgt := hu_tgt _ (Metric.ball_subset_closedBall hy.1)
    have h1 : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞
        (fun w : Euc 5 => joinLastEuc 4 ((splitLastEuc 4 w).1, c)) y :=
      ((joinLastEuc 4).contDiff.comp
        ((contDiff_fst.comp (splitLastEuc 4).contDiff).prodMk contDiff_const)).contMDiff.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞
        (fun w : Euc 5 => ψ.symm (joinLastEuc 4 ((splitLastEuc 4 w).1, c))) y :=
      (hψs_sm.contMDiffAt (ψ.open_target.mem_nhds hjoin_tgt)).comp y h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
        (fun w : Euc 5 => (splitLastEuc 4 w).2 - c) y :=
      ((contDiff_snd.comp (splitLastEuc 4).contDiff).sub contDiff_const).contMDiff.contMDiffAt
    exact (hΦb_sm.contMDiffAt.comp y (h3.prodMk h2)).contMDiffWithinAt
  let e_box : OpenPartialHomeomorph M (Euc 5) :=
    { toFun := toF, invFun := invF, source := src, target := tgt
      map_source' := hmap_src, map_target' := hmap_tgt, left_inv' := hleft, right_inv' := hright
      open_source := hsrc_open, open_target := htgt_open
      continuousOn_toFun := htoF_sm.continuousOn, continuousOn_invFun := hinvF_sm.continuousOn }
  have hebox_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ e_box e_box.source := htoF_sm
  have heboxs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ e_box.symm e_box.target := hinvF_sm
  have hebox_f : ∀ y ∈ e_box.target, f (e_box.symm y) = (splitLastEuc 4 y).2 :=
    fun y hy => (hinv_props y hy).1
  have hebox_atlas : e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn e_box hebox_sm heboxs_sm
  -- Step 2: Unit-integral height bump `φ, A`, box cutoff `χ_box` inside `O_supp`, and `v`-independent `C_pert`!
  obtain ⟨φ, A, hφ_cd, hφ_nn, hφ_van, hA_deriv, hA_le, hA_ge, hA_Icc⟩ :=
    exists_unit_integral_bump c (half_pos hr_pos)
  let K_box_euc : Set (Euc 5) :=
    splitLastEuc 4 ⁻¹' (Metric.closedBall u₀ (3 * ρ / 2) ×ˢ Set.Icc (c - r_ht) (c + r_ht))
  have hKbox_euc_cpt : IsCompact K_box_euc := by
    have heq : K_box_euc = joinLastEuc 4 '' (Metric.closedBall u₀ (3 * ρ / 2) ×ˢ Set.Icc (c - r_ht) (c + r_ht)) := by
      ext y; constructor
      · intro hy; exact ⟨splitLastEuc 4 y, hy, joinLastEuc_splitLastEuc 4 y⟩
      · rintro ⟨p, hp, rfl⟩; unfold K_box_euc; rw [Set.mem_preimage, splitLastEuc_joinLastEuc]; exact hp
    rw [heq]; exact ((isCompact_closedBall _ _).prod isCompact_Icc).image (joinLastEuc 4).continuous
  have hKbox_sub_tgt : K_box_euc ⊆ e_box.target := fun y hy =>
    ⟨Metric.closedBall_subset_ball (by linarith) hy.1, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  let K_box : Set M := e_box.symm '' K_box_euc
  have hKbox_cpt : IsCompact K_box :=
    hKbox_euc_cpt.image_of_continuousOn (e_box.continuousOn_symm.mono hKbox_sub_tgt)
  let O_box : Set M := e_box.source ∩ {x : M | f x ∈ Set.Ioo (c - 3 * r_ht / 2) (c + 3 * r_ht / 2)} ∩ O_supp
  have hObox_open : IsOpen O_box :=
    (e_box.open_source.inter (isOpen_Ioo.preimage hf.continuous)).inter hOsupp_open
  have hKbox_sub_Obox : K_box ⊆ O_box := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨e_box.map_target (hKbox_sub_tgt hy), ?_⟩, ?_⟩
    · change f (e_box.symm y) ∈ Set.Ioo (c - 3 * r_ht / 2) (c + 3 * r_ht / 2)
      rw [hebox_f y (hKbox_sub_tgt hy)]; exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    · exact (hflow_box _ (Metric.closedBall_subset_closedBall (by linarith) hy.1)
        ((splitLastEuc 4 y).2 - c) ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩).2
  obtain ⟨χ_box, W_box, K_supp_box, _, hKbox_Wbox, _, hKsupp_cpt, hKsupp_sub,
      hχ_sm, hχ_Icc, hχ_one, hχ_van⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hKbox_cpt hObox_open hKbox_sub_Obox
  -- Compute `v`-independent bound `C_pert > 0` for `|Y_twist.lieDeriv r_ctrl x|` on `K_supp_box`!
  let K_euc_supp : Set (Euc 5) := e_box '' K_supp_box
  have hKeuc_cpt : IsCompact K_euc_supp :=
    hKsupp_cpt.image_of_continuousOn (e_box.continuousOn.mono fun x hx => (hKsupp_sub hx).1.1)
  have hKeuc_sub_tgt : K_euc_supp ⊆ e_box.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e_box.map_source (hKsupp_sub hx).1.1
  have hr_ebox_cd : ContDiffOn ℝ ∞ (r_ctrl ∘ e_box.symm) e_box.target :=
    (hr_ctrl.comp_contMDiffOn hinvF_sm).contDiffOn
  have hr_fderiv_cont : ContinuousOn (fun y => ‖fderiv ℝ (r_ctrl ∘ e_box.symm) y‖) K_euc_supp :=
    continuous_norm.comp_continuousOn
      ((hr_ebox_cd.continuousOn_fderiv_of_isOpen e_box.open_target (by simp)).mono hKeuc_sub_tgt)
  have hM_r_ex : ∃ M_r : ℝ, 0 ≤ M_r ∧ ∀ y ∈ K_euc_supp, ‖fderiv ℝ (r_ctrl ∘ e_box.symm) y‖ ≤ M_r := by
    rcases K_euc_supp.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, le_rfl, fun _ hy => by rw [hKe] at hy; exact hy.elim⟩
    · obtain ⟨y₀, _, hy₀_max⟩ := hKeuc_cpt.exists_isMaxOn hKne hr_fderiv_cont
      exact ⟨‖fderiv ℝ (r_ctrl ∘ e_box.symm) y₀‖, norm_nonneg _, fun y hy => hy₀_max hy⟩
  have hM_φ_ex : ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ y ∈ K_euc_supp, |φ (splitLastEuc 4 y).2| ≤ M_φ := by
    rcases K_euc_supp.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, le_rfl, fun _ hy => by rw [hKe] at hy; exact hy.elim⟩
    · have hcont : Continuous (fun y : Euc 5 => |φ (splitLastEuc 4 y).2|) :=
        continuous_abs.comp (hφ_cd.continuous.comp (continuous_snd.comp (splitLastEuc 4).continuous))
      obtain ⟨y₀, _, hy₀_max⟩ := hKeuc_cpt.exists_isMaxOn hKne hcont.continuousOn
      exact ⟨|φ (splitLastEuc 4 y₀).2|, abs_nonneg _, fun y hy => hy₀_max hy⟩
  obtain ⟨M_r, hMr_nn, hMr_le⟩ := hM_r_ex
  obtain ⟨M_φ, hMφ_nn, hMφ_le⟩ := hM_φ_ex
  let C_pert : ℝ := M_r * ‖(joinLastEuc 4).toContinuousLinearMap‖ * M_φ + 1
  have hCpert_pos : 0 < C_pert := by
    dsimp [C_pert]
    have h1 : 0 ≤ M_r * ‖(joinLastEuc 4).toContinuousLinearMap‖ * M_φ :=
      mul_nonneg (mul_nonneg hMr_nn (norm_nonneg _)) hMφ_nn
    linarith
  -- Helper: `chartVec e_box X_base.toFun y = joinLastEuc 4 (0, 1)` on `e_box.target`!
  have hXb_chartVec : ∀ y ∈ e_box.target,
      chartVec e_box X_base.toFun y = joinLastEuc 4 (0, 1) := by
    intro y hy
    have hmem : e_box.symm y ∈ e_box.source := e_box.map_target hy
    have hhd := (hΦb_curve (e_box.symm y)).2 0 (Set.mem_univ 0) e_box hebox_atlas
      (by simpa [hΦb0] using hmem)
    dsimp only at hhd; rw [hΦb0, e_box.right_inv hy] at hhd
    have hev : (fun τ => e_box (Φ_base τ (e_box.symm y))) =ᶠ[𝓝 (0 : ℝ)]
        fun τ => joinLastEuc 4 ((splitLastEuc 4 y).1, (splitLastEuc 4 y).2 + τ) := by
      have hopen : IsOpen {τ : ℝ | (splitLastEuc 4 y).2 + τ ∈ I_open} :=
        isOpen_Ioo.preimage (continuous_const.add continuous_id)
      filter_upwards [hopen.mem_nhds (by simpa using hy.2)] with τ hτ
      have hyt_mem : joinLastEuc 4 ((splitLastEuc 4 y).1, (splitLastEuc 4 y).2 + τ) ∈ e_box.target := by
        change splitLastEuc 4 (joinLastEuc 4 _) ∈ Metric.ball u₀ (2 * ρ) ×ˢ I_open
        rw [splitLastEuc_joinLastEuc]; exact ⟨hy.1, hτ⟩
      have hflow_eq : Φ_base τ (e_box.symm y) =
          e_box.symm (joinLastEuc 4 ((splitLastEuc 4 y).1, (splitLastEuc 4 y).2 + τ)) := by
        change Φ_base τ (Φ_base ((splitLastEuc 4 y).2 - c) (ψ.symm (joinLastEuc 4 ((splitLastEuc 4 y).1, c)))) =
          Φ_base ((splitLastEuc 4 (joinLastEuc 4 ((splitLastEuc 4 y).1, (splitLastEuc 4 y).2 + τ))).2 - c)
            (ψ.symm (joinLastEuc 4 ((splitLastEuc 4 (joinLastEuc 4 ((splitLastEuc 4 y).1, (splitLastEuc 4 y).2 + τ))).1, c)))
        rw [splitLastEuc_joinLastEuc, hΦb_add]; congr 1; ring
      rw [hflow_eq, e_box.right_inv hyt_mem]
    have hderiv_lin : HasDerivAt
        (fun τ : ℝ => joinLastEuc 4 ((splitLastEuc 4 y).1, (splitLastEuc 4 y).2 + τ))
        (joinLastEuc 4 (0, 1)) 0 :=
      (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (splitLastEuc 4 y).1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add _))
    exact hhd.unique (hderiv_lin.congr_of_eventuallyEq hev)
  refine ⟨C_pert, K_supp_box, hCpert_pos, hKsupp_cpt, fun x hx => (hKsupp_sub hx).2,
    fun x hx => (hKsupp_sub hx).1.2, fun v => ?_⟩
  -- Step 3: For arbitrary `v : Euc 4`, build `W_sp`, `Y_twist`, and global flow `Φ_new`!
  obtain ⟨W_sp, hWsp_V, hWsp_supp, hWsp_out, hWsp_in, hWsp_disp, hWsp_trans⟩ :=
    exists_bump_translation_flow_euc u₀ hρ v
  let V_twist : Euc 5 → Euc 5 := fun y =>
    joinLastEuc 4 (φ (splitLastEuc 4 y).2 • W_sp.V (splitLastEuc 4 y).1, 0)
  have hVtwist_cd : ContDiff ℝ ∞ V_twist :=
    (joinLastEuc 4).contDiff.comp
      (((hφ_cd.comp (contDiff_snd.comp (splitLastEuc 4).contDiff)).smul
        (W_sp.contDiff_V.comp (contDiff_fst.comp (splitLastEuc 4).contDiff))).prodMk contDiff_const)
  have hKsupp_ebox : K_supp_box ⊆ e_box.source := fun x hx => (hKsupp_sub hx).1.1
  let Y_twist : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart e_box hebox_sm heboxs_sm V_twist hVtwist_cd
      χ_box hχ_sm K_supp_box hKsupp_cpt.isClosed hKsupp_ebox hχ_van
  let X_new : SmoothVectorField 5 M := X_base.add Y_twist
  have hY_van_out : ∀ x ∉ K_supp_box, Y_twist.toFun x = 0 := fun x hx =>
    SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx
  have hY_van_band : ∀ x : M, f x ∉ Set.Ioo (c - r_ht / 2) (c + r_ht / 2) → Y_twist.toFun x = 0 := by
    intro x hx
    by_cases hxe : x ∈ e_box.source
    · have hfx_eq : (splitLastEuc 4 (e_box x)).2 = f x := by
        have h1 := hebox_f (e_box x) (e_box.map_source hxe); rw [e_box.left_inv hxe] at h1; exact h1.symm
      have hVt0 : V_twist (e_box x) = 0 := by
        dsimp only [V_twist]; rw [hφ_van _ (by rwa [hfx_eq]), zero_smul]; exact map_zero (joinLastEuc 4)
      unfold Y_twist SmoothVectorField.pushforwardChart; dsimp only
      have h0_eq : (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box.symm (e_box x)
          (V_twist (e_box x)) : TangentSpace (𝓘(ℝ, Euc 5)) (e_box.symm (e_box x))) = 0 := by
        rw [hVt0]; exact map_zero _
      have hcast0 : ∀ {w₁ w₂ : M} (h : w₁ = w₂),
          (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc 5)) w₁) : TangentSpace (𝓘(ℝ, Euc 5)) w₂) = 0 := by
        intro w₁ w₂ h; subst h; rfl
      simp only [hxe, ↓reduceDIte]; rw [h0_eq, hcast0, smul_zero]
    · exact hY_van_out x (fun h => hxe (hKsupp_sub h).1.1)
  have hY_lie_f : ∀ x : M, Y_twist.lieDeriv f x = 0 := by
    intro x
    by_cases hx : x ∈ e_box.source
    · dsimp only [Y_twist]
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hf hx]
      have hfe : f ∘ e_box.symm =ᶠ[𝓝 (e_box x)] fun y => (splitLastEuc 4 y).2 := by
        filter_upwards [e_box.open_target.mem_nhds (e_box.map_source hx)] with y hy; exact hebox_f y hy
      rw [hfe.fderiv_eq]
      let Lsnd : Euc 5 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (Euc 4) ℝ).comp (splitLastEuc 4).toContinuousLinearMap
      have hfd : fderiv ℝ (fun y => (splitLastEuc 4 y).2) (e_box x) = Lsnd := Lsnd.hasFDerivAt.fderiv
      rw [hfd]
      have hval : Lsnd (V_twist (e_box x)) = 0 := by
        change (splitLastEuc 4 (joinLastEuc 4 (φ (splitLastEuc 4 (e_box x)).2 • W_sp.V (splitLastEuc 4 (e_box x)).1, 0))).2 = 0
        rw [splitLastEuc_joinLastEuc]
      rw [hval, mul_zero]
    · change mfderivReal 5 f x (Y_twist.toFun x) = 0
      rw [hY_van_out x (fun h => hx (hKsupp_sub h).1.1), map_zero]
  have hY_lie_r : ∀ x : M, |Y_twist.lieDeriv r_ctrl x| ≤ C_pert * ‖v‖ := by
    intro x
    by_cases hxK : x ∈ K_supp_box
    · have hxe : x ∈ e_box.source := (hKsupp_sub hxK).1.1
      dsimp only [Y_twist]
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hr_ctrl hxe, abs_mul]
      have hχ_le1 : |χ_box x| ≤ 1 := by rw [abs_of_nonneg (hχ_Icc x).1]; exact (hχ_Icc x).2
      have hye : e_box x ∈ K_euc_supp := ⟨x, hxK, rfl⟩
      have hW_norm : ‖W_sp.V (splitLastEuc 4 (e_box x)).1‖ ≤ ‖v‖ := by
        let b : ContDiffBump u₀ := ⟨ρ, 3 * ρ / 2, hρ, by linarith⟩
        rw [hWsp_V, norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg)]
        calc _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right b.le_one (norm_nonneg v)
          _ = ‖v‖ := one_mul _
      have hV_norm : ‖V_twist (e_box x)‖ ≤ ‖(joinLastEuc 4).toContinuousLinearMap‖ * (M_φ * ‖v‖) := by
        calc ‖V_twist (e_box x)‖
            ≤ ‖(joinLastEuc 4).toContinuousLinearMap‖ *
                ‖(φ (splitLastEuc 4 (e_box x)).2 • W_sp.V (splitLastEuc 4 (e_box x)).1, (0 : ℝ))‖ :=
              (joinLastEuc 4).toContinuousLinearMap.le_opNorm _
          _ ≤ ‖(joinLastEuc 4).toContinuousLinearMap‖ * (M_φ * ‖v‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hMφ_le _ hye) hW_norm (norm_nonneg _) hMφ_nn
      have hfd_le : |fderiv ℝ (r_ctrl ∘ e_box.symm) (e_box x) (V_twist (e_box x))| ≤
          M_r * (‖(joinLastEuc 4).toContinuousLinearMap‖ * (M_φ * ‖v‖)) := by
        calc |fderiv ℝ (r_ctrl ∘ e_box.symm) (e_box x) (V_twist (e_box x))|
            = ‖fderiv ℝ (r_ctrl ∘ e_box.symm) (e_box x) (V_twist (e_box x))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (r_ctrl ∘ e_box.symm) (e_box x)‖ * ‖V_twist (e_box x)‖ :=
              (fderiv ℝ (r_ctrl ∘ e_box.symm) (e_box x)).le_opNorm _
          _ ≤ M_r * (‖(joinLastEuc 4).toContinuousLinearMap‖ * (M_φ * ‖v‖)) :=
              mul_le_mul (hMr_le _ hye) hV_norm (norm_nonneg _) hMr_nn
      calc |χ_box x| * |fderiv ℝ (r_ctrl ∘ e_box.symm) (e_box x) (V_twist (e_box x))|
          ≤ 1 * (M_r * (‖(joinLastEuc 4).toContinuousLinearMap‖ * (M_φ * ‖v‖))) :=
            mul_le_mul hχ_le1 hfd_le (abs_nonneg _) zero_le_one
        _ ≤ C_pert * ‖v‖ := by dsimp [C_pert]; nlinarith [norm_nonneg v]
    · have h0 : Y_twist.lieDeriv r_ctrl x = 0 := by
        change mfderivReal 5 r_ctrl x (Y_twist.toFun x) = 0; rw [hY_van_out x hxK, map_zero]
      rw [h0, abs_zero]; exact mul_nonneg hCpert_pos.le (norm_nonneg v)
  have hXnew_van : ∀ x ∉ K_base ∪ K_supp_box, X_new.toFun x = 0 := fun x hx => by
    change X_base.toFun x + Y_twist.toFun x = 0
    rw [hXbase_van x (fun h => hx (Or.inl h)), hY_van_out x (fun h => hx (Or.inr h)), add_zero]
  obtain ⟨Φ_new, hΦn0, hΦn_add, _, hΦn_sm, hΦn_curve, hΦn_deriv⟩ :=
    X_new.exists_global_smooth_flow_compact_support (hKbase_cpt.union hKsupp_cpt) hXnew_van
  have hY_chartVec : ∀ y ∈ e_box.target,
      chartVec e_box Y_twist.toFun y = χ_box (e_box.symm y) • V_twist y := by
    intro y hy
    have hx : e_box.symm y ∈ e_box.source := e_box.map_target hy
    have hright_y : e_box (e_box.symm y) = y := e_box.right_inv hy
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc 5)) w₁),
        mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box w₂ (h ▸ u) =
          mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    unfold chartVec Y_twist SmoothVectorField.pushforwardChart; dsimp only
    simp only [hx, ↓reduceDIte, map_smul]; rw [hcast (e_box.left_inv hx)]; congr 1
    have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box.symm (e_box (e_box.symm y)) :=
      (hinvF_sm.contMDiffAt (e_box.open_target.mem_nhds (by rw [hright_y]; exact hy))).mdifferentiableAt (by simp)
    have he_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box (e_box.symm (e_box (e_box.symm y))) :=
      (htoF_sm.contMDiffAt (e_box.open_source.mem_nhds (by rwa [e_box.left_inv hx]))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (e_box (e_box.symm y)) he_diff hes_diff
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (e_box ∘ e_box.symm)
        (e_box (e_box.symm y)) (V_twist (e_box (e_box.symm y))) : Euc 5) =
        (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box (e_box.symm (e_box (e_box.symm y)))
          (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box.symm (e_box (e_box.symm y))
            (V_twist (e_box (e_box.symm y)))) : Euc 5) :=
      congrArg (fun L => L (V_twist (e_box (e_box.symm y)))) hcomp
    have hid : e_box ∘ e_box.symm =ᶠ[𝓝 y] id := by
      filter_upwards [e_box.open_target.mem_nhds hy] with z hz; exact e_box.right_inv hz
    have h2 : mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (e_box ∘ e_box.symm) y =
        ContinuousLinearMap.id ℝ (Euc 5) := by rw [hid.mfderiv_eq]; exact mfderiv_id
    change (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box (e_box.symm (e_box (e_box.symm y)))
      (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box.symm (e_box (e_box.symm y))
        (V_twist (e_box (e_box.symm y)))) : Euc 5) = V_twist y
    rw [← h1, hright_y, h2]; rfl
  have hY_van_Kbox : ∀ x ∉ K_box, Y_twist.toFun x = 0 := by
    intro x hxK
    by_cases hxe : x ∈ e_box.source
    · have hy_not : e_box x ∉ K_box_euc := fun hyK => hxK ⟨e_box x, hyK, e_box.left_inv hxe⟩
      have hVt0 : V_twist (e_box x) = 0 := by
        have hnot_and : (splitLastEuc 4 (e_box x)).1 ∉ Metric.closedBall u₀ (3 * ρ / 2) ∨
            (splitLastEuc 4 (e_box x)).2 ∉ Set.Icc (c - r_ht) (c + r_ht) := by
          by_contra hall; push Not at hall; exact hy_not ⟨hall.1, hall.2⟩
        dsimp only [V_twist]
        rcases hnot_and with hu_out | ht_out
        · rw [W_sp.vanish_outside _ (by rwa [hWsp_supp]), smul_zero]; exact map_zero (joinLastEuc 4)
        · rw [hφ_van _ (fun h => ht_out ⟨by linarith [h.1], by linarith [h.2]⟩), zero_smul]
          exact map_zero (joinLastEuc 4)
      unfold Y_twist SmoothVectorField.pushforwardChart; dsimp only
      have h0_eq : (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box.symm (e_box x)
          (V_twist (e_box x)) : TangentSpace (𝓘(ℝ, Euc 5)) (e_box.symm (e_box x))) = 0 := by
        rw [hVt0]; exact map_zero _
      have hcast0 : ∀ {w₁ w₂ : M} (h : w₁ = w₂),
          (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc 5)) w₁) : TangentSpace (𝓘(ℝ, Euc 5)) w₂) = 0 := by
        intro w₁ w₂ h; subst h; rfl
      simp only [hxe, ↓reduceDIte]; rw [h0_eq, hcast0, smul_zero]
    · exact hY_van_out x (fun h => hxe (hKsupp_sub h).1.1)
  let I_col : Set ℝ := Set.Ioo (-(r_ht / 2)) (2 * r_ht + r_ht / 2)
  have h0_Icol : (0 : ℝ) ∈ I_col := ⟨by linarith, by linarith⟩
  have h2r_Icol : 2 * r_ht ∈ I_col := ⟨by linarith, by linarith⟩
  have hmono_in : ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
      Φ_new (2 * r_ht) (Φ_base (-r_ht) (ψ.symm (joinLastEuc 4 (u, c)))) =
        Φ_base r_ht (ψ.symm (joinLastEuc 4 (W_sp.flow 1 u, c))) := by
    intro u hu
    let γ_euc : ℝ → Euc 5 := fun τ => joinLastEuc 4 (W_sp.flow (A (c - r_ht + τ)) u, c - r_ht + τ)
    let γ : ℝ → M := fun τ => e_box.symm (γ_euc τ)
    have hγ_tgt : ∀ τ ∈ I_col, γ_euc τ ∈ e_box.target := fun τ hτ => by
      change splitLastEuc 4 (joinLastEuc 4 _) ∈ Metric.ball u₀ (2 * ρ) ×ˢ I_open
      rw [splitLastEuc_joinLastEuc]
      exact ⟨Metric.closedBall_subset_ball (by linarith) (hWsp_in _ u hu), ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
    have hγ_deriv_euc : ∀ τ ∈ I_col,
        HasDerivAt γ_euc (joinLastEuc 4 (φ (c - r_ht + τ) • W_sp.V (W_sp.flow (A (c - r_ht + τ)) u), 1)) τ := by
      intro τ _
      have hA_d : HasDerivAt (fun s => A (c - r_ht + s)) (φ (c - r_ht + τ)) τ := by
        simpa [Function.comp_def] using
          (hA_deriv (c - r_ht + τ)).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).const_add (c - r_ht))
      have hflow_d : HasDerivAt (fun s => W_sp.flow (A (c - r_ht + s)) u)
          (φ (c - r_ht + τ) • W_sp.V (W_sp.flow (A (c - r_ht + τ)) u)) τ := by
        simpa [Function.comp_def] using
          (W_sp.flow_hasDerivAt (A (c - r_ht + τ)) u).hasFDerivAt.comp_hasDerivAt τ hA_d
      exact (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt τ (hflow_d.prodMk ((hasDerivAt_id τ).const_add (c - r_ht)))
    have hγ_cont : ContinuousOn γ I_col :=
      e_box.continuousOn_symm.comp (HasDerivAt.continuousOn fun τ hτ => hγ_deriv_euc τ hτ) hγ_tgt
    have hγ_curve : X_new.IsIntegralCurve γ I_col := by
      refine ⟨hγ_cont, fun τ hτ e' he' hγ_e' => ?_⟩
      have hderiv_box : HasDerivAt (fun s => e_box (γ s)) (chartVec e_box X_new.toFun (e_box (γ τ))) τ := by
        have hev : (fun s => e_box (γ s)) =ᶠ[𝓝 τ] γ_euc := by
          filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs; exact e_box.right_inv (hγ_tgt s hs)
        have hd := (hγ_deriv_euc τ hτ).congr_of_eventuallyEq hev
        have hvec_eq : chartVec e_box X_new.toFun (e_box (γ τ)) =
            joinLastEuc 4 (φ (c - r_ht + τ) • W_sp.V (W_sp.flow (A (c - r_ht + τ)) u), 1) := by
          rw [e_box.right_inv (hγ_tgt τ hτ)]
          have hadd_cv : chartVec e_box X_new.toFun (γ_euc τ) =
              chartVec e_box X_base.toFun (γ_euc τ) + chartVec e_box Y_twist.toFun (γ_euc τ) := by
            change mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e_box (e_box.symm (γ_euc τ))
              (X_base.toFun (e_box.symm (γ_euc τ)) + Y_twist.toFun (e_box.symm (γ_euc τ))) = _
            rw [map_add]; rfl
          rw [hadd_cv, hXb_chartVec _ (hγ_tgt τ hτ), hY_chartVec _ (hγ_tgt τ hτ)]
          have hχVt : χ_box (e_box.symm (γ_euc τ)) • V_twist (γ_euc τ) = V_twist (γ_euc τ) := by
            by_cases hI : c - r_ht + τ ∈ Set.Icc (c - r_ht) (c + r_ht)
            · have hK : γ_euc τ ∈ K_box_euc := by
                unfold K_box_euc; rw [Set.mem_preimage]; dsimp only [γ_euc]
                rw [splitLastEuc_joinLastEuc]; exact ⟨hWsp_in _ u hu, hI⟩
              rw [hχ_one _ (hKbox_Wbox ⟨γ_euc τ, hK, rfl⟩), one_smul]
            · have hV0 : V_twist (γ_euc τ) = 0 := by
                dsimp only [V_twist, γ_euc]
                rw [splitLastEuc_joinLastEuc, hφ_van _ (fun h => hI ⟨by linarith [h.1], by linarith [h.2]⟩), zero_smul]
                exact map_zero (joinLastEuc 4)
              rw [hV0, smul_zero]
          rw [hχVt]; dsimp only [V_twist, γ_euc]; rw [splitLastEuc_joinLastEuc, ← map_add]
          congr 1; ext <;> simp
        rwa [hvec_eq]
      exact SmoothVectorField.hasDerivAt_chart_of_chart X_new hebox_atlas he'
        (hγ_cont.continuousAt (isOpen_Ioo.mem_nhds hτ)) (e_box.map_target (hγ_tgt τ hτ)) hγ_e' hderiv_box
    have hγ0 : γ 0 = Φ_base (-r_ht) (ψ.symm (joinLastEuc 4 (u, c))) := by
      change Φ_base ((splitLastEuc 4 (γ_euc 0)).2 - c)
        (ψ.symm (joinLastEuc 4 ((splitLastEuc 4 (γ_euc 0)).1, c))) = _
      dsimp only [γ_euc]; rw [splitLastEuc_joinLastEuc, add_zero, hA_le (c - r_ht) (by linarith), W_sp.flow_zero]
      congr 1; ring
    have hγ2r : γ (2 * r_ht) = Φ_base r_ht (ψ.symm (joinLastEuc 4 (W_sp.flow 1 u, c))) := by
      change Φ_base ((splitLastEuc 4 (γ_euc (2 * r_ht))).2 - c)
        (ψ.symm (joinLastEuc 4 ((splitLastEuc 4 (γ_euc (2 * r_ht))).1, c))) = _
      dsimp only [γ_euc]; rw [splitLastEuc_joinLastEuc, show c - r_ht + 2 * r_ht = c + r_ht by ring,
        hA_ge (c + r_ht) (by linarith)]
      congr 1; ring
    have hΦ_curve_I : X_new.IsIntegralCurve (fun t => Φ_new t (γ 0)) I_col :=
      ⟨(hΦn_curve (γ 0)).1.mono (Set.subset_univ _), fun t _ => (hΦn_curve (γ 0)).2 t (Set.mem_univ t)⟩
    have huniq := X_new.integralCurve_unique_of_Ioo h0_Icol hΦ_curve_I hγ_curve (hΦn0 (γ 0)) (2 * r_ht) h2r_Icol
    rw [hγ0, hγ2r] at huniq; exact huniq
  have hmono_out : ∀ z : M, f z = c - r_ht →
      (∀ τ ∈ I_col, Φ_base τ z ∈ W) →
      (∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2), z ≠ Φ_base (-r_ht) (ψ.symm (joinLastEuc 4 (u, c)))) →
      Φ_new (2 * r_ht) z = Φ_base (2 * r_ht) z := by
    intro z hfz hzW hz_out
    have hnot_Kbox : ∀ τ ∈ I_col, Φ_base τ z ∉ K_box := by
      intro τ hτ hmem
      rcases hmem with ⟨y, hyK, hy_eq⟩
      have hfy : f (Φ_base τ z) = (splitLastEuc 4 y).2 := by
        rw [← hy_eq]; exact hebox_f y (hKbox_sub_tgt hyK)
      have hlin := flow_height_linear_in_W_5d hf hΦb0 hΦb_deriv hXb_f
        (fun s hs => hzW s (ordConnected_Ioo.uIcc_subset h0_Icol hτ hs))
      have ht_eq : (splitLastEuc 4 y).2 - c = τ - r_ht := by linarith
      have h1 : Φ_base τ z = Φ_base (τ - r_ht) (ψ.symm (joinLastEuc 4 ((splitLastEuc 4 y).1, c))) := by
        rw [← hy_eq]
        change Φ_base ((splitLastEuc 4 y).2 - c) (ψ.symm (joinLastEuc 4 ((splitLastEuc 4 y).1, c))) = _
        rw [ht_eq]
      have h2 := congrArg (Φ_base (-τ)) h1
      rw [hΦb_add, neg_add_cancel, hΦb0, hΦb_add, show -τ + (τ - r_ht) = -r_ht by ring] at h2
      exact hz_out (splitLastEuc 4 y).1 hyK.1 h2
    have hbase_curve_new : X_new.IsIntegralCurve (fun t => Φ_base t z) I_col := by
      refine ⟨(hΦb_curve z).1.mono (Set.subset_univ _), fun t ht e' he' hmem => ?_⟩
      have hd := (hΦb_curve z).2 t (Set.mem_univ t) e' he' hmem
      have hXeq : X_new.toFun (Φ_base t z) = X_base.toFun (Φ_base t z) := by
        change X_base.toFun (Φ_base t z) + Y_twist.toFun (Φ_base t z) = X_base.toFun (Φ_base t z)
        rw [hY_van_Kbox _ (hnot_Kbox t ht), add_zero]
      have hcv : chartVec e' X_new.toFun (e' (Φ_base t z)) = chartVec e' X_base.toFun (e' (Φ_base t z)) := by
        unfold chartVec; rw [e'.left_inv hmem, hXeq]
      rwa [hcv]
    have hΦ_curve_I : X_new.IsIntegralCurve (fun t => Φ_new t z) I_col :=
      ⟨(hΦn_curve z).1.mono (Set.subset_univ _), fun t _ => (hΦn_curve z).2 t (Set.mem_univ t)⟩
    exact X_new.integralCurve_unique_of_Ioo h0_Icol hΦ_curve_I hbase_curve_new
      (by rw [hΦn0, hΦb0]) (2 * r_ht) h2r_Icol
  exact ⟨Y_twist, Φ_new, W_sp, hY_van_out, hY_van_band, hY_lie_f, hY_lie_r,
    hΦn0, hΦn_add, hΦn_sm, hΦn_curve, hΦn_deriv, hWsp_disp, hWsp_out, hWsp_trans,
    hmono_in, hmono_out⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private lemma isOpen_openWallWindow_int {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int_cont : Continuous (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (slabCut : ℕ → ℝ) (lo : Option ℕ) (hi : ℕ) :
    IsOpen (openWallWindow r_sm slabCut lo hi) := by
  cases lo with
  | none => exact isOpen_lt hr_int_cont continuous_const
  | some k => exact (isOpen_lt continuous_const hr_int_cont).inter (isOpen_lt hr_int_cont continuous_const)

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Core finite induction for wall-sign-preserving collar separation in a compact 5-slab block
`B5 = closedWallWindow (expandLo lo3) (hi3 + 1)` around `O3 = openWallWindow lo3 hi3`! -/
private lemma collar_twist_wall_induction_5d
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k)
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {s : Bool} {lo3 : Option ℕ} {hi3 : ℕ}
    {m₁ m₂ A_cnt B_cnt N : ℕ} (hdim : m₁ + m₂ < 4)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_a : SmoothVectorField 5 (CappedInterior U)}
    (hXa_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_a)
    {X₀ : SmoothVectorField 5 (CappedInterior U)} {K₀ : Set (CappedInterior U)}
    (hK₀_cpt : IsCompact K₀) (hX₀_van : ∀ w ∉ K₀, X₀.toFun w = 0)
    {Φ₀ : ℝ → CappedInterior U → CappedInterior U}
    (hΦ₀0 : ∀ w, Φ₀ 0 w = w)
    (hΦ₀_add : ∀ t₁ t₂ w, Φ₀ t₁ (Φ₀ t₂ w) = Φ₀ (t₁ + t₂) w)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ w, X₀.IsIntegralCurve (fun t => Φ₀ t w) Set.univ)
    (hΦ₀_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t w, HasDerivAt (fun τ => h (Φ₀ τ w)) (X₀.lieDeriv h (Φ₀ t w)) t)
    {a c₁ c₂ b r_ht r_buf : ℝ}
    (ha_c₁ : a < c₁) (hc₂_b : c₂ < b) (hr_pos : 0 < r_ht) (hrbuf_pos : 0 < r_buf)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hB5_W : {w : CappedInterior U |
      w ∈ closedWallWindow r_sm slabCut (expandLo lo3) (hi3 + 1) ∧ a ≤ g w ∧ g w ≤ b} ⊆ W)
    (hX₀_col : ∀ w ∈ W, X₀.toFun w = (X_a.lieDeriv g w)⁻¹ • X_a.toFun w)
    (hXa_pos_W : ∀ w ∈ W, 0 < X_a.lieDeriv g w)
    {α : Fin A_cnt → Euc m₁ → CappedInterior U} {KA UA : Fin A_cnt → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i))
    (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc 5)) ∞ (α i) (UA i))
    (hα_lvl : ∀ i, ∀ x ∈ UA i, g (α i x) = c₁)
    (hα_O3 : ∀ i, ∀ x ∈ KA i, α i x ∈ openWallWindow r_sm slabCut lo3 hi3)
    {β : Fin B_cnt → Euc m₂ → CappedInterior U} {UB : Fin B_cnt → Set (Euc m₂)}
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc 5)) ∞ (β j) (UB j))
    (hβ_lvl : ∀ j, ∀ y ∈ UB j, g (β j y) = c₂)
    (jOf : Fin N → Fin B_cnt) (u₀_k : Fin N → Euc 4) (ρ_k : Fin N → ℝ)
    (D_k : Fin N → Set (Euc m₂)) (c_k : Fin N → ℝ)
    (ψ_t : Fin N → OpenPartialHomeomorph (CappedInterior U) (Euc 5))
    (hρk_pos : ∀ k, 0 < ρ_k k)
    (hDk_cpt : ∀ k, IsCompact (D_k k))
    (hDk_sub : ∀ k, D_k k ⊆ UB (jOf k))
    (hDk_O3 : ∀ k, ∀ y ∈ D_k k, β (jOf k) y ∈ openWallWindow r_sm slabCut lo3 hi3)
    (hck_lo : ∀ k, c₁ + r_buf < c_k k - 3 * r_ht)
    (hck_hi : ∀ k, c_k k + 3 * r_ht < c₂ - r_buf)
    (hck_sep : ∀ j k : Fin N, j.1 < k.1 → c_k j + 2 * r_ht < c_k k - 3 * r_ht)
    (hψt_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (ψ_t k) (ψ_t k).source)
    (hψts_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (ψ_t k).symm (ψ_t k).target)
    (hψt_f : ∀ k, ∀ w ∈ (ψ_t k).target, g ((ψ_t k).symm w) = w (Fin.last 4))
    (hψt_u : ∀ k, ∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k), joinLastEuc 4 (u, c_k k) ∈ (ψ_t k).target)
    (hψt_box : ∀ k, ∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k), ∀ t ∈ Set.Icc (-2 * r_ht) (2 * r_ht),
      Φ₀ t ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) ∈ W ∧
      Φ₀ t ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) ∈ openWallWindow r_sm slabCut (expandLo lo3) (hi3 + 1))
    (hψt_D : ∀ k, ∀ y ∈ D_k k,
      Φ₀ (c_k k - c₂) (β (jOf k) y) ∈ (ψ_t k).source ∧
      dist ((splitLastEuc 4 ((ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)))).1) (u₀_k k) ≤ ρ_k k / 4) :
    ∀ step : ℕ, step ≤ N →
      ∃ (Y_s : SmoothVectorField 5 (CappedInterior U)) (K_tw : Set (CappedInterior U))
        (Φ_s : ℝ → CappedInterior U → CappedInterior U),
        let X_s := X₀.add Y_s
        let X_un := X_a.add (Y_s.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))
        IsCompact K_tw ∧
        K_tw ⊆ openWallWindow r_sm slabCut (expandLo lo3) (hi3 + 1) ∧
        (∀ w ∉ K_tw, Y_s.toFun w = 0) ∧
        (∀ w : CappedInterior U,
          (∀ k : Fin N, k.1 < step → g w ∉ Set.Ioo (c_k k - r_ht / 2) (c_k k + r_ht / 2)) →
          Y_s.toFun w = 0) ∧
        (∀ w : CappedInterior U, Y_s.lieDeriv g w = 0) ∧
        HasAlternatingWallSigns r_sm slabCut δ_wall s X_un ∧
        (∀ w, Φ_s 0 w = w) ∧
        (∀ t₁ t₂ w, Φ_s t₁ (Φ_s t₂ w) = Φ_s (t₁ + t₂) w) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_s) ∧
        (∀ w, X_s.IsIntegralCurve (fun t => Φ_s t w) Set.univ) ∧
        (∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_s τ w)) (X_s.lieDeriv h (Φ_s t w)) t) ∧
        (∀ k : Fin N, k.1 < step →
          Disjoint (Φ_s (c₂ - c₁) '' (⋃ i : Fin A_cnt, α i '' KA i)) (β (jOf k) '' D_k k)) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  let O3 : Set (CappedInterior U) := openWallWindow r_sm slabCut lo3 hi3
  let O5 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo lo3) (hi3 + 1)
  have hO5_open : IsOpen O5 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hX₀_g : ∀ w ∈ W, X₀.lieDeriv g w = 1 := fun w hw => by
    change mfderivReal 5 g w (X₀.toFun w) = 1
    rw [hX₀_col w hw, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hXa_pos_W w hw).ne'
  have hwalls_of_un : ∀ (Y : SmoothVectorField 5 (CappedInterior U)),
      HasAlternatingWallSigns r_sm slabCut δ_wall s
        (X_a.add (Y.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))) →
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < (X₀.add Y).lieDeriv (r_sm ∘ Subtype.val) w
        else (X₀.add Y).lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then (X₀.add Y).lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < (X₀.add Y).lieDeriv (r_sm ∘ Subtype.val) w) := by
    intro Y hUn
    have hcol : ∀ w ∈ W, (X₀.add Y).lieDeriv (r_sm ∘ Subtype.val) w =
        (X_a.lieDeriv g w)⁻¹ *
          (X_a.add (Y.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))).lieDeriv (r_sm ∘ Subtype.val) w := by
      intro w hw
      have hpos := hXa_pos_W w hw
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
      have hX₀r : X₀.lieDeriv (r_sm ∘ Subtype.val) w = (X_a.lieDeriv g w)⁻¹ * X_a.lieDeriv (r_sm ∘ Subtype.val) w := by
        change mfderivReal 5 (r_sm ∘ Subtype.val) w (X₀.toFun w) = _
        rw [hX₀_col w hw, map_smul, smul_eq_mul]; rfl
      rw [hX₀r, mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    constructor
    · intro k w hw hwall; rw [hcol w hw]
      have hinv := inv_pos.mpr (hXa_pos_W w hw)
      have h1 := hUn.1 k w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro k w hw hwall; rw [hcol w hw]
      have hinv := inv_pos.mpr (hXa_pos_W w hw)
      have h1 := hUn.2 k w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  have hX₀_walls_W :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X₀.lieDeriv (r_sm ∘ Subtype.val) w
        else X₀.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X₀.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X₀.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have h0 := hwalls_of_un (X₀.smul (fun _ => (0 : ℝ)) contMDiff_const) (by
      have heq : ∀ w, (X_a.add ((X₀.smul (fun _ => (0 : ℝ)) contMDiff_const).smul (X_a.lieDeriv g)
          (X_a.contMDiff_lieDeriv hg))).lieDeriv (r_sm ∘ Subtype.val) w = X_a.lieDeriv (r_sm ∘ Subtype.val) w := fun w => by
        rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]; ring
      exact ⟨fun k w hw => by rw [heq w]; exact hXa_walls.1 k w hw,
        fun k w hw => by rw [heq w]; exact hXa_walls.2 k w hw⟩)
    have h0eq : ∀ w, (X₀.add (X₀.smul (fun _ => (0 : ℝ)) contMDiff_const)).lieDeriv (r_sm ∘ Subtype.val) w =
        X₀.lieDeriv (r_sm ∘ Subtype.val) w := fun w => by
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]; ring
    exact ⟨fun k w hw hwall => by rw [← h0eq w]; exact h0.1 k w hw hwall,
      fun k w hw hwall => by rw [← h0eq w]; exact h0.2 k w hw hwall⟩
  have hΦ₀_time_sm : ∀ t : ℝ, ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (Φ₀ t) := fun t =>
    hΦ₀_sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ₀_trap : ∀ z ∈ O3, a ≤ g z → g z ≤ b → ∀ t : ℝ, a ≤ g z + t → g z + t ≤ b →
      ∀ τ ∈ Set.uIcc 0 t, Φ₀ τ z ∈ O5 ∧ g (Φ₀ τ z) = g z + τ ∧ Φ₀ τ z ∈ W :=
    fun z hz h1 h2 t h3 h4 =>
      wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_deriv
        hW_open hX₀_g hX₀_walls_W hB5_W hz ⟨h1, h2⟩ ⟨h3, h4⟩
  let K₁ : Set (CappedInterior U) := ⋃ i : Fin A_cnt, α i '' KA i
  have hK₁_cpt : IsCompact K₁ :=
    isCompact_iUnion fun i => (hKA_cpt i).image_of_continuousOn ((hα_sm i).continuousOn.mono (hKA_sub i))
  have hK₁_lvl : ∀ w ∈ K₁, g w = c₁ := by
    rintro w hw; rcases Set.mem_iUnion.mp hw with ⟨i, x, hx, rfl⟩; exact hα_lvl i x (hKA_sub i hx)
  have hK₁_O3 : K₁ ⊆ O3 := by
    rintro w hw; rcases Set.mem_iUnion.mp hw with ⟨i, x, hx, rfl⟩; exact hα_O3 i x hx
  intro step
  induction step with
  | zero =>
    intro _
    let Y₀ : SmoothVectorField 5 (CappedInterior U) := X₀.smul (fun _ => (0 : ℝ)) contMDiff_const
    have hY₀_zero : ∀ w, Y₀.toFun w = 0 := fun w => by change (0 : ℝ) • X₀.toFun w = 0; simp
    have hX₀_add0 : ∀ w, (X₀.add Y₀).toFun w = X₀.toFun w := fun w => by
      change X₀.toFun w + Y₀.toFun w = X₀.toFun w; rw [hY₀_zero w, add_zero]
    have hX₀_add0_lie : ∀ (h : CappedInterior U → ℝ) (w : CappedInterior U),
        (X₀.add Y₀).lieDeriv h w = X₀.lieDeriv h w := fun h w => by
      change mfderivReal 5 h w ((X₀.add Y₀).toFun w) = _; rw [hX₀_add0 w]; rfl
    refine ⟨Y₀, ∅, Φ₀, isCompact_empty, Set.empty_subset _, fun w _ => hY₀_zero w, fun w _ => hY₀_zero w,
      fun w => by change mfderivReal 5 g w (Y₀.toFun w) = 0; rw [hY₀_zero w, map_zero], ?_,
      hΦ₀0, hΦ₀_add, hΦ₀_sm, ?_, fun h hh t w => by rw [hX₀_add0_lie h]; exact hΦ₀_deriv h hh t w,
      fun k hk => (Nat.not_lt_zero k.1 hk).elim⟩
    · have hEq : ∀ w, (X_a.add (Y₀.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))).lieDeriv
          (r_sm ∘ Subtype.val) w = X_a.lieDeriv (r_sm ∘ Subtype.val) w := fun w => by
        rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]; ring
      exact ⟨fun k w hw => by rw [hEq w]; exact hXa_walls.1 k w hw,
        fun k w hw => by rw [hEq w]; exact hXa_walls.2 k w hw⟩
    · intro w
      refine ⟨(hΦ₀_curve w).1, fun t ht e he hmem => ?_⟩
      have hd := (hΦ₀_curve w).2 t ht e he hmem
      have hcv : chartVec e (X₀.add Y₀).toFun (e (Φ₀ t w)) = chartVec e X₀.toFun (e (Φ₀ t w)) := by
        unfold chartVec; rw [e.left_inv hmem, hX₀_add0]
      rwa [hcv]
  | succ step ih =>
    intro hstep_le
    obtain ⟨Y_s, K_tw, Φ_s, hKtw_cpt, hKtw_O5, hYs_van, hYs_band, hYs_g, hXun_walls,
      hΦs0, hΦs_add, hΦs_sm, hΦs_curve, hΦs_deriv, hdisj_prev⟩ := ih (Nat.le_of_succ_le hstep_le)
    let k : Fin N := ⟨step, hstep_le⟩
    let X_s : SmoothVectorField 5 (CappedInterior U) := X₀.add Y_s
    let X_un : SmoothVectorField 5 (CappedInterior U) :=
      X_a.add (Y_s.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))
    have hXs_van : ∀ w ∉ K₀ ∪ K_tw, X_s.toFun w = 0 := fun w hw => by
      change X₀.toFun w + Y_s.toFun w = 0
      rw [hX₀_van w (fun h => hw (Or.inl h)), hYs_van w (fun h => hw (Or.inr h)), add_zero]
    have hXs_g : ∀ w ∈ W, X_s.lieDeriv g w = 1 := fun w hw => by
      rw [SmoothVectorField.lieDeriv_add, hX₀_g w hw, hYs_g w, add_zero]
    have hXs_walls_W := hwalls_of_un Y_s hXun_walls
    have hΦs_time_sm : ∀ t : ℝ, ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (Φ_s t) := fun t =>
      hΦs_sm.comp (contMDiff_const.prodMk contMDiff_id)
    have hΦs_trap : ∀ z ∈ O3, a ≤ g z → g z ≤ b → ∀ t : ℝ, a ≤ g z + t → g z + t ≤ b →
        ∀ τ ∈ Set.uIcc 0 t, Φ_s τ z ∈ O5 ∧ g (Φ_s τ z) = g z + τ ∧ Φ_s τ z ∈ W :=
      fun z hz h1 h2 t h3 h4 =>
        wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦs0 hΦs_add hΦs_sm hΦs_deriv
          hW_open hXs_g hXs_walls_W hB5_W hz ⟨h1, h2⟩ ⟨h3, h4⟩
    have hXs_above : ∀ w : CappedInterior U, g w ∈ Set.Ioo (c_k k - 3 * r_ht) b → X_s.toFun w = X₀.toFun w := by
      intro w hw
      change X₀.toFun w + Y_s.toFun w = X₀.toFun w
      have h0 : Y_s.toFun w = 0 := hYs_band w fun j hj hmem => by
        have hsep := hck_sep j k hj; linarith [hw.1, hmem.2]
      rw [h0, add_zero]
    have hΦs_eq_Φ₀_above : ∀ (z : CappedInterior U) (t : ℝ),
        g z ∈ Set.Ioo (c_k k - 3 * r_ht) b → g z + t ∈ Set.Ioo (c_k k - 3 * r_ht) b →
        (∀ τ ∈ Set.uIcc 0 t, Φ₀ τ z ∈ W) → Φ_s t z = Φ₀ t z := fun z t hgz ht hstay =>
      flow_eq_of_vf_eq_on_Ioo_local_5d hg hΦ₀0 hΦs0 hΦ₀_sm.continuous hΦ₀_curve hΦs_curve hΦ₀_deriv
        hW_open hX₀_g (fun w _ hw => hXs_above w hw) hgz ht hstay
    -- Verify `Φ_s` agrees with `Φ₀` on the entire flowbox `[-2*r_ht, 2*r_ht]` of `ψ_t k`!
    have hflow_box_s : ∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k),
        ∀ t ∈ Set.Icc (-2 * r_ht) (2 * r_ht),
          Φ_s t ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) ∈ W ∧
          Φ_s t ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) ∈ O5 := by
      intro u hu t ht
      have hgz : g ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) = c_k k := by
        rw [hψt_f k _ (hψt_u k u hu), joinLastEuc_last]
      have hstay : ∀ τ ∈ Set.uIcc 0 t, Φ₀ τ ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) ∈ W := fun τ hτ =>
        (hψt_box k u hu τ (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht hτ)).1
      have hEq : Φ_s t ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) =
          Φ₀ t ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) :=
        hΦs_eq_Φ₀_above _ t ⟨by rw [hgz]; linarith, by rw [hgz]; linarith [hck_hi k]⟩
          ⟨by rw [hgz]; linarith [ht.1], by rw [hgz]; linarith [ht.2, hck_hi k]⟩ hstay
      rw [hEq]; exact hψt_box k u hu t ht
    -- Build `C_pert, K_supp_box ⊆ O5` from `exists_small_collar_twist_5d` BEFORE picking `v_tw`!
    obtain ⟨C_pert, K_supp_box, hCpert_pos, hKsupp_cpt, hKsupp_O5, _, htwist_v⟩ :=
      exists_small_collar_twist_5d hg hr_int (hK₀_cpt.union hKtw_cpt) hXs_van
        hΦs0 hΦs_add hΦs_sm hΦs_curve hΦs_deriv hr_pos hW_open hO5_open hXs_g
        (hψt_sm k) (hψts_sm k) (hψt_f k) (u₀_k k) (hρk_pos k) (hψt_u k) hflow_box_s
    -- Wall-barrier tolerance `ε_wall > 0` on compact `K_supp_box`!
    obtain ⟨ε_wall, hεwall_pos, hεwall_pres⟩ :=
      wall_barrier_preserved_of_small_vf_perturbation hr_int hslab_step hδ_le hXun_walls hKsupp_cpt
    have hMg_ex : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ w ∈ K_supp_box, |X_a.lieDeriv g w| ≤ M_g := by
      rcases K_supp_box.eq_empty_or_nonempty with hKe | hKne
      · exact ⟨0, le_rfl, fun _ hw => by rw [hKe] at hw; exact hw.elim⟩
      · obtain ⟨w₀, _, hw₀_max⟩ := hKsupp_cpt.exists_isMaxOn hKne
          (continuous_abs.comp (X_a.contMDiff_lieDeriv hg).continuous).continuousOn
        exact ⟨|X_a.lieDeriv g w₀|, abs_nonneg _, fun w hw => hw₀_max hw⟩
    obtain ⟨M_g, hMg_nn, hMg_le⟩ := hMg_ex
    -- Compute `δ_prev > 0` keeping previously separated pieces disjoint!
    let Q_prev : Set (CappedInterior U) := ⋃ j : {j : Fin N // j.1 < step}, β (jOf j.1) '' D_k j.1
    have hQprev_cpt : IsCompact Q_prev :=
      isCompact_iUnion fun j => (hDk_cpt j.1).image_of_continuousOn
        ((hβ_sm (jOf j.1)).continuousOn.mono (hDk_sub j.1))
    have hQprev_lvl : ∀ w ∈ Q_prev, g w = c₂ := by
      rintro w hw; rcases Set.mem_iUnion.mp hw with ⟨j, y, hy, rfl⟩; exact hβ_lvl (jOf j.1) y (hDk_sub j.1 hy)
    have hQprev_O3 : Q_prev ⊆ O3 := by
      rintro w hw; rcases Set.mem_iUnion.mp hw with ⟨j, y, hy, rfl⟩; exact hDk_O3 j.1 y hy
    let K_prev : Set (CappedInterior U) := Φ₀ (c_k k + r_ht - c₂) '' Q_prev
    have hKprev_cpt : IsCompact K_prev := hQprev_cpt.image (hΦ₀_time_sm _).continuous
    let A_k : Set (CappedInterior U) := Φ_s (c_k k - r_ht - c₁) '' K₁
    have hAk_cpt : IsCompact A_k := hK₁_cpt.image (hΦs_time_sm _).continuous
    have hdisj_Ak : Disjoint (Φ_s (2 * r_ht) '' A_k) K_prev := by
      rw [Set.disjoint_left]
      rintro z ⟨_, ⟨x, hxK₁, rfl⟩, rfl⟩ ⟨w, hwQ, hw_eq⟩
      have hgx : g x = c₁ := hK₁_lvl x hxK₁
      have hgw : g w = c₂ := hQprev_lvl w hwQ
      have htr_x := hΦs_trap x (hK₁_O3 hxK₁) (by linarith) (by linarith [hck_lo k, hck_hi k])
        (c₂ - c₁) (by linarith [hck_lo k, hck_hi k]) (by linarith)
      have hgz_lvl : g (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) = c_k k + r_ht := by
        rw [hΦs_add]
        have h1 := (htr_x (2 * r_ht + (c_k k - r_ht - c₁))
          (by rw [Set.uIcc_of_le (by linarith [hck_lo k, hck_hi k])]; exact ⟨by linarith [hck_lo k], by linarith [hck_hi k]⟩)).2.1
        rw [hgx] at h1; linarith
      have h1 : Φ₀ (c₂ - (c_k k + r_ht)) (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) = w := by
        rw [← hw_eq, hΦ₀_add, show c₂ - (c_k k + r_ht) + (c_k k + r_ht - c₂) = 0 by ring, hΦ₀0]
      have hstay_z : ∀ τ ∈ Set.uIcc 0 (c₂ - (c_k k + r_ht)),
          Φ₀ τ (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) ∈ W := by
        intro τ hτ
        rw [← hw_eq, hΦ₀_add]
        have htr_w := hΦ₀_trap w (hQprev_O3 hwQ) (by linarith [hck_lo k, hck_hi k]) (by linarith)
          (c_k k + r_ht - c₂) (by linarith [hck_lo k]) (by linarith [hck_hi k])
        rw [Set.uIcc_of_le (by linarith [hck_hi k])] at hτ
        exact (htr_w (τ + (c_k k + r_ht - c₂))
          (by rw [Set.uIcc_of_ge (by linarith [hck_hi k])]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).2.2
      have h2 : Φ_s (c₂ - (c_k k + r_ht)) (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) =
          Φ₀ (c₂ - (c_k k + r_ht)) (Φ_s (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) :=
        hΦs_eq_Φ₀_above _ _ ⟨by rw [hgz_lvl]; linarith, by rw [hgz_lvl]; linarith [hck_hi k]⟩
          ⟨by rw [hgz_lvl]; linarith [hck_hi k], by rw [hgz_lvl]; linarith⟩ hstay_z
      rw [← h2, hΦs_add, hΦs_add, show c₂ - (c_k k + r_ht) + 2 * r_ht + (c_k k - r_ht - c₁) = c₂ - c₁ by ring] at h1
      rcases Set.mem_iUnion.mp hwQ with ⟨⟨j, hj⟩, hwj⟩
      exact Set.disjoint_left.mp (hdisj_prev j hj) ⟨x, hxK₁, h1⟩ hwj
    let mapNeg : Euc 4 → CappedInterior U := fun u => Φ₀ (-r_ht) ((ψ_t k).symm (joinLastEuc 4 (u, c_k k)))
    let mapPos : Euc 4 → CappedInterior U := fun u => Φ₀ r_ht ((ψ_t k).symm (joinLastEuc 4 (u, c_k k)))
    have hmapNeg_cont : ContinuousOn mapNeg (Metric.closedBall (u₀_k k) (2 * ρ_k k)) :=
      (hΦ₀_time_sm (-r_ht)).continuous.comp_continuousOn
        ((hψts_sm k).continuousOn.comp
          ((joinLastEuc 4).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn (hψt_u k))
    have hmapPos_cont : ContinuousOn mapPos (Metric.ball (u₀_k k) (2 * ρ_k k)) :=
      (hΦ₀_time_sm r_ht).continuous.comp_continuousOn
        ((hψts_sm k).continuousOn.comp
          ((joinLastEuc 4).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun u hu => hψt_u k u (Metric.ball_subset_closedBall hu)))
    let S_in : Set (Euc 4) := {u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) | mapNeg u ∈ A_k}
    have hSin_cpt : IsCompact S_in :=
      (isCompact_closedBall _ _).of_isClosed_subset
        ((hmapNeg_cont.mono (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]))).preimage_isClosed_of_isClosed
          Metric.isClosed_closedBall hAk_cpt.isClosed)
        (fun _ h => h.1)
    let O_good : Set (Euc 4) := Metric.ball (u₀_k k) (2 * ρ_k k) ∩ mapPos ⁻¹' K_prevᶜ
    have hOgood_open : IsOpen O_good :=
      hmapPos_cont.isOpen_inter_preimage Metric.isOpen_ball hKprev_cpt.isClosed.isOpen_compl
    have hSin_sub : S_in ⊆ O_good := by
      intro u hu
      have hu2 : u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k) :=
        Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu.1
      refine ⟨Metric.closedBall_subset_ball (by linarith [hρk_pos k]) hu.1, ?_⟩
      change mapPos u ∉ K_prev
      have hgt : g ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) = c_k k := by
        rw [hψt_f k _ (hψt_u k u hu2), joinLastEuc_last]
      have hstay_m : ∀ τ ∈ Set.uIcc 0 (-r_ht), Φ₀ τ ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) ∈ W := fun τ hτ =>
        (hψt_box k u hu2 τ (Set.uIcc_subset_Icc
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hτ)).1
      have hgm : g (mapNeg u) = c_k k - r_ht := by
        have h1 := flow_height_linear_in_W_5d hg hΦ₀0 hΦ₀_deriv hX₀_g hstay_m
        rw [hgt] at h1; linarith
      have hstay_2r : ∀ τ ∈ Set.uIcc 0 (2 * r_ht), Φ₀ τ (mapNeg u) ∈ W := fun τ hτ => by
        dsimp only [mapNeg]; rw [hΦ₀_add]
        rw [Set.uIcc_of_le (by linarith)] at hτ
        exact (hψt_box k u hu2 (τ + -r_ht) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
      have h2r_eq : Φ_s (2 * r_ht) (mapNeg u) = mapPos u := by
        rw [hΦs_eq_Φ₀_above _ _ ⟨by rw [hgm]; linarith, by rw [hgm]; linarith [hck_hi k]⟩
          ⟨by rw [hgm]; linarith, by rw [hgm]; linarith [hck_hi k]⟩ hstay_2r]
        change Φ₀ (2 * r_ht) (Φ₀ (-r_ht) _) = Φ₀ r_ht _; rw [hΦ₀_add]; congr 1; ring
      rw [← h2r_eq]; exact Set.disjoint_left.mp hdisj_Ak ⟨mapNeg u, hu.2, rfl⟩
    obtain ⟨δ_prev, hδprev_pos, hδprev_sub⟩ := hSin_cpt.exists_thickening_subset_open hOgood_open hSin_sub
    -- Sard / measure-zero small translation `v_tw` ALSO respecting `ε_wall / ((M_g + 1) * C_pert)`!
    let u₁ : Set (Euc m₂) := UB (jOf k) ∩ (fun y => Φ₀ (c_k k - c₂) (β (jOf k) y)) ⁻¹' (ψ_t k).source
    let f₁ : Euc m₂ → Euc 4 := fun y => (splitLastEuc 4 ((ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)))).1
    have hf₁_diff : DifferentiableOn ℝ f₁ u₁ :=
      (((contDiff_fst.comp (splitLastEuc 4).contDiff).contMDiff.comp_contMDiffOn
        ((hψt_sm k).comp ((hΦ₀_time_sm (c_k k - c₂)).comp_contMDiffOn
          ((hβ_sm (jOf k)).mono Set.inter_subset_left)) (fun _ hy => hy.2))).contDiffOn).differentiableOn (by simp)
    let u₂ : Fin A_cnt → Set (Euc m₁) := fun i => UA i ∩ (fun x => Φ_s (c_k k - c₁) (α i x)) ⁻¹' (ψ_t k).source
    let f₂ : Fin A_cnt → Euc m₁ → Euc 4 := fun i x => (splitLastEuc 4 ((ψ_t k) (Φ_s (c_k k - c₁) (α i x)))).1
    have hf₂_diff : ∀ i : Fin A_cnt, DifferentiableOn ℝ (f₂ i) (u₂ i) := fun i =>
      (((contDiff_fst.comp (splitLastEuc 4).contDiff).contMDiff.comp_contMDiffOn
        ((hψt_sm k).comp ((hΦs_time_sm (c_k k - c₁)).comp_contMDiffOn
          ((hα_sm i).mono Set.inter_subset_left)) (fun _ hx => hx.2))).contDiffOn).differentiableOn (by simp)
    let ε_tw : ℝ := min (min (ρ_k k / 4) δ_prev) (ε_wall / ((M_g + 1) * C_pert))
    have hεtw_pos : 0 < ε_tw :=
      lt_min (lt_min (by linarith [hρk_pos k]) hδprev_pos) (div_pos hεwall_pos (by positivity))
    obtain ⟨w_tw, hw_norm, hw_disj⟩ :=
      exists_small_translation_disjoint_fin_of_sum_lt (by omega : m₂ + m₁ < 4) hf₁_diff hf₂_diff hεtw_pos
    let v_tw : Euc 4 := -w_tw
    have hv_lt_ρ4 : ‖v_tw‖ < ρ_k k / 4 := by
      simpa [v_tw, norm_neg] using lt_of_lt_of_le hw_norm ((min_le_left _ _).trans (min_le_left _ _))
    have hv_lt_δ : ‖v_tw‖ < δ_prev := by
      simpa [v_tw, norm_neg] using lt_of_lt_of_le hw_norm ((min_le_left _ _).trans (min_le_right _ _))
    have hv_lt_wall : ‖v_tw‖ < ε_wall / ((M_g + 1) * C_pert) := by
      simpa [v_tw, norm_neg] using lt_of_lt_of_le hw_norm (min_le_right _ _)
    obtain ⟨Y_tw, Φ_n, W_sp, hYtw_van, hYtw_band, hYtw_g, hYtw_r,
      hΦn0, hΦn_add, hΦn_sm, hΦn_curve, hΦn_deriv, hWsp_disp, hWsp_out, hWsp_trans,
      hmono_in, hmono_out⟩ := htwist_v v_tw
    let Y_next : SmoothVectorField 5 (CappedInterior U) := Y_s.add Y_tw
    have hYnext_van : ∀ w ∉ K_tw ∪ K_supp_box, Y_next.toFun w = 0 := fun w hw => by
      change Y_s.toFun w + Y_tw.toFun w = 0
      rw [hYs_van w (fun h => hw (Or.inl h)), hYtw_van w (fun h => hw (Or.inr h)), add_zero]
    have hYnext_band : ∀ w : CappedInterior U,
        (∀ j : Fin N, j.1 < step + 1 → g w ∉ Set.Ioo (c_k j - r_ht / 2) (c_k j + r_ht / 2)) →
        Y_next.toFun w = 0 := fun w hw => by
      change Y_s.toFun w + Y_tw.toFun w = 0
      rw [hYs_band w (fun j hj => hw j (Nat.lt_succ_of_lt hj)), hYtw_band w (hw k (Nat.lt_succ_self step)), add_zero]
    have hYnext_g : ∀ w : CappedInterior U, Y_next.lieDeriv g w = 0 := fun w => by
      rw [SmoothVectorField.lieDeriv_add, hYs_g w, hYtw_g w, add_zero]
    -- Wall-sign preservation for `X_un_next`!
    let Y_un_tw : SmoothVectorField 5 (CappedInterior U) :=
      Y_tw.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg)
    have hXun_next_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s
        (X_a.add (Y_next.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))) := by
      have hstep_walls := hεwall_pres Y_un_tw
        (fun w hw => by change X_a.lieDeriv g w • Y_tw.toFun w = 0; rw [hYtw_van w hw, smul_zero])
        (fun w hw => by
          dsimp only [Y_un_tw]; rw [SmoothVectorField.lieDeriv_smul, abs_mul]
          have h1 := hMg_le w hw; have h2 := hYtw_r w
          have h3 : (M_g + 1) * (C_pert * ‖v_tw‖) < ε_wall := by
            have h4 : 0 < (M_g + 1) * C_pert := by positivity
            have h5 := (lt_div_iff₀ h4).mp hv_lt_wall
            linarith
          nlinarith [abs_nonneg (Y_tw.lieDeriv (r_sm ∘ Subtype.val) w), norm_nonneg v_tw])
      have hEq : ∀ w, (X_a.add (Y_next.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))).lieDeriv
          (r_sm ∘ Subtype.val) w = (X_un.add Y_un_tw).lieDeriv (r_sm ∘ Subtype.val) w := fun w => by
        dsimp only [X_un, Y_un_tw, Y_next]
        rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_add,
          SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul,
          SmoothVectorField.lieDeriv_smul]
        ring
      exact ⟨fun j w hw => by rw [hEq w]; exact hstep_walls.1 j w hw,
        fun j w hw => by rw [hEq w]; exact hstep_walls.2 j w hw⟩
    -- Notice `(X₀.add Y_next)` has the exact same vector values as `(X_s.add Y_tw)`!
    have hXnext_eq : ∀ w, (X₀.add Y_next).toFun w = (X_s.add Y_tw).toFun w := fun w => by
      change X₀.toFun w + (Y_s.toFun w + Y_tw.toFun w) = (X₀.toFun w + Y_s.toFun w) + Y_tw.toFun w
      rw [add_assoc]
    have hXnext_lie : ∀ (h : CappedInterior U → ℝ) (w : CappedInterior U),
        (X₀.add Y_next).lieDeriv h w = (X_s.add Y_tw).lieDeriv h w := fun h w => by
      change mfderivReal 5 h w ((X₀.add Y_next).toFun w) = _; rw [hXnext_eq w]; rfl
    have hXnext_g : ∀ w ∈ W, (X₀.add Y_next).lieDeriv g w = 1 := fun w hw => by
      rw [SmoothVectorField.lieDeriv_add, hX₀_g w hw, hYnext_g w, add_zero]
    have hXnext_walls_W := hwalls_of_un Y_next hXun_next_walls
    have hΦn_curve' : ∀ w, (X₀.add Y_next).IsIntegralCurve (fun t => Φ_n t w) Set.univ := fun w => by
      refine ⟨(hΦn_curve w).1, fun t ht e he hmem => ?_⟩
      have hd := (hΦn_curve w).2 t ht e he hmem
      have hcv : chartVec e (X₀.add Y_next).toFun (e (Φ_n t w)) =
          chartVec e (X_s.add Y_tw).toFun (e (Φ_n t w)) := by
        unfold chartVec; rw [e.left_inv hmem, hXnext_eq]
      rwa [hcv]
    have hΦn_deriv' : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
        ∀ t w, HasDerivAt (fun τ => h (Φ_n τ w)) ((X₀.add Y_next).lieDeriv h (Φ_n t w)) t :=
      fun h hh t w => by rw [hXnext_lie h]; exact hΦn_deriv h hh t w
    have hΦn_trap : ∀ z ∈ O3, a ≤ g z → g z ≤ b → ∀ t : ℝ, a ≤ g z + t → g z + t ≤ b →
        ∀ τ ∈ Set.uIcc 0 t, Φ_n τ z ∈ O5 ∧ g (Φ_n τ z) = g z + τ ∧ Φ_n τ z ∈ W :=
      fun z hz h1 h2 t h3 h4 =>
        wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦn0 hΦn_add hΦn_sm hΦn_deriv'
          hW_open hXnext_g hXnext_walls_W hB5_W hz ⟨h1, h2⟩ ⟨h3, h4⟩
    -- Factor `Φ_n (c₂ - c₁) x` across collar `k` for every `x ∈ K₁ ⊆ O3`!
    have hΦn_factor : ∀ x ∈ K₁,
        Φ_n (c₂ - c₁) x = Φ₀ (c₂ - (c_k k + r_ht)) (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) := by
      intro x hxK₁
      have hgx : g x = c₁ := hK₁_lvl x hxK₁
      have hstay_s : ∀ τ ∈ Set.uIcc 0 (c_k k - r_ht - c₁), Φ_s τ x ∈ W := fun τ hτ =>
        (hΦs_trap x (hK₁_O3 hxK₁) (by linarith) (by linarith [hck_lo k, hck_hi k])
          (c_k k - r_ht - c₁) (by linarith [hck_lo k]) (by linarith [hck_hi k]) τ hτ).2.2
      have hbot : Φ_n (c_k k - r_ht - c₁) x = Φ_s (c_k k - r_ht - c₁) x :=
        flow_eq_of_vf_eq_on_Ioo_local_5d (p_lo := a) (q_hi := c_k k - r_ht / 2)
          hg hΦs0 hΦn0 hΦs_sm.continuous hΦs_curve hΦn_curve' hΦs_deriv
          hW_open hXs_g (fun z _ hz => by
            rw [hXnext_eq z]; change X_s.toFun z + Y_tw.toFun z = X_s.toFun z
            rw [hYtw_band z (fun h => by linarith [hz.2, h.1]), add_zero])
          ⟨by rw [hgx]; linarith, by rw [hgx]; linarith [hck_lo k]⟩
          ⟨by rw [hgx]; linarith [hck_lo k], by rw [hgx]; linarith⟩ hstay_s
      have htr_n := hΦn_trap x (hK₁_O3 hxK₁) (by linarith) (by linarith [hck_lo k, hck_hi k])
        (c₂ - c₁) (by linarith [hck_lo k, hck_hi k]) (by linarith)
      have hgm1 : g (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) = c_k k + r_ht := by
        rw [← hbot, hΦn_add]
        have h1 := (htr_n (2 * r_ht + (c_k k - r_ht - c₁))
          (by rw [Set.uIcc_of_le (by linarith [hck_lo k, hck_hi k])]; exact ⟨by linarith [hck_lo k], by linarith [hck_hi k]⟩)).2.1
        rw [hgx] at h1; linarith
      have hstay_top : ∀ τ ∈ Set.uIcc 0 (c₂ - (c_k k + r_ht)),
          Φ_n τ (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) ∈ W := fun τ hτ => by
        rw [← hbot, hΦn_add, hΦn_add]
        rw [Set.uIcc_of_le (by linarith [hck_hi k])] at hτ
        exact (htr_n (τ + 2 * r_ht + (c_k k - r_ht - c₁))
          (by rw [Set.uIcc_of_le (by linarith [hck_lo k, hck_hi k])]; exact ⟨by linarith [hτ.1, hck_lo k], by linarith [hτ.2]⟩)).2.2
      have htop : Φ₀ (c₂ - (c_k k + r_ht)) (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) =
          Φ_n (c₂ - (c_k k + r_ht)) (Φ_n (2 * r_ht) (Φ_s (c_k k - r_ht - c₁) x)) :=
        flow_eq_of_vf_eq_on_Ioo_local_5d (p_lo := c_k k + r_ht / 2) (q_hi := b)
          hg hΦn0 hΦ₀0 hΦn_sm.continuous hΦn_curve' hΦ₀_curve hΦn_deriv'
          hW_open hXnext_g (fun z _ hz => by
            rw [hXnext_eq z]; change X₀.toFun z = X_s.toFun z + Y_tw.toFun z
            rw [hYtw_band z (fun h => by linarith [hz.1, h.2]), add_zero, hXs_above z ⟨by linarith [hz.1], hz.2⟩])
          ⟨by rw [hgm1]; linarith, by rw [hgm1]; linarith [hck_hi k]⟩
          ⟨by rw [hgm1]; linarith [hck_hi k], by rw [hgm1]; linarith⟩ hstay_top
      rw [htop, ← hbot, hΦn_add, hΦn_add]; congr 1; ring
    have hmapNeg_eq_s : ∀ u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2),
        Φ_s (-r_ht) ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) = mapNeg u := fun u hu => by
      have hu2 : u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k) :=
        Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu
      have hgt : g ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) = c_k k := by
        rw [hψt_f k _ (hψt_u k u hu2), joinLastEuc_last]
      exact hΦs_eq_Φ₀_above _ _ ⟨by rw [hgt]; linarith, by rw [hgt]; linarith [hck_hi k]⟩
        ⟨by rw [hgt]; linarith, by rw [hgt]; linarith [hck_hi k]⟩
        (fun τ hτ => (hψt_box k u hu2 τ (Set.uIcc_subset_Icc
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hτ)).1)
    have hmapPos_eq_s : ∀ u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2),
        Φ_s r_ht ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) = mapPos u := fun u hu => by
      have hu2 : u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k) :=
        Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu
      have hgt : g ((ψ_t k).symm (joinLastEuc 4 (u, c_k k))) = c_k k := by
        rw [hψt_f k _ (hψt_u k u hu2), joinLastEuc_last]
      exact hΦs_eq_Φ₀_above _ _ ⟨by rw [hgt]; linarith, by rw [hgt]; linarith [hck_hi k]⟩
        ⟨by rw [hgt]; linarith, by rw [hgt]; linarith [hck_hi k]⟩
        (fun τ hτ => (hψt_box k u hu2 τ (Set.uIcc_subset_Icc
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hτ)).1)
    -- Verify disjointness for all `j < step + 1`!
    have hdisj_next : ∀ j : Fin N, j.1 < step + 1 →
        Disjoint (Φ_n (c₂ - c₁) '' K₁) (β (jOf j) '' D_k j) := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · rw [Set.disjoint_left]
        rintro w ⟨x, hxK₁, rfl⟩ hwj
        have hwQ : Φ_n (c₂ - c₁) x ∈ Q_prev := Set.mem_iUnion.mpr ⟨⟨j, hj_lt⟩, hwj⟩
        have hfac := hΦn_factor x hxK₁
        let z : CappedInterior U := Φ_s (c_k k - r_ht - c₁) x
        have hz_Ak : z ∈ A_k := ⟨x, hxK₁, rfl⟩
        have hgz : g z = c_k k - r_ht := by
          have h1 := (hΦs_trap x (hK₁_O3 hxK₁) (by linarith [hK₁_lvl x hxK₁])
            (by linarith [hK₁_lvl x hxK₁, hck_lo k, hck_hi k])
            (c_k k - r_ht - c₁) (by linarith [hK₁_lvl x hxK₁, hck_lo k])
            (by linarith [hK₁_lvl x hxK₁, hck_hi k]) (c_k k - r_ht - c₁) Set.right_mem_uIcc).2.1
          rw [hK₁_lvl x hxK₁] at h1; linarith
        have h2r_in_Kprev : Φ_n (2 * r_ht) z ∈ K_prev := by
          refine ⟨Φ_n (c₂ - c₁) x, hwQ, ?_⟩
          rw [hfac, hΦ₀_add, show c_k k + r_ht - c₂ + (c₂ - (c_k k + r_ht)) = 0 by ring, hΦ₀0]
        by_cases hex_u : ∃ u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2), z = mapNeg u
        · rcases hex_u with ⟨u, hu, hz_eq⟩
          have hu_Sin : u ∈ S_in := ⟨hu, hz_eq ▸ hz_Ak⟩
          have hW_mem : W_sp.flow 1 u ∈ O_good := by
            apply hδprev_sub; rw [Metric.mem_thickening_iff]
            refine ⟨u, hu_Sin, ?_⟩
            rw [dist_eq_norm]
            exact lt_of_le_of_lt (by simpa using hWsp_disp 1 u) hv_lt_δ
          have hmono := hmono_in u hu
          rw [hmapNeg_eq_s u hu, ← hz_eq, hmapPos_eq_s (W_sp.flow 1 u) (by
            by_contra hnot; have h1 := hWsp_out (-1) (W_sp.flow 1 u) hnot
            rw [W_sp.flow_add, neg_add_cancel, W_sp.flow_zero] at h1; exact hnot (h1 ▸ hu))] at hmono
          rw [hmono] at h2r_in_Kprev; exact hW_mem.2 h2r_in_Kprev
        · push Not at hex_u
          have hstay_col : ∀ τ ∈ Set.Ioo (-(r_ht / 2)) (2 * r_ht + r_ht / 2), Φ_s τ z ∈ W := by
            intro τ hτ
            dsimp only [z]; rw [hΦs_add]
            have htr := hΦs_trap x (hK₁_O3 hxK₁) (by linarith [hK₁_lvl x hxK₁])
              (by linarith [hK₁_lvl x hxK₁, hck_lo k, hck_hi k])
              (c₂ - c₁) (by linarith [hK₁_lvl x hxK₁, hck_lo k, hck_hi k]) (by linarith [hK₁_lvl x hxK₁])
            exact (htr (τ + (c_k k - r_ht - c₁))
              (by rw [Set.uIcc_of_le (by linarith [hck_lo k, hck_hi k])]; exact ⟨by linarith [hτ.1, hck_lo k], by linarith [hτ.2, hck_hi k]⟩)).2.2
          have hmono := hmono_out z hgz hstay_col fun u hu hEq =>
            hex_u u hu (by rw [← hmapNeg_eq_s u hu]; exact hEq)
          rw [hmono] at h2r_in_Kprev
          exact Set.disjoint_left.mp hdisj_Ak ⟨z, hz_Ak, rfl⟩ h2r_in_Kprev
      · have hjk : j = k := Fin.ext hj_eq; subst hjk
        rw [Set.disjoint_left]
        rintro _ ⟨x, hxK₁, rfl⟩ ⟨y, hyD, hy_eq⟩
        rcases Set.mem_iUnion.mp hxK₁ with ⟨i, x₀, hx₀KA, rfl⟩
        have hfac := hΦn_factor (α i x₀) hxK₁
        let z : CappedInterior U := Φ_s (c_k k - r_ht - c₁) (α i x₀)
        have hgz : g z = c_k k - r_ht := by
          have h1 := (hΦs_trap (α i x₀) (hα_O3 i x₀ hx₀KA) (by linarith [hα_lvl i x₀ (hKA_sub i hx₀KA)])
            (by linarith [hα_lvl i x₀ (hKA_sub i hx₀KA), hck_lo k, hck_hi k])
            (c_k k - r_ht - c₁) (by linarith [hα_lvl i x₀ (hKA_sub i hx₀KA), hck_lo k])
            (by linarith [hα_lvl i x₀ (hKA_sub i hx₀KA), hck_hi k]) (c_k k - r_ht - c₁) Set.right_mem_uIcc).2.1
          rw [hα_lvl i x₀ (hKA_sub i hx₀KA)] at h1; linarith
        have hy_Dprop := hψt_D k y hyD
        let u_y : Euc 4 := f₁ y
        have huy_ball4 : dist u_y (u₀_k k) ≤ ρ_k k / 4 := hy_Dprop.2
        have huy_tgt : joinLastEuc 4 (u_y, c_k k) ∈ (ψ_t k).target :=
          hψt_u k u_y (Metric.mem_closedBall.mpr (by linarith [hρk_pos k]))
        have hβy_ck : g (Φ₀ (c_k k - c₂) (β (jOf k) y)) = c_k k := by
          have hgy := hβ_lvl (jOf k) y (hDk_sub k hyD)
          have h1 := (hΦ₀_trap (β (jOf k) y) (hDk_O3 k y hyD)
            (by linarith [hck_lo k, hck_hi k]) (by linarith)
            (c_k k - c₂) (by linarith [hck_lo k]) (by linarith [hck_hi k])
            (c_k k - c₂) Set.right_mem_uIcc).2.1
          rw [hgy] at h1; linarith
        have hψ_mid_y : (ψ_t k).symm (joinLastEuc 4 (u_y, c_k k)) = Φ₀ (c_k k - c₂) (β (jOf k) y) := by
          have hsnd : (splitLastEuc 4 ((ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)))).2 = c_k k := by
            rw [splitLastEuc_snd]
            have h1 := hψt_f k _ ((ψ_t k).map_source hy_Dprop.1)
            rw [(ψ_t k).left_inv hy_Dprop.1, hβy_ck] at h1; exact h1.symm
          have hjoin : joinLastEuc 4 (u_y, c_k k) = (ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y)) := by
            rw [show (u_y, c_k k) = splitLastEuc 4 ((ψ_t k) (Φ₀ (c_k k - c₂) (β (jOf k) y))) from
              Prod.ext rfl hsnd.symm, joinLastEuc_splitLastEuc]
          rw [hjoin, (ψ_t k).left_inv hy_Dprop.1]
        have h2r_eq_pos : Φ_n (2 * r_ht) z = mapPos u_y := by
          have h1 : Φ₀ (c_k k + r_ht - c₂) (Φ_n (c₂ - c₁) (α i x₀)) = Φ_n (2 * r_ht) z := by
            rw [hfac, hΦ₀_add, show c_k k + r_ht - c₂ + (c₂ - (c_k k + r_ht)) = 0 by ring, hΦ₀0]
          rw [← h1, ← hy_eq]; dsimp only [mapPos]; rw [hψ_mid_y, hΦ₀_add]; congr 1; ring
        let u_x : Euc 4 := u_y - v_tw
        have hux_ball2 : u_x ∈ Metric.closedBall (u₀_k k) (ρ_k k / 2) := by
          rw [Metric.mem_closedBall]
          have h1 : dist u_x u_y = ‖v_tw‖ := by rw [dist_eq_norm]; simp [u_x]
          linarith [dist_triangle u_x u_y (u₀_k k)]
        have hux_ball32 : u_x ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) :=
          Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hux_ball2
        have hWsp_ux : W_sp.flow 1 u_x = u_y := by
          rw [hWsp_trans (by linarith [hρk_pos k]) 1 ⟨zero_le_one, le_rfl⟩ u_x hux_ball2, one_smul]
          dsimp [u_x]; abel
        have hmono_ux : Φ_n (2 * r_ht) (mapNeg u_x) = mapPos u_y := by
          have hm := hmono_in u_x hux_ball32
          rw [hmapNeg_eq_s u_x hux_ball32, hWsp_ux, hmapPos_eq_s u_y
            (Metric.mem_closedBall.mpr (by linarith [hρk_pos k]))] at hm
          exact hm
        have hz_eq_neg : z = mapNeg u_x := by
          have h1 := congrArg (Φ_n (-(2 * r_ht))) (h2r_eq_pos.trans hmono_ux.symm)
          simpa [hΦn_add, hΦn0] using h1
        have hΦs_ck_eq : Φ_s (c_k k - c₁) (α i x₀) = (ψ_t k).symm (joinLastEuc 4 (u_x, c_k k)) := by
          have h1 : Φ_s r_ht z = Φ_s (c_k k - c₁) (α i x₀) := by
            dsimp only [z]; rw [hΦs_add]; congr 1; ring
          rw [← h1, hz_eq_neg, ← hmapNeg_eq_s u_x hux_ball32, hΦs_add, add_neg_cancel, hΦs0]
        have hux_tgt : joinLastEuc 4 (u_x, c_k k) ∈ (ψ_t k).target :=
          hψt_u k u_x (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hux_ball2)
        have hx₀_u₂ : x₀ ∈ u₂ i := ⟨hKA_sub i hx₀KA, by
          change Φ_s (c_k k - c₁) (α i x₀) ∈ (ψ_t k).source
          rw [hΦs_ck_eq]; exact (ψ_t k).map_target hux_tgt⟩
        have hf₂_eq : f₂ i x₀ = u_x := by
          dsimp only [f₂]; rw [hΦs_ck_eq, (ψ_t k).right_inv hux_tgt, splitLastEuc_joinLastEuc]
        have hcoll : f₁ y + w_tw = f₂ i x₀ := by
          rw [hf₂_eq]; change u_y + w_tw = u_y - (-w_tw); abel
        exact Set.disjoint_left.mp (hw_disj i) ⟨y, ⟨hDk_sub k hyD, hy_Dprop.1⟩, hcoll⟩ ⟨x₀, hx₀_u₂, rfl⟩
    refine ⟨Y_next, K_tw ∪ K_supp_box, Φ_n, hKtw_cpt.union hKsupp_cpt, Set.union_subset hKtw_O5 hKsupp_O5,
      hYnext_van, hYnext_band, hYnext_g, hXun_next_walls,
      hΦn0, hΦn_add, hΦn_sm, hΦn_curve', hΦn_deriv', hdisj_next⟩

set_option maxHeartbeats 1000000 in
omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Wall-Sign-Preserving Separation Flow in a Compact 5-Slab Block**:
Given a global wall-trapped vector field `X_a` on `CappedInterior U`, its scalar normalization `X₀`
on open `W ⊇ B5 ∩ {a ≤ g ≤ b}`, and two low-dimensional smooth compact sphere/patch families `α`
at height `c₁` (inside `O3`) and `β` at height `c₂` (inside `O1` or `O3`) with `m₁ + m₂ < 4`:
constructs a smooth perturbation `Y_tot` supported in a compact `K_tw ⊆ O5 ∩ {c₁ + r_buf < g < c₂ - r_buf}`
with `Y_tot.lieDeriv g = 0` everywhere such that:
1. `X_sep := X₀.add Y_tot` has global flow `Φ_sep` separating `Φ_sep (c₂ - c₁) '' (⋃ α_i(KA_i))`
   from `⋃ β_j(KB_j)`, AND
2. **`X_new := X_a.add (Y_tot.smul (X_a.lieDeriv g) ...)`** STILL satisfies
   `HasAlternatingWallSigns r_sm slabCut δ_wall s X_new`, `X_new.lieDeriv g = X_a.lieDeriv g`, and
   `X_new = X_a` outside `K_tw`! -/
theorem exists_wall_preserving_separating_flow_5d
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k)
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {s : Bool} {lo3 : Option ℕ} {hi3 : ℕ}
    {m₁ m₂ A_cnt B_cnt : ℕ} (hdim : m₁ + m₂ < 4)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_a : SmoothVectorField 5 (CappedInterior U)}
    (hXa_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_a)
    {X₀ : SmoothVectorField 5 (CappedInterior U)} {K₀ : Set (CappedInterior U)}
    (hK₀_cpt : IsCompact K₀) (hX₀_van : ∀ w ∉ K₀, X₀.toFun w = 0)
    {Φ₀ : ℝ → CappedInterior U → CappedInterior U}
    (hΦ₀0 : ∀ w, Φ₀ 0 w = w)
    (hΦ₀_add : ∀ t₁ t₂ w, Φ₀ t₁ (Φ₀ t₂ w) = Φ₀ (t₁ + t₂) w)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ w, X₀.IsIntegralCurve (fun t => Φ₀ t w) Set.univ)
    (hΦ₀_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t w, HasDerivAt (fun τ => h (Φ₀ τ w)) (X₀.lieDeriv h (Φ₀ t w)) t)
    {a c₁ c₂ b : ℝ} (ha_c₁ : a < c₁) (hc₁_c₂ : c₁ < c₂) (hc₂_b : c₂ < b)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hB5_W : {w : CappedInterior U |
      w ∈ closedWallWindow r_sm slabCut (expandLo lo3) (hi3 + 1) ∧ a ≤ g w ∧ g w ≤ b} ⊆ W)
    (hX₀_col : ∀ w ∈ W, X₀.toFun w = (X_a.lieDeriv g w)⁻¹ • X_a.toFun w)
    (hXa_pos_W : ∀ w ∈ W, 0 < X_a.lieDeriv g w)
    {α : Fin A_cnt → Euc m₁ → CappedInterior U} {KA UA : Fin A_cnt → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i))
    (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc 5)) ∞ (α i) (UA i))
    (hα_lvl : ∀ i, ∀ x ∈ UA i, g (α i x) = c₁)
    (hα_O3 : ∀ i, ∀ x ∈ KA i, α i x ∈ openWallWindow r_sm slabCut lo3 hi3)
    {β : Fin B_cnt → Euc m₂ → CappedInterior U} {KB UB : Fin B_cnt → Set (Euc m₂)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j))
    (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc 5)) ∞ (β j) (UB j))
    (hβ_lvl : ∀ j, ∀ y ∈ UB j, g (β j y) = c₂)
    (hβ_O1 : ∀ j, ∀ y ∈ KB j, Φ₀ ((c₁ + c₂) / 2 - c₂) (β j y) ∈ openWallWindow r_sm slabCut lo3 hi3 ∧
      β j y ∈ openWallWindow r_sm slabCut lo3 hi3) :
    ∃ (Y_tot : SmoothVectorField 5 (CappedInterior U)) (K_tw : Set (CappedInterior U))
      (Φ_sep : ℝ → CappedInterior U → CappedInterior U) (r_buf : ℝ),
      let X_sep := X₀.add Y_tot
      let X_new := X_a.add (Y_tot.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))
      0 < r_buf ∧ r_buf < (c₂ - c₁) / 2 ∧
      IsCompact K_tw ∧
      K_tw ⊆ openWallWindow r_sm slabCut (expandLo lo3) (hi3 + 1) ∧
      (∀ w ∉ K_tw, Y_tot.toFun w = 0) ∧
      (∀ w : CappedInterior U, g w ∉ Set.Ioo (c₁ + r_buf) (c₂ - r_buf) → Y_tot.toFun w = 0) ∧
      (∀ w : CappedInterior U, Y_tot.lieDeriv g w = 0) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall s X_new ∧
      (∀ w, Φ_sep 0 w = w) ∧
      (∀ t₁ t₂ w, Φ_sep t₁ (Φ_sep t₂ w) = Φ_sep (t₁ + t₂) w) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_sep) ∧
      (∀ w, X_sep.IsIntegralCurve (fun t => Φ_sep t w) Set.univ) ∧
      (∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
        ∀ t w, HasDerivAt (fun τ => h (Φ_sep τ w)) (X_sep.lieDeriv h (Φ_sep t w)) t) ∧
      Disjoint (Φ_sep (c₂ - c₁) '' (⋃ i : Fin A_cnt, α i '' KA i))
        (⋃ j : Fin B_cnt, β j '' KB j) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  let O3 : Set (CappedInterior U) := openWallWindow r_sm slabCut lo3 hi3
  let O5 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo lo3) (hi3 + 1)
  have hO3_open : IsOpen O3 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hX₀_g : ∀ w ∈ W, X₀.lieDeriv g w = 1 := fun w hw => by
    change mfderivReal 5 g w (X₀.toFun w) = 1
    rw [hX₀_col w hw, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hXa_pos_W w hw).ne'
  have hX₀_walls_W :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X₀.lieDeriv (r_sm ∘ Subtype.val) w
        else X₀.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X₀.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X₀.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hlie : ∀ w ∈ W, X₀.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_a.lieDeriv g w)⁻¹ * X_a.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X₀.toFun w) = _
      rw [hX₀_col w hw, map_smul, smul_eq_mul]; rfl
    constructor
    · intro k w hw hwall; rw [hlie w hw]
      have hinv := inv_pos.mpr (hXa_pos_W w hw); have h1 := hXa_walls.1 k w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro k w hw hwall; rw [hlie w hw]
      have hinv := inv_pos.mpr (hXa_pos_W w hw); have h1 := hXa_walls.2 k w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  have hΦ₀_time_sm : ∀ t : ℝ, ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (Φ₀ t) := fun t =>
    hΦ₀_sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ₀_trap : ∀ z ∈ O3, a ≤ g z → g z ≤ b → ∀ t : ℝ, a ≤ g z + t → g z + t ≤ b →
      ∀ τ ∈ Set.uIcc 0 t, Φ₀ τ z ∈ O5 ∧ g (Φ₀ τ z) = g z + τ ∧ Φ₀ τ z ∈ W :=
    fun z hz h1 h2 t h3 h4 =>
      wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_deriv
        hW_open hX₀_g hX₀_walls_W hB5_W hz ⟨h1, h2⟩ ⟨h3, h4⟩
  let c_mid : ℝ := (c₁ + c₂) / 2
  have hreg_on_W : ∀ w ∈ W, ¬ IsCriticalPt 5 g w := fun w hw hc => by
    have h0 : X₀.lieDeriv g w = 0 := by
      change mfderivReal 5 g w (X₀.toFun w) = 0; rw [← mfderivReal_eq_zero_iff 5] at hc; rw [hc]; rfl
    linarith [hX₀_g w hw]
  -- Step 1: Cover `⋃ j, β j '' KB j` at `c_mid` by flowboxes whose `closedBall u₀ (2 * ρ)` slice lies in `O3`!
  have hloc_cov : ∀ (j : Fin B_cnt) (y : Euc m₂), y ∈ KB j →
      ∃ (ψ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)) (u₀ : Euc 4) (ρ r_y : ℝ),
        0 < ρ ∧ 0 < r_y ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ ψ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ.symm ψ.target ∧
        (∀ w ∈ ψ.target, g (ψ.symm w) = w (Fin.last 4)) ∧
        (∀ u ∈ Metric.closedBall u₀ (2 * ρ), joinLastEuc 4 (u, c_mid) ∈ ψ.target ∧
          ψ.symm (joinLastEuc 4 (u, c_mid)) ∈ O3) ∧
        Metric.closedBall y r_y ⊆ UB j ∧
        (∀ y' ∈ Metric.closedBall y r_y,
          β j y' ∈ O3 ∧
          Φ₀ (c_mid - c₂) (β j y') ∈ ψ.source ∧
          dist ((splitLastEuc 4 (ψ (Φ₀ (c_mid - c₂) (β j y')))).1) u₀ ≤ ρ / 4) := by
    intro j y hy
    have hyU : y ∈ UB j := hKB_sub j hy
    let z : CappedInterior U := Φ₀ (c_mid - c₂) (β j y)
    have htr := hΦ₀_trap (β j y) (hβ_O1 j y hy).2 (by rw [hβ_lvl j y hyU]; linarith)
      (by rw [hβ_lvl j y hyU]; linarith) (c_mid - c₂)
      (by rw [hβ_lvl j y hyU]; dsimp [c_mid]; linarith)
      (by rw [hβ_lvl j y hyU]; dsimp [c_mid]; linarith) (c_mid - c₂) Set.right_mem_uIcc
    have hgz : g z = c_mid := by have h1 := htr.2.1; rw [hβ_lvl j y hyU] at h1; linarith
    have hzW : z ∈ W := htr.2.2
    have hzO3 : z ∈ O3 := (hβ_O1 j y hy).1
    obtain ⟨ψ, hz_src, hψ_sm, hψs_sm, hψ_f⟩ := exists_smooth_regular_flowbox_chart_5d hg (hreg_on_W z hzW)
    let u₀ : Euc 4 := (splitLastEuc 4 (ψ z)).1
    have hψz_last : (splitLastEuc 4 (ψ z)).2 = c_mid := by
      rw [splitLastEuc_snd]; have h1 := hψ_f (ψ z) (ψ.map_source hz_src); rw [ψ.left_inv hz_src, hgz] at h1; exact h1.symm
    have hjoin_u₀ : joinLastEuc 4 (u₀, c_mid) = ψ z := by
      dsimp only [u₀]; rw [← hψz_last, joinLastEuc_splitLastEuc]
    have hu₀_open : IsOpen {u : Euc 4 | joinLastEuc 4 (u, c_mid) ∈ ψ.target ∩ ψ.symm ⁻¹' O3} :=
      (ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target hO3_open).preimage
        ((joinLastEuc 4).continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.isOpen_iff.mp hu₀_open u₀ (by
      rw [Set.mem_ofPred_eq, hjoin_u₀]
      exact ⟨ψ.map_source hz_src, by change ψ.symm (ψ z) ∈ O3; rw [ψ.left_inv hz_src]; exact hzO3⟩)
    let ρ : ℝ := ρ₂ / 3
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hu_tgt : ∀ u ∈ Metric.closedBall u₀ (2 * ρ),
        joinLastEuc 4 (u, c_mid) ∈ ψ.target ∧ ψ.symm (joinLastEuc 4 (u, c_mid)) ∈ O3 := fun u hu =>
      hρ₂_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by dsimp [ρ]; linarith)))
    let g_y : Euc m₂ → CappedInterior U := fun y' => Φ₀ (c_mid - c₂) (β j y')
    have hgy_cont : ContinuousOn g_y (UB j) :=
      (hΦ₀_time_sm (c_mid - c₂)).continuous.comp_continuousOn (hβ_sm j).continuousOn
    let V_y : Set (Euc m₂) :=
      (UB j ∩ (β j) ⁻¹' O3) ∩
        g_y ⁻¹' (ψ.source ∩ ψ ⁻¹' (splitLastEuc 4 ⁻¹' (Metric.ball u₀ (ρ / 4) ×ˢ Set.univ)))
    have hVy_open : IsOpen V_y := by
      have h1 : IsOpen (UB j ∩ (β j) ⁻¹' O3) := (hβ_sm j).continuousOn.isOpen_inter_preimage (hUB_open j) hO3_open
      have h2 : IsOpen (ψ.source ∩ ψ ⁻¹' (splitLastEuc 4 ⁻¹' (Metric.ball u₀ (ρ / 4) ×ˢ Set.univ))) :=
        ψ.continuousOn.isOpen_inter_preimage ψ.open_source
          ((Metric.isOpen_ball.prod isOpen_univ).preimage (splitLastEuc 4).continuous)
      exact (hgy_cont.mono Set.inter_subset_left).isOpen_inter_preimage h1 h2
    have hy_Vy : y ∈ V_y := ⟨⟨hyU, (hβ_O1 j y hy).2⟩, hz_src,
      by change splitLastEuc 4 (ψ z) ∈ Metric.ball u₀ (ρ / 4) ×ˢ Set.univ
         exact ⟨by simp [u₀, Metric.mem_ball, show 0 < ρ / 4 by linarith], trivial⟩⟩
    obtain ⟨r_b, hrb_pos, hrb_sub⟩ := Metric.isOpen_iff.mp hVy_open y hy_Vy
    let r_y : ℝ := r_b / 2
    have hcb_sub : Metric.closedBall y r_y ⊆ V_y :=
      (Metric.closedBall_subset_ball (by dsimp [r_y]; linarith)).trans hrb_sub
    exact ⟨ψ, u₀, ρ, r_y, hρ_pos, half_pos hrb_pos, hψ_sm, hψs_sm, hψ_f, hu_tgt,
      fun y' hy' => (hcb_sub hy').1.1, fun y' hy' =>
        ⟨(hcb_sub hy').1.2, (hcb_sub hy').2.1, le_of_lt (Metric.mem_ball.mp (hcb_sub hy').2.2.1)⟩⟩
  have hfin_cov_j : ∀ j : Fin B_cnt,
      ∃ (N_j : ℕ) (ψ_j : Fin N_j → OpenPartialHomeomorph (CappedInterior U) (Euc 5))
        (u₀_j : Fin N_j → Euc 4) (ρ_j : Fin N_j → ℝ) (D_j : Fin N_j → Set (Euc m₂)),
        (∀ k, 0 < ρ_j k) ∧ (∀ k, IsCompact (D_j k)) ∧ (∀ k, D_j k ⊆ UB j) ∧
        KB j ⊆ (⋃ k : Fin N_j, D_j k) ∧
        (∀ k, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (ψ_j k) (ψ_j k).source) ∧
        (∀ k, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (ψ_j k).symm (ψ_j k).target) ∧
        (∀ k, ∀ w ∈ (ψ_j k).target, g ((ψ_j k).symm w) = w (Fin.last 4)) ∧
        (∀ k, ∀ u ∈ Metric.closedBall (u₀_j k) (2 * ρ_j k),
          joinLastEuc 4 (u, c_mid) ∈ (ψ_j k).target ∧ (ψ_j k).symm (joinLastEuc 4 (u, c_mid)) ∈ O3) ∧
        (∀ k, ∀ y' ∈ D_j k,
          β j y' ∈ O3 ∧ Φ₀ (c_mid - c₂) (β j y') ∈ (ψ_j k).source ∧
          dist ((splitLastEuc 4 ((ψ_j k) (Φ₀ (c_mid - c₂) (β j y')))).1) (u₀_j k) ≤ ρ_j k / 4) := by
    intro j
    have hcov_ball : KB j ⊆ ⋃ y : KB j, Metric.ball y.1
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y.1 y.2))))) :=
      fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y hy))))).2.1⟩
    obtain ⟨S_j, hSj_cov⟩ := (hKB_cpt j).elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov_ball
    let eS := S_j.equivFin
    let pick : Fin S_j.card → KB j := fun k => (eS.symm k).1
    refine ⟨S_j.card,
      fun k => Classical.choose (hloc_cov j (pick k).1 (pick k).2),
      fun k => Classical.choose (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2)),
      fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))),
      fun k => Metric.closedBall (pick k).1 (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))),
      fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).1,
      fun _ => isCompact_closedBall _ _,
      fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.2.2.1,
      ?_,
      fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.1,
      fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.1,
      fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.1,
      fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.2.1,
      fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick k).1 (pick k).2))))).2.2.2.2.2.2.2⟩
    intro y hy
    rcases Set.mem_iUnion₂.mp (hSj_cov hy) with ⟨y₀, hy₀S, hy_ball⟩
    refine Set.mem_iUnion.mpr ⟨eS ⟨y₀, hy₀S⟩, ?_⟩
    have hp : pick (eS ⟨y₀, hy₀S⟩) = y₀ := by simp [pick]
    rw [hp]; exact Metric.ball_subset_closedBall hy_ball
  choose N_j ψ_j u₀_j ρ_j D_j hρ_j hD_cpt_j hD_sub_j hKB_cov_j hψ_sm_j hψs_sm_j hψ_f_j hu_tgt_j hD_map_j using hfin_cov_j
  let idxEquiv : (Σ j : Fin B_cnt, Fin (N_j j)) ≃ Fin (Fintype.card (Σ j : Fin B_cnt, Fin (N_j j))) :=
    Fintype.equivFin (Σ j : Fin B_cnt, Fin (N_j j))
  let N : ℕ := Fintype.card (Σ j : Fin B_cnt, Fin (N_j j))
  let jOf : Fin N → Fin B_cnt := fun k => (idxEquiv.symm k).1
  let lOf : (k : Fin N) → Fin (N_j (jOf k)) := fun k => (idxEquiv.symm k).2
  let ψ_mid : Fin N → OpenPartialHomeomorph (CappedInterior U) (Euc 5) := fun k => ψ_j (jOf k) (lOf k)
  let u₀_k : Fin N → Euc 4 := fun k => u₀_j (jOf k) (lOf k)
  let ρ_k : Fin N → ℝ := fun k => ρ_j (jOf k) (lOf k)
  let D_k : Fin N → Set (Euc m₂) := fun k => D_j (jOf k) (lOf k)
  have hK₂_sub : (⋃ j : Fin B_cnt, β j '' KB j) ⊆ ⋃ k : Fin N, β (jOf k) '' D_k k := by
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨j, y, hy, rfl⟩
    rcases Set.mem_iUnion.mp (hKB_cov_j j hy) with ⟨l, hl⟩
    let k : Fin N := idxEquiv ⟨j, l⟩
    refine Set.mem_iUnion.mpr ⟨k, y, ?_, ?_⟩
    · have hk := idxEquiv.symm_apply_apply ⟨j, l⟩; change y ∈ D_j (idxEquiv.symm k).1 (idxEquiv.symm k).2; rw [hk]; exact hl
    · have hk := idxEquiv.symm_apply_apply ⟨j, l⟩; change β (idxEquiv.symm k).1 y = β j y; rw [hk]
  -- Step 2: Disjoint collars with spacing `c_k j + 2 * r_ht < c_k k - 3 * r_ht`!
  let Δ : ℝ := c₂ - c₁
  have hΔ_pos : 0 < Δ := sub_pos.mpr hc₁_c₂
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let r_ht : ℝ := Δ / (16 * (N + 1 : ℝ))
  have hr_pos : 0 < r_ht := by dsimp [r_ht]; positivity
  let r_buf : ℝ := Δ / (4 * (N + 1 : ℝ))
  have hrbuf_pos : 0 < r_buf := by dsimp [r_buf]; positivity
  have hrbuf_lt : r_buf < (c₂ - c₁) / 2 := by
    dsimp [r_buf, Δ]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    nlinarith
  let c_k : Fin N → ℝ := fun k => c₁ + (Δ / (N + 1 : ℝ)) * ((k.1 : ℝ) + 1)
  have hck_lo : ∀ k : Fin N, c₁ + r_buf < c_k k - 3 * r_ht := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hstep : 0 < Δ / (N + 1 : ℝ) := div_pos hΔ_pos hN1_pos
    have hmul : Δ / (N + 1 : ℝ) ≤ (Δ / (N + 1 : ℝ)) * ((k.1 : ℝ) + 1) := by nlinarith
    have h2 : r_buf + 3 * r_ht = (7 / 16 : ℝ) * (Δ / (N + 1 : ℝ)) := by dsimp [r_buf, r_ht]; field_simp; ring
    dsimp [c_k]; linarith
  have hck_hi : ∀ k : Fin N, c_k k + 3 * r_ht < c₂ - r_buf := by
    intro k
    have hk_le : ((k.1 : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast k.2
    have hstep : 0 < Δ / (N + 1 : ℝ) := div_pos hΔ_pos hN1_pos
    have hmul : (Δ / (N + 1 : ℝ)) * ((k.1 : ℝ) + 1) ≤ (Δ / (N + 1 : ℝ)) * (N : ℝ) := by nlinarith
    have hsum : (Δ / (N + 1 : ℝ)) * (N : ℝ) + Δ / (N + 1 : ℝ) = Δ := by field_simp
    have h2 : r_buf + 3 * r_ht = (7 / 16 : ℝ) * (Δ / (N + 1 : ℝ)) := by dsimp [r_buf, r_ht]; field_simp; ring
    dsimp [c_k, Δ] at *; linarith
  have hck_sep : ∀ j k : Fin N, j.1 < k.1 → c_k j + 2 * r_ht < c_k k - 3 * r_ht := by
    intro j k hjk
    have hjk_r : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjk
    have hstep : 0 < Δ / (N + 1 : ℝ) := div_pos hΔ_pos hN1_pos
    have h5 : 5 * r_ht = (5 / 16 : ℝ) * (Δ / (N + 1 : ℝ)) := by dsimp [r_ht]; field_simp
    dsimp [c_k]; nlinarith
  -- Step 3: Transport `ψ_mid k` from `c_mid` to `c_k k` along `Φ₀` using `O_inv_k` (NO global `hslab_W`!)
  have hψ_trans_ex : ∀ k : Fin N,
      ∃ ψ_t : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ_t ψ_t.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ ψ_t.symm ψ_t.target ∧
        (∀ w ∈ ψ_t.target, g (ψ_t.symm w) = w (Fin.last 4)) ∧
        (∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k), joinLastEuc 4 (u, c_k k) ∈ ψ_t.target) ∧
        (∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k), ∀ t ∈ Set.Icc (-2 * r_ht) (2 * r_ht),
          Φ₀ t (ψ_t.symm (joinLastEuc 4 (u, c_k k))) ∈ W ∧
          Φ₀ t (ψ_t.symm (joinLastEuc 4 (u, c_k k))) ∈ O5) ∧
        (∀ y ∈ D_k k,
          Φ₀ (c_k k - c₂) (β (jOf k) y) ∈ ψ_t.source ∧
          dist ((splitLastEuc 4 (ψ_t (Φ₀ (c_k k - c₂) (β (jOf k) y)))).1) (u₀_k k) ≤ ρ_k k / 4) := by
    intro k
    let δc : ℝ := c_k k - c_mid
    let shiftV : Euc 5 := joinLastEuc 4 (0, δc)
    let J_k : Set ℝ := Set.Ioo (c_k k - r_ht / 4) (c_k k + r_ht / 4)
    let J_mid : Set ℝ := Set.Ioo (c_mid - r_ht / 4) (c_mid + r_ht / 4)
    let toT : CappedInterior U → Euc 5 := fun x => ψ_mid k (Φ₀ (-δc) x) + shiftV
    let invT : Euc 5 → CappedInterior U := fun w => Φ₀ δc ((ψ_mid k).symm (w - shiftV))
    let srcT : Set (CappedInterior U) :=
      Φ₀ (-δc) ⁻¹' ({z : CappedInterior U | g z ∈ J_mid} ∩ ((ψ_mid k).source ∩ O3))
    let tgtT : Set (Euc 5) :=
      {w : Euc 5 | w (Fin.last 4) ∈ J_k} ∩
        ((fun w => w - shiftV) ⁻¹' ((ψ_mid k).target ∩ (ψ_mid k).symm ⁻¹' O3))
    have hsrcT_open : IsOpen srcT :=
      ((isOpen_Ioo.preimage hg.continuous).inter ((ψ_mid k).open_source.inter hO3_open)).preimage
        (hΦ₀_time_sm (-δc)).continuous
    have htgtT_open : IsOpen tgtT :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 4)).continuous).inter
        (((ψ_mid k).continuousOn_symm.isOpen_inter_preimage (ψ_mid k).open_target hO3_open).preimage
          (continuous_id.sub continuous_const))
    have hck_in : c₁ < c_k k - r_ht / 4 ∧ c_k k + r_ht / 4 < c₂ :=
      ⟨by linarith [hck_lo k], by linarith [hck_hi k]⟩
    have hcmid_in : c₁ < c_mid - r_ht / 4 ∧ c_mid + r_ht / 4 < c₂ := by
      have h1 : r_ht / 4 < Δ / 2 := by
        dsimp [r_ht]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h1' : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
        nlinarith
      dsimp [c_mid, Δ] at *; exact ⟨by linarith, by linarith⟩
    have hlast_shift : ∀ w : Euc 5, (w - shiftV) (Fin.last 4) = w (Fin.last 4) - δc := fun w => by
      change w (Fin.last 4) - (joinLastEuc 4 (0, δc)) (Fin.last 4) = _; rw [joinLastEuc_last]
    have hlast_add : ∀ w : Euc 5, (w + shiftV) (Fin.last 4) = w (Fin.last 4) + δc := fun w => by
      change w (Fin.last 4) + (joinLastEuc 4 (0, δc)) (Fin.last 4) = _; rw [joinLastEuc_last]
    have hinv_f : ∀ w ∈ tgtT, g (invT w) = w (Fin.last 4) := by
      intro w hw
      have hw1 : c_k k - r_ht / 4 < w (Fin.last 4) := hw.1.1
      have hw2 : w (Fin.last 4) < c_k k + r_ht / 4 := hw.1.2
      have hgw' : g ((ψ_mid k).symm (w - shiftV)) = w (Fin.last 4) - δc := by
        rw [hψ_f_j (jOf k) (lOf k) _ hw.2.1, hlast_shift]
      have h1 := (hΦ₀_trap ((ψ_mid k).symm (w - shiftV)) hw.2.2
        (by rw [hgw']; dsimp [δc] at hw1 ⊢; linarith [hw1, hcmid_in.1])
        (by rw [hgw']; dsimp [δc] at hw2 ⊢; linarith [hw2, hcmid_in.2])
        δc (by rw [hgw']; linarith [hw1, hck_in.1]) (by rw [hgw']; linarith [hw2, hck_in.2])
        δc Set.right_mem_uIcc).2.1
      rw [hgw', sub_add_cancel] at h1; exact h1
    have hmap_srcT : Set.MapsTo toT srcT tgtT := by
      intro x hx
      have hx1 : c_mid - r_ht / 4 < g (Φ₀ (-δc) x) := hx.1.1
      have hx2 : g (Φ₀ (-δc) x) < c_mid + r_ht / 4 := hx.1.2
      have hlast_ψ : (ψ_mid k (Φ₀ (-δc) x)) (Fin.last 4) = g (Φ₀ (-δc) x) := by
        have h1 := hψ_f_j (jOf k) (lOf k) (ψ_mid k (Φ₀ (-δc) x)) ((ψ_mid k).map_source hx.2.1)
        rw [(ψ_mid k).left_inv hx.2.1] at h1; exact h1.symm
      refine ⟨?_, ?_, ?_⟩
      · change (ψ_mid k (Φ₀ (-δc) x) + shiftV) (Fin.last 4) ∈ J_k
        rw [hlast_add, hlast_ψ]
        exact ⟨by dsimp [δc]; linarith, by dsimp [δc]; linarith⟩
      · change (ψ_mid k (Φ₀ (-δc) x) + shiftV) - shiftV ∈ (ψ_mid k).target
        rw [add_sub_cancel_right]; exact (ψ_mid k).map_source hx.2.1
      · change (ψ_mid k).symm ((ψ_mid k (Φ₀ (-δc) x) + shiftV) - shiftV) ∈ O3
        rw [add_sub_cancel_right, (ψ_mid k).left_inv hx.2.1]; exact hx.2.2
    have hmap_tgtT : Set.MapsTo invT tgtT srcT := fun w hw => by
      have hw1 : c_k k - r_ht / 4 < w (Fin.last 4) := hw.1.1
      have hw2 : w (Fin.last 4) < c_k k + r_ht / 4 := hw.1.2
      have hback : Φ₀ (-δc) (invT w) = (ψ_mid k).symm (w - shiftV) := by
        dsimp only [invT]; rw [hΦ₀_add, neg_add_cancel, hΦ₀0]
      refine ⟨?_, ?_, ?_⟩
      · change g (Φ₀ (-δc) (invT w)) ∈ J_mid
        rw [hback, hψ_f_j (jOf k) (lOf k) _ hw.2.1, hlast_shift]
        exact ⟨by dsimp [δc] at hw1 ⊢; linarith, by dsimp [δc] at hw2 ⊢; linarith⟩
      · rw [hback]; exact (ψ_mid k).map_target hw.2.1
      · rw [hback]; exact hw.2.2
    have hleftT : Set.LeftInvOn invT toT srcT := fun x hx => by
      dsimp only [invT, toT]
      rw [add_sub_cancel_right, (ψ_mid k).left_inv hx.2.1, hΦ₀_add, add_neg_cancel, hΦ₀0]
    have hrightT : Set.RightInvOn invT toT tgtT := fun w hw => by
      dsimp only [toT, invT]
      rw [hΦ₀_add, neg_add_cancel, hΦ₀0, (ψ_mid k).right_inv hw.2.1, sub_add_cancel]
    have htoT_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ toT srcT :=
      ((hψ_sm_j (jOf k) (lOf k)).comp (hΦ₀_time_sm (-δc)).contMDiffOn (fun _ hx => (by exact hx.2.1))).add contMDiffOn_const
    have hinvT_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ invT tgtT :=
      (hΦ₀_time_sm δc).comp_contMDiffOn
        ((hψs_sm_j (jOf k) (lOf k)).comp (contMDiffOn_id.sub contMDiffOn_const) (fun _ hw => hw.2.1))
    let ψ_t : OpenPartialHomeomorph (CappedInterior U) (Euc 5) :=
      { toFun := toT, invFun := invT, source := srcT, target := tgtT
        map_source' := hmap_srcT, map_target' := hmap_tgtT
        left_inv' := hleftT, right_inv' := hrightT
        open_source := hsrcT_open, open_target := htgtT_open
        continuousOn_toFun := htoT_sm.continuousOn, continuousOn_invFun := hinvT_sm.continuousOn }
    have hu_sub : ∀ u ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k),
        joinLastEuc 4 (u, c_k k) - shiftV = joinLastEuc 4 (u, c_mid) := fun u _ => by
      rw [← map_sub]; congr 1; ext <;> simp [δc]
    refine ⟨ψ_t, htoT_sm, hinvT_sm, hinv_f, ?_, ?_, ?_⟩
    · intro u hu
      refine ⟨by change (joinLastEuc 4 (u, c_k k)) (Fin.last 4) ∈ J_k; rw [joinLastEuc_last]; exact ⟨by linarith, by linarith⟩,
        by change joinLastEuc 4 (u, c_k k) - shiftV ∈ _; rw [hu_sub u hu]; exact (hu_tgt_j (jOf k) (lOf k) u hu).1,
        by change (ψ_mid k).symm (joinLastEuc 4 (u, c_k k) - shiftV) ∈ O3; rw [hu_sub u hu]; exact (hu_tgt_j (jOf k) (lOf k) u hu).2⟩
    · intro u hu t ht
      change Φ₀ t (Φ₀ δc ((ψ_mid k).symm (joinLastEuc 4 (u, c_k k) - shiftV))) ∈ W ∧
        Φ₀ t (Φ₀ δc ((ψ_mid k).symm (joinLastEuc 4 (u, c_k k) - shiftV))) ∈ O5
      rw [hu_sub u hu, hΦ₀_add]
      let z₀ := (ψ_mid k).symm (joinLastEuc 4 (u, c_mid))
      have hz₀_O3 : z₀ ∈ O3 := (hu_tgt_j (jOf k) (lOf k) u hu).2
      have hgz₀ : g z₀ = c_mid := by
        rw [hψ_f_j (jOf k) (lOf k) _ (hu_tgt_j (jOf k) (lOf k) u hu).1, joinLastEuc_last]
      have htr := hΦ₀_trap z₀ hz₀_O3 (by rw [hgz₀]; dsimp [c_mid]; linarith) (by rw [hgz₀]; dsimp [c_mid]; linarith)
        (t + δc) (by rw [hgz₀]; dsimp [δc]; linarith [ht.1, hck_lo k])
        (by rw [hgz₀]; dsimp [δc]; linarith [ht.2, hck_hi k]) (t + δc) Set.right_mem_uIcc
      exact ⟨htr.2.2, htr.1⟩
    · intro y hy
      have hyU : y ∈ UB (jOf k) := hD_sub_j (jOf k) (lOf k) hy
      have hD := hD_map_j (jOf k) (lOf k) y hy
      have hshift_flow : Φ₀ (-δc) (Φ₀ (c_k k - c₂) (β (jOf k) y)) = Φ₀ (c_mid - c₂) (β (jOf k) y) := by
        rw [hΦ₀_add]; congr 1; dsimp [δc]; ring
      have hg_mid : g (Φ₀ (c_mid - c₂) (β (jOf k) y)) = c_mid := by
        have hgy := hβ_lvl (jOf k) y hyU
        have h1 := (hΦ₀_trap (β (jOf k) y) hD.1 (by linarith) (by linarith) (c_mid - c₂)
          (by rw [hgy]; dsimp [c_mid]; linarith) (by rw [hgy]; dsimp [c_mid]; linarith)
          (c_mid - c₂) Set.right_mem_uIcc).2.1
        rw [hgy] at h1; linarith
      have hmid_O3 : Φ₀ (c_mid - c₂) (β (jOf k) y) ∈ O3 := by
        -- From `dist (fst (ψ_mid k (Φ₀ (c_mid - c₂) (β y)))) (u₀_k k) ≤ ρ_k k / 4`, it lies in `hu_tgt_j`!
        let u_y := (splitLastEuc 4 ((ψ_mid k) (Φ₀ (c_mid - c₂) (β (jOf k) y)))).1
        have hu_mem : u_y ∈ Metric.closedBall (u₀_k k) (2 * ρ_k k) :=
          Metric.mem_closedBall.mpr (by linarith [hD.2.2, hρ_j (jOf k) (lOf k)])
        have hsnd : (splitLastEuc 4 ((ψ_mid k) (Φ₀ (c_mid - c₂) (β (jOf k) y)))).2 = c_mid := by
          rw [splitLastEuc_snd]
          have h1 := hψ_f_j (jOf k) (lOf k) _ ((ψ_mid k).map_source hD.2.1)
          rw [(ψ_mid k).left_inv hD.2.1, hg_mid] at h1; exact h1.symm
        have hjoin : joinLastEuc 4 (u_y, c_mid) = (ψ_mid k) (Φ₀ (c_mid - c₂) (β (jOf k) y)) := by
          rw [show (u_y, c_mid) = splitLastEuc 4 ((ψ_mid k) (Φ₀ (c_mid - c₂) (β (jOf k) y))) from
            Prod.ext rfl hsnd.symm, joinLastEuc_splitLastEuc]
        have hO3 := (hu_tgt_j (jOf k) (lOf k) u_y hu_mem).2
        rwa [hjoin, (ψ_mid k).left_inv hD.2.1] at hO3
      refine ⟨⟨by change g (Φ₀ (-δc) _) ∈ J_mid; rw [hshift_flow, hg_mid]; exact ⟨by linarith, by linarith⟩,
        by rw [hshift_flow]; exact hD.2.1,
        by rw [hshift_flow]; exact hmid_O3⟩, ?_⟩
      change dist ((splitLastEuc 4 (ψ_mid k (Φ₀ (-δc) (Φ₀ (c_k k - c₂) (β (jOf k) y))) + shiftV)).1) (u₀_k k) ≤ ρ_k k / 4
      rw [hshift_flow, map_add]
      have hfst : ((splitLastEuc 4 (ψ_mid k (Φ₀ (c_mid - c₂) (β (jOf k) y)))) + splitLastEuc 4 shiftV).1 =
          (splitLastEuc 4 (ψ_mid k (Φ₀ (c_mid - c₂) (β (jOf k) y)))).1 := by
        change (splitLastEuc 4 _).1 + (splitLastEuc 4 (joinLastEuc 4 (0, δc))).1 = _
        rw [splitLastEuc_joinLastEuc]; simp
      rw [hfst]; exact hD.2.2
  choose ψ_t hψt_sm hψts_sm hψt_f hψt_u hψt_box hψt_D using hψ_trans_ex
  -- Step 4: Execute the finite wall-sign-preserving collar-twisting induction!
  obtain ⟨Y_tot, K_tw, Φ_sep, hKtw_cpt, hKtw_O5, hYtot_van, hYtot_band, hYtot_g, hXnew_walls,
    hΦsep0, hΦsep_add, hΦsep_sm, hΦsep_curve, hΦsep_deriv, hdisj_all⟩ :=
    collar_twist_wall_induction_5d hr_int hslab_step hδ_pos hδ_le hdim hg hXa_walls
      hK₀_cpt hX₀_van hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hΦ₀_deriv
      ha_c₁ hc₂_b hr_pos hrbuf_pos hW_open hB5_W hX₀_col hXa_pos_W
      hKA_cpt hKA_sub hα_sm hα_lvl hα_O3 hβ_sm hβ_lvl
      jOf u₀_k ρ_k D_k c_k ψ_t (fun k => hρ_j (jOf k) (lOf k))
      (fun k => hD_cpt_j (jOf k) (lOf k)) (fun k => hD_sub_j (jOf k) (lOf k))
      (fun k y hy => (hD_map_j (jOf k) (lOf k) y hy).1)
      hck_lo hck_hi hck_sep hψt_sm hψts_sm hψt_f hψt_u hψt_box hψt_D N le_rfl
  refine ⟨Y_tot, K_tw, Φ_sep, r_buf, hrbuf_pos, hrbuf_lt, hKtw_cpt, hKtw_O5, hYtot_van, ?_,
    hYtot_g, hXnew_walls, hΦsep0, hΦsep_add, hΦsep_sm, hΦsep_curve, hΦsep_deriv, ?_⟩
  · intro w hw
    exact hYtot_band w fun k _ hmem => hw ⟨by linarith [hck_lo k, hmem.1], by linarith [hck_hi k, hmem.2]⟩
  · refine Set.disjoint_of_subset_right hK₂_sub ?_
    rw [Set.disjoint_iUnion_right]
    exact fun k => hdisj_all k k.2

end SmallWallPreservingCollarTwist

/-! ### Part 2B — Wall-Trapped Adjacent-Swap Tubes (`0 ≤ k_i ≤ k_j ≤ 5`) & Single-Crit Moves -/

section WallTrappedSwapAndMoves

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Linear isometric embedding of `Euc k` into the first `k` coordinates of `Euc 5`. -/
private def embNeg5_wt (k : ℕ) (_hk : k ≤ 5) : Euc k →L[ℝ] Euc 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun i : Fin 5 => if h : i.1 < k then u ⟨i.1, h⟩ else 0
      map_add' := fun u v => by
        ext i
        change (if h : i.1 < k then (u + v) ⟨i.1, h⟩ else 0) =
          (if h : i.1 < k then u ⟨i.1, h⟩ else 0) + (if h : i.1 < k then v ⟨i.1, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r u => by
        ext i
        change (if h : i.1 < k then (r • u) ⟨i.1, h⟩ else 0) =
          r * (if h : i.1 < k then u ⟨i.1, h⟩ else 0)
        split_ifs <;> simp }

/-- Linear isometric embedding of `Euc (5 - k)` into the last `5 - k` coordinates of `Euc 5`. -/
private def embPos5_wt (k : ℕ) (hk : k ≤ 5) : Euc (5 - k) →L[ℝ] Euc 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun i : Fin 5 =>
        if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0
      map_add' := fun u v => by
        ext i
        change (if h : k ≤ i.1 then (u + v) ⟨i.1 - k, by omega⟩ else 0) =
          (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0) +
          (if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r u => by
        ext i
        change (if h : k ≤ i.1 then (r • u) ⟨i.1 - k, by omega⟩ else 0) =
          r * (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0)
        split_ifs <;> simp }

private lemma embNeg5_wt_neg_pos {k : ℕ} (hk : k ≤ 5) (u : Euc k) :
    negNormSq k 5 (embNeg5_wt k hk u) = ‖u‖ ^ 2 ∧ posNormSq k 5 (embNeg5_wt k hk u) = 0 := by
  constructor
  · rw [negNormSq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ hEq => Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => ?_)
    have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
    change (if h : i.1 < k then u ⟨i.1, h⟩ else 0) ^ 2 = ‖u ⟨i.1, hlt⟩‖ ^ 2
    simp [hlt, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    have hnot : ¬ i.1 < k := by omega
    change (if h : i.1 < k then u ⟨i.1, h⟩ else 0) ^ 2 = 0; simp [hnot]

private lemma embPos5_wt_neg_pos {k : ℕ} (hk : k ≤ 5) (u : Euc (5 - k)) :
    negNormSq k 5 (embPos5_wt k hk u) = 0 ∧ posNormSq k 5 (embPos5_wt k hk u) = ‖u‖ ^ 2 := by
  constructor
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
    have hnot : ¬ k ≤ i.1 := by omega
    change (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0) ^ 2 = 0; simp [hnot]
  · rw [posNormSq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun i hi => (⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (5 - k)))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ hEq => by
        have h1 : k ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : k ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - k = i₂.1 - k := congrArg (Fin.val : Fin (5 - k) → ℕ) hEq
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨j.1 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => ?_)
    have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
    change (if h : k ≤ i.1 then u ⟨i.1 - k, by omega⟩ else 0) ^ 2 = ‖u ⟨i.1 - k, by omega⟩‖ ^ 2
    simp [hge, Real.norm_eq_abs, sq_abs]

private lemma mem_range_embNeg5_wt_sphere {k : ℕ} (hk : k ≤ 5) {r : ℝ} (hr : 0 < r) {y : Euc 5}
    (hneg : negNormSq k 5 y = r ^ 2) (hpos : posNormSq k 5 y = 0) :
    ∃ u ∈ Metric.sphere (0 : Euc k) r, embNeg5_wt k hk u = y := by
  let u : Euc k := WithLp.toLp 2 fun j : Fin k => y ⟨j.1, by omega⟩
  have heq : embNeg5_wt k hk u = y := by
    ext i
    change (if h : i.1 < k then y ⟨i.1, by omega⟩ else 0) = y i
    split_ifs with hlt
    · rfl
    · have hmem : i ∈ Finset.filter (fun j : Fin 5 => k ≤ j.1) Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hlt⟩
      have hle : (y i) ^ 2 ≤ posNormSq k 5 y :=
        Finset.single_le_sum (f := fun j : Fin 5 => (y j) ^ 2) (fun _ _ => sq_nonneg _) hmem
      have h0 : (y i) ^ 2 = 0 := by linarith [sq_nonneg (y i)]
      exact (sq_eq_zero_iff.mp h0).symm
  have hunorm : ‖u‖ = r := by
    have h1 := (embNeg5_wt_neg_pos hk u).1; rw [heq, hneg] at h1; nlinarith [norm_nonneg u]
  exact ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hunorm, heq⟩

private lemma mem_range_embPos5_wt_sphere {k : ℕ} (hk : k ≤ 5) {r : ℝ} (hr : 0 < r) {y : Euc 5}
    (hneg : negNormSq k 5 y = 0) (hpos : posNormSq k 5 y = r ^ 2) :
    ∃ u ∈ Metric.sphere (0 : Euc (5 - k)) r, embPos5_wt k hk u = y := by
  let u : Euc (5 - k) := WithLp.toLp 2 fun j : Fin (5 - k) => y ⟨j.1 + k, by omega⟩
  have heq : embPos5_wt k hk u = y := by
    ext i
    change (if h : k ≤ i.1 then y ⟨(i.1 - k) + k, by omega⟩ else 0) = y i
    split_ifs with hge
    · exact congrArg y (Fin.ext (by dsimp; omega))
    · have hmem : i ∈ Finset.filter (fun j : Fin 5 => j.1 < k) Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hge⟩
      have hle : (y i) ^ 2 ≤ negNormSq k 5 y :=
        Finset.single_le_sum (f := fun j : Fin 5 => (y j) ^ 2) (fun _ _ => sq_nonneg _) hmem
      have h0 : (y i) ^ 2 = 0 := by linarith [sq_nonneg (y i)]
      exact (sq_eq_zero_iff.mp h0).symm
  have hunorm : ‖u‖ = r := by
    have h1 := (embPos5_wt_neg_pos hk u).2; rw [heq, hpos] at h1; nlinarith [norm_nonneg u]
  exact ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hunorm, heq⟩

/-- Coordinate-reversal linear isomorphism on `Euc 5`: negates `morseQuad k 5` into `morseQuad (5 - k) 5`! -/
private def revEuc5 : Euc 5 ≃L[ℝ] Euc 5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y (Fin.rev i)
      invFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y (Fin.rev i)
      left_inv := fun y => by ext i; change y (Fin.rev (Fin.rev i)) = y i; rw [Fin.rev_rev]
      right_inv := fun y => by ext i; change y (Fin.rev (Fin.rev i)) = y i; rw [Fin.rev_rev]
      map_add' := fun u v => by ext i; rfl
      map_smul' := fun r u => by ext i; rfl }

private lemma morseQuad_revEuc5 {k : ℕ} (hk : k ≤ 5) (y : Euc 5) :
    morseQuad (5 - k) 5 (revEuc5 y) = -(morseQuad k 5 y) := by
  rw [morseQuad_eq_pos_sub_neg, morseQuad_eq_pos_sub_neg]
  have h1 : posNormSq (5 - k) 5 (revEuc5 y) = negNormSq k 5 y := by
    refine Finset.sum_bij (fun i _ => Fin.rev i)
      (fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.val_rev]; omega)
      (fun i₁ _ i₂ _ h => Fin.rev_injective h)
      (fun j hj => by
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega)
      (fun i _ => rfl)
  have h2 : negNormSq (5 - k) 5 (revEuc5 y) = posNormSq k 5 y := by
    refine Finset.sum_bij (fun i _ => Fin.rev i)
      (fun i hi => by
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.val_rev]; omega)
      (fun i₁ _ i₂ _ h => Fin.rev_injective h)
      (fun j hj => by
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev j⟩
        rw [Fin.val_rev]; omega)
      (fun i _ => rfl)
  rw [h1, h2]; ring

/-- Exact radial integral curve on the descending disk in 5D Morse coordinates. -/
private lemma morse_desc_radial_flow_eq_wt
    {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    {R : ℝ} (hR_pos : 0 < R) (hcbR : Metric.closedBall (0 : Euc 5) R ⊆ φ.target)
    {X_morse : SmoothVectorField 5 M}
    (hXm_chartVec : ∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10),
      chartVec φ X_morse.toFun y = morseGradVec k 5 y)
    (hXm_lie_ball : ∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10),
      X_morse.lieDeriv g (φ.symm y) = 2 * ‖y‖ ^ 2)
    {X : SmoothVectorField 5 M} {Φ : ℝ → M → M} {W₀ : Set M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_curve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (hX_col : ∀ x ∈ W₀, X.toFun x = (X_morse.lieDeriv g x)⁻¹ • X_morse.toFun x)
    {y : Euc 5} {r₀ τ_lo τ_hi τ_tgt : ℝ}
    (hr₀_pos : 0 < r₀)
    (hpos0 : posNormSq k 5 y = 0) (hneg_eq : negNormSq k 5 y = r₀)
    (h0_Ioo : (0 : ℝ) ∈ Set.Ioo τ_lo τ_hi)
    (hτ_Ioo : τ_tgt ∈ Set.Ioo τ_lo τ_hi)
    (hhi_lt : τ_hi < r₀)
    (hnorm_hi : r₀ - τ_lo < (9 * R / 10) ^ 2)
    (hseg_W₀ : ∀ τ ∈ Set.Ioo τ_lo τ_hi,
      φ.symm (Real.sqrt ((r₀ - τ) / r₀) • y) ∈ W₀) :
    Φ τ_tgt (φ.symm y) = φ.symm (Real.sqrt ((r₀ - τ_tgt) / r₀) • y) := by
  have hφ_atlas : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn φ hφ_sm hφs_sm
  have hy_norm_sq : ‖y‖ ^ 2 = r₀ := by have hsum := negNormSq_add_posNormSq k 5 y; linarith
  have hy_pos_coord : ∀ i : Fin 5, k ≤ i.1 → y i = 0 := fun i hi => by
    have hmem : i ∈ Finset.filter (fun j : Fin 5 => k ≤ j.1) Finset.univ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hle : (y i) ^ 2 ≤ posNormSq k 5 y :=
      Finset.single_le_sum (f := fun j : Fin 5 => (y j) ^ 2) (fun _ _ => sq_nonneg _) hmem
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (y i)])
  have hmorse_neg_y : ∀ s : ℝ, morseGradVec k 5 (s • y) = -(s • y) := fun s => by
    ext i; unfold morseGradVec
    change (if i.1 < k then -((s • y) i) else (s • y) i) = -((s • y) i)
    split_ifs with hlt
    · rfl
    · simp [hy_pos_coord i (not_lt.mp hlt)]
  let lam : ℝ → ℝ := fun τ => Real.sqrt ((r₀ - τ) / r₀)
  let γ_euc : ℝ → Euc 5 := fun τ => lam τ • y
  let γ : ℝ → M := fun τ => φ.symm (γ_euc τ)
  have hlam_pos : ∀ τ ∈ Set.Ioo τ_lo τ_hi, 0 < lam τ := fun τ hτ =>
    Real.sqrt_pos.mpr (div_pos (by linarith [hτ.2]) hr₀_pos)
  have hγ_norm_sq : ∀ τ ∈ Set.Ioo τ_lo τ_hi, ‖γ_euc τ‖ ^ 2 = r₀ - τ := fun τ hτ => by
    dsimp only [γ_euc, lam]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (by linarith [hτ.2]) hr₀_pos.le), hy_norm_sq, div_mul_cancel₀ _ hr₀_pos.ne']
  have hγ_cb9 : ∀ τ ∈ Set.Ioo τ_lo τ_hi, γ_euc τ ∈ Metric.closedBall (0 : Euc 5) (9 * R / 10) := fun τ hτ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hγ_norm_sq τ hτ; have hR9 : 0 < 9 * R / 10 := by positivity
    nlinarith [norm_nonneg (γ_euc τ), hτ.1]
  have hγ_tgt : ∀ τ ∈ Set.Ioo τ_lo τ_hi, γ_euc τ ∈ φ.target := fun τ hτ =>
    hcbR (Metric.closedBall_subset_closedBall (by linarith) (hγ_cb9 τ hτ))
  have hγ_cont : ContinuousOn γ (Set.Ioo τ_lo τ_hi) :=
    hφs_sm.continuousOn.comp
      ((((continuous_const.sub continuous_id).div_const r₀).sqrt.smul continuous_const).continuousOn) hγ_tgt
  have hγ_curve : X.IsIntegralCurve γ (Set.Ioo τ_lo τ_hi) := by
    refine ⟨hγ_cont, fun τ hτ e he hγe => ?_⟩
    have hpos_div : 0 < (r₀ - τ) / r₀ := div_pos (by linarith [hτ.2]) hr₀_pos
    have hlam_d : HasDerivAt lam ((1 / (2 * lam τ)) * (-1 / r₀)) τ :=
      (Real.hasDerivAt_sqrt hpos_div.ne').comp τ (by simpa using ((hasDerivAt_const τ r₀).sub (hasDerivAt_id τ)).div_const r₀)
    have hchart_X : chartVec φ X.toFun (γ_euc τ) = ((1 / (2 * lam τ)) * (-1 / r₀)) • y := by
      have hcv : chartVec φ X.toFun (γ_euc τ) =
          (X_morse.lieDeriv g (φ.symm (γ_euc τ)))⁻¹ • chartVec φ X_morse.toFun (γ_euc τ) := by
        unfold chartVec; rw [hX_col (φ.symm (γ_euc τ)) (hseg_W₀ τ hτ), map_smul]; rfl
      rw [hcv, hXm_lie_ball _ (hγ_cb9 τ hτ), hXm_chartVec _ (hγ_cb9 τ hτ),
        hγ_norm_sq τ hτ, hmorse_neg_y (lam τ), smul_neg, smul_smul, ← neg_smul]
      congr 1
      have hlam_p := hlam_pos τ hτ
      have hmul_sq : r₀ * lam τ ^ 2 = r₀ - τ := by
        rw [Real.sq_sqrt hpos_div.le, mul_div_cancel₀ _ hr₀_pos.ne']
      have hsub_pos : 0 < r₀ - τ := by linarith [hτ.2]
      field_simp [hlam_p.ne', hr₀_pos.ne', hsub_pos.ne']; linarith [hmul_sq]
    have hφγ_ev : (fun s => φ (γ s)) =ᶠ[𝓝 τ] γ_euc := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs; exact φ.right_inv (hγ_tgt s hs)
    have hd_φ : HasDerivAt (fun s => φ (γ s)) (chartVec φ X.toFun (φ (γ τ))) τ := by
      rw [φ.right_inv (hγ_tgt τ hτ), hchart_X]; exact (hlam_d.smul_const y).congr_of_eventuallyEq hφγ_ev
    exact X.hasDerivAt_chart_of_chart hφ_atlas he (hγ_cont.continuousAt (isOpen_Ioo.mem_nhds hτ))
      (φ.map_target (hγ_tgt τ hτ)) hγe hd_φ
  have hΦ_curve_Ioo : X.IsIntegralCurve (fun t => Φ t (φ.symm y)) (Set.Ioo τ_lo τ_hi) :=
    ⟨(hΦ_curve (φ.symm y)).1.mono (Set.subset_univ _), fun t _ => (hΦ_curve (φ.symm y)).2 t (Set.mem_univ t)⟩
  have h0_eq : Φ 0 (φ.symm y) = γ 0 := by
    rw [hΦ0]; dsimp only [γ, γ_euc, lam]; rw [sub_zero, div_self hr₀_pos.ne', Real.sqrt_one, one_smul]
  exact X.integralCurve_unique_of_Ioo h0_Ioo hΦ_curve_Ioo hγ_curve h0_eq τ_tgt hτ_Ioo

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Obstacle-Relative Backward Wall-Window Trapping**:
Same supremum argument as `wall_window_trapping_core`, EXCEPT `W` only needs to cover
`(closedWallWindow (expandLo lo) (hi + 1) ∩ [a_lo, b_hi]) \ Obs_op`, provided the specific
backward trajectory `τ ↦ Φ_dn τ z` (`τ ∈ Icc T_lo 0`) stays outside `Obs_op`! -/
private lemma wall_window_trapping_backward_avoiding
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_dn : SmoothVectorField 5 (CappedInterior U)}
    {Φ_dn : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_dn 0 x = x)
    (hΦ_add : ∀ s t x, Φ_dn s (Φ_dn t x) = Φ_dn (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_dn))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_dn τ x)) (X_dn.lieDeriv h (Φ_dn t x)) t)
    {W Obs_op : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXdn_g : ∀ w ∈ W, X_dn.lieDeriv g w = 1)
    {s : Bool}
    (hXdn_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w
        else X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w))
    {lo : Option ℕ} {hi : ℕ} {a_lo b_hi : ℝ}
    (hK_W : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1),
      a_lo ≤ g w → g w ≤ b_hi → w ∉ Obs_op → w ∈ W)
    {z : CappedInterior U} (hz_win : z ∈ openWallWindow r_sm slabCut lo hi)
    (hgz_hi : g z ≤ b_hi) {T_lo : ℝ} (hT_le0 : T_lo ≤ 0) (hT_lo : a_lo ≤ g z + T_lo)
    (hno_obs : ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ z ∉ Obs_op) :
    ∀ τ ∈ Set.Icc T_lo 0,
      Φ_dn τ z ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      g (Φ_dn τ z) = g z + τ ∧ Φ_dn τ z ∈ W := by
  classical
  -- Pass to forward time `t = -τ ∈ Icc 0 (-T_lo)` along `Φ_neg t z := Φ_dn (-t) z`!
  obtain ⟨hΦneg0, _, hΦneg_sm, hΦneg_deriv⟩ := neg_vf_flow_props_5d hΦ0 hΦ_add hΦ_sm hΦ_deriv
  have hneg_r : ∀ w, X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w = -(X_dn.lieDeriv (r_sm ∘ Subtype.val) w) := fun w => by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  have hXneg_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if !s then 0 < X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w
        else X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if !s then X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w) := by
    constructor
    · intro k w hw hwall; rw [hneg_r]; have h1 := hXdn_walls.1 k w hw hwall
      cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith
    · intro k w hw hwall; rw [hneg_r]; have h1 := hXdn_walls.2 k w hw hwall
      cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith
  -- Pick right blocking index `r_idx ∈ {hi, hi + 1}` with `X_dn.neg.lieDeriv r_sm < 0` on `W`!
  have hr_ex : ∃ r_idx : ℕ, (r_idx = hi ∨ r_idx = hi + 1) ∧
      ∀ w ∈ W, |r_sm w.1 - slabCut r_idx| ≤ δ_wall r_idx → X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w < 0 := by
    rcases Nat.even_or_odd hi with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2k : k + k = 2 * k := by ring
      rw [h2k]
      cases hs : !s
      · refine ⟨2 * k, Or.inl rfl, fun w hw hwall => ?_⟩
        have h1 := hXneg_walls.1 k w hw hwall; rwa [hs] at h1
      · refine ⟨2 * k + 1, Or.inr rfl, fun w hw hwall => ?_⟩
        have h1 := hXneg_walls.2 k w hw hwall; rwa [hs] at h1
    · cases hs : !s
      · refine ⟨2 * (k + 1), Or.inr (by ring), fun w hw hwall => ?_⟩
        have h1 := hXneg_walls.1 (k + 1) w hw hwall; rwa [hs] at h1
      · refine ⟨2 * k + 1, Or.inl rfl, fun w hw hwall => ?_⟩
        have h1 := hXneg_walls.2 k w hw hwall; rwa [hs] at h1
  obtain ⟨r_idx, hr_idx, hR_neg⟩ := hr_ex
  have hr_le : r_idx ≤ hi + 1 := by rcases hr_idx with rfl | rfl <;> omega
  have hr_ge : hi ≤ r_idx := by rcases hr_idx with rfl | rfl <;> omega
  -- Pick optional left blocking index `l_idx` if `expandLo lo = some mL`!
  have hl_ex : ∃ (a_L_opt : Option (ℝ × ℝ)),
      (∀ a_L η_L, a_L_opt = some (a_L, η_L) →
        0 < η_L ∧ ∀ w ∈ W, |r_sm w.1 - a_L| ≤ η_L → 0 < X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w) ∧
      (∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L < r_sm z.1) ∧
      (∀ w : CappedInterior U, r_sm w.1 < slabCut r_idx →
        (∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L < r_sm w.1) →
        w ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1)) ∧
      (∀ w : CappedInterior U, r_sm w.1 ≤ slabCut r_idx →
        (∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L ≤ r_sm w.1) →
        w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1)) := by
    cases lo with
    | none =>
      refine ⟨none, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun w hR _ => lt_of_lt_of_le hR (hslab_mono.monotone hr_le),
        fun w hR _ => le_trans hR (hslab_mono.monotone hr_le)⟩
    | some k0 =>
      cases k0 with
      | zero =>
        refine ⟨none, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
          fun w hR _ => lt_of_lt_of_le hR (hslab_mono.monotone hr_le),
          fun w hR _ => le_trans hR (hslab_mono.monotone hr_le)⟩
      | succ j =>
        have hl_idx_ex : ∃ l_idx : ℕ, (l_idx = j ∨ l_idx = j + 1) ∧
            ∀ w ∈ W, |r_sm w.1 - slabCut l_idx| ≤ δ_wall l_idx → 0 < X_dn.neg.lieDeriv (r_sm ∘ Subtype.val) w := by
          rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have h2m : m + m = 2 * m := by ring
            rw [h2m]
            cases hs : !s
            · refine ⟨2 * m + 1, Or.inr rfl, fun w hw hwall => ?_⟩
              have h1 := hXneg_walls.2 m w hw hwall; rwa [hs] at h1
            · refine ⟨2 * m, Or.inl rfl, fun w hw hwall => ?_⟩
              have h1 := hXneg_walls.1 m w hw hwall; rwa [hs] at h1
          · cases hs : !s
            · refine ⟨2 * m + 1, Or.inl rfl, fun w hw hwall => ?_⟩
              have h1 := hXneg_walls.2 m w hw hwall; rwa [hs] at h1
            · refine ⟨2 * (m + 1), Or.inr (by ring), fun w hw hwall => ?_⟩
              have h1 := hXneg_walls.1 (m + 1) w hw hwall; rwa [hs] at h1
        obtain ⟨l_idx, hl_idx, hL_pos⟩ := hl_idx_ex
        have hl_ge : j ≤ l_idx := by rcases hl_idx with rfl | rfl <;> omega
        have hl_le : l_idx ≤ j + 1 := by rcases hl_idx with rfl | rfl <;> omega
        refine ⟨some (slabCut l_idx, δ_wall l_idx), ?_, ?_, ?_, ?_⟩
        · intro a_L η_L hEq; cases hEq; exact ⟨hδ_pos l_idx, hL_pos⟩
        · intro a_L η_L hEq; cases hEq; exact lt_of_le_of_lt (hslab_mono.monotone hl_le) hz_win.1
        · intro w hR hL
          exact ⟨lt_of_le_of_lt (hslab_mono.monotone hl_ge) (hL _ _ rfl),
            lt_of_lt_of_le hR (hslab_mono.monotone hr_le)⟩
        · intro w hR hL
          exact ⟨le_trans (hslab_mono.monotone hl_ge) (hL _ _ rfl),
            le_trans hR (hslab_mono.monotone hr_le)⟩
  obtain ⟨a_L_opt, hL_pos, hz_L, hopen_win, hclosed_win⟩ := hl_ex
  have hz_R : r_sm z.1 < slabCut r_idx := by
    have h1 : r_sm z.1 < slabCut hi := by cases lo <;> [exact hz_win; exact hz_win.2]
    exact lt_of_lt_of_le h1 (hslab_mono.monotone hr_ge)
  -- Supremum proof on `[0, -T_lo]`!
  let T : ℝ := -T_lo
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  let P_open : Set (CappedInterior U) :=
    match a_L_opt with
    | none => {w | r_sm w.1 < slabCut r_idx}
    | some (a_L, _) => {w | r_sm w.1 < slabCut r_idx ∧ a_L < r_sm w.1}
  have hPopen_open : IsOpen P_open := by
    cases a_L_opt with
    | none => exact isOpen_lt hr_int.continuous continuous_const
    | some p => exact (isOpen_lt hr_int.continuous continuous_const).inter (isOpen_lt continuous_const hr_int.continuous)
  have hPopen_iff : ∀ w, w ∈ P_open ↔ r_sm w.1 < slabCut r_idx ∧ ∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L < r_sm w.1 := by
    intro w; cases a_L_opt with
    | none => simp [P_open]
    | some p => constructor <;> [exact fun h => ⟨h.1, fun a η hEq => by cases hEq; exact h.2⟩; exact fun h => ⟨h.1, h.2 p.1 p.2 rfl⟩]
  have hflow_cont : Continuous (fun t : ℝ => Φ_dn (-t) z) :=
    hΦneg_sm.continuous.comp (continuous_id.prodMk continuous_const)
  have hmain : ∀ t ∈ Set.Icc 0 T, Φ_dn (-t) z ∈ P_open ∧ g (Φ_dn (-t) z) = g z - t := by
    by_contra hnot
    let Good : Set ℝ := {t ∈ Set.Icc 0 T | ∀ u ∈ Set.Icc 0 t, Φ_dn (-u) z ∈ P_open ∧ g (Φ_dn (-u) z) = g z - u}
    have h0_Good : (0 : ℝ) ∈ Good := ⟨⟨le_rfl, hT0⟩, fun u hu => by
      have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0
      rw [neg_zero, hΦ0, sub_zero]; exact ⟨(hPopen_iff z).mpr ⟨hz_R, hz_L⟩, rfl⟩⟩
    have hGood_bdd : BddAbove Good := ⟨T, fun t ht => ht.1.2⟩
    let t_star : ℝ := sSup Good
    have ht_star_Icc : t_star ∈ Set.Icc 0 T := ⟨le_csSup hGood_bdd h0_Good, csSup_le ⟨0, h0_Good⟩ fun t ht => ht.1.2⟩
    have hbefore : ∀ u ∈ Set.Ico 0 t_star, Φ_dn (-u) z ∈ P_open ∧ g (Φ_dn (-u) z) = g z - u := fun u hu => by
      obtain ⟨t', ht'_G, hut'⟩ := exists_lt_of_lt_csSup ⟨0, h0_Good⟩ hu.2; exact ht'_G.2 u ⟨hu.1, hut'.le⟩
    have hg_star : g (Φ_dn (-t_star) z) = g z - t_star := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0, sub_zero]
      · have hlim1 : Tendsto (fun u => g (Φ_dn (-u) z)) (𝓝[<] t_star) (𝓝 (g (Φ_dn (-t_star) z))) :=
          (hg.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun u => g z - u) (𝓝[<] t_star) (𝓝 (g z - t_star)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique (hlim1.congr' ?_) hlim2
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu; exact (hbefore u ⟨hu.1.le, hu.2⟩).2
    have hstar_R_le : r_sm (Φ_dn (-t_star) z).1 ≤ slabCut r_idx := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0]; exact hz_R.le
      · refine le_of_tendsto ((hr_int.continuous.comp hflow_cont).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio t_star))) ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu; exact ((hPopen_iff _).mp (hbefore u ⟨hu.1.le, hu.2⟩).1).1.le
    have hstar_L_ge : ∀ a_L η_L, a_L_opt = some (a_L, η_L) → a_L ≤ r_sm (Φ_dn (-t_star) z).1 := by
      intro a_L η_L hEq
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0]; exact (hz_L a_L η_L hEq).le
      · refine ge_of_tendsto ((hr_int.continuous.comp hflow_cont).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio t_star))) ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu; exact (((hPopen_iff _).mp (hbefore u ⟨hu.1.le, hu.2⟩).1).2 a_L η_L hEq).le
    have hstar_W : Φ_dn (-t_star) z ∈ W :=
      hK_W _ (hclosed_win _ hstar_R_le hstar_L_ge)
        (by rw [hg_star]; dsimp [T] at ht_star_Icc; linarith [ht_star_Icc.2])
        (by rw [hg_star]; linarith [ht_star_Icc.1])
        (hno_obs (-t_star) ⟨by dsimp [T] at ht_star_Icc; linarith [ht_star_Icc.2], by linarith [ht_star_Icc.1]⟩)
    have hstar_Popen : Φ_dn (-t_star) z ∈ P_open := by
      rw [hPopen_iff]
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0]; exact ⟨hz_R, hz_L⟩
      · refine ⟨lt_of_le_of_ne hstar_R_le fun hEq => ?_, fun a_L η_L hOpt => lt_of_le_of_ne (hstar_L_ge a_L η_L hOpt) fun hEq => ?_⟩
        · let U_R : Set (CappedInterior U) := W ∩ {w | |r_sm w.1 - slabCut r_idx| < δ_wall r_idx}
          have hUR_open : IsOpen U_R :=
            hW_open.inter (isOpen_lt (continuous_abs.comp (hr_int.continuous.sub continuous_const)) continuous_const)
          obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
            (hflow_cont.continuousAt.eventually (hUR_open.mem_nhds
              ⟨hstar_W, by change |r_sm _ - _| < _; rw [hEq, sub_self, abs_zero]; exact hδ_pos r_idx⟩))
          let t₁ : ℝ := max 0 (t_star - ε / 2)
          have ht₁_lt : t₁ < t_star := max_lt hpos (by linarith)
          have hanti : AntitoneOn (fun u => r_sm (Φ_dn (-u) z).1) (Set.Icc t₁ t_star) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t_star)
              (hr_int.continuous.comp hflow_cont).continuousOn
              (fun u _ => (hΦneg_deriv (r_sm ∘ Subtype.val) hr_int u z).differentiableAt.differentiableWithinAt) ?_
            intro u hu; rw [interior_Icc] at hu
            have hu_ball : u ∈ Metric.ball t_star ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hu.2])]
              linarith [le_max_right (0 : ℝ) (t_star - ε / 2), hu.1]
            change deriv (fun τ => (r_sm ∘ Subtype.val) (Φ_dn (-τ) z)) u ≤ 0
            rw [(hΦneg_deriv (r_sm ∘ Subtype.val) hr_int u z).deriv]
            exact (hR_neg _ (hε_sub hu_ball).1 (hε_sub hu_ball).2.le).le
          have h1 := hanti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
          have h2 := ((hPopen_iff _).mp (hbefore t₁ ⟨le_max_left _ _, ht₁_lt⟩).1).1
          linarith
        · obtain ⟨hηL_pos, hL_gt⟩ := hL_pos a_L η_L hOpt
          let U_L : Set (CappedInterior U) := W ∩ {w | |r_sm w.1 - a_L| < η_L}
          have hUL_open : IsOpen U_L :=
            hW_open.inter (isOpen_lt (continuous_abs.comp (hr_int.continuous.sub continuous_const)) continuous_const)
          obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
            (hflow_cont.continuousAt.eventually (hUL_open.mem_nhds
              ⟨hstar_W, by change |r_sm _ - _| < _; rw [← hEq, sub_self, abs_zero]; exact hηL_pos⟩))
          let t₁ : ℝ := max 0 (t_star - ε / 2)
          have ht₁_lt : t₁ < t_star := max_lt hpos (by linarith)
          have hmono_L : MonotoneOn (fun u => r_sm (Φ_dn (-u) z).1) (Set.Icc t₁ t_star) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t_star)
              (hr_int.continuous.comp hflow_cont).continuousOn
              (fun u _ => (hΦneg_deriv (r_sm ∘ Subtype.val) hr_int u z).differentiableAt.differentiableWithinAt) ?_
            intro u hu; rw [interior_Icc] at hu
            have hu_ball : u ∈ Metric.ball t_star ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hu.2])]
              linarith [le_max_right (0 : ℝ) (t_star - ε / 2), hu.1]
            change 0 ≤ deriv (fun τ => (r_sm ∘ Subtype.val) (Φ_dn (-τ) z)) u
            rw [(hΦneg_deriv (r_sm ∘ Subtype.val) hr_int u z).deriv]
            exact (hL_gt _ (hε_sub hu_ball).1 (hε_sub hu_ball).2.le).le
          have h1 := hmono_L ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
          have h2 := ((hPopen_iff _).mp (hbefore t₁ ⟨le_max_left _ _, ht₁_lt⟩).1).2 a_L η_L hOpt
          linarith
    have hstar_Good : t_star ∈ Good := ⟨ht_star_Icc, fun u hu => by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact ⟨hstar_Popen, hg_star⟩
      · exact hbefore u ⟨hu.1, hlt⟩⟩
    rcases eq_or_lt_of_le ht_star_Icc.2 with hT_eq | ht_star_lt
    · apply hnot; intro t ht; exact hstar_Good.2 t ⟨ht.1, by linarith [ht.2]⟩
    · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually ((hW_open.inter hPopen_open).mem_nhds ⟨hstar_W, hstar_Popen⟩))
      let t_next : ℝ := min T (t_star + ε / 2)
      have ht_next_gt : t_star < t_next := lt_min ht_star_lt (by linarith)
      have ht_next_Good : t_next ∈ Good := by
        refine ⟨⟨ht_star_Icc.1.trans ht_next_gt.le, min_le_left _ _⟩, fun u hu => ?_⟩
        by_cases hle : u ≤ t_star
        · exact hstar_Good.2 u ⟨hu.1, hle⟩
        · push Not at hle
          have hu_ball : u ∈ Metric.ball t_star ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            linarith [min_le_right T (t_star + ε / 2), hu.2]
          refine ⟨(hε_sub hu_ball).2, ?_⟩
          let h_aux : ℝ → ℝ := fun v => g (Φ_dn (-v) z) + v
          have hh_d : ∀ v ∈ Metric.ball t_star ε, HasDerivAt h_aux 0 v := fun v hv => by
            have h1 := (hΦneg_deriv g hg v z).add (hasDerivAt_id v)
            have hneg_g : X_dn.neg.lieDeriv g (Φ_dn (-v) z) = -(X_dn.lieDeriv g (Φ_dn (-v) z)) := by
              unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
            rw [hneg_g, hXdn_g _ (hε_sub hv).1, neg_add_cancel] at h1; exact h1
          have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t_star ε)
            (fun v hv => (hh_d v hv).differentiableAt.differentiableWithinAt)
            (fun v hv => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hv, (hh_d v hv).hasFDerivAt.fderiv]; ext; simp)
            hu_ball (Metric.mem_ball_self hε_pos)
          dsimp only [h_aux] at hc; linarith [hg_star]
      exact not_lt_of_ge (le_csSup hGood_bdd ht_next_Good) ht_next_gt
  intro τ hτ
  have h1 := hmain (-τ) ⟨by linarith [hτ.2], by dsimp [T]; linarith [hτ.1]⟩
  rw [neg_neg] at h1
  obtain ⟨hR, hL⟩ := (hPopen_iff _).mp h1.1
  refine ⟨hopen_win _ hR hL, by linarith [h1.2],
    hK_W _ (hclosed_win _ hR.le (fun a η h => (hL a η h).le))
      (by linarith [h1.2, hτ.1]) (by linarith [h1.2, hτ.2]) (hno_obs τ hτ)⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Wall-Trapped Downward Avoidance of an Index-5 Local Maximum (`k_j = 5`)**:
Starting from `x ∈ openWallWindow lo hi` with `g p_j < g x ≤ c_top`, the downward trajectory
`Φ_dn τ x` (`τ ∈ Icc T_lo 0`) NEVER hits `φ_j.symm '' closedBall 0 (r_j / 2)`, stays in
`openWallWindow (expandLo lo) (hi + 1) ∩ W_dn`, and has exact linear height `g (Φ_dn τ x) = g x + τ`! -/
private lemma downward_flow_avoids_local_max_wt
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_j : CappedInterior U} {φ_j : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad 5 5 y)
    {r_j a_lo c_top : ℝ} (hrj_pos : 0 < r_j)
    (hcb_rj : Metric.closedBall (0 : Euc 5) r_j ⊆ φ_j.target)
    {X_dn : SmoothVectorField 5 (CappedInterior U)}
    {Φ_dn : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_dn 0 x = x)
    (hΦ_add : ∀ s t x, Φ_dn s (Φ_dn t x) = Φ_dn (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_dn))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_dn τ x)) (X_dn.lieDeriv h (Φ_dn t x)) t)
    {W_dn : Set (CappedInterior U)} (hWdn_open : IsOpen W_dn)
    (hXdn_g : ∀ x ∈ W_dn, X_dn.lieDeriv g x = 1)
    {s : Bool}
    (hXdn_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w
        else X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w))
    {lo : Option ℕ} {hi : ℕ}
    (hK_sub_W : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1),
      a_lo ≤ g w → g w ≤ c_top → w ∉ (φ_j.symm '' Metric.ball (0 : Euc 5) (r_j / 2)) → w ∈ W_dn)
    {x : CappedInterior U} (hx_win : x ∈ openWallWindow r_sm slabCut lo hi)
    (hfx_hi : g x ≤ c_top) (hfx_gt : g p_j < g x)
    {T_lo : ℝ} (hT_lo : a_lo ≤ g x + T_lo) (hT_le0 : T_lo ≤ 0) :
    ∀ τ ∈ Set.Icc T_lo 0,
      Φ_dn τ x ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      g (Φ_dn τ x) = g x + τ ∧ Φ_dn τ x ∈ W_dn := by
  let B_tiny_cl : Set (CappedInterior U) := φ_j.symm '' Metric.closedBall (0 : Euc 5) (r_j / 2)
  let B_tiny_op : Set (CappedInterior U) := φ_j.symm '' Metric.ball (0 : Euc 5) (r_j / 2)
  let B_big_op : Set (CappedInterior U) := φ_j.symm '' Metric.ball (0 : Euc 5) r_j
  have hBtiny_cpt : IsCompact B_tiny_cl :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hφjs_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_rj))
  have hBbig_open : IsOpen B_big_op := by
    have hEq : B_big_op = φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) r_j := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcb_rj (Metric.ball_subset_closedBall hy)
        exact ⟨φ_j.map_target hyt, by change φ_j (φ_j.symm y) ∈ Metric.ball 0 r_j; rwa [φ_j.right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
    rw [hEq]; exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball
  have hBtiny_op_open : IsOpen B_tiny_op := by
    have hEq : B_tiny_op = φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) (r_j / 2) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcb_rj (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy))
        exact ⟨φ_j.map_target hyt, by change φ_j (φ_j.symm y) ∈ Metric.ball 0 (r_j / 2); rwa [φ_j.right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
    rw [hEq]; exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball
  have hmorse5 : ∀ y : Euc 5, morseQuad 5 5 y = -(‖y‖ ^ 2) := fun y => by
    rw [morseQuad_eq_pos_sub_neg]
    have hp0 : posNormSq 5 5 y = 0 := Finset.sum_eq_zero fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
    linarith [negNormSq_add_posNormSq 5 5 y]
  have hflow_cont : Continuous (fun τ : ℝ => Φ_dn τ x) :=
    hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)
  have hno_hit : ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ x ∉ B_tiny_cl := by
    by_contra hhit; push Not at hhit
    let S : Set ℝ := {τ ∈ Set.Icc T_lo 0 | Φ_dn τ x ∈ B_tiny_cl}
    have hS_ne : S.Nonempty := by rcases hhit with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
    have hS_cpt : IsCompact S :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hBtiny_cpt.isClosed.preimage hflow_cont)) (fun _ h => h.1)
    obtain ⟨τ₁, hτ₁_S, hτ₁_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
    have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_S.1.2 fun h0 => by
      rcases hτ₁_S.2 with ⟨y, hy, hy_eq⟩; rw [h0, hΦ0] at hy_eq
      have hgx : g x = g p_j - ‖y‖ ^ 2 := by
        rw [← hy_eq, hquad_j y (hcb_rj (Metric.closedBall_subset_closedBall (by linarith) hy)), hmorse5]; ring
      linarith [sq_nonneg ‖y‖]
    have hnot_op : ∀ τ ∈ Set.Icc τ₁ 0, Φ_dn τ x ∉ B_tiny_op := by
      intro τ hτ hmem
      rcases lt_or_eq_of_le hτ.1 with hgt | rfl
      · exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ.1, hτ.2⟩,
          by rcases hmem with ⟨y, hy, hEq⟩; exact ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩) hgt
      · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
          (hflow_cont.continuousAt.eventually (hBtiny_op_open.mem_nhds hmem))
        let τ' : ℝ := min 0 (τ₁ + ε / 2)
        have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith)
        have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right 0 (τ₁ + ε / 2)]
        exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, min_le_left _ _⟩,
          by rcases hε_sub hτ'_ball with ⟨y, hy, hEq⟩; exact ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩) hτ'_gt
    have hlin_Icc : ∀ τ ∈ Set.Icc τ₁ 0, g (Φ_dn τ x) = g x + τ := fun τ hτ =>
      (wall_window_trapping_backward_avoiding hr_int hslab_mono hδ_pos hg hΦ0 hΦ_add hΦ_sm hΦ_deriv
        hWdn_open hXdn_g hXdn_walls hK_sub_W hx_win hfx_hi hτ₁_neg.le (by linarith [hτ₁_S.1.1]) hnot_op τ hτ).2.1
    have h0_not_big : Φ_dn 0 x ∉ B_big_op := by
      rw [hΦ0]; rintro ⟨y, hy, hy_eq⟩
      have hgx : g x = g p_j - ‖y‖ ^ 2 := by
        rw [← hy_eq, hquad_j y (hcb_rj (Metric.ball_subset_closedBall hy)), hmorse5]; ring
      linarith [sq_nonneg ‖y‖]
    let B_big_cl : Set (CappedInterior U) := φ_j.symm '' Metric.closedBall (0 : Euc 5) r_j
    have hBbig_cl_cpt : IsCompact B_big_cl :=
      (isCompact_closedBall _ _).image_of_continuousOn (hφjs_sm.continuousOn.mono hcb_rj)
    let S₂ : Set ℝ := {τ ∈ Set.Icc τ₁ 0 | Φ_dn τ x ∈ B_big_cl}
    have hS₂_ne : S₂.Nonempty := ⟨τ₁, ⟨le_rfl, hτ₁_neg.le⟩,
      by rcases hτ₁_S.2 with ⟨y, hy, hEq⟩; exact ⟨y, Metric.closedBall_subset_closedBall (by linarith) hy, hEq⟩⟩
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hBbig_cl_cpt.isClosed.preimage hflow_cont)) (fun _ h => h.1)
    obtain ⟨τ₂, hτ₂_S, hτ₂_max⟩ := hS₂_cpt.exists_isMaxOn hS₂_ne continuousOn_id
    have hτ₂_not_op : Φ_dn τ₂ x ∉ B_big_op := by
      intro hmem
      have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_S.1.2 fun h0 => h0_not_big (h0 ▸ hmem)
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hBbig_open.mem_nhds hmem))
      let τ' : ℝ := min 0 (τ₂ + ε / 2)
      have hτ'_gt : τ₂ < τ' := lt_min hτ₂_neg (by linarith)
      have hτ'_ball : τ' ∈ Metric.ball τ₂ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right 0 (τ₂ + ε / 2)]
      exact not_lt_of_ge (hτ₂_max ⟨⟨hτ₂_S.1.1.trans hτ'_gt.le, min_le_left _ _⟩,
        by rcases hε_sub hτ'_ball with ⟨y, hy, hEq⟩; exact ⟨y, Metric.ball_subset_closedBall hy, hEq⟩⟩) hτ'_gt
    rcases hτ₁_S.2 with ⟨y₁, hy₁, hEq₁⟩
    rcases hτ₂_S.2 with ⟨y₂, hy₂, hEq₂⟩
    have hn₁ : ‖y₁‖ ≤ r_j / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy₁
    have hn₂ : ‖y₂‖ = r_j := le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hy₂)
      (by by_contra hlt; push Not at hlt; exact hτ₂_not_op ⟨y₂, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hEq₂⟩)
    have hg₁ : g (Φ_dn τ₁ x) = g p_j - ‖y₁‖ ^ 2 := by
      rw [← hEq₁, hquad_j y₁ (hcb_rj (Metric.closedBall_subset_closedBall (by linarith) hy₁)), hmorse5]; ring
    have hg₂ : g (Φ_dn τ₂ x) = g p_j - r_j ^ 2 := by
      rw [← hEq₂, hquad_j y₂ (hcb_rj hy₂), hmorse5, hn₂]; ring
    have h1 := hlin_Icc τ₁ ⟨le_rfl, hτ₁_neg.le⟩
    have h2 := hlin_Icc τ₂ hτ₂_S.1
    nlinarith [norm_nonneg y₁, hτ₂_S.1.1]
  exact wall_window_trapping_backward_avoiding hr_int hslab_mono hδ_pos hg hΦ0 hΦ_add hΦ_sm hΦ_deriv
    hWdn_open hXdn_g hXdn_walls hK_sub_W hx_win hfx_hi hT_le0 hT_lo
    (fun τ hτ ⟨y, hy, hEq⟩ => hno_hit τ hτ ⟨y, Metric.ball_subset_closedBall hy, hEq⟩)

set_option maxHeartbeats 600000 in
omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Wall-Trapped Downward Avoidance of a Saddle Hyperbolic Core (`1 ≤ k_j ≤ 4`)**:
Starting from `x ∈ openWallWindow lo hi` at height `g x = g p_j + h_j` outside `C_j_cl`, the
downward trajectory `Φ_dn τ x` (`τ ∈ Icc T_lo 0`) NEVER hits `C_j_cl`, stays in
`openWallWindow (expandLo lo) (hi + 1) ∩ W_dn`, and satisfies `g (Φ_dn τ x) = g x + τ`! -/
private lemma downward_flow_avoids_hyperbolic_core_wt
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {k_j : ℕ} {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {p_j : CappedInterior U} {φ_j : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hφj_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j φ_j.source)
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad k_j 5 y)
    {R_j h_op h_j c_hyp_j a_lo c_top : ℝ}
    (hhop_le : h_op ≤ h_j) (hhj_pos : 0 < h_j) (hchyp_pos : 0 < c_hyp_j)
    (hcb_Rj : Metric.closedBall (0 : Euc 5) R_j ⊆ φ_j.target)
    (hchyp_lt : c_hyp_j < (h_j / 2) ^ 2)
    (h3hj_Rj : 3 * (h_j / 2) < (8 * R_j / 10) ^ 2)
    (hhi_le : g p_j + h_j ≤ c_top)
    {X_morse_j : SmoothVectorField 5 (CappedInterior U)}
    (hXmj_inv : ∀ x ∈ φ_j.source,
      mfderivReal 5 (fun z => morseHyperbolicProd k_j 5 (φ_j z)) x (X_morse_j.toFun x) = 0)
    {X_dn : SmoothVectorField 5 (CappedInterior U)}
    {Φ_dn : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_dn 0 x = x)
    (hΦ_add : ∀ s t x, Φ_dn s (Φ_dn t x) = Φ_dn (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_dn))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_dn τ x)) (X_dn.lieDeriv h (Φ_dn t x)) t)
    {W_dn W₀_j : Set (CappedInterior U)} (hWdn_open : IsOpen W_dn) (hW₀j_open : IsOpen W₀_j)
    (hXdn_g : ∀ x ∈ W_dn, X_dn.lieDeriv g x = 1)
    (hXdn_col : ∀ x ∈ W₀_j, X_dn.toFun x = (X_morse_j.lieDeriv g x)⁻¹ • X_morse_j.toFun x)
    {s : Bool}
    (hXdn_walls :
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
        if s then 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w
        else X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (k : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
        if s then X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0
        else 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w))
    {lo : Option ℕ} {hi : ℕ}
    (hK_sub_W : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1),
      a_lo ≤ g w → g w ≤ c_top →
      w ∉ (φ_j.symm '' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < h_op ∧
        morseHyperbolicProd k_j 5 y < c_hyp_j / 2}) → w ∈ W_dn)
    (hWall_sub :
      (φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_j / 10 ∧ |morseQuad k_j 5 y| ≤ h_j ∧
        c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y ∧ morseHyperbolicProd k_j 5 y ≤ c_hyp_j}) ⊆ W₀_j)
    {x : CappedInterior U} (hx_win : x ∈ openWallWindow r_sm slabCut lo hi)
    (hfx_eq : g x = g p_j + h_j)
    (hx_out : x ∉ φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ h_j ∧
      morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4})
    {T_lo : ℝ} (hT_lo : a_lo ≤ g x + T_lo) (hT_le0 : T_lo ≤ 0) :
    ∀ τ ∈ Set.Icc T_lo 0,
      Φ_dn τ x ∈ openWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
      g (Φ_dn τ x) = g x + τ ∧ Φ_dn τ x ∈ W_dn := by
  classical
  let C_cl : Set (CappedInterior U) := φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ h_j ∧
    morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4}
  let C_op : Set (CappedInterior U) := φ_j.symm '' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < h_op ∧
    morseHyperbolicProd k_j 5 y < c_hyp_j / 2}
  have hquad_cont : Continuous (morseQuad k_j 5) := by
    have hEq : morseQuad k_j 5 = fun y => posNormSq k_j 5 y - negNormSq k_j 5 y :=
      funext (morseQuad_eq_pos_sub_neg k_j 5)
    rw [hEq]; exact ((contDiff_posNormSq k_j 5).sub (contDiff_negNormSq k_j 5)).continuous
  have hCcl_cpt : IsCompact C_cl := by
    have hclosed : IsClosed {y : Euc 5 | |morseQuad k_j 5 y| ≤ h_j ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} :=
      (isClosed_le (continuous_abs.comp hquad_cont) continuous_const).inter
        (isClosed_le (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const)
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧
        |morseQuad k_j 5 y| ≤ h_j ∧ morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.inter hclosed) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ h_j ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧
        |morseQuad k_j 5 y| ≤ h_j ∧ morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} := by
      ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_cl]; rw [hEq]
    exact hsub.image_of_continuousOn (hφjs_sm.continuousOn.mono (by exact fun _ hy => hcb_Rj hy.1))
  have hCop_open : IsOpen C_op := by
    have hEq : C_op = φ_j.source ∩ φ_j ⁻¹' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < h_op ∧
        morseHyperbolicProd k_j 5 y < c_hyp_j / 2} := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcb_Rj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.1.le))
        exact ⟨φ_j.map_target hyt, by change ‖φ_j (φ_j.symm y)‖ < _ ∧ _ ∧ _; rwa [φ_j.right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
    rw [hEq]
    exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt (continuous_abs.comp hquad_cont) continuous_const).inter
          (isOpen_lt (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const)))
  have hCop_sub_Ccl : C_op ⊆ C_cl := by
    rintro _ ⟨y, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨y, ⟨h1.le, by linarith, by linarith⟩, rfl⟩
  have hflow_cont : Continuous (fun τ : ℝ => Φ_dn τ x) :=
    hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)
  have hno_hit : ∀ τ ∈ Set.Icc T_lo 0, Φ_dn τ x ∉ C_cl := by
    by_contra hhit; push Not at hhit
    let S : Set ℝ := {τ ∈ Set.Icc T_lo 0 | Φ_dn τ x ∈ C_cl}
    have hS_ne : S.Nonempty := by rcases hhit with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
    have hS_cpt : IsCompact S :=
      isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hCcl_cpt.isClosed.preimage hflow_cont)) (fun _ h => h.1)
    obtain ⟨τ₁, hτ₁_S, hτ₁_max⟩ := hS_cpt.exists_isMaxOn hS_ne continuousOn_id
    have hτ₁_neg : τ₁ < 0 := lt_of_le_of_ne hτ₁_S.1.2 fun h0 => by
      have h1 : Φ_dn τ₁ x ∈ C_cl := hτ₁_S.2; rw [h0, hΦ0] at h1; exact hx_out h1
    have hnot_op : ∀ τ ∈ Set.Icc τ₁ 0, Φ_dn τ x ∉ C_op := by
      intro τ hτ hmem
      rcases lt_or_eq_of_le hτ.1 with hgt | rfl
      · exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ.1, hτ.2⟩, hCop_sub_Ccl hmem⟩) hgt
      · obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
          (hflow_cont.continuousAt.eventually (hCop_open.mem_nhds hmem))
        let τ' : ℝ := min 0 (τ₁ + ε / 2)
        have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith)
        have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right 0 (τ₁ + ε / 2)]
        exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, min_le_left _ _⟩,
          hCop_sub_Ccl (hε_sub hτ'_ball)⟩) hτ'_gt
    have hlin_Icc : ∀ τ ∈ Set.Icc τ₁ 0, g (Φ_dn τ x) = g x + τ := fun τ hτ =>
      (wall_window_trapping_backward_avoiding hr_int hslab_mono hδ_pos hg hΦ0 hΦ_add hΦ_sm hΦ_deriv
        hWdn_open hXdn_g hXdn_walls hK_sub_W hx_win (by linarith) hτ₁_neg.le (by linarith [hτ₁_S.1.1]) hnot_op τ hτ).2.1
    rcases hτ₁_S.2 with ⟨y₁, ⟨hy₁_R, hy₁_q, hy₁_h⟩, hEq₁⟩
    have hy₁_tgt : y₁ ∈ φ_j.target := hcb_Rj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy₁_R))
    have hnsq : ‖y₁‖ ^ 2 < 3 * (h_j / 2) := by
      have hsum := negNormSq_add_posNormSq k_j 5 y₁
      have hdiff := morseQuad_eq_pos_sub_neg k_j 5 y₁
      have hsq : (morseQuad k_j 5 y₁) ^ 2 ≤ h_j ^ 2 := by have h1 := abs_le.mp hy₁_q; nlinarith
      have hsq_sum : (‖y₁‖ ^ 2) ^ 2 < (3 * (h_j / 2)) ^ 2 := by
        have h1 : (posNormSq k_j 5 y₁ + negNormSq k_j 5 y₁) ^ 2 =
            (posNormSq k_j 5 y₁ - negNormSq k_j 5 y₁) ^ 2 +
              4 * (negNormSq k_j 5 y₁ * posNormSq k_j 5 y₁) := by ring
        rw [add_comm (posNormSq k_j 5 y₁) (negNormSq k_j 5 y₁), hsum, ← hdiff] at h1
        have hprod : negNormSq k_j 5 y₁ * posNormSq k_j 5 y₁ ≤ 3 * c_hyp_j / 4 := hy₁_h
        nlinarith [sq_pos_of_pos hhj_pos]
      nlinarith [sq_nonneg ‖y₁‖]
    have hy₁_810 : ‖y₁‖ < 8 * R_j / 10 := by nlinarith [norm_nonneg y₁]
    have hτ₁_src : Φ_dn τ₁ x ∈ φ_j.source := by rw [← hEq₁]; exact φ_j.map_target hy₁_tgt
    have hφ_τ₁ : φ_j (Φ_dn τ₁ x) = y₁ := by rw [← hEq₁, φ_j.right_inv hy₁_tgt]
    have hq_τ₁ : morseQuad k_j 5 y₁ = h_j + τ₁ := by
      have h1 := hquad_j y₁ hy₁_tgt; have h2 := hlin_Icc τ₁ ⟨le_rfl, hτ₁_neg.le⟩
      rw [hEq₁, h2, hfx_eq] at h1; linarith
    by_cases hlt_half : morseHyperbolicProd k_j 5 y₁ < c_hyp_j / 2
    · let U_lt : Set (CappedInterior U) := φ_j.source ∩ φ_j ⁻¹'
        (Metric.ball (0 : Euc 5) R_j ∩ {y : Euc 5 | morseHyperbolicProd k_j 5 y < c_hyp_j / 2})
      have hUlt_open : IsOpen U_lt :=
        φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source
          (Metric.isOpen_ball.inter (isOpen_lt (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const))
      have hτ₁_Ult : Φ_dn τ₁ x ∈ U_lt :=
        ⟨hτ₁_src, by rw [hφ_τ₁, Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg y₁],
          by change morseHyperbolicProd k_j 5 (φ_j _) < _; rwa [hφ_τ₁]⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hUlt_open.mem_nhds hτ₁_Ult))
      let τ' : ℝ := min 0 (τ₁ + min (ε / 2) h_j)
      have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith [lt_min (half_pos hε_pos) hhj_pos])
      have hτ'_Icc : τ' ∈ Set.Icc τ₁ 0 := ⟨hτ'_gt.le, min_le_left _ _⟩
      have hτ'_ball : τ' ∈ Metric.ball τ₁ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_right 0 (τ₁ + min (ε / 2) h_j), min_le_left (ε / 2) h_j]
      have hτ'_mem := hε_sub hτ'_ball
      have hτ'_q : |morseQuad k_j 5 (φ_j (Φ_dn τ' x))| ≤ h_j := by
        have h1 := hquad_j (φ_j (Φ_dn τ' x)) (φ_j.map_source hτ'_mem.1)
        rw [φ_j.left_inv hτ'_mem.1, hlin_Icc τ' hτ'_Icc, hfx_eq] at h1
        have hmq : morseQuad k_j 5 (φ_j (Φ_dn τ' x)) = h_j + τ' := by linarith
        rw [hmq, abs_le]; exact ⟨by linarith [(abs_le.mp hy₁_q).1], by linarith [hτ'_Icc.2]⟩
      have hτ'_Ccl : Φ_dn τ' x ∈ C_cl :=
        ⟨φ_j (Φ_dn τ' x), ⟨(by simpa [Metric.mem_ball, dist_zero_right] using hτ'_mem.2.1 : ‖φ_j (Φ_dn τ' x)‖ < R_j).le,
          hτ'_q, by have hH : morseHyperbolicProd k_j 5 (φ_j (Φ_dn τ' x)) < c_hyp_j / 2 := hτ'_mem.2.2; linarith⟩,
          φ_j.left_inv hτ'_mem.1⟩
      exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, hτ'_Icc.2⟩, hτ'_Ccl⟩) hτ'_gt
    · -- Branch 2: `c_hyp_j / 2 ≤ H(y₁) ≤ 3*c_hyp_j/4`, so `Φ_dn τ₁ x` lies in the annular wall `W₀_j`,
      -- where `H(φ_j (Φ_dn τ x))` is locally CONSTANT along `Φ_dn`, forcing `Φ_dn τ' x ∈ C_cl` for `τ' > τ₁`!
      push Not at hlt_half
      have hτ₁_W₀ : Φ_dn τ₁ x ∈ W₀_j :=
        hWall_sub ⟨y₁, ⟨hy₁_810.le, hy₁_q, hlt_half, by linarith⟩, hEq₁⟩
      let U_wall : Set (CappedInterior U) := W₀_j ∩ (φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) R_j)
      have hUwall_open : IsOpen U_wall :=
        hW₀j_open.inter (φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball)
      have hτ₁_Uwall : Φ_dn τ₁ x ∈ U_wall :=
        ⟨hτ₁_W₀, hτ₁_src, by change φ_j _ ∈ Metric.ball 0 R_j; rw [hφ_τ₁, Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg y₁]⟩
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hUwall_open.mem_nhds hτ₁_Uwall))
      -- Build global smooth function `H_glob` agreeing with `morseHyperbolicProd ∘ φ_j` near `Φ_dn τ₁ x`!
      obtain ⟨χ_loc, W_loc, K_loc, hWloc_open, hτ₁_Wloc, hWloc_K, hKloc_cpt, hKloc_sub, hχloc_sm, _, hχloc_one, hχloc_van⟩ :=
        exists_smooth_bump_on_compact_in_open (n := 5) isCompact_singleton hUwall_open
          (Set.singleton_subset_iff.mpr hτ₁_Uwall)
      let H_glob : CappedInterior U → ℝ := fun z =>
        if z ∈ φ_j.source then χ_loc z * morseHyperbolicProd k_j 5 (φ_j z) else 0
      have hHglob_eq : ∀ z ∈ W_loc, H_glob z = morseHyperbolicProd k_j 5 (φ_j z) := fun z hz => by
        have hzU : z ∈ U_wall := hKloc_sub (hWloc_K hz)
        simp only [H_glob, hzU.2.1, ↓reduceIte, hχloc_one z hz, one_mul]
      have hHglob_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ H_glob := by
        intro z
        by_cases hzK : z ∈ K_loc
        · have hzsrc : z ∈ φ_j.source := (hKloc_sub hzK).2.1
          have hev : H_glob =ᶠ[𝓝 z] fun w => χ_loc w * morseHyperbolicProd k_j 5 (φ_j w) := by
            filter_upwards [φ_j.open_source.mem_nhds hzsrc] with w hw; simp [H_glob, hw]
          exact ((hχloc_sm z).mul ((contDiff_morseHyperbolicProd k_j 5).contMDiff.contMDiffAt.comp z
            (hφj_sm.contMDiffAt (φ_j.open_source.mem_nhds hzsrc)))).congr_of_eventuallyEq hev
        · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
          filter_upwards [hKloc_cpt.isClosed.isOpen_compl.mem_nhds hzK] with w hw
          dsimp only [H_glob]; split_ifs <;> simp [hχloc_van w hw]
      obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually ((hUwall_open.inter hWloc_open).mem_nhds ⟨hτ₁_Uwall, hτ₁_Wloc rfl⟩))
      have hH_const : ∀ u ∈ Metric.ball τ₁ ε₂, H_glob (Φ_dn u x) = H_glob (Φ_dn τ₁ x) := by
        intro u hu
        have hd0 : ∀ v ∈ Metric.ball τ₁ ε₂, HasDerivAt (fun s => H_glob (Φ_dn s x)) 0 v := fun v hv => by
          have hvM := hε₂_sub hv
          have hev : H_glob =ᶠ[𝓝 (Φ_dn v x)] fun z => morseHyperbolicProd k_j 5 (φ_j z) := by
            filter_upwards [hWloc_open.mem_nhds hvM.2] with z hz; exact hHglob_eq z hz
          have hlie0 : X_dn.lieDeriv H_glob (Φ_dn v x) = 0 := by
            change mfderivReal 5 H_glob (Φ_dn v x) (X_dn.toFun (Φ_dn v x)) = 0
            rw [mfderivReal_congr_of_eventuallyEq hev, hXdn_col _ hvM.1.1, map_smul, smul_eq_mul,
              hXmj_inv _ hvM.1.2.1, mul_zero]
          simpa [hlie0] using hΦ_deriv H_glob hHglob_sm v x
        exact Convex.is_const_of_fderivWithin_eq_zero (f := fun s => H_glob (Φ_dn s x)) (convex_ball τ₁ ε₂)
          (fun v hv => (hd0 v hv).differentiableAt.differentiableWithinAt)
          (fun v hv => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hv, (hd0 v hv).hasFDerivAt.fderiv]; ext; simp)
          hu (Metric.mem_ball_self hε₂_pos)
      let τ' : ℝ := min 0 (τ₁ + min (min (ε / 2) (ε₂ / 2)) h_j)
      have hτ'_gt : τ₁ < τ' := lt_min hτ₁_neg (by linarith [lt_min (lt_min (half_pos hε_pos) (half_pos hε₂_pos)) hhj_pos])
      have hτ'_Icc : τ' ∈ Set.Icc τ₁ 0 := ⟨hτ'_gt.le, min_le_left _ _⟩
      have hτ'_ball₂ : τ' ∈ Metric.ball τ₁ ε₂ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have h1 : min (min (ε / 2) (ε₂ / 2)) h_j ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [min_le_right 0 (τ₁ + min (min (ε / 2) (ε₂ / 2)) h_j)]
      have hτ'_M := hε₂_sub hτ'_ball₂
      have hH_eq : morseHyperbolicProd k_j 5 (φ_j (Φ_dn τ' x)) = morseHyperbolicProd k_j 5 y₁ := by
        rw [← hHglob_eq _ hτ'_M.2, hH_const τ' hτ'_ball₂, hHglob_eq _ (hτ₁_Wloc rfl), hφ_τ₁]
      have hτ'_q : |morseQuad k_j 5 (φ_j (Φ_dn τ' x))| ≤ h_j := by
        have h1 := hquad_j (φ_j (Φ_dn τ' x)) (φ_j.map_source hτ'_M.1.2.1)
        rw [φ_j.left_inv hτ'_M.1.2.1, hlin_Icc τ' hτ'_Icc, hfx_eq] at h1
        have hmq : morseQuad k_j 5 (φ_j (Φ_dn τ' x)) = h_j + τ' := by linarith
        rw [hmq, abs_le]; exact ⟨by linarith [(abs_le.mp hy₁_q).1], by linarith [hτ'_Icc.2]⟩
      have hτ'_Ccl : Φ_dn τ' x ∈ C_cl :=
        ⟨φ_j (Φ_dn τ' x), ⟨(by simpa [Metric.mem_ball, dist_zero_right] using hτ'_M.1.2.2 : ‖φ_j (Φ_dn τ' x)‖ < R_j).le,
          hτ'_q, by rw [hH_eq]; exact hy₁_h⟩, φ_j.left_inv hτ'_M.1.2.1⟩
      exact not_lt_of_ge (hτ₁_max ⟨⟨hτ₁_S.1.1.trans hτ'_gt.le, hτ'_Icc.2⟩, hτ'_Ccl⟩) hτ'_gt
  exact wall_window_trapping_backward_avoiding hr_int hslab_mono hδ_pos hg hΦ0 hΦ_add hΦ_sm hΦ_deriv
    hWdn_open hXdn_g hXdn_walls hK_sub_W hx_win (by linarith) hT_le0 hT_lo
    (fun τ hτ hmem => hno_hit τ hτ (hCop_sub_Ccl hmem))

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Shared Wall-Trapped Upper Regular Tube Builder** (used uniformly by all swap cases `k_i = 0`,
`k_j = 5`, and `1 ≤ k_i ≤ k_j ≤ 4`): constructs `(T_up, ρ_up, ε_up)` inside `O3` invariant under `X_new`! -/
private lemma exists_wall_trapped_upper_tube_5d
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {F : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ} {A_bot B_top : ℝ}
    (hF_cont : Continuous F) (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u)) (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {lo₀ : Option ℕ} {hi₀ : ℕ} {s : Bool}
    {X_new X_morse : SmoothVectorField 5 (CappedInterior U)}
    (hXnew_pos : ∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new)
    {p_i : CappedInterior U} {φ_i : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    {R_i δ η b₀ : ℝ} (hRi_pos : 0 < R_i) (hδ_pos' : 0 < δ) (hη_pos : 0 < η) (hδ_η : δ ≤ η / 4)
    (hδ_b₀ : g p_i + 2 * δ < b₀) (hAbot_lt : A_bot < g p_i + δ / 2) (hb₀_Btop : b₀ + η / 2 < B_top)
    (hcbRi : Metric.closedBall (0 : Euc 5) R_i ⊆ φ_i.target)
    (hXnew_eq_morse : ∀ w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100),
      g p_i ≤ g w → X_new.toFun w = X_morse.toFun w)
    (hno_crit_up : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1),
      g p_i + δ / 2 ≤ g w → g w ≤ b₀ + η / 2 → ¬ IsCriticalPt 5 g w)
    {C_p : Set (CappedInterior U)} (hCp_cpt : IsCompact C_p)
    (hCp_ball8 : C_p ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) (8 * R_i / 10))
    (hCp_win : C_p ⊆ openWallWindow r_sm slabCut lo₀ hi₀)
    {ρ_mid : CappedInterior U → ℝ}
    (hρmid_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_mid {w | |g w - g p_i| < 2 * δ})
    (hρmid_Icc : ∀ w, ρ_mid w ∈ Set.Icc (0 : ℝ) 1)
    (hρmid_van : ∀ w, |g w - g p_i| < 2 * δ → w ∉ C_p → ρ_mid w = 0)
    (hρmid_inv : ∀ w, |g w - g p_i| < 2 * δ → mfderivReal 5 ρ_mid w (X_morse.toFun w) = 0) :
    ∃ (T_up : Set (CappedInterior U)) (ρ_up : CappedInterior U → ℝ) (ε_up : ℝ),
      IsCompact T_up ∧
      T_up ⊆ openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1) ∧
      T_up ⊆ {w | g p_i + δ / 2 ≤ g w ∧ g w ≤ b₀ + η / 2} ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ_up ∧
      (∀ w, ρ_up w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_up, ρ_up w = 0) ∧
      (∀ w ∈ T_up, g w ∈ Set.Ioo (g p_i + 3 * δ / 4) b₀ → X_new.lieDeriv ρ_up w = 0) ∧
      0 < ε_up ∧ ε_up < δ / 8 ∧
      (∀ w : CappedInterior U, g w ∈ Set.Ioo (g p_i + 3 * δ / 4 - ε_up) (g p_i + 3 * δ / 4 + ε_up) →
        ρ_up w = ρ_mid w) := by
  let B3 : Set (CappedInterior U) := closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let O3 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let K_up : Set (CappedInterior U) := {w | w ∈ B3 ∧ g p_i + δ / 2 ≤ g w ∧ g w ≤ b₀ + η / 2}
  have hKup_cpt : IsCompact K_up := by
    have hEq : K_up = {w | w ∈ B3 ∧ g p_i + δ / 2 ≤ F w.1 ∧ F w.1 ≤ b₀ + η / 2} := by
      ext w; simp only [Set.mem_ofPred_eq, K_up, hFg]
    rw [hEq]; exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _ hAbot_lt hb₀_Btop
  have hKup_pos : ∀ w ∈ K_up, 0 < X_new.lieDeriv g w := fun w hw =>
    (hXnew_pos w).mpr (hno_crit_up w hw.1 hw.2.1 hw.2.2)
  obtain ⟨X_up, W_up, K_supp_up, hWup_open, hKup_Wup, _, hKsup_cpt, _, hXup_van, hXup_col, hXup_g, hXup_pos⟩ :=
    exists_compact_scalar_normalization_vf hg X_new hKup_cpt isOpen_univ (Set.subset_univ _) hKup_pos
  obtain ⟨Φ_up, hΦup0, hΦup_add, _, hΦup_sm, _, hΦup_deriv⟩ :=
    X_up.exists_global_smooth_flow_compact_support hKsup_cpt hXup_van
  let W₀_up : Set (CappedInterior U) :=
    W_up ∩ {w | g p_i < g w} ∩ (φ_i.source ∩ φ_i ⁻¹' Metric.ball (0 : Euc 5) (85 * R_i / 100))
  have hW₀up_open : IsOpen W₀_up :=
    (hWup_open.inter (isOpen_lt continuous_const hg.continuous)).inter
      (φ_i.continuousOn.isOpen_inter_preimage φ_i.open_source Metric.isOpen_ball)
  have hK₀up_sub : C_p ∩ {w | g p_i + δ / 2 ≤ g w ∧ g w ≤ g p_i + δ} ⊆ W₀_up ∩ W_up := by
    intro w ⟨hwCp, hlo, hhi⟩
    have hwW : w ∈ W_up := hKup_Wup ⟨openWallWindow_subset_closed _ _ _ _
      (openWallWindow_subset_expand r_sm hslab_mono _ _ (hCp_win hwCp)), hlo, by linarith⟩
    rcases hCp_ball8 hwCp with ⟨y, hy8, rfl⟩
    have hyt : y ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy8)
    exact ⟨⟨⟨hwW, by change g p_i < g (φ_i.symm y); linarith⟩, φ_i.map_target hyt,
      by change φ_i (φ_i.symm y) ∈ Metric.ball 0 (85 * R_i / 100); rw [φ_i.right_inv hyt]; exact Metric.closedBall_subset_ball (by linarith) hy8⟩, hwW⟩
  have hXup_morse_col : ∀ w ∈ W₀_up, X_up.toFun w = (X_morse.lieDeriv g w)⁻¹ • X_morse.toFun w := fun w hw => by
    have hw85 : w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100) :=
      ⟨φ_i w, Metric.ball_subset_closedBall hw.2.2, φ_i.left_inv hw.2.1⟩
    rw [hXup_col w hw.1.1]
    have hEq := hXnew_eq_morse w hw85 hw.1.2.le
    have hlie : X_new.lieDeriv g w = X_morse.lieDeriv g w := by
      change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
    rw [hlie, hEq]
  have hXup_walls :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_up → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X_up.lieDeriv (r_sm ∘ Subtype.val) w else X_up.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_up → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X_up.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X_up.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hlie : ∀ w ∈ W_up, X_up.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_new.lieDeriv g w)⁻¹ * X_new.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_up.toFun w) = _
      rw [hXup_col w hw, map_smul, smul_eq_mul]; rfl
    constructor
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXup_pos w hw); have h1 := hXnew_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXup_pos w hw); have h1 := hXnew_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  have hflow_up_O3 : ∀ z ∈ C_p, g p_i + 9 * δ / 16 ≤ g z → g z ≤ g p_i + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) (b₀ - (g p_i + 3 * δ / 4) + δ / 16), Φ_up t z ∈ O3 ∧ Φ_up t z ∈ W_up := by
    intro z hzCp hlo hhi t ht
    have htr := wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦup0 hΦup_add hΦup_sm hΦup_deriv
      hWup_open hXup_g hXup_walls hKup_Wup (hCp_win hzCp) ⟨by linarith, by linarith⟩
      ⟨by linarith [ht.1], by linarith [ht.2, hδ_η]⟩ t Set.right_mem_uIcc
    exact ⟨htr.1, htr.2.2⟩
  obtain ⟨T_up, ρ_up, ε_up, hTup_cpt, hTup_W, hTup_band, hTup_mem, hρup_sm, hρup_Icc, hρup_van,
      _, hρup_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
    exists_half_tube_from_normalized_vf_local hg hδ_pos' hη_pos hδ_η hδ_b₀ hCp_cpt hρmid_sm hρmid_Icc
      hρmid_van hρmid_inv hWup_open hW₀up_open hK₀up_sub hXup_g hXup_morse_col hΦup0 hΦup_add hΦup_sm hΦup_deriv
      (fun z hz hlo hhi t ht => (hflow_up_O3 z hz hlo hhi t ht).2)
  have hTup_O3 : T_up ⊆ O3 := fun x hx => by
    obtain ⟨z, hzCp, hlo, hhi, t, ht, rfl⟩ := hTup_mem x hx; exact (hflow_up_O3 z hzCp hlo hhi t ht).1
  have hXnew_up_inv : ∀ w ∈ T_up, g w ∈ Set.Ioo (g p_i + 3 * δ / 4) b₀ → X_new.lieDeriv ρ_up w = 0 := by
    intro w hw hgw
    have h1 := hρup_inv w hw hgw
    change mfderivReal 5 ρ_up w (X_up.toFun w) = 0 at h1
    rw [hXup_col w (hTup_W hw), map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (hXup_pos w (hTup_W hw)).ne')
  exact ⟨T_up, ρ_up, ε_up, hTup_cpt, hTup_O3, hTup_band, hρup_sm, hρup_Icc, hρup_van,
    hXnew_up_inv, hεup_pos, hεup_δ8, hseam_up⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Helper: open neighborhood of a point `p` inside open `O` avoiding ALL closed wall collars
`|r_sm w - slabCut j| ≤ δ_wall j` (when `p` itself avoids all closed wall collars). -/
private lemma exists_wall_free_chart_ball_5d
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {p : CappedInterior U} {φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    {O : Set (CappedInterior U)} (hO_open : IsOpen O) (hp_O : p ∈ O)
    (hp_no_wall : ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|) :
    ∃ R > 0, Metric.closedBall (0 : Euc 5) R ⊆ φ.target ∧
      φ.symm '' Metric.closedBall (0 : Euc 5) R ⊆ O ∧
      ∀ (j : ℕ) (w : CappedInterior U),
        w ∈ φ.symm '' Metric.closedBall (0 : Euc 5) R → δ_wall j < |r_sm w.1 - slabCut j| := by
  have hslab_unbdd : ∀ n : ℕ, slabCut 0 + (n : ℝ) * (1 / 4) ≤ slabCut n := fun n => by
    induction n with | zero => simp | succ k ih => push_cast; linarith [hslab_step k]
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  obtain ⟨N_hi, hNhi⟩ := exists_nat_gt (4 * (r_sm p.1 + 2 - slabCut 0) + 1)
  have hp_lt_Nhi : r_sm p.1 + 1 < slabCut N_hi := by linarith [hslab_unbdd N_hi]
  let U_nw : Set (CappedInterior U) :=
    O ∩ {w | r_sm w.1 + 1 < slabCut N_hi} ∩
      ⋂ j ∈ Finset.range (N_hi + 1), {w | δ_wall j < |r_sm w.1 - slabCut j|}
  have hUnw_open : IsOpen U_nw :=
    (hO_open.inter (isOpen_lt (hr_int.continuous.add continuous_const) continuous_const)).inter
      (isOpen_biInter_finset fun j _ =>
        isOpen_lt continuous_const (continuous_abs.comp (hr_int.continuous.sub continuous_const)))
  have hp_Unw : p ∈ U_nw :=
    ⟨⟨hp_O, hp_lt_Nhi⟩, Set.mem_iInter₂.mpr fun j _ => hp_no_wall j⟩
  have hUnw_no_wall : ∀ (j : ℕ) (w : CappedInterior U), w ∈ U_nw → δ_wall j < |r_sm w.1 - slabCut j| := by
    intro j w hw
    by_cases hj : j < N_hi + 1
    · exact Set.mem_iInter₂.mp hw.2 j (Finset.mem_range.mpr hj)
    · have h1 : slabCut N_hi ≤ slabCut j := hslab_mono.monotone (by omega)
      have h2 : r_sm w.1 + 1 < slabCut N_hi := hw.1.2
      rw [abs_of_neg (by linarith)]; linarith [hδ_le j]
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' U_nw) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hUnw_open
  have h0mem : (0 : Euc 5) ∈ φ.target ∩ φ.symm ⁻¹' U_nw :=
    ⟨by rw [← hφp]; exact φ.map_source hp_src,
      by change φ.symm 0 ∈ U_nw; rw [← hφp, φ.left_inv hp_src]; exact hp_Unw⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  refine ⟨r / 2, half_pos hr_pos,
    fun y hy => (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).1,
    fun _ ⟨y, hy, hEq⟩ => by rw [← hEq]; exact (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).2.1.1,
    fun j _ ⟨y, hy, hEq⟩ => by rw [← hEq]; exact hUnw_no_wall j _ (hr_sub (Metric.closedBall_subset_ball (by linarith) hy)).2⟩

set_option maxHeartbeats 1600000 in
omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Case 3 (`1 ≤ k_i ≤ k_j ≤ 4`, `p_j ∈ O3`) Wall-Trapped Adjacent-Swap Tube & Global Gradient Update**:
Uses `exists_wall_preserving_separating_flow_5d`, the un-normalization trick
`X_new = X_a + (X_a.lieDeriv g) • Y_tot` (avoiding any height-band blending!),
`morse_desc_radial_flow_eq_wt`, and `downward_flow_avoids_hyperbolic_core_wt`! -/
private lemma exists_wall_trapped_swap_case3_5d
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k)
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {F : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ} {A_bot B_top : ℝ}
    (hF_cont : Continuous F) (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u)) (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {s : Bool} {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    {lo₀ : Option ℕ} {hi₀ : ℕ}
    {k_i k_j : ℕ} (hki_pos : 1 ≤ k_i) (hk_le : k_i ≤ k_j) (hkj_le : k_j ≤ 4)
    {p_i p_j : CappedInterior U}
    (hpi_win : p_i ∈ openWallWindow r_sm slabCut lo₀ hi₀)
    (hpj_O3 : p_j ∈ openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1))
    (hpi_no_wall : ∀ j : ℕ, δ_wall j < |r_sm p_i.1 - slabCut j|)
    (hpj_no_wall : ∀ j : ℕ, δ_wall j < |r_sm p_j.1 - slabCut j|)
    (hgp_lt : g p_j < g p_i)
    {φ_i φ_j : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hpi_src : p_i ∈ φ_i.source) (hφip : φ_i p_i = 0)
    (hφi_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i φ_i.source)
    (hφis_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i.symm φ_i.target)
    (hquad_i : ∀ y ∈ φ_i.target, g (φ_i.symm y) = g p_i + morseQuad k_i 5 y)
    (hpj_src : p_j ∈ φ_j.source) (hφjp : φ_j p_j = 0)
    (hφj_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j φ_j.source)
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad k_j 5 y)
    {a₀ b₀ η : ℝ} (hη_pos : 0 < η) (ha₀_lt : a₀ < g p_j) (hb₀_gt : g p_i < b₀)
    (hAbot_lt : A_bot < a₀ - η) (hb₀_Btop : b₀ + η < B_top)
    (honly_two : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2),
      a₀ - η ≤ g w → g w ≤ b₀ + η → IsCriticalPt 5 g w → w = p_i ∨ w = p_j) :
    ∃ (X_new : SmoothVectorField 5 (CappedInterior U)) (K_x T_r : Set (CappedInterior U))
      (ρ : CappedInterior U → ℝ),
      IsCompact K_x ∧
      K_x ⊆ openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2) ∧
      (∀ w ∉ K_x, X_new.toFun w = X.toFun w) ∧
      (∀ w, 0 ≤ X_new.lieDeriv g w) ∧
      (∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall s X_new ∧
      IsCompact T_r ∧
      T_r ⊆ openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2) ∧
      T_r ⊆ {w | a₀ - η ≤ g w ∧ g w ≤ b₀ + η} ∧
      p_i ∈ T_r ∧ p_j ∉ T_r ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_r, ρ w = 0) ∧
      (ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ)) ∧
      (∀ w ∈ T_r, g w ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hki_le5 : k_i ≤ 5 := by omega
  have hkj_le5 : k_j ≤ 5 := by omega
  let O1 : Set (CappedInterior U) := openWallWindow r_sm slabCut lo₀ hi₀
  let O3 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let B3 : Set (CappedInterior U) := closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let O5 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2)
  let B5 : Set (CappedInterior U) := closedWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2)
  have hO1_open : IsOpen O1 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hO3_open : IsOpen O3 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hO1_O3 : O1 ⊆ O3 := openWallWindow_subset_expand r_sm hslab_mono _ _
  have hO3_O5 : O3 ⊆ O5 := openWallWindow_subset_expand r_sm hslab_mono _ _
  have hB3_B5 : B3 ⊆ B5 := fun w hw => by
    cases lo₀ with
    | none => exact le_trans hw (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
    | some k0 =>
      cases k0 with
      | zero => exact le_trans hw (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
      | succ j =>
        cases j with
        | zero => exact le_trans hw.2 (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
        | succ m =>
          exact ⟨le_trans (hslab_mono (by omega : m < m + 1)).le hw.1,
            le_trans hw.2 (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le⟩
  have hpij_ne : p_i ≠ p_j := fun h => by rw [h] at hgp_lt; exact lt_irrefl _ hgp_lt
  obtain ⟨U_i0, U_j0, hUi0_open, hUj0_open, hpi_Ui0, hpj_Uj0, hUij0_disj⟩ := t2_separation hpij_ne
  obtain ⟨R_i, hRi_pos, hcbRi, hBi_O1, hBi_nw⟩ :=
    exists_wall_free_chart_ball_5d hr_int hslab_step hδ_le hpi_src hφip (hO1_open.inter hUi0_open)
      ⟨hpi_win, hpi_Ui0⟩ hpi_no_wall
  obtain ⟨R_j, hRj_pos, hcbRj, hBj_O3, hBj_nw⟩ :=
    exists_wall_free_chart_ball_5d hr_int hslab_step hδ_le hpj_src hφjp (hO3_open.inter hUj0_open)
      ⟨hpj_O3, hpj_Uj0⟩ hpj_no_wall
  have hBi_Bj_disj : Disjoint (φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i)
      (φ_j.symm '' Metric.closedBall (0 : Euc 5) R_j) :=
    hUij0_disj.mono (hBi_O1.trans Set.inter_subset_right) (hBj_O3.trans Set.inter_subset_right)
  -- Helper: Morse chart points are critical iff `y = 0`!
  have hpi_crit : IsCriticalPt 5 g p_i := by
    rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_i hφi_sm hφis_sm) hpi_src ((hg p_i).of_le (by norm_num))]
    have hev : g ∘ φ_i.symm =ᶠ[𝓝 (φ_i p_i)] fun z => g p_i + (posNormSq k_i 5 z - negNormSq k_i 5 z) := by
      filter_upwards [φ_i.open_target.mem_nhds (φ_i.map_source hpi_src)] with z hz
      rw [← morseQuad_eq_pos_sub_neg]; exact hquad_i z hz
    rw [hev.fderiv_eq, hφip]
    have hd := ((hasFDerivAt_posNormSq k_i 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq k_i 5 (0 : Euc 5))).const_add (g p_i)
    have h0 : (∑ i ∈ Finset.filter (fun j : Fin 5 => k_i ≤ j.1) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
        (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < k_i) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
        (0 : Euc 5 →L[ℝ] ℝ) := by simp
    rw [h0] at hd; exact hd.fderiv
  have hpj_crit : IsCriticalPt 5 g p_j := by
    rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_j hφj_sm hφjs_sm) hpj_src ((hg p_j).of_le (by norm_num))]
    have hev : g ∘ φ_j.symm =ᶠ[𝓝 (φ_j p_j)] fun z => g p_j + (posNormSq k_j 5 z - negNormSq k_j 5 z) := by
      filter_upwards [φ_j.open_target.mem_nhds (φ_j.map_source hpj_src)] with z hz
      rw [← morseQuad_eq_pos_sub_neg]; exact hquad_j z hz
    rw [hev.fderiv_eq, hφjp]
    have hd := ((hasFDerivAt_posNormSq k_j 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq k_j 5 (0 : Euc 5))).const_add (g p_j)
    have h0 : (∑ i ∈ Finset.filter (fun j : Fin 5 => k_j ≤ j.1) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
        (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < k_j) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
        (0 : Euc 5 →L[ℝ] ℝ) := by simp
    rw [h0] at hd; exact hd.fderiv
  -- Step 1: Blend `X` with `X_morse_i` on `B_i` and `X_morse_j` on `B_j` into `X_a`!
  obtain ⟨X_morse_i, χ_mi, _, _, _, hχmi_one, hXmi_nn, hXmi_lie, _, hXmi_cv, hXmi_inv⟩ :=
    exists_morse_chart_vf_5d hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hcbRi
  obtain ⟨X_morse_j, χ_mj, _, _, _, hχmj_one, hXmj_nn, hXmj_lie, _, _, hXmj_inv⟩ :=
    exists_morse_chart_vf_5d hg hpj_src hφjp hφj_sm hφjs_sm hquad_j hRj_pos hcbRj
  obtain ⟨χ_bi, hχbi_sm, hχbi_Icc, hχbi_one, hχbi_van, hKbi_cpt, _⟩ :=
    chartBump φ_i hφi_sm (0 : Euc 5) (r₁ := 85 * R_i / 100) (r₂ := 9 * R_i / 10)
      (by positivity) (by linarith) ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)
  obtain ⟨χ_bj, hχbj_sm, hχbj_Icc, hχbj_one, hχbj_van, hKbj_cpt, _⟩ :=
    chartBump φ_j hφj_sm (0 : Euc 5) (r₁ := 85 * R_j / 100) (r₂ := 9 * R_j / 10)
      (by positivity) (by linarith) ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRj)
  let K_bi : Set (CappedInterior U) := φ_i.symm '' Metric.closedBall (0 : Euc 5) (9 * R_i / 10)
  let K_bj : Set (CappedInterior U) := φ_j.symm '' Metric.closedBall (0 : Euc 5) (9 * R_j / 10)
  let K_a : Set (CappedInterior U) := K_bi ∪ K_bj
  have hKa_cpt : IsCompact K_a := hKbi_cpt.union hKbj_cpt
  have hKbi_Bi : K_bi ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i :=
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hKbj_Bj : K_bj ⊆ φ_j.symm '' Metric.closedBall (0 : Euc 5) R_j :=
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hKbi_O1 : K_bi ⊆ O1 := hKbi_Bi.trans (hBi_O1.trans Set.inter_subset_left)
  have hKbj_O3 : K_bj ⊆ O3 := hKbj_Bj.trans (hBj_O3.trans Set.inter_subset_left)
  have hKa_O5 : K_a ⊆ O5 := Set.union_subset (hKbi_O1.trans (hO1_O3.trans hO3_O5)) (hKbj_O3.trans hO3_O5)
  have hKa_nw : ∀ (j : ℕ) (w : CappedInterior U), w ∈ K_a → δ_wall j < |r_sm w.1 - slabCut j| := by
    rintro j w (hw | hw)
    · exact hBi_nw j w (hKbi_Bi hw)
    · exact hBj_nw j w (hKbj_Bj hw)
  have hKbi_Kbj_disj : Disjoint K_bi K_bj := hBi_Bj_disj.mono hKbi_Bi hKbj_Bj
  let X_a : SmoothVectorField 5 (CappedInterior U) :=
    ((X.smul (fun w => 1 - χ_bi w - χ_bj w) ((contMDiff_const.sub hχbi_sm).sub hχbj_sm)).add
      (X_morse_i.smul χ_bi hχbi_sm)).add (X_morse_j.smul χ_bj hχbj_sm)
  have hXa_out : ∀ w ∉ K_a, X_a.toFun w = X.toFun w := fun w hw => by
    have h1 : χ_bi w = 0 := hχbi_van w (fun h => hw (Or.inl h))
    have h2 : χ_bj w = 0 := hχbj_van w (fun h => hw (Or.inr h))
    change ((1 - χ_bi w - χ_bj w) • X.toFun w + χ_bi w • X_morse_i.toFun w) + χ_bj w • X_morse_j.toFun w = X.toFun w
    rw [h1, h2]; simp
  have hXa_eq_mi : ∀ w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100),
      X_a.toFun w = X_morse_i.toFun w := fun w hw => by
    have h1 : χ_bi w = 1 := hχbi_one w hw
    have hw_bi : w ∈ K_bi := Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hw
    have h2 : χ_bj w = 0 := hχbj_van w (Set.disjoint_left.mp hKbi_Kbj_disj hw_bi)
    change ((1 - χ_bi w - χ_bj w) • X.toFun w + χ_bi w • X_morse_i.toFun w) + χ_bj w • X_morse_j.toFun w = X_morse_i.toFun w
    rw [h1, h2]; simp
  have hXa_eq_mj : ∀ w ∈ φ_j.symm '' Metric.closedBall (0 : Euc 5) (85 * R_j / 100),
      X_a.toFun w = X_morse_j.toFun w := fun w hw => by
    have h1 : χ_bj w = 1 := hχbj_one w hw
    have hw_bj : w ∈ K_bj := Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hw
    have h2 : χ_bi w = 0 := hχbi_van w (Set.disjoint_right.mp hKbi_Kbj_disj hw_bj)
    change ((1 - χ_bi w - χ_bj w) • X.toFun w + χ_bi w • X_morse_i.toFun w) + χ_bj w • X_morse_j.toFun w = X_morse_j.toFun w
    rw [h1, h2]; simp
  have hXa_lie : ∀ w, X_a.lieDeriv g w =
      (1 - χ_bi w - χ_bj w) * X.lieDeriv g w + χ_bi w * X_morse_i.lieDeriv g w + χ_bj w * X_morse_j.lieDeriv g w := fun w => by
    dsimp only [X_a]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul,
      SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]
  have hχ_sum_le : ∀ w, χ_bi w + χ_bj w ≤ 1 := fun w => by
    by_cases h1 : w ∈ K_bi
    · rw [hχbj_van w (Set.disjoint_left.mp hKbi_Kbj_disj h1), add_zero]; exact (hχbi_Icc w).2
    · rw [hχbi_van w h1, zero_add]; exact (hχbj_Icc w).2
  have hXa_nn : ∀ w, 0 ≤ X_a.lieDeriv g w := fun w => by
    rw [hXa_lie w]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith [hχ_sum_le w]) (hX_nn w))
      (mul_nonneg (hχbi_Icc w).1 (hXmi_nn w))) (mul_nonneg (hχbj_Icc w).1 (hXmj_nn w))
  have hXa_pos : ∀ w, 0 < X_a.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := by
    intro w; constructor
    · intro hp hc; rw [← mfderivReal_eq_zero_iff 5] at hc
      have h0 : X_a.lieDeriv g w = 0 := by change mfderivReal 5 g w (X_a.toFun w) = 0; rw [hc]; rfl
      linarith
    · intro hreg
      have hXp := (hX_pos w).mpr hreg
      rw [hXa_lie w]
      by_cases h1 : χ_bi w ≠ 0
      · have hw_bi : w ∈ K_bi := by by_contra hnot; exact h1 (hχbi_van w hnot)
        rcases hw_bi with ⟨y, hy9, rfl⟩
        have hyt : y ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy9)
        have hne : φ_i.symm y ≠ p_i := fun hEq => hreg (hEq ▸ hpi_crit)
        have hy0 : y ≠ 0 := fun h0 => hne (by rw [h0, ← hφip, φ_i.left_inv hpi_src])
        have hXmi_p : 0 < X_morse_i.lieDeriv g (φ_i.symm y) := by
          rw [hXmi_lie _ (φ_i.map_target hyt), hχmi_one _ ⟨y, hy9, rfl⟩, one_mul, φ_i.right_inv hyt]
          have : 0 < ‖y‖ := norm_pos_iff.mpr hy0; positivity
        have hχp : 0 < χ_bi (φ_i.symm y) := lt_of_le_of_ne (hχbi_Icc _).1 (Ne.symm h1)
        have hnn1 : 0 ≤ (1 - χ_bi (φ_i.symm y) - χ_bj (φ_i.symm y)) * X.lieDeriv g (φ_i.symm y) :=
          mul_nonneg (by linarith [hχ_sum_le (φ_i.symm y)]) hXp.le
        have hnn2 : 0 ≤ χ_bj (φ_i.symm y) * X_morse_j.lieDeriv g (φ_i.symm y) :=
          mul_nonneg (hχbj_Icc _).1 (hXmj_nn _)
        linarith [mul_pos hχp hXmi_p]
      · push Not at h1
        by_cases h2 : χ_bj w ≠ 0
        · have hw_bj : w ∈ K_bj := by by_contra hnot; exact h2 (hχbj_van w hnot)
          rcases hw_bj with ⟨y, hy9, rfl⟩
          have hyt : y ∈ φ_j.target := hcbRj (Metric.closedBall_subset_closedBall (by linarith) hy9)
          have hne : φ_j.symm y ≠ p_j := fun hEq => hreg (hEq ▸ hpj_crit)
          have hy0 : y ≠ 0 := fun h0 => hne (by rw [h0, ← hφjp, φ_j.left_inv hpj_src])
          have hXmj_p : 0 < X_morse_j.lieDeriv g (φ_j.symm y) := by
            rw [hXmj_lie _ (φ_j.map_target hyt), hχmj_one _ ⟨y, hy9, rfl⟩, one_mul, φ_j.right_inv hyt]
            have : 0 < ‖y‖ := norm_pos_iff.mpr hy0; positivity
          have hχp : 0 < χ_bj (φ_j.symm y) := lt_of_le_of_ne (hχbj_Icc _).1 (Ne.symm h2)
          have hnn1 : 0 ≤ (1 - χ_bi (φ_j.symm y) - χ_bj (φ_j.symm y)) * X.lieDeriv g (φ_j.symm y) :=
            mul_nonneg (by linarith [hχ_sum_le (φ_j.symm y)]) hXp.le
          have hnn2 : 0 ≤ χ_bi (φ_j.symm y) * X_morse_i.lieDeriv g (φ_j.symm y) :=
            mul_nonneg (hχbi_Icc _).1 (hXmi_nn _)
          linarith [mul_pos hχp hXmj_p]
        · push Not at h2; rw [h1, h2]; simpa using hXp
  have hXa_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_a := by
    have heq : ∀ (j : ℕ) (w : CappedInterior U), |r_sm w.1 - slabCut j| ≤ δ_wall j →
        X_a.lieDeriv (r_sm ∘ Subtype.val) w = X.lieDeriv (r_sm ∘ Subtype.val) w := fun j w hw => by
      have hnot : w ∉ K_a := fun hK => not_lt_of_ge hw (hKa_nw j w hK)
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_a.toFun w) = _; rw [hXa_out w hnot]; rfl
    exact ⟨fun j w hw => by rw [heq (2 * j) w hw]; exact hX_walls.1 j w hw,
      fun j w hw => by rw [heq (2 * j + 1) w hw]; exact hX_walls.2 j w hw⟩
  -- Step 2: Choose `δ > 0` and height levels `a_mid < c₁ < c₂ < b_mid`, normalize `X_a` on `B5 ∩ [a_mid, b_mid]`!
  let δ : ℝ :=
    min (min ((g p_i - g p_j) / 16) (min ((g p_j - a₀) / 4) ((b₀ - g p_i) / 4)))
      (min (η / 4) (min ((8 * R_i / 10) ^ 2 / 16) ((8 * R_j / 10) ^ 2 / 16)))
  have hδ_pos' : 0 < δ :=
    lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      (lt_min (by linarith) (lt_min (by positivity) (by positivity)))
  have h16δ_gap : 16 * δ ≤ g p_i - g p_j := by
    have : δ ≤ (g p_i - g p_j) / 16 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h4δ_a₀ : 4 * δ ≤ g p_j - a₀ := by
    have : δ ≤ (g p_j - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
  have h4δ_b₀ : 4 * δ ≤ b₀ - g p_i := by
    have : δ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
  have hδ_η : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h16δ_Ri : 16 * δ ≤ (8 * R_i / 10) ^ 2 := by
    have : δ ≤ (8 * R_i / 10) ^ 2 / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
  have h16δ_Rj : 16 * δ ≤ (8 * R_j / 10) ^ 2 := by
    have : δ ≤ (8 * R_j / 10) ^ 2 / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
  let a_mid : ℝ := g p_j + 15 * δ / 8
  let c₁ : ℝ := g p_j + 2 * δ
  let c₂ : ℝ := g p_i - 3 * δ
  let b_mid : ℝ := g p_i - δ / 2
  let K_mid : Set (CappedInterior U) := {w | w ∈ B5 ∧ a_mid ≤ g w ∧ g w ≤ b_mid}
  have hKmid_cpt : IsCompact K_mid := by
    have hEq : K_mid = {w | w ∈ B5 ∧ a_mid ≤ F w.1 ∧ F w.1 ≤ b_mid} := by
      ext w; simp only [Set.mem_ofPred_eq, K_mid, hFg]
    rw [hEq]
    exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _
      (by dsimp [a_mid]; linarith) (by dsimp [b_mid]; linarith)
  have hKmid_pos : ∀ w ∈ K_mid, 0 < X_a.lieDeriv g w := fun w hw =>
    (hXa_pos w).mpr fun hc => by
      have hlo : g p_j + 15 * δ / 8 ≤ g w := hw.2.1
      have hhi : g w ≤ g p_i - δ / 2 := hw.2.2
      rcases honly_two w hw.1 (by linarith) (by linarith) hc with rfl | rfl <;> linarith
  obtain ⟨X₀_mid, W_mid, K_supp_mid, hWmid_open, hKmid_W, _, hKsmid_cpt, _, hX₀mid_van, hX₀mid_col, hX₀mid_g, hXa_pos_Wmid⟩ :=
    exists_compact_scalar_normalization_vf hg X_a hKmid_cpt isOpen_univ (Set.subset_univ _) hKmid_pos
  obtain ⟨Φ₀_mid, hΦ₀m0, hΦ₀m_add, _, hΦ₀m_sm, hΦ₀m_curve, hΦ₀m_deriv⟩ :=
    X₀_mid.exists_global_smooth_flow_compact_support hKsmid_cpt hX₀mid_van
  -- Step 3: Call Part 2A `exists_wall_preserving_separating_flow_5d` on `S_asc_j(2*δ) ⊆ O3` vs `S_desc_i(3*δ) ⊆ O1`!
  obtain ⟨R_ca, R_oa, hemi_a, hRca_pos, hRca_lt, hhemia_sm, hhemia_sph, hhemia_cov⟩ :=
    exists_smooth_sphere_hemisphere_cover (d := 5 - k_j) (by omega)
      (r := Real.sqrt (2 * δ)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨R_cb, R_ob, hemi_b, hRcb_pos, hRcb_lt, hhemib_sm, hhemib_sph, hhemib_cov⟩ :=
    exists_smooth_sphere_hemisphere_cover (d := k_i) hki_pos
      (r := Real.sqrt (3 * δ)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨A_cnt, ⟨eqA⟩⟩ : ∃ n : ℕ, Nonempty ((Fin (5 - k_j) × Bool) ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨B_cnt, ⟨eqB⟩⟩ : ∃ n : ℕ, Nonempty ((Fin k_i × Bool) ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let α_f : Fin A_cnt → Euc ((5 - k_j) - 1) → CappedInterior U := fun a w =>
    φ_j.symm (embPos5_wt k_j hkj_le5 (hemi_a (eqA.symm a) w))
  let β_f : Fin B_cnt → Euc (k_i - 1) → CappedInterior U := fun b w =>
    φ_i.symm (embNeg5_wt k_i hki_le5 (hemi_b (eqB.symm b) w))
  have hα_ball8 : ∀ (a : Fin A_cnt) (w : Euc ((5 - k_j) - 1)), w ∈ Metric.ball 0 R_oa →
      embPos5_wt k_j hkj_le5 (hemi_a (eqA.symm a) w) ∈ Metric.closedBall (0 : Euc 5) (8 * R_j / 10) := by
    intro a w hw
    have hsp := hhemia_sph (eqA.symm a) w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embPos5_wt_neg_pos hkj_le5 (hemi_a (eqA.symm a) w)
    have hnsq : ‖embPos5_wt k_j hkj_le5 (hemi_a (eqA.symm a) w)‖ ^ 2 = 2 * δ := by
      have hs := negNormSq_add_posNormSq k_j 5 (embPos5_wt k_j hkj_le5 (hemi_a (eqA.symm a) w))
      rw [hnp.1, hnp.2, hsp, Real.sq_sqrt (by positivity)] at hs; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (embPos5_wt k_j hkj_le5 (hemi_a (eqA.symm a) w)), h16δ_Rj]
  have hβ_ball8 : ∀ (b : Fin B_cnt) (w : Euc (k_i - 1)), w ∈ Metric.ball 0 R_ob →
      embNeg5_wt k_i hki_le5 (hemi_b (eqB.symm b) w) ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) := by
    intro b w hw
    have hsp := hhemib_sph (eqB.symm b) w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embNeg5_wt_neg_pos hki_le5 (hemi_b (eqB.symm b) w)
    have hnsq : ‖embNeg5_wt k_i hki_le5 (hemi_b (eqB.symm b) w)‖ ^ 2 = 3 * δ := by
      have hs := negNormSq_add_posNormSq k_i 5 (embNeg5_wt k_i hki_le5 (hemi_b (eqB.symm b) w))
      rw [hnp.1, hnp.2, hsp, Real.sq_sqrt (by positivity)] at hs; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (embNeg5_wt k_i hki_le5 (hemi_b (eqB.symm b) w)), h16δ_Ri]
  have hα_tgt : ∀ a w, w ∈ Metric.ball 0 R_oa → embPos5_wt k_j hkj_le5 (hemi_a (eqA.symm a) w) ∈ φ_j.target :=
    fun a w hw => hcbRj (Metric.closedBall_subset_closedBall (by linarith) (hα_ball8 a w hw))
  have hβ_tgt : ∀ b w, w ∈ Metric.ball 0 R_ob → embNeg5_wt k_i hki_le5 (hemi_b (eqB.symm b) w) ∈ φ_i.target :=
    fun b w hw => hcbRi (Metric.closedBall_subset_closedBall (by linarith) (hβ_ball8 b w hw))
  have hα_sm : ∀ a, ContMDiffOn (𝓘(ℝ, Euc ((5 - k_j) - 1))) (𝓘(ℝ, Euc 5)) ∞ (α_f a) (Metric.ball 0 R_oa) := fun a =>
    hφjs_sm.comp ((embPos5_wt k_j hkj_le5).contDiff.contDiffOn.comp (hhemia_sm (eqA.symm a))
      (fun _ _ => Set.mem_univ _)).contMDiffOn (hα_tgt a)
  have hβ_sm : ∀ b, ContMDiffOn (𝓘(ℝ, Euc (k_i - 1))) (𝓘(ℝ, Euc 5)) ∞ (β_f b) (Metric.ball 0 R_ob) := fun b =>
    hφis_sm.comp ((embNeg5_wt k_i hki_le5).contDiff.contDiffOn.comp (hhemib_sm (eqB.symm b))
      (fun _ _ => Set.mem_univ _)).contMDiffOn (hβ_tgt b)
  have hα_lvl : ∀ a w, w ∈ Metric.ball 0 R_oa → g (α_f a w) = c₁ := fun a w hw => by
    have hsp := hhemia_sph (eqA.symm a) w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embPos5_wt_neg_pos hkj_le5 (hemi_a (eqA.symm a) w)
    dsimp only [α_f, c₁]; rw [hquad_j _ (hα_tgt a w hw), morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hsp,
      Real.sq_sqrt (by positivity)]; ring
  have hβ_lvl : ∀ b w, w ∈ Metric.ball 0 R_ob → g (β_f b w) = c₂ := fun b w hw => by
    have hsp := hhemib_sph (eqB.symm b) w hw; rw [Metric.mem_sphere, dist_zero_right] at hsp
    have hnp := embNeg5_wt_neg_pos hki_le5 (hemi_b (eqB.symm b) w)
    dsimp only [β_f, c₂]; rw [hquad_i _ (hβ_tgt b w hw), morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hsp,
      Real.sq_sqrt (by positivity)]; ring
  have hX₀mid_walls_W :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w else X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hlie : ∀ w ∈ W_mid, X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_a.lieDeriv g w)⁻¹ * X_a.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X₀_mid.toFun w) = _
      rw [hX₀mid_col w hw, map_smul, smul_eq_mul]; rfl
    constructor
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXa_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXa_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  have hβ_O1_to_O3 : ∀ b y, y ∈ Metric.closedBall (0 : Euc (k_i - 1)) R_cb →
      Φ₀_mid ((c₁ + c₂) / 2 - c₂) (β_f b y) ∈ O3 ∧ β_f b y ∈ O3 := by
    intro b y hy
    have hyO : y ∈ Metric.ball 0 R_ob := Metric.closedBall_subset_ball hRcb_lt hy
    have hβ_O1 : β_f b y ∈ O1 :=
      (hBi_O1 ⟨_, Metric.closedBall_subset_closedBall (by linarith) (hβ_ball8 b y hyO), rfl⟩).1
    have htr := wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦ₀m0 hΦ₀m_add hΦ₀m_sm hΦ₀m_deriv
      hWmid_open hX₀mid_g hX₀mid_walls_W (a_lo := a_mid) (b_hi := b_mid) (fun w hw => hKmid_W ⟨hB3_B5 hw.1, hw.2⟩)
      hβ_O1 ⟨by rw [hβ_lvl b y hyO]; dsimp [a_mid, c₂]; linarith, by rw [hβ_lvl b y hyO]; dsimp [c₂, b_mid]; linarith⟩
      ⟨by rw [hβ_lvl b y hyO]; dsimp [a_mid, c₁, c₂]; linarith, by rw [hβ_lvl b y hyO]; dsimp [c₁, c₂, b_mid]; linarith⟩
      ((c₁ + c₂) / 2 - c₂) Set.right_mem_uIcc
    exact ⟨htr.1, hO1_O3 hβ_O1⟩
  obtain ⟨Y_tot, K_tw, Φ_sep, r_buf, hrbuf_pos, hrbuf_lt, hKtw_cpt, hKtw_O5, hYtot_van, hYtot_band,
      hYtot_g, hXnew_walls, hΦsep0, hΦsep_add, hΦsep_sm, hΦsep_curve, hΦsep_deriv, hdisj_sep⟩ :=
    exists_wall_preserving_separating_flow_5d hr_int hslab_step hδ_pos hδ_le
      (lo3 := expandLo lo₀) (hi3 := hi₀ + 1) (m₁ := (5 - k_j) - 1) (m₂ := k_i - 1) (by omega)
      hg hXa_walls hKsmid_cpt hX₀mid_van hΦ₀m0 hΦ₀m_add hΦ₀m_sm hΦ₀m_curve hΦ₀m_deriv
      (a := a_mid) (c₁ := c₁) (c₂ := c₂) (b := b_mid)
      (by dsimp [a_mid, c₁]; linarith) (by dsimp [c₁, c₂]; linarith) (by dsimp [c₂, b_mid]; linarith)
      hWmid_open hKmid_W hX₀mid_col hXa_pos_Wmid
      (α := α_f) (KA := fun _ => Metric.closedBall 0 R_ca) (UA := fun _ => Metric.ball 0 R_oa)
      (fun _ => isCompact_closedBall _ _) (fun _ => Metric.closedBall_subset_ball hRca_lt) hα_sm hα_lvl
      (fun a x hx => (hBj_O3 ⟨_, Metric.closedBall_subset_closedBall (by linarith)
        (hα_ball8 a x (Metric.closedBall_subset_ball hRca_lt hx)), rfl⟩).1)
      (β := β_f) (KB := fun _ => Metric.closedBall 0 R_cb) (UB := fun _ => Metric.ball 0 R_ob)
      (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isOpen_ball)
      (fun _ => Metric.closedBall_subset_ball hRcb_lt) hβ_sm hβ_lvl hβ_O1_to_O3
  -- Un-normalize `Y_tot` back into ONE global wall-trapped gradient `X_new`!
  let X_sep : SmoothVectorField 5 (CappedInterior U) := X₀_mid.add Y_tot
  let X_new : SmoothVectorField 5 (CappedInterior U) :=
    X_a.add (Y_tot.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))
  let K_x : Set (CappedInterior U) := K_a ∪ K_tw
  have hKx_cpt : IsCompact K_x := hKa_cpt.union hKtw_cpt
  have hKx_O5 : K_x ⊆ O5 := Set.union_subset hKa_O5 hKtw_O5
  have hXnew_out : ∀ w ∉ K_x, X_new.toFun w = X.toFun w := fun w hw => by
    change X_a.toFun w + X_a.lieDeriv g w • Y_tot.toFun w = X.toFun w
    rw [hYtot_van w (fun h => hw (Or.inr h)), smul_zero, add_zero, hXa_out w (fun h => hw (Or.inl h))]
  have hXnew_lie_g : ∀ w, X_new.lieDeriv g w = X_a.lieDeriv g w := fun w => by
    dsimp only [X_new]; rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, hYtot_g w, mul_zero, add_zero]
  have hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv g w := fun w => by rw [hXnew_lie_g w]; exact hXa_nn w
  have hXnew_pos : ∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := fun w => by rw [hXnew_lie_g w]; exact hXa_pos w
  have hXnew_eq_Xa_out : ∀ w, g w ∉ Set.Ioo (c₁ + r_buf) (c₂ - r_buf) → X_new.toFun w = X_a.toFun w := fun w hw => by
    change X_a.toFun w + X_a.lieDeriv g w • Y_tot.toFun w = X_a.toFun w
    rw [hYtot_band w hw, smul_zero, add_zero]
  have hXnew_eq_mi_hi : ∀ w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100),
      c₂ - r_buf ≤ g w → X_new.toFun w = X_morse_i.toFun w := fun w hw hgw => by
    rw [hXnew_eq_Xa_out w (fun h => by linarith [h.2]), hXa_eq_mi w hw]
  have hXnew_eq_mj_lo : ∀ w ∈ φ_j.symm '' Metric.closedBall (0 : Euc 5) (85 * R_j / 100),
      g w ≤ c₁ + r_buf → X_new.toFun w = X_morse_j.toFun w := fun w hw hgw => by
    rw [hXnew_eq_Xa_out w (fun h => by linarith [h.1]), hXa_eq_mj w hw]
  -- Step 4: Compute `c_hyp_j ∈ (0, δ^2)` so `L₁ := Φ_sep (c₁ - c₂) '' S_desc_i(3*δ)` is disjoint from `C_j_cl`!
  let S_asc_j : Set (CappedInterior U) :=
    (fun u => φ_j.symm (embPos5_wt k_j hkj_le5 u)) '' Metric.sphere (0 : Euc (5 - k_j)) (Real.sqrt (2 * δ))
  let S_desc_i : Set (CappedInterior U) :=
    (fun u => φ_i.symm (embNeg5_wt k_i hki_le5 u)) '' Metric.sphere (0 : Euc k_i) (Real.sqrt (3 * δ))
  have hSasc_sub : S_asc_j ⊆ ⋃ a : Fin A_cnt, α_f a '' Metric.closedBall 0 R_ca := by
    rintro _ ⟨u, hu, rfl⟩; rcases Set.mem_iUnion.mp (hhemia_cov hu) with ⟨a₀', w, hw, hEq⟩
    refine Set.mem_iUnion.mpr ⟨eqA a₀', w, hw, ?_⟩
    change φ_j.symm (embPos5_wt k_j hkj_le5 (hemi_a (eqA.symm (eqA a₀')) w)) = _; rw [eqA.symm_apply_apply, hEq]
  have hSdesc_sub : S_desc_i ⊆ ⋃ b : Fin B_cnt, β_f b '' Metric.closedBall 0 R_cb := by
    rintro _ ⟨u, hu, rfl⟩; rcases Set.mem_iUnion.mp (hhemib_cov hu) with ⟨b₀', w, hw, hEq⟩
    refine Set.mem_iUnion.mpr ⟨eqB b₀', w, hw, ?_⟩
    change φ_i.symm (embNeg5_wt k_i hki_le5 (hemi_b (eqB.symm (eqB b₀')) w)) = _; rw [eqB.symm_apply_apply, hEq]
  have hdisj_spheres : Disjoint (Φ_sep (c₁ - c₂) '' S_desc_i) S_asc_j := by
    rw [Set.disjoint_left]; rintro z ⟨w, hw_desc, rfl⟩ hz_asc
    exact Set.disjoint_left.mp hdisj_sep
      ⟨Φ_sep (c₁ - c₂) w, hSasc_sub hz_asc, by rw [hΦsep_add, show (c₂ - c₁) + (c₁ - c₂) = 0 by ring, hΦsep0]⟩
      (hSdesc_sub hw_desc)
  have hSdesc_ball8 : ∀ u ∈ Metric.sphere (0 : Euc k_i) (Real.sqrt (3 * δ)),
      embNeg5_wt k_i hki_le5 u ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) := fun u hu => by
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hnp := embNeg5_wt_neg_pos hki_le5 u
    have hnsq : ‖embNeg5_wt k_i hki_le5 u‖ ^ 2 = 3 * δ := by
      have hs := negNormSq_add_posNormSq k_i 5 (embNeg5_wt k_i hki_le5 u)
      rw [hnp.1, hnp.2, hu, Real.sq_sqrt (by positivity)] at hs; linarith
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (embNeg5_wt k_i hki_le5 u), h16δ_Ri]
  have hSdesc_cpt : IsCompact S_desc_i :=
    (isCompact_sphere _ _).image_of_continuousOn
      (hφis_sm.continuousOn.comp (embNeg5_wt k_i hki_le5).continuous.continuousOn
        fun u hu => hcbRi (Metric.closedBall_subset_closedBall (by linarith) (hSdesc_ball8 u hu)))
  have hSdesc_O1 : S_desc_i ⊆ O1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hBi_O1 ⟨_, Metric.closedBall_subset_closedBall (by linarith) (hSdesc_ball8 u hu), rfl⟩).1
  have hSdesc_lvl : ∀ w ∈ S_desc_i, g w = c₂ := by
    rintro _ ⟨u, hu, rfl⟩; rw [Metric.mem_sphere, dist_zero_right] at hu
    have hnp := embNeg5_wt_neg_pos hki_le5 u
    rw [hquad_i _ (hcbRi (Metric.closedBall_subset_closedBall (by linarith) (hSdesc_ball8 u (by simpa [Metric.mem_sphere, dist_zero_right] using hu)))),
      morseQuad_eq_pos_sub_neg, hnp.1, hnp.2, hu, Real.sq_sqrt (by positivity)]; dsimp [c₂]; ring
  have hXsep_g : ∀ w ∈ W_mid, X_sep.lieDeriv g w = 1 := fun w hw => by
    dsimp only [X_sep]; rw [SmoothVectorField.lieDeriv_add, hX₀mid_g w hw, hYtot_g w, add_zero]
  have hXsep_walls_W :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X_sep.lieDeriv (r_sm ∘ Subtype.val) w else X_sep.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_mid → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X_sep.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X_sep.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hcol : ∀ w ∈ W_mid, X_sep.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_a.lieDeriv g w)⁻¹ * X_new.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      have hpos := hXa_pos_Wmid w hw
      have hXsep_r : X_sep.lieDeriv (r_sm ∘ Subtype.val) w =
          X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w + Y_tot.lieDeriv (r_sm ∘ Subtype.val) w := by
        dsimp only [X_sep]; rw [SmoothVectorField.lieDeriv_add]
      have hXnew_r : X_new.lieDeriv (r_sm ∘ Subtype.val) w =
          X_a.lieDeriv (r_sm ∘ Subtype.val) w + X_a.lieDeriv g w * Y_tot.lieDeriv (r_sm ∘ Subtype.val) w := by
        dsimp only [X_new]; rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
      have hX₀r : X₀_mid.lieDeriv (r_sm ∘ Subtype.val) w = (X_a.lieDeriv g w)⁻¹ * X_a.lieDeriv (r_sm ∘ Subtype.val) w := by
        change mfderivReal 5 (r_sm ∘ Subtype.val) w (X₀_mid.toFun w) = _
        rw [hX₀mid_col w hw, map_smul, smul_eq_mul]; rfl
      rw [hXsep_r, hXnew_r, hX₀r, mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    constructor
    · intro j w hw hwall; rw [hcol w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXnew_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hcol w hw]; have hinv := inv_pos.mpr (hXa_pos_Wmid w hw); have h1 := hXnew_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  let L₁ : Set (CappedInterior U) := Φ_sep (c₁ - c₂) '' S_desc_i
  have hL₁_cpt : IsCompact L₁ := hSdesc_cpt.image (hΦsep_sm.continuous.comp (continuous_const.prodMk continuous_id))
  have hΦsep_Sdesc_trap : ∀ w ∈ S_desc_i, ∀ τ ∈ Set.uIcc 0 (c₁ - c₂),
      Φ_sep τ w ∈ O3 ∧ g (Φ_sep τ w) = c₂ + τ ∧ Φ_sep τ w ∈ W_mid := by
    intro w hw τ hτ
    have htr := wall_window_trapping_normalized_uIcc hr_int hslab_mono hδ_pos hg hΦsep0 hΦsep_add hΦsep_sm hΦsep_deriv
      hWmid_open hXsep_g hXsep_walls_W (a_lo := a_mid) (b_hi := b_mid) (fun z hz => hKmid_W ⟨hB3_B5 hz.1, hz.2⟩)
      (hSdesc_O1 hw) ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₂, b_mid]; linarith⟩
      ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₁, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₁, c₂, b_mid]; linarith⟩
      τ hτ
    rw [hSdesc_lvl w hw] at htr; exact htr
  have hL₁_lvl : ∀ z ∈ L₁, g z = c₁ := by
    rintro _ ⟨w, hw, rfl⟩; have h1 := (hΦsep_Sdesc_trap w hw (c₁ - c₂) Set.right_mem_uIcc).2.1; linarith
  have hquad_j_cont : Continuous (morseQuad k_j 5) := by
    have hEq : morseQuad k_j 5 = fun y => posNormSq k_j 5 y - negNormSq k_j 5 y := funext (morseQuad_eq_pos_sub_neg k_j 5)
    rw [hEq]; exact ((contDiff_posNormSq k_j 5).sub (contDiff_negNormSq k_j 5)).continuous
  let D_j : Set (Euc 5) := {y ∈ Metric.closedBall (0 : Euc 5) R_j | morseQuad k_j 5 y = 2 * δ ∧ φ_j.symm y ∈ L₁}
  have hDj_cpt : IsCompact D_j := by
    have hcl_L₁ : IsClosed (Metric.closedBall (0 : Euc 5) R_j ∩ φ_j.symm ⁻¹' L₁) :=
      (hφjs_sm.continuousOn.mono hcbRj).preimage_isClosed_of_isClosed isClosed_closedBall hL₁_cpt.isClosed
    have hEq : D_j = (Metric.closedBall (0 : Euc 5) R_j ∩ φ_j.symm ⁻¹' L₁) ∩ {y : Euc 5 | morseQuad k_j 5 y = 2 * δ} := by
      ext y; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]; exact (isCompact_closedBall _ _).of_isClosed_subset
      (hcl_L₁.inter (isClosed_eq hquad_j_cont continuous_const)) (fun _ h => h.1.1)
  have hchyp_ex : ∃ c_hyp_j > 0, c_hyp_j < δ ^ 2 ∧ ∀ y ∈ D_j, c_hyp_j ≤ morseHyperbolicProd k_j 5 y := by
    have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos'
    rcases D_j.eq_empty_or_nonempty with hDe | hDne
    · exact ⟨δ ^ 2 / 2, half_pos hδsq_pos, half_lt_self hδsq_pos, fun y hy => by rw [hDe] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀_D, hy₀_min⟩ := hDj_cpt.exists_isMinOn hDne (contDiff_morseHyperbolicProd k_j 5).continuous.continuousOn
      have hH_pos : 0 < morseHyperbolicProd k_j 5 y₀ := by
        have hnn : 0 ≤ morseHyperbolicProd k_j 5 y₀ :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine lt_of_le_of_ne hnn fun h0 => ?_
        have hpos_ge : 2 * δ ≤ posNormSq k_j 5 y₀ := by
          have := morseQuad_eq_pos_sub_neg k_j 5 y₀
          have : 0 ≤ negNormSq k_j 5 y₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [hy₀_D.2.1]
        have hneg0 : negNormSq k_j 5 y₀ = 0 := (mul_eq_zero.mp h0.symm).resolve_right (by linarith)
        have hpos_eq : posNormSq k_j 5 y₀ = (Real.sqrt (2 * δ)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; have := morseQuad_eq_pos_sub_neg k_j 5 y₀; linarith [hy₀_D.2.1]
        obtain ⟨u, hu_sph, hu_eq⟩ := mem_range_embPos5_wt_sphere hkj_le5 (Real.sqrt_pos.mpr (by positivity)) hneg0 hpos_eq
        exact Set.disjoint_left.mp hdisj_spheres hy₀_D.2.2 ⟨u, hu_sph, by dsimp only; rw [hu_eq]⟩
      exact ⟨min (δ ^ 2 / 2) (morseHyperbolicProd k_j 5 y₀), lt_min (half_pos hδsq_pos) hH_pos,
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδsq_pos), fun y hy => (min_le_right _ _).trans (hy₀_min hy)⟩
  obtain ⟨c_hyp_j, hchyp_pos, hchyp_lt, hchyp_Dj⟩ := hchyp_ex
  let C_j_cl : Set (CappedInterior U) := φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
    morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4}
  let C_j_op : Set (CappedInterior U) := φ_j.symm '' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < 7 * δ / 4 ∧
    morseHyperbolicProd k_j 5 y < c_hyp_j / 2}
  have hL₁_disj_Cj : Disjoint L₁ C_j_cl := by
    rw [Set.disjoint_left]; rintro z hzL ⟨y, ⟨hyR, _, hyH⟩, rfl⟩
    have hgz := hL₁_lvl _ hzL
    have hyt : y ∈ φ_j.target := hcbRj (by simpa [Metric.mem_closedBall, dist_zero_right] using hyR)
    rw [hquad_j y hyt] at hgz
    have hyD : y ∈ D_j := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hyR, by dsimp [c₁] at hgz; linarith, hzL⟩
    linarith [hchyp_Dj y hyD]
  have hCjcl_cpt : IsCompact C_j_cl := by
    have hsub : IsCompact {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_closedBall.inter ((isClosed_le (continuous_abs.comp hquad_j_cont) continuous_const).inter
          (isClosed_le (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const))) (fun _ h => h.1)
    have hEq : {y : Euc 5 | ‖y‖ ≤ R_j ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧ morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} =
        {y : Euc 5 | y ∈ Metric.closedBall (0 : Euc 5) R_j ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd k_j 5 y ≤ 3 * c_hyp_j / 4} := by ext y; simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only [C_j_cl]; rw [hEq]; exact hsub.image_of_continuousOn (hφjs_sm.continuousOn.mono (by exact fun _ hy => hcbRj hy.1))
  have hCjop_open : IsOpen C_j_op := by
    have hEq : C_j_op = φ_j.source ∩ φ_j ⁻¹' {y : Euc 5 | ‖y‖ < R_j ∧ |morseQuad k_j 5 y| < 7 * δ / 4 ∧
        morseHyperbolicProd k_j 5 y < c_hyp_j / 2} := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.1.le))
        exact ⟨φ_j.map_target hyt, by change ‖φ_j (φ_j.symm y)‖ < _ ∧ _ ∧ _; rwa [φ_j.right_inv hyt]⟩
      · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
    rw [hEq]; exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt (continuous_abs.comp hquad_j_cont) continuous_const).inter
          (isOpen_lt (contDiff_morseHyperbolicProd k_j 5).continuous continuous_const)))
  -- Step 5: Normalize `X_new` ONCE on `K_dn := (B5 ∩ {a₀ - η/2 ≤ g ≤ g p_i - δ/2}) \ C_j_op`!
  let K_dn : Set (CappedInterior U) := {w | w ∈ B5 ∧ a₀ - η / 2 ≤ g w ∧ g w ≤ g p_i - δ / 2} \ C_j_op
  have hKdn_cpt : IsCompact K_dn := by
    have hEq : {w : CappedInterior U | w ∈ B5 ∧ a₀ - η / 2 ≤ g w ∧ g w ≤ g p_i - δ / 2} =
        {w | w ∈ B5 ∧ a₀ - η / 2 ≤ F w.1 ∧ F w.1 ≤ g p_i - δ / 2} := by
      ext w; simp only [Set.mem_ofPred_eq, hFg]
    exact (hEq ▸ isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _
      (by linarith) (by linarith)).diff hCjop_open
  have hKdn_pos : ∀ w ∈ K_dn, 0 < X_new.lieDeriv g w := fun w hw =>
    (hXnew_pos w).mpr fun hc => by
      rcases honly_two w hw.1.1 (by linarith [hw.1.2.1]) (by linarith [hw.1.2.2]) hc with rfl | rfl
      · linarith [hw.1.2.2]
      · apply hw.2
        refine ⟨0, ⟨by simp [hRj_pos], ?_, ?_⟩, by rw [← hφjp, φ_j.left_inv hpj_src]⟩
        · simp [morseQuad]; positivity
        · have h0 : negNormSq k_j 5 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
          rw [morseHyperbolicProd, h0, zero_mul]; positivity
  obtain ⟨X_dn, W_dn, K_supp_dn, hWdn_open, hKdn_Wdn, _, hKsdn_cpt, _, hXdn_van, hXdn_col, hXdn_g, hXdn_pos⟩ :=
    exists_compact_scalar_normalization_vf hg X_new hKdn_cpt isOpen_univ (Set.subset_univ _) hKdn_pos
  obtain ⟨Φ_dn, hΦdn0, hΦdn_add, _, hΦdn_sm, hΦdn_curve, hΦdn_deriv⟩ :=
    X_dn.exists_global_smooth_flow_compact_support hKsdn_cpt hXdn_van
  have hXdn_walls_W :
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
        if s then 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w else X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
      (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
        if s then X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w) := by
    have hlie : ∀ w ∈ W_dn, X_dn.lieDeriv (r_sm ∘ Subtype.val) w =
        (X_new.lieDeriv g w)⁻¹ * X_new.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
      change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_dn.toFun w) = _
      rw [hXdn_col w hw, map_smul, smul_eq_mul]; rfl
    constructor
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXdn_pos w hw); have h1 := hXnew_walls.1 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_neg_of_pos_of_neg hinv h1
      · exact mul_pos hinv h1
    · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXdn_pos w hw); have h1 := hXnew_walls.2 j w hwall
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
      · exact mul_pos hinv h1
      · exact mul_neg_of_pos_of_neg hinv h1
  -- Key identity: `X_dn = X_sep` on `W_dn ∩ W_mid`, and `K_mid ⊆ K_dn ⊆ W_dn`, so `Φ_dn (c₁ - c₂) = Φ_sep (c₁ - c₂)` on `S_desc_i`!
  have hKmid_sub_Kdn : K_mid ⊆ K_dn := fun w hw => by
    have hlo : a_mid ≤ g w := hw.2.1
    have hhi : g w ≤ b_mid := hw.2.2
    dsimp only [a_mid, b_mid] at hlo hhi
    refine ⟨⟨hw.1, by linarith, by linarith⟩, ?_⟩
    rintro ⟨y, ⟨hyR, hyq, _⟩, rfl⟩
    have hyt : y ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hyR.le))
    have h1 := hquad_j y hyt; have h2 := (abs_lt.mp hyq).2
    linarith
  have hXdn_eq_Xsep : ∀ w ∈ W_mid, w ∈ W_dn → X_dn.toFun w = X_sep.toFun w := fun w hwM hwD => by
    rw [hXdn_col w hwD, hXnew_lie_g w]
    change (X_a.lieDeriv g w)⁻¹ • (X_a.toFun w + X_a.lieDeriv g w • Y_tot.toFun w) = X₀_mid.toFun w + Y_tot.toFun w
    rw [smul_add, smul_smul, inv_mul_cancel₀ (hXa_pos_Wmid w hwM).ne', one_smul, hX₀mid_col w hwM]
  have hΦdn_eq_Φsep_Sdesc : ∀ w ∈ S_desc_i, Φ_dn (c₁ - c₂) w = Φ_sep (c₁ - c₂) w := fun w hw =>
    flow_eq_of_vf_eq_on_Ioo_local_5d (p_lo := a_mid) (q_hi := b_mid)
      hg hΦsep0 hΦdn0 hΦsep_sm.continuous hΦsep_curve hΦdn_curve hΦsep_deriv
      (hWmid_open.inter hWdn_open) (fun z hz => hXsep_g z hz.1)
      (fun z hz _ => hXdn_eq_Xsep z hz.1 hz.2)
      ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₂, b_mid]; linarith⟩
      ⟨by rw [hSdesc_lvl w hw]; dsimp [a_mid, c₁, c₂]; linarith, by rw [hSdesc_lvl w hw]; dsimp [c₁, c₂, b_mid]; linarith⟩
      (fun τ hτ => by
        have htr := hΦsep_Sdesc_trap w hw τ hτ
        have hIcc : τ ∈ Set.Icc (c₁ - c₂) 0 := by rwa [Set.uIcc_of_ge (by dsimp [c₁, c₂]; linarith)] at hτ
        refine ⟨htr.2.2, hKdn_Wdn (hKmid_sub_Kdn ⟨hB3_B5 (openWallWindow_subset_closed _ _ _ _ htr.1), ?_, ?_⟩)⟩
        · rw [htr.2.1]; dsimp [a_mid, c₁] at *; linarith [hIcc.1]
        · rw [htr.2.1]; dsimp [c₂, b_mid] at *; linarith [hIcc.2])
  -- Step 6: Choose `ε_hyp_i ∈ (0, δ^2 / 2)` so EVERY `z ∈ C_p(ε_hyp_i)` with `g z ∈ [g p_i - 15δ/16, g p_i - 9δ/16]`
  -- lands in `C_j_clᶜ` under `Φ_dn (c₁ - g z) z`!
  let W₀_i : Set (CappedInterior U) :=
    W_dn ∩ {w | c₂ - r_buf < g w} ∩ (φ_i.source ∩ φ_i ⁻¹' Metric.ball (0 : Euc 5) (85 * R_i / 100))
  have hW₀i_open : IsOpen W₀_i :=
    (hWdn_open.inter (isOpen_lt continuous_const hg.continuous)).inter
      (φ_i.continuousOn.isOpen_inter_preimage φ_i.open_source Metric.isOpen_ball)
  have hXdn_col_mi : ∀ w ∈ W₀_i, X_dn.toFun w = (X_morse_i.lieDeriv g w)⁻¹ • X_morse_i.toFun w := fun w hw => by
    have hw85 : w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100) :=
      ⟨φ_i w, Metric.ball_subset_closedBall hw.2.2, φ_i.left_inv hw.2.1⟩
    have hEq := hXnew_eq_mi_hi w hw85 hw.1.2.le
    rw [hXdn_col w hw.1.1]
    have hlie : X_new.lieDeriv g w = X_morse_i.lieDeriv g w := by
      change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
    rw [hlie, hEq]
  have hXm_lie_ball_i : ∀ y ∈ Metric.closedBall (0 : Euc 5) (9 * R_i / 10),
      X_morse_i.lieDeriv g (φ_i.symm y) = 2 * ‖y‖ ^ 2 := fun y hy => by
    have hyt : y ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy)
    rw [hXmi_lie _ (φ_i.map_target hyt), hχmi_one _ ⟨y, hy, rfl⟩, one_mul, φ_i.right_inv hyt]
  have hcore_lands_L₁ : ∀ y : Euc 5, posNormSq k_i 5 y = 0 →
      9 * δ / 16 ≤ negNormSq k_i 5 y → negNormSq k_i 5 y ≤ 15 * δ / 16 →
      Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y) ∈ L₁ := by
    intro y hpos0 hneg_lo hneg_hi
    let r₀ : ℝ := negNormSq k_i 5 y
    have hy_norm_sq : ‖y‖ ^ 2 = r₀ := by have := negNormSq_add_posNormSq k_i 5 y; linarith
    have hy_tgt : y ∈ φ_i.target := hcbRi (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; nlinarith [norm_nonneg y, h16δ_Ri]))
    have hgy : g (φ_i.symm y) = g p_i - r₀ := by
      rw [hquad_i y hy_tgt, morseQuad_eq_pos_sub_neg, hpos0]; ring
    let τ_tgt : ℝ := c₂ - g (φ_i.symm y)
    have hτ_eq : r₀ - τ_tgt = 3 * δ := by dsimp [τ_tgt, c₂]; linarith
    let τ_lo : ℝ := τ_tgt - min (r_buf / 2) (δ / 4)
    let τ_hi : ℝ := δ / 16
    have hseg_W₀ : ∀ τ ∈ Set.Ioo τ_lo τ_hi, φ_i.symm (Real.sqrt ((r₀ - τ) / r₀) • y) ∈ W₀_i := by
      intro τ hτ
      have hr₀_lo : 9 * δ / 16 ≤ r₀ := hneg_lo
      have hr₀_hi : r₀ ≤ 15 * δ / 16 := hneg_hi
      have hpos_div : 0 < (r₀ - τ) / r₀ := div_pos (by dsimp [τ_hi] at hτ; linarith [hτ.2]) (by linarith)
      let yτ : Euc 5 := Real.sqrt ((r₀ - τ) / r₀) • y
      have hyτ_nsq : ‖yτ‖ ^ 2 = r₀ - τ := by
        dsimp only [yτ]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hpos_div.le, hy_norm_sq, div_mul_cancel₀ _ (by linarith : r₀ ≠ 0)]
      have hyτ_lt8 : ‖yτ‖ < 85 * R_i / 100 := by
        have h1 : r₀ - τ < 16 * δ := by
          have : min (r_buf / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
          dsimp [τ_lo] at hτ; linarith [hτ.1]
        nlinarith [norm_nonneg yτ, h16δ_Ri]
      have hyτ_tgt : yτ ∈ φ_i.target := hcbRi (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
      have hgyτ : g (φ_i.symm yτ) = g p_i - (r₀ - τ) := by
        have hpτ : posNormSq k_i 5 yτ = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : y j = 0 := sq_eq_zero_iff.mp (by
            have hle : (y j) ^ 2 ≤ posNormSq k_i 5 y :=
              Finset.single_le_sum (f := fun l : Fin 5 => (y l) ^ 2) (fun _ _ => sq_nonneg _) hj
            linarith [sq_nonneg (y j)])
          change (Real.sqrt ((r₀ - τ) / r₀) * y j) ^ 2 = 0; rw [hj0, mul_zero, zero_pow two_ne_zero]
        have hnτ : negNormSq k_i 5 yτ = r₀ - τ := by have := negNormSq_add_posNormSq k_i 5 yτ; linarith
        rw [hquad_i yτ hyτ_tgt, morseQuad_eq_pos_sub_neg, hpτ, hnτ]; ring
      have hO1_yτ : φ_i.symm yτ ∈ O1 :=
        (hBi_O1 ⟨yτ, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith), rfl⟩).1
      have hrb : min (r_buf / 2) (δ / 4) ≤ r_buf / 2 := min_le_left _ _
      have hq4 : min (r_buf / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
      refine ⟨⟨hKdn_Wdn (hKmid_sub_Kdn ⟨openWallWindow_subset_closed _ _ _ _ (hO3_O5 (hO1_O3 hO1_yτ)),
        by rw [hgyτ]; dsimp [a_mid, c₂, τ_lo] at hτ ⊢; linarith [hτ.1],
        by rw [hgyτ]; dsimp [b_mid, τ_hi] at hτ ⊢; linarith [hτ.2]⟩),
        by change c₂ - r_buf < g (φ_i.symm yτ); rw [hgyτ]; dsimp [τ_lo] at hτ; linarith [hτ.1]⟩,
        φ_i.map_target hyτ_tgt,
        by change φ_i (φ_i.symm yτ) ∈ Metric.ball 0 (85 * R_i / 100)
           rw [φ_i.right_inv hyτ_tgt, Metric.mem_ball, dist_zero_right]; exact hyτ_lt8⟩
    have hr₀_lo : 9 * δ / 16 ≤ r₀ := hneg_lo
    have hr₀_hi : r₀ ≤ 15 * δ / 16 := hneg_hi
    have hrad := morse_desc_radial_flow_eq_wt hφi_sm hφis_sm hRi_pos hcbRi hXmi_cv hXm_lie_ball_i
      hΦdn0 hΦdn_curve hXdn_col_mi (by linarith : 0 < r₀) hpos0 rfl
      (τ_lo := τ_lo) (τ_hi := τ_hi) (τ_tgt := τ_tgt)
      ⟨by dsimp [τ_lo]; linarith [lt_min (half_pos hrbuf_pos) (by positivity : 0 < δ / 4)], by dsimp [τ_hi]; positivity⟩
      ⟨by dsimp [τ_lo]; linarith [lt_min (half_pos hrbuf_pos) (by positivity : 0 < δ / 4)], by dsimp [τ_hi]; linarith⟩
      (by dsimp [τ_hi]; linarith)
      (by have : min (r_buf / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _; dsimp [τ_lo]; nlinarith [h16δ_Ri])
      hseg_W₀
    let y_s : Euc 5 := Real.sqrt ((r₀ - τ_tgt) / r₀) • y
    have hys_Sdesc : φ_i.symm y_s ∈ S_desc_i := by
      have hp0 : posNormSq k_i 5 y_s = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0 : y j = 0 := sq_eq_zero_iff.mp (by
          have hle : (y j) ^ 2 ≤ posNormSq k_i 5 y :=
            Finset.single_le_sum (f := fun l : Fin 5 => (y l) ^ 2) (fun _ _ => sq_nonneg _) hj
          linarith [sq_nonneg (y j)])
        change (Real.sqrt ((r₀ - τ_tgt) / r₀) * y j) ^ 2 = 0; rw [hj0, mul_zero, zero_pow two_ne_zero]
      have hn : negNormSq k_i 5 y_s = (Real.sqrt (3 * δ)) ^ 2 := by
        have hnsq : ‖y_s‖ ^ 2 = 3 * δ := by
          dsimp only [y_s]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), hy_norm_sq, div_mul_cancel₀ _ (by linarith : r₀ ≠ 0), hτ_eq]
        rw [Real.sq_sqrt (by positivity)]; have := negNormSq_add_posNormSq k_i 5 y_s; linarith
      obtain ⟨u, hu_sph, hu_eq⟩ := mem_range_embNeg5_wt_sphere hki_le5 (Real.sqrt_pos.mpr (by positivity)) hn hp0
      exact ⟨u, hu_sph, by dsimp only; rw [hu_eq]⟩
    have hsplit : Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y) = Φ_dn (c₁ - c₂) (Φ_dn τ_tgt (φ_i.symm y)) := by
      rw [hΦdn_add]; congr 1; dsimp [τ_tgt]; ring
    rw [hsplit, hrad, hΦdn_eq_Φsep_Sdesc _ hys_Sdesc]
    exact ⟨φ_i.symm y_s, hys_Sdesc, rfl⟩
  -- Compactness choice of `ε_hyp_i ∈ (0, δ^2 / 2)`!
  have hquad_i_cont : Continuous (morseQuad k_i 5) := by
    have hEq : morseQuad k_i 5 = fun y => posNormSq k_i 5 y - negNormSq k_i 5 y := funext (morseQuad_eq_pos_sub_neg k_i 5)
    rw [hEq]; exact ((contDiff_posNormSq k_i 5).sub (contDiff_negNormSq k_i 5)).continuous
  let Bad_i : Set (Euc 5) := {y ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) |
    -(15 * δ / 16) ≤ morseQuad k_i 5 y ∧ morseQuad k_i 5 y ≤ -(9 * δ / 16) ∧
    Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y) ∈ C_j_cl}
  have hBadi_cpt : IsCompact Bad_i := by
    have hmap_cont : ContinuousOn (fun y : Euc 5 => Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y))
        (Metric.closedBall (0 : Euc 5) (8 * R_i / 10)) :=
      hΦdn_sm.continuous.comp_continuousOn
        ((continuousOn_const.sub (hg.continuous.comp_continuousOn
          (hφis_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)))).prodMk
          (hφis_sm.continuousOn.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)))
    have hcl1 : IsClosed (Metric.closedBall (0 : Euc 5) (8 * R_i / 10) ∩
        (fun y => Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y)) ⁻¹' C_j_cl) :=
      hmap_cont.preimage_isClosed_of_isClosed isClosed_closedBall hCjcl_cpt.isClosed
    have hEq : Bad_i = (Metric.closedBall (0 : Euc 5) (8 * R_i / 10) ∩
        (fun y => Φ_dn (c₁ - g (φ_i.symm y)) (φ_i.symm y)) ⁻¹' C_j_cl) ∩
        {y | -(15 * δ / 16) ≤ morseQuad k_i 5 y ∧ morseQuad k_i 5 y ≤ -(9 * δ / 16)} := by
      ext y; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h4⟩, h2, h3⟩, fun ⟨⟨h1, h4⟩, h2, h3⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]; exact (isCompact_closedBall _ _).of_isClosed_subset
      (hcl1.inter ((isClosed_le continuous_const hquad_i_cont).inter (isClosed_le hquad_i_cont continuous_const)))
      (fun _ h => h.1.1)
  have hεi_ex : ∃ ε_hyp_i > 0, ε_hyp_i < δ ^ 2 ∧ ∀ y ∈ Bad_i, ε_hyp_i < morseHyperbolicProd k_i 5 y := by
    have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos'
    rcases Bad_i.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨δ ^ 2 / 2, half_pos hδsq_pos, half_lt_self hδsq_pos, fun y hy => by rw [hBe] at hy; exact hy.elim⟩
    · obtain ⟨y₀, hy₀_B, hy₀_min⟩ := hBadi_cpt.exists_isMinOn hBne (contDiff_morseHyperbolicProd k_i 5).continuous.continuousOn
      have hH_pos : 0 < morseHyperbolicProd k_i 5 y₀ := by
        have hnn : 0 ≤ morseHyperbolicProd k_i 5 y₀ :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine lt_of_le_of_ne hnn fun h0 => ?_
        have hdiff := morseQuad_eq_pos_sub_neg k_i 5 y₀
        have hneg_ge : 9 * δ / 16 ≤ negNormSq k_i 5 y₀ := by
          have : 0 ≤ posNormSq k_i 5 y₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith [hy₀_B.2.2.1]
        have hpos0 : posNormSq k_i 5 y₀ = 0 := (mul_eq_zero.mp h0.symm).resolve_left (by linarith)
        have hneg_le : negNormSq k_i 5 y₀ ≤ 15 * δ / 16 := by linarith [hy₀_B.2.1]
        exact Set.disjoint_left.mp hL₁_disj_Cj (hcore_lands_L₁ y₀ hpos0 hneg_ge hneg_le) hy₀_B.2.2.2
      exact ⟨min (δ ^ 2 / 2) (morseHyperbolicProd k_i 5 y₀ / 2), lt_min (half_pos hδsq_pos) (half_pos hH_pos),
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδsq_pos),
        fun y hy => lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hH_pos) (hy₀_min hy))⟩
  obtain ⟨ε_hyp_i, hεi_pos, hεi_lt, hεi_bad⟩ := hεi_ex
  -- Step 7: Build `C_p`, `ρ_mid`, `T_up`, `T_dn`, and glue into `(T_r, ρ)`!
  let C_p : Set (CappedInterior U) := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ R_i ∧ |morseQuad k_i 5 y| ≤ 2 * δ ∧
    morseHyperbolicProd k_i 5 y ≤ ε_hyp_i}
  obtain ⟨ρ_mid, hCp_cpt, hpi_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
    morse_cylinder_pack_local hg hpi_src hφip hφi_sm hφis_sm hquad_i (R := R_i) (δ := δ) (ε_hyp := ε_hyp_i)
      hRi_pos hδ_pos' hεi_pos hcbRi hεi_lt (by linarith) hXmi_inv
  have hCp_ball85 : C_p ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100) :=
    hCp_ball8.trans (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)))
  have hCp_O1 : C_p ⊆ O1 := hCp_ball8.trans
    ((Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))).trans (hBi_O1.trans Set.inter_subset_left))
  obtain ⟨T_up, ρ_up, ε_up, hTup_cpt, hTup_O3, hTup_band, hρup_sm, hρup_Icc, hρup_van,
      hXnew_up_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
    exists_wall_trapped_upper_tube_5d hr_cont hr_prop hr_int hslab_mono hδ_pos hF_cont hF_bot hF_top hFg hg
      hXnew_pos hXnew_walls (b₀ := b₀) hRi_pos hδ_pos' hη_pos hδ_η (by linarith) (by linarith) (by linarith) hcbRi
      (fun w hw hgw => hXnew_eq_mi_hi w hw (by dsimp [c₂]; linarith))
      (fun w hw hlo hhi hc => by
        rcases honly_two w (hB3_B5 hw) (by linarith) (by linarith) hc with rfl | rfl <;> linarith)
      hCp_cpt hCp_ball8 hCp_O1 hρmid_sm hρmid_Icc hρmid_van hρmid_inv
  -- Build lower half-tube `(T_dn, ρ_dn, ε_dn)` avoiding `C_j_cl` and trapped in `O5`!
  obtain ⟨hΦneg0, hΦneg_add, hΦneg_sm, hΦneg_deriv⟩ :=
    neg_vf_flow_props_5d hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
  let W₀_j : Set (CappedInterior U) :=
    W_dn ∩ {w | g w < c₁ + r_buf} ∩ (φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) (85 * R_j / 100))
  have hW₀j_open : IsOpen W₀_j :=
    (hWdn_open.inter (isOpen_lt hg.continuous continuous_const)).inter
      (φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball)
  have hXdn_col_mj : ∀ w ∈ W₀_j, X_dn.toFun w = (X_morse_j.lieDeriv g w)⁻¹ • X_morse_j.toFun w := fun w hw => by
    have hw85 : w ∈ φ_j.symm '' Metric.closedBall (0 : Euc 5) (85 * R_j / 100) :=
      ⟨φ_j w, Metric.ball_subset_closedBall hw.2.2, φ_j.left_inv hw.2.1⟩
    have hEq := hXnew_eq_mj_lo w hw85 hw.1.2.le
    rw [hXdn_col w hw.1.1]
    have hlie : X_new.lieDeriv g w = X_morse_j.lieDeriv g w := by
      change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
    rw [hlie, hEq]
  have hWall_sub_j : (φ_j.symm '' {y : Euc 5 | ‖y‖ ≤ 8 * R_j / 10 ∧ |morseQuad k_j 5 y| ≤ 2 * δ ∧
      c_hyp_j / 2 ≤ morseHyperbolicProd k_j 5 y ∧ morseHyperbolicProd k_j 5 y ≤ c_hyp_j}) ⊆ W₀_j := by
    rintro _ ⟨y, ⟨hyR, hyq, hyHlo, _⟩, rfl⟩
    have hyt : y ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
    have hgy : g (φ_j.symm y) = g p_j + morseQuad k_j 5 y := hquad_j y hyt
    have hO3_y : φ_j.symm y ∈ O3 := (hBj_O3 ⟨y, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith), rfl⟩).1
    have hnot_op : φ_j.symm y ∉ C_j_op := by
      rintro ⟨y', ⟨hy'R, _, hy'H⟩, hEq⟩
      have hy't : y' ∈ φ_j.target := hcbRj (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy'R.le))
      have hyy' : y' = y := by have := congrArg φ_j hEq; rwa [φ_j.right_inv hy't, φ_j.right_inv hyt] at this
      rw [hyy'] at hy'H; linarith
    refine ⟨⟨hKdn_Wdn ⟨⟨openWallWindow_subset_closed _ _ _ _ (hO3_O5 hO3_y),
        by rw [hgy]; linarith [(abs_le.mp hyq).1], by rw [hgy]; linarith [(abs_le.mp hyq).2]⟩, hnot_op⟩,
      by change g (φ_j.symm y) < c₁ + r_buf; rw [hgy]; dsimp [c₁]; linarith [(abs_le.mp hyq).2]⟩,
      φ_j.map_target hyt,
      by change φ_j (φ_j.symm y) ∈ Metric.ball 0 (85 * R_j / 100); rw [φ_j.right_inv hyt, Metric.mem_ball, dist_zero_right]; linarith⟩
  have hK₀dn_sub : C_p ∩ {w | (-g p_i) + δ / 2 ≤ -g w ∧ -g w ≤ (-g p_i) + δ} ⊆ W₀_i ∩ W_dn := by
    intro w ⟨hwCp, hlo, hhi⟩
    have hwW : w ∈ W_dn := hKdn_Wdn (hKmid_sub_Kdn ⟨openWallWindow_subset_closed _ _ _ _ (hO3_O5 (hO1_O3 (hCp_O1 hwCp))),
      by dsimp [a_mid]; linarith, by dsimp [b_mid]; linarith⟩)
    rcases hCp_ball8 hwCp with ⟨y, hy8, rfl⟩
    have hyt : y ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy8)
    exact ⟨⟨⟨hwW, by change c₂ - r_buf < g (φ_i.symm y); dsimp [c₂]; linarith⟩, φ_i.map_target hyt,
      by change φ_i (φ_i.symm y) ∈ Metric.ball 0 (85 * R_i / 100); rw [φ_i.right_inv hyt]; exact Metric.closedBall_subset_ball (by linarith) hy8⟩, hwW⟩
  have hXdn_morse_col : ∀ w ∈ W₀_i,
      X_dn.neg.toFun w = (X_morse_i.neg.lieDeriv (fun z => -g z) w)⁻¹ • X_morse_i.neg.toFun w := fun w hw => by
    rw [neg_vf_lieDeriv_neg_5d X_morse_i hg w]
    change (-1 : ℝ) • X_dn.toFun w = (X_morse_i.lieDeriv g w)⁻¹ • ((-1 : ℝ) • X_morse_i.toFun w)
    rw [hXdn_col_mi w hw, smul_comm]
  have hflow_dn_O5 : ∀ z ∈ C_p, (-g p_i) + 9 * δ / 16 ≤ -g z → -g z ≤ (-g p_i) + 15 * δ / 16 →
      ∀ t ∈ Set.Icc (-(δ / 16)) ((-a₀) - ((-g p_i) + 3 * δ / 4) + δ / 16), Φ_dn (-t) z ∈ O5 ∧ Φ_dn (-t) z ∈ W_dn := by
    intro z hzCp hlo hhi t ht
    by_cases ht0 : t ≤ 0
    · -- Forward time `-t ∈ [0, δ/16]` above `c₁`, stays in `O3 ⊆ O5` and `W_dn`!
      have h1 := wall_window_trapping_normalized_forward hr_int hslab_mono hδ_pos hg hΦdn0 hΦdn_sm.continuous
        hΦdn_deriv hWdn_open hXdn_g hXdn_walls_W (a_lo := g p_i - 15 * δ / 16) (b_hi := g p_i - δ / 2)
        (fun w hw => hKdn_Wdn (hKmid_sub_Kdn ⟨hB3_B5 hw.1, by dsimp [a_mid]; linarith [hw.2.1], by dsimp [b_mid]; linarith [hw.2.2]⟩))
        (hCp_O1 hzCp) (by linarith : g p_i - 15 * δ / 16 ≤ g z) (by linarith : 0 ≤ -t)
        (by linarith [ht.1]) (-t) ⟨by linarith, le_rfl⟩
      exact ⟨hO3_O5 h1.1, h1.2.2⟩
    · push Not at ht0
      -- Phase 1: from `0` down to `c₁ - g z` stays in `O3 ∩ W_dn` (height ≥ `c₁ > g p_j + 7*δ/4`, automatically outside `C_j_op`!)
      have hphase1 : ∀ τ ∈ Set.Icc (c₁ - g z) 0, Φ_dn τ z ∈ O3 ∧ g (Φ_dn τ z) = g z + τ ∧ Φ_dn τ z ∈ W_dn := by
        have hraw := wall_window_trapping_normalized_backward hr_int hslab_mono hδ_pos hg hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
          hWdn_open hXdn_g hXdn_walls_W (a_lo := c₁) (b_hi := g p_i - δ / 2)
          (fun w hw => hKdn_Wdn (hKmid_sub_Kdn ⟨hB3_B5 hw.1, by dsimp [a_mid, c₁] at *; linarith [hw.2.1], by dsimp [b_mid]; linarith [hw.2.2]⟩))
          (hCp_O1 hzCp) (by linarith : g z ≤ g p_i - δ / 2)
          (by dsimp [c₁]; linarith : 0 ≤ g z - c₁) (by linarith)
        intro τ hτ; exact hraw τ ⟨by linarith [hτ.1], hτ.2⟩
      by_cases hmid : c₁ - g z ≤ -t
      · have h1 := hphase1 (-t) ⟨hmid, by linarith⟩
        exact ⟨hO3_O5 h1.1, h1.2.2⟩
      · push Not at hmid
        -- Phase 2: starting at `x₁ := Φ_dn (c₁ - g z) z ∈ O3` (with `g x₁ = c₁` and `x₁ ∉ C_j_cl`!),
        -- `downward_flow_avoids_hyperbolic_core_wt` traps `O3 → O5` all the way down to `a₀ - η/2`!
        let x₁ : CappedInterior U := Φ_dn (c₁ - g z) z
        have hx₁_p := hphase1 (c₁ - g z) ⟨le_rfl, by dsimp [c₁]; linarith⟩
        have hx₁_O3 : x₁ ∈ O3 := hx₁_p.1
        have hx₁_g : g x₁ = g p_j + 2 * δ := by have := hx₁_p.2.1; dsimp [c₁] at this ⊢; linarith
        have hx₁_not_Cj : x₁ ∉ C_j_cl := by
          intro hx₁_in
          rcases hzCp with ⟨y, ⟨hyR, hyq, hyH⟩, rfl⟩
          have hyt : y ∈ φ_i.target := hcbRi (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hyR))
          have hy8 : y ∈ Metric.closedBall (0 : Euc 5) (8 * R_i / 10) := by
            rcases hCp_ball8 ⟨y, ⟨hyR, hyq, hyH⟩, rfl⟩ with ⟨y', hy'8, hEq⟩
            have hy't : y' ∈ φ_i.target := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy'8)
            have hyy' : y' = y := by have := congrArg φ_i hEq; rwa [φ_i.right_inv hy't, φ_i.right_inv hyt] at this
            rwa [← hyy']
          have hy_bad : y ∈ Bad_i := ⟨hy8, by rw [hquad_i y hyt] at hhi; linarith, by rw [hquad_i y hyt] at hlo; linarith, hx₁_in⟩
          linarith [hεi_bad y hy_bad]
        have hphase2 := downward_flow_avoids_hyperbolic_core_wt hr_int hslab_mono hδ_pos hg hφj_sm hφjs_sm hquad_j
          (R_j := R_j) (h_op := 7 * δ / 4) (h_j := 2 * δ) (c_hyp_j := c_hyp_j)
          (a_lo := a₀ - η / 2) (c_top := g p_i - δ / 2)
          (by linarith) (by positivity) hchyp_pos hcbRj (by linarith) (by linarith) (by linarith)
          (fun w hw => hXmj_inv _ (contDiff_morseHyperbolicProd k_j 5)
            (fun y => by
              have h1 := (morse_hyperbolic_bump_invariant k_j 5 contDiff_id y).2
              simpa using h1) w hw)
          hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv hWdn_open hW₀j_open hXdn_g hXdn_col_mj hXdn_walls_W
          (fun w hw h1 h2 h3 => hKdn_Wdn ⟨⟨hw, h1, h2⟩, h3⟩) hWall_sub_j hx₁_O3 hx₁_g hx₁_not_Cj
          (T_lo := -t - (c₁ - g z)) (by rw [hx₁_g]; dsimp [c₁]; linarith [ht.2, hδ_η]) (by linarith)
          (-t - (c₁ - g z)) ⟨le_rfl, by linarith⟩
        have hrew : Φ_dn (-t - (c₁ - g z)) x₁ = Φ_dn (-t) z := by
          dsimp only [x₁]; rw [hΦdn_add]; congr 1; ring
        rw [hrew] at hphase2
        exact ⟨hphase2.1, hphase2.2.2⟩
  have hUmid_neg_eq : {w : CappedInterior U | |(-g w) - (-g p_i)| < 2 * δ} = {w | |g w - g p_i| < 2 * δ} := by
    ext w; simp only [Set.mem_ofPred_eq]; rw [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg]
  obtain ⟨T_dn, ρ_dn, ε_dn, hTdn_cpt, hTdn_W, hTdn_band, hTdn_mem, hρdn_sm, hρdn_Icc, hρdn_van,
      _, hρdn_inv_neg, hεdn_pos, hεdn_δ8, hseam_dn_neg⟩ :=
    exists_half_tube_from_normalized_vf_local (f := fun w => -g w) hg.neg (p := p_i) (b₀ := -a₀)
      hδ_pos' hη_pos hδ_η (by linarith) hCp_cpt (by rwa [hUmid_neg_eq]) hρmid_Icc
      (fun w hw => hρmid_van w (by rwa [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg] at hw))
      (X_morse := X_morse_i.neg)
      (fun w hw => by
        change mfderivReal 5 ρ_mid w ((-1 : ℝ) • X_morse_i.toFun w) = 0
        rw [map_smul, smul_eq_mul, hρmid_inv w (by rwa [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg] at hw), mul_zero])
      (X_up := X_dn.neg) hWdn_open hW₀i_open hK₀dn_sub
      (fun w hw => by rw [neg_vf_lieDeriv_neg_5d X_dn hg w]; exact hXdn_g w hw)
      hXdn_morse_col hΦneg0 hΦneg_add hΦneg_sm hΦneg_deriv
      (fun z hz hlo hhi t ht => (hflow_dn_O5 z hz hlo hhi t ht).2)
  have hTdn_O5 : T_dn ⊆ O5 := fun x hx => by
    obtain ⟨z, hzCp, hlo, hhi, t, ht, rfl⟩ := hTdn_mem x hx; exact (hflow_dn_O5 z hzCp hlo hhi t ht).1
  have hXnew_dn_inv : ∀ w ∈ T_dn, g w ∈ Set.Ioo a₀ (g p_i - 3 * δ / 4) → X_new.lieDeriv ρ_dn w = 0 := by
    intro w hw hgw
    have h1 := hρdn_inv_neg w hw ⟨by linarith [hgw.2], by linarith [hgw.1]⟩
    unfold SmoothVectorField.neg at h1; rw [SmoothVectorField.lieDeriv_smul] at h1
    have h2 : X_dn.lieDeriv ρ_dn w = 0 := by linarith
    change mfderivReal 5 ρ_dn w (X_dn.toFun w) = 0 at h2
    rw [hXdn_col w (hTdn_W hw), map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero (hXdn_pos w (hTdn_W hw)).ne')
  obtain ⟨ρ, hTr_cpt, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
    glue_milnor_tube_and_bump_single_vf hg (X_glob := X_new) (a₀ := a₀) (b₀ := b₀) hδ_pos' hη_pos (by linarith) (by linarith)
      hCp_cpt hpi_Cp (fun w hw => ⟨by linarith [(abs_le.mp (hCp_band w hw)).1], by linarith [(abs_le.mp (hCp_band w hw)).2]⟩)
      hρmid_sm hρmid_Icc hρmid_van hρmid_one
      (fun w hwCp hgw => by
        rw [hXnew_eq_mi_hi w (hCp_ball85 hwCp) (by dsimp [c₂]; linarith [(abs_lt.mp hgw).1])]; exact hρmid_inv w hgw)
      hTup_cpt (fun w hw => ⟨by linarith [(hTup_band hw).1], by linarith [(hTup_band hw).2]⟩)
      hρup_sm hρup_Icc hρup_van hXnew_up_inv hεup_pos hεup_δ8 hseam_up
      hTdn_cpt (fun w hw => ⟨by linarith [(hTdn_band hw).2], by linarith [(hTdn_band hw).1]⟩)
      hρdn_sm hρdn_Icc hρdn_van hXnew_dn_inv hεdn_pos hεdn_δ8
      (fun w hgw => hseam_dn_neg w ⟨by linarith [hgw.2], by linarith [hgw.1]⟩)
  have hpj_not_Tr : p_j ∉ T_dn ∪ C_p ∪ T_up := by
    rintro ((h | h) | h)
    · have h1 := hXdn_g p_j (hTdn_W h)
      rw [← mfderivReal_eq_zero_iff 5] at hpj_crit
      have h0 : X_dn.lieDeriv g p_j = 0 := by change mfderivReal 5 g p_j (X_dn.toFun p_j) = 0; rw [hpj_crit]; rfl
      linarith
    · linarith [(abs_le.mp (hCp_band p_j h)).1]
    · linarith [(hTup_band h).1]
  exact ⟨X_new, K_x, T_dn ∪ C_p ∪ T_up, ρ, hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
    hTr_cpt, Set.union_subset (Set.union_subset hTdn_O5 (hCp_O1.trans (hO1_O3.trans hO3_O5))) (hTup_O3.trans hO3_O5),
    hTr_band, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, fun w _ hgw => hρ_inv w hgw⟩

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Unconditional Wall-Trapped Adjacent-Swap Tube & Global Gradient Update (ALL `0 ≤ k_i ≤ k_j ≤ 5`)**:
Dispatches cleanly across ALL 4 cases (`p_j ∉ O3`, `k_i = 0`, `k_j = 5`, and `1 ≤ k_i ≤ k_j ≤ 4`)! -/
theorem exists_wall_trapped_downward_swap_tube_5d
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k)
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {F : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ} {A_bot B_top : ℝ}
    (hF_cont : Continuous F) (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u)) (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {s : Bool} {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    {lo₀ : Option ℕ} {hi₀ : ℕ}
    {k_i k_j : ℕ} (hk_le : k_i ≤ k_j) (hkj_le : k_j ≤ 5)
    {p_i p_j : CappedInterior U}
    (hpi_win : p_i ∈ openWallWindow r_sm slabCut lo₀ hi₀)
    (hpi_no_wall : ∀ j : ℕ, δ_wall j < |r_sm p_i.1 - slabCut j|)
    (hpj_no_wall : ∀ j : ℕ, δ_wall j < |r_sm p_j.1 - slabCut j|)
    (hgp_lt : g p_j < g p_i)
    {φ_i φ_j : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hpi_src : p_i ∈ φ_i.source) (hφip : φ_i p_i = 0)
    (hφi_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i φ_i.source)
    (hφis_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_i.symm φ_i.target)
    (hquad_i : ∀ y ∈ φ_i.target, g (φ_i.symm y) = g p_i + morseQuad k_i 5 y)
    (hpj_src : p_j ∈ φ_j.source) (hφjp : φ_j p_j = 0)
    (hφj_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j φ_j.source)
    (hφjs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ_j.symm φ_j.target)
    (hquad_j : ∀ y ∈ φ_j.target, g (φ_j.symm y) = g p_j + morseQuad k_j 5 y)
    {a₀ b₀ η : ℝ} (hη_pos : 0 < η) (ha₀_lt : a₀ < g p_j) (hb₀_gt : g p_i < b₀)
    (hAbot_lt : A_bot < a₀ - η) (hb₀_Btop : b₀ + η < B_top)
    (honly_two : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2),
      a₀ - η ≤ g w → g w ≤ b₀ + η → IsCriticalPt 5 g w → w = p_i ∨ w = p_j) :
    ∃ (X_new : SmoothVectorField 5 (CappedInterior U)) (K_x T_r : Set (CappedInterior U))
      (ρ : CappedInterior U → ℝ),
      IsCompact K_x ∧
      K_x ⊆ openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2) ∧
      (∀ w ∉ K_x, X_new.toFun w = X.toFun w) ∧
      (∀ w, 0 ≤ X_new.lieDeriv g w) ∧
      (∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall s X_new ∧
      IsCompact T_r ∧
      T_r ⊆ openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2) ∧
      T_r ⊆ {w | a₀ - η ≤ g w ∧ g w ≤ b₀ + η} ∧
      p_i ∈ T_r ∧ p_j ∉ T_r ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_r, ρ w = 0) ∧
      (ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ)) ∧
      (∀ w ∈ T_r, g w ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  let O1 : Set (CappedInterior U) := openWallWindow r_sm slabCut lo₀ hi₀
  let O3 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let B3 : Set (CappedInterior U) := closedWallWindow r_sm slabCut (expandLo lo₀) (hi₀ + 1)
  let O5 : Set (CappedInterior U) := openWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2)
  have hO1_open : IsOpen O1 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hO3_open : IsOpen O3 := isOpen_openWallWindow_int hr_int.continuous slabCut _ _
  have hO1_O3 : O1 ⊆ O3 := openWallWindow_subset_expand r_sm hslab_mono _ _
  have hO3_O5 : O3 ⊆ O5 := openWallWindow_subset_expand r_sm hslab_mono _ _
  have hB3_B5 : B3 ⊆ closedWallWindow r_sm slabCut (expandLo (expandLo lo₀)) (hi₀ + 2) := fun w hw => by
    cases lo₀ with
    | none => exact le_trans hw (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
    | some k0 =>
      cases k0 with
      | zero => exact le_trans hw (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
      | succ j =>
        cases j with
        | zero => exact le_trans hw.2 (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le
        | succ m => exact ⟨le_trans (hslab_mono (by omega : m < m + 1)).le hw.1,
            le_trans hw.2 (hslab_mono (by omega : hi₀ + 1 < hi₀ + 2)).le⟩
  -- Case 0: `p_j ∉ O3` → `p_j ∉ B3` (no critical point on a wall), so Part 1 applies directly!
  by_cases hpj_O3 : p_j ∈ O3
  · -- Cases 1, 2, 3 (`p_j ∈ O3`)
    by_cases hki0 : k_i = 0
    · -- Case 1: `k_i = 0` (local minimum, `T_dn = ∅`, `ρ_dn = 0`)!
      subst hki0
      obtain ⟨R_i, hRi_pos, hcbRi, hBi_O1, hBi_nw⟩ :=
        exists_wall_free_chart_ball_5d hr_int hslab_step hδ_le hpi_src hφip hO1_open hpi_win hpi_no_wall
      obtain ⟨X_morse_i, χ_mi, _, _, _, hχmi_one, hXmi_nn, hXmi_lie, _, _, hXmi_inv⟩ :=
        exists_morse_chart_vf_5d hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hcbRi
      obtain ⟨χ_bi, hχbi_sm, hχbi_Icc, hχbi_one, hχbi_van, hKx_cpt, _⟩ :=
        chartBump φ_i hφi_sm (0 : Euc 5) (r₁ := 85 * R_i / 100) (r₂ := 9 * R_i / 10)
          (by positivity) (by linarith) ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)
      let K_x : Set (CappedInterior U) := φ_i.symm '' Metric.closedBall (0 : Euc 5) (9 * R_i / 10)
      have hKx_Bi : K_x ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i :=
        Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))
      let X_new : SmoothVectorField 5 (CappedInterior U) :=
        (X.smul (fun w => 1 - χ_bi w) (contMDiff_const.sub hχbi_sm)).add (X_morse_i.smul χ_bi hχbi_sm)
      have hXnew_out : ∀ w ∉ K_x, X_new.toFun w = X.toFun w := fun w hw => by
        change (1 - χ_bi w) • X.toFun w + χ_bi w • X_morse_i.toFun w = X.toFun w; rw [hχbi_van w hw]; simp
      have hXnew_eq_mi : ∀ w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100),
          X_new.toFun w = X_morse_i.toFun w := fun w hw => by
        change (1 - χ_bi w) • X.toFun w + χ_bi w • X_morse_i.toFun w = X_morse_i.toFun w; rw [hχbi_one w hw]; simp
      have hXnew_lie : ∀ w, X_new.lieDeriv g w = (1 - χ_bi w) * X.lieDeriv g w + χ_bi w * X_morse_i.lieDeriv g w := fun w => by
        dsimp only [X_new]; rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]
      have hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv g w := fun w => by
        rw [hXnew_lie w]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hχbi_Icc w).2) (hX_nn w))
          (mul_nonneg (hχbi_Icc w).1 (hXmi_nn w))
      have hpi_crit : IsCriticalPt 5 g p_i := by
        rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_i hφi_sm hφis_sm) hpi_src ((hg p_i).of_le (by norm_num))]
        have hev : g ∘ φ_i.symm =ᶠ[𝓝 (φ_i p_i)] fun z => g p_i + (posNormSq 0 5 z - negNormSq 0 5 z) := by
          filter_upwards [φ_i.open_target.mem_nhds (φ_i.map_source hpi_src)] with z hz
          rw [← morseQuad_eq_pos_sub_neg]; exact hquad_i z hz
        rw [hev.fderiv_eq, hφip]
        have hd := ((hasFDerivAt_posNormSq 0 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq 0 5 (0 : Euc 5))).const_add (g p_i)
        have h0 : (∑ i ∈ Finset.filter (fun j : Fin 5 => 0 ≤ j.1) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
            (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < 0) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
            (0 : Euc 5 →L[ℝ] ℝ) := by simp
        rw [h0] at hd; exact hd.fderiv
      have hXnew_pos : ∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := by
        intro w; constructor
        · intro hp hc; rw [← mfderivReal_eq_zero_iff 5] at hc
          have h0 : X_new.lieDeriv g w = 0 := by change mfderivReal 5 g w (X_new.toFun w) = 0; rw [hc]; rfl
          linarith
        · intro hreg; have hXp := (hX_pos w).mpr hreg; rw [hXnew_lie w]
          by_cases hχ : χ_bi w = 0
          · rw [hχ]; simpa using hXp
          · have hwK : w ∈ K_x := by by_contra hnot; exact hχ (hχbi_van w hnot)
            rcases hwK with ⟨y, hy9, rfl⟩
            have hyt := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy9)
            have hy0 : y ≠ 0 := fun h0 => hreg (by rw [h0, ← hφip, φ_i.left_inv hpi_src]; exact hpi_crit)
            have hXmp : 0 < X_morse_i.lieDeriv g (φ_i.symm y) := by
              rw [hXmi_lie _ (φ_i.map_target hyt), hχmi_one _ ⟨y, hy9, rfl⟩, one_mul, φ_i.right_inv hyt]
              have : 0 < ‖y‖ := norm_pos_iff.mpr hy0; positivity
            have hχp : 0 < χ_bi (φ_i.symm y) := lt_of_le_of_ne (hχbi_Icc _).1 (Ne.symm hχ)
            linarith [mul_nonneg (sub_nonneg.mpr (hχbi_Icc (φ_i.symm y)).2) hXp.le, mul_pos hχp hXmp]
      have hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new := by
        have heq : ∀ (j : ℕ) (w : CappedInterior U), |r_sm w.1 - slabCut j| ≤ δ_wall j →
            X_new.lieDeriv (r_sm ∘ Subtype.val) w = X.lieDeriv (r_sm ∘ Subtype.val) w := fun j w hw => by
          have hnot : w ∉ K_x := fun hK => not_lt_of_ge hw (hBi_nw j w (hKx_Bi hK))
          change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_new.toFun w) = _; rw [hXnew_out w hnot]; rfl
        exact ⟨fun j w hw => by rw [heq (2 * j) w hw]; exact hX_walls.1 j w hw,
          fun j w hw => by rw [heq (2 * j + 1) w hw]; exact hX_walls.2 j w hw⟩
      let δ : ℝ := min (min ((g p_i - g p_j) / 4) (min ((g p_j - a₀) / 4) ((b₀ - g p_i) / 4)))
        (min (η / 4) ((8 * R_i / 10) ^ 2 / 16))
      have hδ_pos' : 0 < δ := lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by positivity))
      have h4δ_gap : 4 * δ ≤ g p_i - g p_j := by have : δ ≤ (g p_i - g p_j) / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
      have h4δ_a₀ : 4 * δ ≤ g p_j - a₀ := by have : δ ≤ (g p_j - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
      have h4δ_b₀ : 4 * δ ≤ b₀ - g p_i := by have : δ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
      have hδ_η : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have h16δ_Ri : 16 * δ ≤ (8 * R_i / 10) ^ 2 := by have : δ ≤ (8 * R_i / 10) ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _); linarith
      let C_p : Set (CappedInterior U) := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ R_i ∧ |morseQuad 0 5 y| ≤ 2 * δ ∧
        morseHyperbolicProd 0 5 y ≤ δ ^ 2 / 2}
      obtain ⟨ρ_mid, hCp_cpt, hpi_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
        morse_cylinder_pack_local hg hpi_src hφip hφi_sm hφis_sm hquad_i (R := R_i) (δ := δ) (ε_hyp := δ ^ 2 / 2)
          hRi_pos hδ_pos' (by positivity) hcbRi (by linarith [sq_pos_of_pos hδ_pos']) (by linarith) hXmi_inv
      have hCp_ge : ∀ w ∈ C_p, g p_i ≤ g w := by
        rintro _ ⟨y, ⟨hyR, _, _⟩, rfl⟩
        have hyt := hcbRi (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hyR))
        rw [hquad_i y hyt, morseQuad_eq_pos_sub_neg]
        have h0 : negNormSq 0 5 y = 0 := Finset.sum_eq_zero fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
        have hnn : 0 ≤ posNormSq 0 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hCp_O1 : C_p ⊆ O1 := hCp_ball8.trans ((Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))).trans hBi_O1)
      obtain ⟨T_up, ρ_up, ε_up, hTup_cpt, hTup_O3, hTup_band, hρup_sm, hρup_Icc, hρup_van,
          hXnew_up_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
        exists_wall_trapped_upper_tube_5d hr_cont hr_prop hr_int hslab_mono hδ_pos hF_cont hF_bot hF_top hFg hg
          hXnew_pos hXnew_walls (b₀ := b₀) hRi_pos hδ_pos' hη_pos hδ_η (by linarith) (by linarith) (by linarith) hcbRi
          (fun w hw _ => hXnew_eq_mi w hw)
          (fun w hw hlo hhi hc => by rcases honly_two w (hB3_B5 hw) (by linarith) (by linarith) hc with rfl | rfl <;> linarith)
          hCp_cpt hCp_ball8 hCp_O1 hρmid_sm hρmid_Icc hρmid_van hρmid_inv
      obtain ⟨ρ, hTr_cpt, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
        glue_milnor_tube_and_bump_single_vf hg (X_glob := X_new) (a₀ := a₀) (b₀ := b₀) hδ_pos' hη_pos (by linarith) (by linarith)
          hCp_cpt hpi_Cp (fun w hw => ⟨by linarith [(abs_le.mp (hCp_band w hw)).1], by linarith [(abs_le.mp (hCp_band w hw)).2]⟩)
          hρmid_sm hρmid_Icc hρmid_van hρmid_one
          (fun w hwCp hgw => by rw [hXnew_eq_mi w (hCp_ball8.trans (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))) hwCp)]; exact hρmid_inv w hgw)
          hTup_cpt (fun w hw => ⟨by linarith [(hTup_band hw).1], by linarith [(hTup_band hw).2]⟩)
          hρup_sm hρup_Icc hρup_van hXnew_up_inv hεup_pos hεup_δ8 hseam_up
          (T_dn := ∅) (ρ_dn := fun _ => (0 : ℝ)) (ε_dn := δ / 16)
          isCompact_empty (Set.empty_subset _) contMDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
          (fun _ _ => rfl) (fun _ h => h.elim) (by positivity) (by linarith)
          (fun w hgw => (hρmid_van w (abs_lt.mpr ⟨by linarith [hgw.1], by linarith [hgw.2]⟩)
            (fun hCp => by linarith [hCp_ge w hCp, hgw.2])).symm)
      have hpj_not_Tr : p_j ∉ ∅ ∪ C_p ∪ T_up := by
        rintro ((h | h) | h)
        · exact h
        · linarith [hCp_ge p_j h]
        · linarith [(hTup_band h).1]
      exact ⟨X_new, K_x, ∅ ∪ C_p ∪ T_up, ρ, hKx_cpt, (hKx_Bi.trans hBi_O1).trans (hO1_O3.trans hO3_O5),
        hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
        hTr_cpt, Set.union_subset (Set.union_subset (Set.empty_subset _) (hCp_O1.trans (hO1_O3.trans hO3_O5))) (hTup_O3.trans hO3_O5),
        hTr_band, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, fun w _ hgw => hρ_inv w hgw⟩
    · by_cases hkj5 : k_j = 5
      · -- Case 2: `k_j = 5` (local maximum, `downward_flow_avoids_local_max_wt`)!
        subst hkj5
        have hpij_ne : p_i ≠ p_j := fun h => by rw [h] at hgp_lt; exact lt_irrefl _ hgp_lt
        obtain ⟨U_i0, U_j0, hUi0_open, hUj0_open, hpi_Ui0, hpj_Uj0, hUij0_disj⟩ := t2_separation hpij_ne
        obtain ⟨R_i, hRi_pos, hcbRi, hBi_O1, hBi_nw⟩ :=
          exists_wall_free_chart_ball_5d hr_int hslab_step hδ_le hpi_src hφip (hO1_open.inter hUi0_open)
            ⟨hpi_win, hpi_Ui0⟩ hpi_no_wall
        obtain ⟨R_j, hRj_pos, hcbRj, _, _⟩ :=
          exists_wall_free_chart_ball_5d hr_int hslab_step hδ_le hpj_src hφjp (hO3_open.inter hUj0_open)
            ⟨hpj_O3, hpj_Uj0⟩ hpj_no_wall
        obtain ⟨X_morse_i, χ_mi, _, _, _, hχmi_one, hXmi_nn, hXmi_lie, _, _, hXmi_inv⟩ :=
          exists_morse_chart_vf_5d hg hpi_src hφip hφi_sm hφis_sm hquad_i hRi_pos hcbRi
        obtain ⟨χ_bi, hχbi_sm, hχbi_Icc, hχbi_one, hχbi_van, hKx_cpt, _⟩ :=
          chartBump φ_i hφi_sm (0 : Euc 5) (r₁ := 85 * R_i / 100) (r₂ := 9 * R_i / 10)
            (by positivity) (by linarith) ((Metric.closedBall_subset_closedBall (by linarith)).trans hcbRi)
        let K_x : Set (CappedInterior U) := φ_i.symm '' Metric.closedBall (0 : Euc 5) (9 * R_i / 10)
        have hKx_Bi : K_x ⊆ φ_i.symm '' Metric.closedBall (0 : Euc 5) R_i :=
          Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))
        let X_new : SmoothVectorField 5 (CappedInterior U) :=
          (X.smul (fun w => 1 - χ_bi w) (contMDiff_const.sub hχbi_sm)).add (X_morse_i.smul χ_bi hχbi_sm)
        have hXnew_out : ∀ w ∉ K_x, X_new.toFun w = X.toFun w := fun w hw => by
          change (1 - χ_bi w) • X.toFun w + χ_bi w • X_morse_i.toFun w = X.toFun w; rw [hχbi_van w hw]; simp
        have hXnew_eq_mi : ∀ w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100),
            X_new.toFun w = X_morse_i.toFun w := fun w hw => by
          change (1 - χ_bi w) • X.toFun w + χ_bi w • X_morse_i.toFun w = X_morse_i.toFun w; rw [hχbi_one w hw]; simp
        have hXnew_lie : ∀ w, X_new.lieDeriv g w = (1 - χ_bi w) * X.lieDeriv g w + χ_bi w * X_morse_i.lieDeriv g w := fun w => by
          dsimp only [X_new]; rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, SmoothVectorField.lieDeriv_smul]
        have hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv g w := fun w => by
          rw [hXnew_lie w]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hχbi_Icc w).2) (hX_nn w))
            (mul_nonneg (hχbi_Icc w).1 (hXmi_nn w))
        have hpi_crit : IsCriticalPt 5 g p_i := by
          rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_i hφi_sm hφis_sm) hpi_src ((hg p_i).of_le (by norm_num))]
          have hev : g ∘ φ_i.symm =ᶠ[𝓝 (φ_i p_i)] fun z => g p_i + (posNormSq k_i 5 z - negNormSq k_i 5 z) := by
            filter_upwards [φ_i.open_target.mem_nhds (φ_i.map_source hpi_src)] with z hz
            rw [← morseQuad_eq_pos_sub_neg]; exact hquad_i z hz
          rw [hev.fderiv_eq, hφip]
          have hd := ((hasFDerivAt_posNormSq k_i 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq k_i 5 (0 : Euc 5))).const_add (g p_i)
          have h0 : (∑ i ∈ Finset.filter (fun j : Fin 5 => k_i ≤ j.1) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
              (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < k_i) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
              (0 : Euc 5 →L[ℝ] ℝ) := by simp
          rw [h0] at hd; exact hd.fderiv
        have hpj_crit : IsCriticalPt 5 g p_j := by
          rw [isCriticalPt_iff_chart (mem_maximalAtlas_of_contMDiffOn φ_j hφj_sm hφjs_sm) hpj_src ((hg p_j).of_le (by norm_num))]
          have hev : g ∘ φ_j.symm =ᶠ[𝓝 (φ_j p_j)] fun z => g p_j + (posNormSq 5 5 z - negNormSq 5 5 z) := by
            filter_upwards [φ_j.open_target.mem_nhds (φ_j.map_source hpj_src)] with z hz
            rw [← morseQuad_eq_pos_sub_neg]; exact hquad_j z hz
          rw [hev.fderiv_eq, hφjp]
          have hd := ((hasFDerivAt_posNormSq 5 5 (0 : Euc 5)).sub (hasFDerivAt_negNormSq 5 5 (0 : Euc 5))).const_add (g p_j)
          have h0 : (∑ i ∈ Finset.filter (fun j : Fin 5 => 5 ≤ j.1) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) -
              (∑ i ∈ Finset.filter (fun j : Fin 5 => j.1 < 5) Finset.univ, (2 * (0 : Euc 5) i) • EuclideanSpace.proj (𝕜 := ℝ) i) =
              (0 : Euc 5 →L[ℝ] ℝ) := by simp
          rw [h0] at hd; exact hd.fderiv
        have hXnew_pos : ∀ w, 0 < X_new.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w := by
          intro w; constructor
          · intro hp hc; rw [← mfderivReal_eq_zero_iff 5] at hc
            have h0 : X_new.lieDeriv g w = 0 := by change mfderivReal 5 g w (X_new.toFun w) = 0; rw [hc]; rfl
            linarith
          · intro hreg; have hXp := (hX_pos w).mpr hreg; rw [hXnew_lie w]
            by_cases hχ : χ_bi w = 0
            · rw [hχ]; simpa using hXp
            · have hwK : w ∈ K_x := by by_contra hnot; exact hχ (hχbi_van w hnot)
              rcases hwK with ⟨y, hy9, rfl⟩
              have hyt := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy9)
              have hy0 : y ≠ 0 := fun h0 => hreg (by rw [h0, ← hφip, φ_i.left_inv hpi_src]; exact hpi_crit)
              have hXmp : 0 < X_morse_i.lieDeriv g (φ_i.symm y) := by
                rw [hXmi_lie _ (φ_i.map_target hyt), hχmi_one _ ⟨y, hy9, rfl⟩, one_mul, φ_i.right_inv hyt]
                have : 0 < ‖y‖ := norm_pos_iff.mpr hy0; positivity
              have hχp : 0 < χ_bi (φ_i.symm y) := lt_of_le_of_ne (hχbi_Icc _).1 (Ne.symm hχ)
              linarith [mul_nonneg (sub_nonneg.mpr (hχbi_Icc (φ_i.symm y)).2) hXp.le, mul_pos hχp hXmp]
        have hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new := by
          have heq : ∀ (j : ℕ) (w : CappedInterior U), |r_sm w.1 - slabCut j| ≤ δ_wall j →
              X_new.lieDeriv (r_sm ∘ Subtype.val) w = X.lieDeriv (r_sm ∘ Subtype.val) w := fun j w hw => by
            have hnot : w ∉ K_x := fun hK => not_lt_of_ge hw (hBi_nw j w (hKx_Bi hK))
            change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_new.toFun w) = _; rw [hXnew_out w hnot]; rfl
          exact ⟨fun j w hw => by rw [heq (2 * j) w hw]; exact hX_walls.1 j w hw,
            fun j w hw => by rw [heq (2 * j + 1) w hw]; exact hX_walls.2 j w hw⟩
        let δ : ℝ := min (min ((g p_i - g p_j) / 4) (min ((g p_j - a₀) / 4) ((b₀ - g p_i) / 4)))
          (min (η / 4) ((8 * R_i / 10) ^ 2 / 16))
        have hδ_pos' : 0 < δ := lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by positivity))
        have h4δ_gap : 4 * δ ≤ g p_i - g p_j := by have : δ ≤ (g p_i - g p_j) / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
        have h4δ_a₀ : 4 * δ ≤ g p_j - a₀ := by have : δ ≤ (g p_j - a₀) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
        have h4δ_b₀ : 4 * δ ≤ b₀ - g p_i := by have : δ ≤ (b₀ - g p_i) / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _); linarith
        have hδ_η : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have h16δ_Ri : 16 * δ ≤ (8 * R_i / 10) ^ 2 := by have : δ ≤ (8 * R_i / 10) ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _); linarith
        let C_p : Set (CappedInterior U) := φ_i.symm '' {y : Euc 5 | ‖y‖ ≤ R_i ∧ |morseQuad k_i 5 y| ≤ 2 * δ ∧
          morseHyperbolicProd k_i 5 y ≤ δ ^ 2 / 2}
        obtain ⟨ρ_mid, hCp_cpt, hpi_Cp, hCp_ball8, hCp_band, hρmid_sm, hρmid_Icc, hρmid_van, hρmid_one, hρmid_inv⟩ :=
          morse_cylinder_pack_local hg hpi_src hφip hφi_sm hφis_sm hquad_i (R := R_i) (δ := δ) (ε_hyp := δ ^ 2 / 2)
            hRi_pos hδ_pos' (by positivity) hcbRi (by linarith [sq_pos_of_pos hδ_pos']) (by linarith) hXmi_inv
        have hCp_O1 : C_p ⊆ O1 := hCp_ball8.trans
          ((Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))).trans (hBi_O1.trans Set.inter_subset_left))
        obtain ⟨T_up, ρ_up, ε_up, hTup_cpt, hTup_O3, hTup_band, hρup_sm, hρup_Icc, hρup_van,
            hXnew_up_inv, hεup_pos, hεup_δ8, hseam_up⟩ :=
          exists_wall_trapped_upper_tube_5d hr_cont hr_prop hr_int hslab_mono hδ_pos hF_cont hF_bot hF_top hFg hg
            hXnew_pos hXnew_walls (b₀ := b₀) hRi_pos hδ_pos' hη_pos hδ_η (by linarith) (by linarith) (by linarith) hcbRi
            (fun w hw _ => hXnew_eq_mi w hw)
            (fun w hw hlo hhi hc => by rcases honly_two w (hB3_B5 hw) (by linarith) (by linarith) hc with rfl | rfl <;> linarith)
            hCp_cpt hCp_ball8 hCp_O1 hρmid_sm hρmid_Icc hρmid_van hρmid_inv
        -- Lower half-tube avoiding `B_tiny_op := φ_j.symm '' ball 0 (R_j / 2)`!
        let B_tiny_op : Set (CappedInterior U) := φ_j.symm '' Metric.ball (0 : Euc 5) (R_j / 2)
        have hBtiny_open : IsOpen B_tiny_op := by
          have hEq : B_tiny_op = φ_j.source ∩ φ_j ⁻¹' Metric.ball (0 : Euc 5) (R_j / 2) := by
            ext z; constructor
            · rintro ⟨y, hy, rfl⟩
              have hyt := hcbRj (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy))
              exact ⟨φ_j.map_target hyt, by change φ_j (φ_j.symm y) ∈ Metric.ball 0 (R_j / 2); rwa [φ_j.right_inv hyt]⟩
            · rintro ⟨hz, hy⟩; exact ⟨φ_j z, hy, φ_j.left_inv hz⟩
          rw [hEq]; exact φ_j.continuousOn.isOpen_inter_preimage φ_j.open_source Metric.isOpen_ball
        let K_dn : Set (CappedInterior U) := {w | w ∈ B3 ∧ a₀ - η / 2 ≤ g w ∧ g w ≤ g p_i - δ / 2} \ B_tiny_op
        have hKdn_cpt : IsCompact K_dn := by
          have hEq : {w : CappedInterior U | w ∈ B3 ∧ a₀ - η / 2 ≤ g w ∧ g w ≤ g p_i - δ / 2} =
              {w | w ∈ B3 ∧ a₀ - η / 2 ≤ F w.1 ∧ F w.1 ≤ g p_i - δ / 2} := by ext w; simp only [Set.mem_ofPred_eq, hFg]
          exact (hEq ▸ isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top _ _
            (by linarith) (by linarith)).diff hBtiny_open
        have hKdn_pos : ∀ w ∈ K_dn, 0 < X_new.lieDeriv g w := fun w hw =>
          (hXnew_pos w).mpr fun hc => by
            rcases honly_two w (hB3_B5 hw.1.1) (by linarith [hw.1.2.1]) (by linarith [hw.1.2.2]) hc with rfl | rfl
            · linarith [hw.1.2.2]
            · exact hw.2 ⟨0, by simp [Metric.mem_ball, hRj_pos], by rw [← hφjp, φ_j.left_inv hpj_src]⟩
        obtain ⟨X_dn, W_dn, K_supp_dn, hWdn_open, hKdn_Wdn, _, hKsdn_cpt, _, hXdn_van, hXdn_col, hXdn_g, hXdn_pos⟩ :=
          exists_compact_scalar_normalization_vf hg X_new hKdn_cpt isOpen_univ (Set.subset_univ _) hKdn_pos
        obtain ⟨Φ_dn, hΦdn0, hΦdn_add, _, hΦdn_sm, _, hΦdn_deriv⟩ :=
          X_dn.exists_global_smooth_flow_compact_support hKsdn_cpt hXdn_van
        obtain ⟨hΦneg0, hΦneg_add, hΦneg_sm, hΦneg_deriv⟩ :=
          neg_vf_flow_props_5d hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv
        have hXdn_walls_W :
            (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j)| ≤ δ_wall (2 * j) →
              if s then 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w else X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0) ∧
            (∀ (j : ℕ) (w : CappedInterior U), w ∈ W_dn → |r_sm w.1 - slabCut (2 * j + 1)| ≤ δ_wall (2 * j + 1) →
              if s then X_dn.lieDeriv (r_sm ∘ Subtype.val) w < 0 else 0 < X_dn.lieDeriv (r_sm ∘ Subtype.val) w) := by
          have hlie : ∀ w ∈ W_dn, X_dn.lieDeriv (r_sm ∘ Subtype.val) w =
              (X_new.lieDeriv g w)⁻¹ * X_new.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
            change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_dn.toFun w) = _
            rw [hXdn_col w hw, map_smul, smul_eq_mul]; rfl
          constructor
          · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXdn_pos w hw); have h1 := hXnew_walls.1 j w hwall
            cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
            · exact mul_neg_of_pos_of_neg hinv h1
            · exact mul_pos hinv h1
          · intro j w hw hwall; rw [hlie w hw]; have hinv := inv_pos.mpr (hXdn_pos w hw); have h1 := hXnew_walls.2 j w hwall
            cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢
            · exact mul_pos hinv h1
            · exact mul_neg_of_pos_of_neg hinv h1
        have hBtiny_le : ∀ w ∈ B_tiny_op, g w ≤ g p_j := by
          rintro _ ⟨y, hy, rfl⟩
          have hyt := hcbRj (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy))
          rw [hquad_j y hyt, morseQuad_eq_pos_sub_neg]
          have hp0 : posNormSq 5 5 y = 0 := Finset.sum_eq_zero fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
          have hnn : 0 ≤ negNormSq 5 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        let W₀_dn : Set (CappedInterior U) := W_dn ∩ (φ_i.source ∩ φ_i ⁻¹' Metric.ball (0 : Euc 5) (85 * R_i / 100))
        have hW₀dn_open : IsOpen W₀_dn :=
          hWdn_open.inter (φ_i.continuousOn.isOpen_inter_preimage φ_i.open_source Metric.isOpen_ball)
        have hK₀dn_sub : C_p ∩ {w | (-g p_i) + δ / 2 ≤ -g w ∧ -g w ≤ (-g p_i) + δ} ⊆ W₀_dn ∩ W_dn := by
          intro w ⟨hwCp, hlo, hhi⟩
          have hwW : w ∈ W_dn := hKdn_Wdn ⟨⟨openWallWindow_subset_closed _ _ _ _ (hO1_O3 (hCp_O1 hwCp)),
            by linarith, by linarith⟩, fun hb => by linarith [hBtiny_le w hb]⟩
          rcases hCp_ball8 hwCp with ⟨y, hy8, rfl⟩
          have hyt := hcbRi (Metric.closedBall_subset_closedBall (by linarith) hy8)
          exact ⟨⟨hwW, φ_i.map_target hyt, by change φ_i (φ_i.symm y) ∈ Metric.ball 0 (85 * R_i / 100); rw [φ_i.right_inv hyt]; exact Metric.closedBall_subset_ball (by linarith) hy8⟩, hwW⟩
        have hXdn_morse_col : ∀ w ∈ W₀_dn,
            X_dn.neg.toFun w = (X_morse_i.neg.lieDeriv (fun z => -g z) w)⁻¹ • X_morse_i.neg.toFun w := fun w hw => by
          have hw85 : w ∈ φ_i.symm '' Metric.closedBall (0 : Euc 5) (85 * R_i / 100) :=
            ⟨φ_i w, Metric.ball_subset_closedBall hw.2.2, φ_i.left_inv hw.2.1⟩
          rw [neg_vf_lieDeriv_neg_5d X_morse_i hg w]
          change (-1 : ℝ) • X_dn.toFun w = (X_morse_i.lieDeriv g w)⁻¹ • ((-1 : ℝ) • X_morse_i.toFun w)
          rw [hXdn_col w hw.1]
          have hEq := hXnew_eq_mi w hw85
          have hlie : X_new.lieDeriv g w = X_morse_i.lieDeriv g w := by
            change mfderivReal 5 g w (X_new.toFun w) = _; rw [hEq]; rfl
          rw [hlie, hEq, smul_comm]
        have hflow_dn_O3 : ∀ z ∈ C_p, (-g p_i) + 9 * δ / 16 ≤ -g z → -g z ≤ (-g p_i) + 15 * δ / 16 →
            ∀ t ∈ Set.Icc (-(δ / 16)) ((-a₀) - ((-g p_i) + 3 * δ / 4) + δ / 16), Φ_dn (-t) z ∈ O3 ∧ Φ_dn (-t) z ∈ W_dn := by
          intro z hzCp hlo hhi t ht
          by_cases ht0 : 0 ≤ t
          · have h1 := downward_flow_avoids_local_max_wt hr_int hslab_mono hδ_pos hg hφjs_sm hquad_j
              hRj_pos hcbRj hΦdn0 hΦdn_add hΦdn_sm hΦdn_deriv hWdn_open hXdn_g hXdn_walls_W
              (fun w hw h1 h2 h3 => hKdn_Wdn ⟨⟨hw, h1, h2⟩, h3⟩) (hCp_O1 hzCp) (by linarith) (by linarith)
              (T_lo := -t) (by linarith [ht.2, hδ_η]) (by linarith) (-t) ⟨le_rfl, by linarith⟩
            exact ⟨h1.1, h1.2.2⟩
          · have h1 := wall_window_trapping_normalized_forward hr_int hslab_mono hδ_pos hg hΦdn0 hΦdn_sm.continuous
              hΦdn_deriv hWdn_open hXdn_g hXdn_walls_W (a_lo := g p_i - 15 * δ / 16) (b_hi := g p_i - δ / 2)
              (fun w hw => hKdn_Wdn ⟨⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩, fun hb => by linarith [hBtiny_le w hb, hw.2.1]⟩)
              (hCp_O1 hzCp) (by linarith : g p_i - 15 * δ / 16 ≤ g z) (by linarith : 0 ≤ -t)
              (by linarith [ht.1]) (-t) ⟨by linarith, le_rfl⟩
            exact ⟨h1.1, h1.2.2⟩
        have hUmid_neg_eq : {w : CappedInterior U | |(-g w) - (-g p_i)| < 2 * δ} = {w | |g w - g p_i| < 2 * δ} := by
          ext w; simp only [Set.mem_ofPred_eq]; rw [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg]
        obtain ⟨T_dn, ρ_dn, ε_dn, hTdn_cpt, hTdn_W, hTdn_band, hTdn_mem, hρdn_sm, hρdn_Icc, hρdn_van,
            _, hρdn_inv_neg, hεdn_pos, hεdn_δ8, hseam_dn_neg⟩ :=
          exists_half_tube_from_normalized_vf_local (f := fun w => -g w) hg.neg (p := p_i) (b₀ := -a₀)
            hδ_pos' hη_pos hδ_η (by linarith) hCp_cpt (by rwa [hUmid_neg_eq]) hρmid_Icc
            (fun w hw => hρmid_van w (by rwa [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg] at hw))
            (X_morse := X_morse_i.neg)
            (fun w hw => by
              change mfderivReal 5 ρ_mid w ((-1 : ℝ) • X_morse_i.toFun w) = 0
              rw [map_smul, smul_eq_mul, hρmid_inv w (by rwa [show (-g w) - (-g p_i) = -(g w - g p_i) by ring, abs_neg] at hw), mul_zero])
            (X_up := X_dn.neg) hWdn_open hW₀dn_open hK₀dn_sub
            (fun w hw => by rw [neg_vf_lieDeriv_neg_5d X_dn hg w]; exact hXdn_g w hw)
            hXdn_morse_col hΦneg0 hΦneg_add hΦneg_sm hΦneg_deriv
            (fun z hz hlo hhi t ht => (hflow_dn_O3 z hz hlo hhi t ht).2)
        have hTdn_O3 : T_dn ⊆ O3 := fun x hx => by
          obtain ⟨z, hzCp, hlo, hhi, t, ht, rfl⟩ := hTdn_mem x hx; exact (hflow_dn_O3 z hzCp hlo hhi t ht).1
        have hXnew_dn_inv : ∀ w ∈ T_dn, g w ∈ Set.Ioo a₀ (g p_i - 3 * δ / 4) → X_new.lieDeriv ρ_dn w = 0 := by
          intro w hw hgw
          have h1 := hρdn_inv_neg w hw ⟨by linarith [hgw.2], by linarith [hgw.1]⟩
          unfold SmoothVectorField.neg at h1; rw [SmoothVectorField.lieDeriv_smul] at h1
          have h2 : X_dn.lieDeriv ρ_dn w = 0 := by linarith
          change mfderivReal 5 ρ_dn w (X_dn.toFun w) = 0 at h2
          rw [hXdn_col w (hTdn_W hw), map_smul, smul_eq_mul] at h2
          exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero (hXdn_pos w (hTdn_W hw)).ne')
        obtain ⟨ρ, hTr_cpt, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
          glue_milnor_tube_and_bump_single_vf hg (X_glob := X_new) (a₀ := a₀) (b₀ := b₀) hδ_pos' hη_pos (by linarith) (by linarith)
            hCp_cpt hpi_Cp (fun w hw => ⟨by linarith [(abs_le.mp (hCp_band w hw)).1], by linarith [(abs_le.mp (hCp_band w hw)).2]⟩)
            hρmid_sm hρmid_Icc hρmid_van hρmid_one
            (fun w hwCp hgw => by rw [hXnew_eq_mi w (hCp_ball8.trans (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))) hwCp)]; exact hρmid_inv w hgw)
            hTup_cpt (fun w hw => ⟨by linarith [(hTup_band hw).1], by linarith [(hTup_band hw).2]⟩)
            hρup_sm hρup_Icc hρup_van hXnew_up_inv hεup_pos hεup_δ8 hseam_up
            hTdn_cpt (fun w hw => ⟨by linarith [(hTdn_band hw).2], by linarith [(hTdn_band hw).1]⟩)
            hρdn_sm hρdn_Icc hρdn_van hXnew_dn_inv hεdn_pos hεdn_δ8
            (fun w hgw => hseam_dn_neg w ⟨by linarith [hgw.2], by linarith [hgw.1]⟩)
        have hpj_not_Tr : p_j ∉ T_dn ∪ C_p ∪ T_up := by
          rintro ((h | h) | h)
          · have h1 := hXdn_g p_j (hTdn_W h)
            rw [← mfderivReal_eq_zero_iff 5] at hpj_crit
            have h0 : X_dn.lieDeriv g p_j = 0 := by change mfderivReal 5 g p_j (X_dn.toFun p_j) = 0; rw [hpj_crit]; rfl
            linarith
          · linarith [(abs_le.mp (hCp_band p_j h)).1]
          · linarith [(hTup_band h).1]
        exact ⟨X_new, K_x, T_dn ∪ C_p ∪ T_up, ρ, hKx_cpt,
          (hKx_Bi.trans (hBi_O1.trans Set.inter_subset_left)).trans (hO1_O3.trans hO3_O5),
          hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
          hTr_cpt, Set.union_subset (Set.union_subset (hTdn_O3.trans hO3_O5) (hCp_O1.trans (hO1_O3.trans hO3_O5))) (hTup_O3.trans hO3_O5),
          hTr_band, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, fun w _ hgw => hρ_inv w hgw⟩
      · -- Case 3: `1 ≤ k_i ≤ k_j ≤ 4` and `p_j ∈ O3`!
        exact exists_wall_trapped_swap_case3_5d hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
          hF_cont hF_bot hF_top hFg hg hX_nn hX_pos hX_walls (by omega) hk_le (by omega)
          hpi_win hpj_O3 hpi_no_wall hpj_no_wall hgp_lt hpi_src hφip hφi_sm hφis_sm hquad_i
          hpj_src hφjp hφj_sm hφjs_sm hquad_j hη_pos ha₀_lt hb₀_gt hAbot_lt hb₀_Btop honly_two
  · -- Case 0: `p_j ∉ O3` → `p_j ∉ B3` (no critical point lies on a wall!), call Part 1 directly!
    have hpj_not_B3 : p_j ∉ B3 := by
      intro hmem; apply hpj_O3
      dsimp only [B3, O3, closedWallWindow, openWallWindow] at hmem ⊢
      cases hlo : expandLo lo₀ with
      | none =>
        rw [hlo] at hmem
        have hle : r_sm p_j.1 ≤ slabCut (hi₀ + 1) := hmem
        have hne : r_sm p_j.1 ≠ slabCut (hi₀ + 1) := fun hEq => by
          have := hpj_no_wall (hi₀ + 1); rw [hEq, sub_self, abs_zero] at this; linarith [hδ_pos (hi₀ + 1)]
        exact lt_of_le_of_ne hle hne
      | some kL =>
        rw [hlo] at hmem
        have hne1 : r_sm p_j.1 ≠ slabCut kL := fun hEq => by
          have := hpj_no_wall kL; rw [hEq, sub_self, abs_zero] at this; linarith [hδ_pos kL]
        have hne2 : r_sm p_j.1 ≠ slabCut (hi₀ + 1) := fun hEq => by
          have := hpj_no_wall (hi₀ + 1); rw [hEq, sub_self, abs_zero] at this; linarith [hδ_pos (hi₀ + 1)]
        exact ⟨lt_of_le_of_ne hmem.1 hne1.symm, lt_of_le_of_ne hmem.2 hne2⟩
    obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O1, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
        hTr_cpt, hTr_O3, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
      exists_wall_trapped_normalized_tube_in_3slab_block hr_cont hr_int hr_prop hslab_step hδ_pos hδ_le
        hF_cont hF_bot hF_top hg hFg hX_nn hX_pos hX_walls hpi_win hpi_no_wall hpi_src hφip hφi_sm hφis_sm hquad_i
        hη_pos hAbot_lt (by linarith) hb₀_gt hb₀_Btop
        (fun w hw hlo hhi hc => (honly_two w (hB3_B5 hw) hlo hhi hc).resolve_right fun hEq => hpj_not_B3 (hEq ▸ hw))
    exact ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O1.trans (hO1_O3.trans hO3_O5),
      hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
      hTr_cpt, hTr_O3.trans hO3_O5, hTr_band, hpi_Tr, fun h => hpj_O3 (hTr_O3 h),
      hρ_sm, hρ_Icc, hρ_van, hρ_one, fun w _ hgw => hρ_inv w hgw⟩

/-! ### Part 2B.2 — Slab-Window Indexing, `WallTrappedMorseState` Duality, and Single-Critical-Point Downward & Upward Moves -/

/-- Lower wall-index option for slab `m`: `slab 0` is `(-∞, slabCut 0)`, `slab (n + 1)` is `(slabCut n, slabCut (n + 1))`. -/
def slabLo1 : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

/-- Open 1-slab window for slab `m`. -/
abbrev slabO1 {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (m : ℕ) :
    Set (CappedInterior U) :=
  openWallWindow r_sm slabCut (slabLo1 m) m

/-- Open 5-slab window around slab `m` (exact support container for wall-trapped swap moves). -/
abbrev slabO5 {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (m : ℕ) :
    Set (CappedInterior U) :=
  openWallWindow r_sm slabCut (expandLo (expandLo (slabLo1 m))) (m + 2)

/-- Closed 5-slab window around slab `m`. -/
abbrev slabB5 {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ) (m : ℕ) :
    Set (CappedInterior U) :=
  closedWallWindow r_sm slabCut (expandLo (expandLo (slabLo1 m))) (m + 2)

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma slabO1_r_lt {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut : ℕ → ℝ}
    (m : ℕ) {w : CappedInterior U} (hw : w ∈ slabO1 r_sm slabCut m) :
    r_sm w.1 < slabCut m := by
  cases m with
  | zero => exact hw
  | succ n => exact hw.2

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma slabB5_r_le {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut : ℕ → ℝ}
    (m : ℕ) {w : CappedInterior U} (hw : w ∈ slabB5 r_sm slabCut m) :
    r_sm w.1 ≤ slabCut (m + 2) := by
  rcases m with _ | _ | _ | n
  · exact hw
  · exact hw
  · exact hw
  · exact hw.2

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma slabB5_r_ge {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut : ℕ → ℝ}
    {m : ℕ} (hm : 3 ≤ m) {w : CappedInterior U} (hw : w ∈ slabB5 r_sm slabCut m) :
    slabCut (m - 3) ≤ r_sm w.1 := by
  rcases m with _ | _ | _ | n
  · omega
  · omega
  · omega
  · exact hw.1

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma slabO1_subset_slabB5 {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut : ℕ → ℝ}
    (hmono : StrictMono slabCut) (m : ℕ) :
    slabO1 r_sm slabCut m ⊆ slabB5 r_sm slabCut m :=
  ((openWallWindow_subset_expand r_sm hmono _ _).trans
    (openWallWindow_subset_expand r_sm hmono _ _)).trans (openWallWindow_subset_closed _ _ _ _)

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma slabO1_share_slabB5_le {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut : ℕ → ℝ}
    (hmono : StrictMono slabCut) {m k : ℕ} {p q : CappedInterior U}
    (hp1 : p ∈ slabO1 r_sm slabCut m) (hpk : p ∈ slabB5 r_sm slabCut k)
    (hqk : q ∈ slabB5 r_sm slabCut k) :
    r_sm q.1 ≤ slabCut (m + 4) := by
  by_cases hkm : k ≤ m + 2
  · exact (slabB5_r_le k hqk).trans (hmono.monotone (by omega))
  · exfalso
    have hk3 : 3 ≤ k := by omega
    have h1 : slabCut (k - 3) ≤ r_sm p.1 := slabB5_r_ge hk3 hpk
    have h2 : r_sm p.1 < slabCut m := slabO1_r_lt m hp1
    have hlt : k - 3 < m := hmono.lt_iff_lt.mp (lt_of_le_of_lt h1 h2)
    omega

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma slabB5_disjoint_of_add_six {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut : ℕ → ℝ}
    (hmono : StrictMono slabCut) {k m : ℕ} (hkm : k + 6 ≤ m) :
    Disjoint (slabB5 r_sm slabCut k) (slabB5 r_sm slabCut m) := by
  rw [Set.disjoint_left]
  intro w hwk hwm
  have h1 : r_sm w.1 ≤ slabCut (k + 2) := slabB5_r_le k hwk
  have h2 : slabCut (m - 3) ≤ r_sm w.1 := slabB5_r_ge (by omega) hwm
  have hlt : slabCut (k + 2) < slabCut (m - 3) := hmono (by omega)
  linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma locallyFinite_slabB5_cyl {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) {slabCut : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) :
    LocallyFinite (fun m : ℕ => (Subtype.val : CappedInterior U → CappedCylinder U) '' slabB5 r_sm slabCut m) := by
  have hslab_unbdd : ∀ n : ℕ, slabCut 0 + (n : ℝ) * (1 / 4) ≤ slabCut n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => push_cast; linarith [hslab_step k]
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  intro z
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (r_sm z - slabCut 0) + 1)
  have hz_lt : r_sm z < slabCut N := by linarith [hslab_unbdd N]
  refine ⟨{y : CappedCylinder U | r_sm y < slabCut N},
    (isOpen_lt hr_cont continuous_const).mem_nhds hz_lt,
    (Finset.finite_toSet (Finset.range (N + 3))).subset fun m hm => ?_⟩
  rcases hm with ⟨_, ⟨w, hw, rfl⟩, hyV⟩
  have hy_lt : r_sm w.1 < slabCut N := hyV
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge; push Not at hge
  have h1 : slabCut (m - 3) ≤ r_sm w.1 := slabB5_r_ge (by omega) hw
  have h2 : slabCut N ≤ slabCut (m - 3) := hslab_mono.monotone (by omega)
  linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma locallyFinite_slabB5_int {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) {slabCut : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) :
    LocallyFinite (fun m : ℕ => slabB5 r_sm slabCut m) := by
  have hcyl := locallyFinite_slabB5_cyl hr_cont hslab_step
  intro w
  obtain ⟨V, hVw, hfin⟩ := hcyl w.1
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hVw, hfin.subset fun m hm => ?_⟩
  rcases hm with ⟨z, hzB, hzV⟩
  exact ⟨z.1, ⟨z, hzB, rfl⟩, hzV⟩

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma exists_slabO1_of_no_wall {U : Set P} {r_sm : CappedCylinder U → ℝ}
    {slabCut δ_wall : ℕ → ℝ} (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) {p : CappedInterior U}
    (hno_wall : ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|) :
    ∃ m : ℕ, p ∈ slabO1 r_sm slabCut m := by
  classical
  have hslab_unbdd : ∀ n : ℕ, slabCut 0 + (n : ℝ) * (1 / 4) ≤ slabCut n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => push_cast; linarith [hslab_step k]
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (r_sm p.1 - slabCut 0) + 1)
  have hex : ∃ n : ℕ, r_sm p.1 < slabCut n := ⟨N, by linarith [hslab_unbdd N]⟩
  let m : ℕ := Nat.find hex
  have hm_lt : r_sm p.1 < slabCut m := Nat.find_spec hex
  refine ⟨m, ?_⟩
  cases hm_eq : m with
  | zero => rw [hm_eq] at hm_lt; exact hm_lt
  | succ n =>
    rw [hm_eq] at hm_lt
    have hnot : ¬ r_sm p.1 < slabCut n := Nat.find_min hex (by omega)
    have hge : slabCut n ≤ r_sm p.1 := not_lt.mp hnot
    have hne : r_sm p.1 ≠ slabCut n := fun hEq => by
      have := hno_wall n; rw [hEq, sub_self, abs_zero] at this; linarith [hδ_pos n]
    exact ⟨lt_of_le_of_ne hge hne.symm, hm_lt⟩

/-- Restrict a `C^∞` Morse chart `(φ, k)` at `p` to an open neighborhood where `g' = g + c`. -/
private lemma restrict_morse_chart_of_eventuallyEq_add_wt
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g g' : M → ℝ} {p : M} {c : ℝ} {k : ℕ}
    {φ : OpenPartialHomeomorph M (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, g (φ.symm y) = g p + morseQuad k 5 y)
    (hev : g' =ᶠ[𝓝 p] fun x => g x + c) :
    ∃ φ' : OpenPartialHomeomorph M (Euc 5),
      p ∈ φ'.source ∧ φ' p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ' φ'.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ'.symm φ'.target ∧
      (∀ y ∈ φ'.target, g' (φ'.symm y) = g' p + morseQuad k 5 y) := by
  obtain ⟨U_e, hU_sub, hU_open, hp_U⟩ := mem_nhds_iff.mp hev
  let V : Set M := φ.source ∩ U_e
  have hV_open : IsOpen V := φ.open_source.inter hU_open
  let φ' : OpenPartialHomeomorph M (Euc 5) := φ.restrOpen V hV_open
  have hsrc : φ'.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
  have hp_src' : p ∈ φ'.source := by rw [hsrc]; exact ⟨hp_src, hp_U⟩
  have hsrc_sub : φ'.source ⊆ φ.source := by rw [hsrc]; exact Set.inter_subset_left
  have htgt_sub : φ'.target ⊆ φ.target := fun _ hy => hy.1
  have hgp' : g' p = g p + c := hU_sub hp_U
  refine ⟨φ', hp_src', hφp, hφ_sm.mono hsrc_sub, hφs_sm.mono htgt_sub, fun y hy => ?_⟩
  have h1 : φ'.symm y ∈ φ'.source := φ'.map_target hy
  rw [hsrc] at h1
  have h1U : φ.symm y ∈ U_e := h1.2
  have hge : g' (φ.symm y) = g (φ.symm y) + c := hU_sub h1U
  change g' (φ.symm y) = g' p + morseQuad k 5 y
  rw [hge, hquad y (htgt_sub hy), hgp']
  ring

/-- Affine rescaling `a * g + b` (`a ≠ 0`) preserves critical points and `IsMorse 5`! -/
private lemma isCriticalPt_and_isMorse_affine_5d
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {a b : ℝ} (ha : a ≠ 0) :
    (∀ x : M, IsCriticalPt 5 (fun z => a * g z + b) x ↔ IsCriticalPt 5 g x) ∧
    (IsMorse 5 g → IsMorse 5 (fun z => a * g z + b)) := by
  have hg_aff : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => a * g z + b) :=
    (contMDiff_const.mul hg).add contMDiff_const
  have hloc_cd : ∀ x : M, ContDiffOn ℝ ∞ (localRep 5 g x) (chartAt (Euc 5) x).target := fun x =>
    contDiffOn_comp_chart_symm le_rfl (IsManifold.subset_maximalAtlas (chart_mem_atlas (Euc 5) x)) hg
  have hloc_fd : ∀ x : M,
      fderiv ℝ (localRep 5 (fun z => a * g z + b) x) =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc 5)) x x)]
        fun y => a • fderiv ℝ (localRep 5 g x) y := fun x => by
    have hmem : extChartAt (𝓘(ℝ, Euc 5)) x x ∈ (chartAt (Euc 5) x).target :=
      (chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x)
    filter_upwards [(chartAt (Euc 5) x).open_target.mem_nhds hmem] with y hy
    have hdiff : DifferentiableAt ℝ (localRep 5 g x) y :=
      ((hloc_cd x).contDiffAt ((chartAt (Euc 5) x).open_target.mem_nhds hy)).differentiableAt (by simp)
    have hEq : localRep 5 (fun z => a * g z + b) x = fun z => a * localRep 5 g x z + b := rfl
    rw [hEq, fderiv_add_const, fderiv_const_mul hdiff]
  have hcrit : ∀ x : M, IsCriticalPt 5 (fun z => a * g z + b) x ↔ IsCriticalPt 5 g x := fun x => by
    rw [isCriticalPt_iff_localRep ((hg_aff x).mdifferentiableAt (by simp)),
      isCriticalPt_iff_localRep ((hg x).mdifferentiableAt (by simp)),
      (hloc_fd x).eq_of_nhds, smul_eq_zero]
    simp [ha]
  refine ⟨hcrit, fun hmorse x _ hcx => ?_⟩
  have hcx_g : IsCriticalPt 5 g x := (hcrit x).mp hcx
  have hnd := hmorse x (Set.mem_univ _) hcx_g
  refine ⟨hcx, ?_⟩
  have hmem : extChartAt (𝓘(ℝ, Euc 5)) x x ∈ (chartAt (Euc 5) x).target :=
    (chartAt (Euc 5) x).map_source (mem_chart_source (Euc 5) x)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) := by
    have h1 := (hloc_cd x).fderiv_of_isOpen (chartAt (Euc 5) x).open_target (m := 1) (by simp)
    exact (h1.contDiffAt ((chartAt (Euc 5) x).open_target.mem_nhds hmem)).differentiableAt (by simp)
  rw [(hloc_fd x).fderiv_eq, fderiv_fun_const_smul hfd_diff]
  constructor
  · intro u v huv
    apply hnd.2.1
    change a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) u =
      a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) v at huv
    exact smul_right_injective _ ha huv
  · intro w
    obtain ⟨u, hu⟩ := hnd.2.2 (a⁻¹ • w)
    refine ⟨u, ?_⟩
    change a • fderiv ℝ (fderiv ℝ (localRep 5 g x)) (extChartAt (𝓘(ℝ, Euc 5)) x x) u = w
    rw [hu, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Complete global invariant state during wall-trapped self-indexing on `CappedCylinder U`:
bundles the continuous cobordism function `F`, its global wall-trapped gradient `X`, Morse charts
of preserved indices `critIdx`, and per-5-slab injectivity `inj_B5`. -/
private structure WallTrappedMorseState
    {U : Set P} (r_sm : CappedCylinder U → ℝ) (slabCut δ_wall : ℕ → ℝ)
    (A_bot B_top : ℝ) (s : Bool)
    (critSet : Set (CappedInterior U)) (critIdx : CappedInterior U → Fin 6) where
  F : CappedCylinder U → ℝ
  X : SmoothVectorField 5 (CappedInterior U)
  F_cont : Continuous F
  F_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x)
  F_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u)
  F_int_bounds : ∀ w : CappedInterior U, A_bot < F w.1 ∧ F w.1 < B_top
  g_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ)
  g_morse : IsMorse 5 (F ∘ Subtype.val : CappedInterior U → ℝ)
  crit_eq : {w : CappedInterior U | IsCriticalPt 5 (F ∘ Subtype.val) w} = critSet
  chart_ex : ∀ p ∈ critSet, ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
    p ∈ φ.source ∧ φ p = 0 ∧
    ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
    ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
    ∀ y ∈ φ.target, F (φ.symm y).1 = F p.1 + morseQuad (critIdx p).1 5 y
  inj_B5 : ∀ m : ℕ, Set.InjOn (F ∘ Subtype.val) (critSet ∩ slabB5 r_sm slabCut m)
  X_nn : ∀ w, 0 ≤ X.lieDeriv (F ∘ Subtype.val) w
  X_pos : ∀ w, 0 < X.lieDeriv (F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (F ∘ Subtype.val) w
  X_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X

/-- Dualizing a `WallTrappedMorseState`: sends `(F, X, s, critIdx)` to `(-F, X.neg, !s, 5 - critIdx)`! -/
private def WallTrappedMorseState.neg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx) :
    WallTrappedMorseState r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩) := by
  have hneg_eq : (fun z : CappedCylinder U => -st.F z) ∘ Subtype.val =
      fun w : CappedInterior U => (-1 : ℝ) * (st.F ∘ Subtype.val) w + 0 := by
    funext w; simp
  have haff := isCriticalPt_and_isMorse_affine_5d st.g_sm (a := -1) (b := 0) (by norm_num)
  have hcrit_iff : ∀ w, IsCriticalPt 5 ((fun z => -st.F z) ∘ Subtype.val) w ↔
      IsCriticalPt 5 (st.F ∘ Subtype.val) w := fun w => by rw [hneg_eq]; exact haff.1 w
  refine {
    F := fun z => -st.F z
    X := st.X.neg
    F_cont := st.F_cont.neg
    F_bot := fun x => by rcases st.F_bot x with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    F_top := fun u => by rcases st.F_top u with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    F_int_bounds := fun w => ⟨by linarith [(st.F_int_bounds w).2], by linarith [(st.F_int_bounds w).1]⟩
    g_sm := st.g_sm.neg
    g_morse := by rw [hneg_eq]; exact haff.2 st.g_morse
    crit_eq := by ext w; simp only [Set.mem_ofPred_eq, hcrit_iff]; exact Set.ext_iff.mp st.crit_eq w
    chart_ex := fun p hp => by
      obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ := st.chart_ex p hp
      let φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ.transHomeomorph revEuc5.toHomeomorph
      refine ⟨φ', hp_src, by change revEuc5 (φ p) = 0; rw [hφp, map_zero],
        revEuc5.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hφ_sm,
        hφs_sm.comp (revEuc5.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn) (fun y hy => hy),
        fun y hy => ?_⟩
      change -st.F (φ.symm (revEuc5.symm y)).1 = -st.F p.1 + morseQuad (5 - (critIdx p).1) 5 y
      have hq := hquad (revEuc5.symm y) hy
      have hr := morseQuad_revEuc5 (Nat.le_of_lt_succ (critIdx p).2) (revEuc5.symm y)
      rw [revEuc5.apply_symm_apply y] at hr
      linarith
    inj_B5 := fun m p hp q hq hEq => st.inj_B5 m hp hq (by change st.F p.1 = st.F q.1; change -st.F p.1 = -st.F q.1 at hEq; linarith)
    X_nn := fun w => by
      have hlie := neg_vf_lieDeriv_neg_5d st.X st.g_sm w
      change 0 ≤ st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w
      rw [hlie]; exact st.X_nn w
    X_pos := fun w => by
      have hlie := neg_vf_lieDeriv_neg_5d st.X st.g_sm w
      rw [hcrit_iff w]
      change 0 < st.X.neg.lieDeriv (fun z => -(st.F ∘ Subtype.val) z) w ↔ _
      rw [hlie]; exact st.X_pos w
    X_walls := st.X_walls.neg }

/-- Reversing `WallTrappedMorseState.neg` back to the exact original parameters `(A_bot, B_top, s, critIdx)`
with ZERO dependent type casts! -/
private def WallTrappedMorseState.unneg
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseState r_sm slabCut δ_wall (-B_top) (-A_bot) (!s) critSet
      (fun w => ⟨5 - (critIdx w).1, by omega⟩)) :
    WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx := by
  let st2 := st.neg
  have hs : (!(!s)) = s := Bool.not_not s
  have hAb : -(-A_bot) = A_bot := neg_neg A_bot
  have hBt : -(-B_top) = B_top := neg_neg B_top
  refine {
    F := st2.F
    X := st2.X
    F_cont := st2.F_cont
    F_bot := fun x => by simpa [hAb, hBt] using st2.F_bot x
    F_top := fun u => by simpa [hAb, hBt] using st2.F_top u
    F_int_bounds := fun w => by simpa [hAb, hBt] using st2.F_int_bounds w
    g_sm := st2.g_sm
    g_morse := st2.g_morse
    crit_eq := st2.crit_eq
    chart_ex := fun p hp => by
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := st2.chart_ex p hp
      have hidx : 5 - (5 - (critIdx p).1) = (critIdx p).1 := by omega
      exact ⟨φ, h1, h2, h3, h4, fun y hy => by simpa [hidx] using h5 y hy⟩
    inj_B5 := st2.inj_B5
    X_nn := st2.X_nn
    X_pos := st2.X_pos
    X_walls := by simpa [hs] using st2.X_walls }

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Wall-Trapped Milnor Height-Shift Step**:
Updates `st : WallTrappedMorseState` along a compact trajectory tube `T_r ⊆ slabO5 m` and
`X_new`-invariant bump `ρ`, moving ONLY `p_i` to `c_new ∈ Ioo a₀ b₀` while preserving global
continuity on `CappedCylinder U`, `C^∞` Morse structure, exact critical set & charts, `inj_B5`,
AND global wall-trapped gradient `X_new`! -/
private lemma milnor_wall_trapped_shift_step
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    {m : ℕ} {p_i : CappedInterior U} (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {a₀ b₀ c_new : ℝ} (ha₀_bot : A_bot < a₀) (hb₀_top : b₀ < B_top)
    (hgp_Ioo : st.F p_i.1 ∈ Set.Ioo a₀ b₀) (hc_Ioo : c_new ∈ Set.Ioo a₀ b₀)
    (hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st.F q.1)
    {X_new : SmoothVectorField 5 (CappedInterior U)}
    (hXnew_nn : ∀ w, 0 ≤ X_new.lieDeriv (st.F ∘ Subtype.val) w)
    (hXnew_pos : ∀ w, 0 < X_new.lieDeriv (st.F ∘ Subtype.val) w ↔ ¬ IsCriticalPt 5 (st.F ∘ Subtype.val) w)
    (hXnew_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X_new)
    {T_r : Set (CappedInterior U)} {ρ : CappedInterior U → ℝ}
    (hTr_cpt : IsCompact T_r)
    (hpi_Tr : p_i ∈ T_r) (hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r)
    (hρ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρ_Icc : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1)
    (hρ_van : ∀ w ∉ T_r, ρ w = 0)
    (hρ_one : ρ =ᶠ[𝓝 p_i] fun _ => (1 : ℝ))
    (hρ_inv : ∀ w ∈ T_r, st.F w.1 ∈ Set.Ioo a₀ b₀ → X_new.lieDeriv ρ w = 0) :
    ∃ st' : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      st'.X = X_new ∧
      (∀ z : CappedCylinder U, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' T_r → st'.F z = st.F z) ∧
      st'.F p_i.1 = c_new ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  classical
  let g : CappedInterior U → ℝ := st.F ∘ Subtype.val
  obtain ⟨φ_1d, a', b', η_1d, ha'_gt, hb'_lt, hη_pos, hφ1d_sm, hφ1d_pos, hφ1d_le, hφ1d_ge, hφ1d_mid, _⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hgp_Ioo hc_Ioo
  have hφ1d_strict : StrictMono φ_1d := strictMono_of_deriv_pos hφ1d_pos
  let g' : CappedInterior U → ℝ := fun w => (1 - ρ w) * g w + ρ w * φ_1d (g w)
  let F' : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then g' ⟨z, hz⟩ else st.F z
  have hF'_int : ∀ w : CappedInterior U, F' w.1 = g' w := fun w => by dsimp only [F']; exact dite_eq_left w.2
  have hF'_comp : (F' ∘ Subtype.val : CappedInterior U → ℝ) = g' := funext hF'_int
  have hg'_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g' :=
    ((contMDiff_const.sub hρ_sm).mul st.g_sm).add (hρ_sm.mul (hφ1d_sm.contMDiff.comp st.g_sm))
  have hg'_out : ∀ w ∉ T_r, g' w = g w := fun w hw => by simp [g', hρ_van w hw]
  have hF'_out : ∀ z : CappedCylinder U, z ∉ Subtype.val '' T_r → F' z = st.F z := fun z hz => by
    by_cases hint : z ∈ CappedInterior U
    · dsimp only [F']; rw [dite_eq_left hint]
      exact hg'_out ⟨z, hint⟩ fun hw => hz ⟨⟨z, hint⟩, hw, rfl⟩
    · dsimp only [F']; exact dite_eq_right hint
  have hKcyl_cpt : IsCompact ((Subtype.val : CappedInterior U → CappedCylinder U) '' T_r) :=
    hTr_cpt.image continuous_subtype_val
  have hF'_cont : Continuous F' := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z ∈ CappedInterior U
    · have hcont_on : ContinuousOn F' (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (CappedInterior U).domRestrict F' = g' := funext hF'_int
        rw [hEq]; exact hg'_sm.continuous
      exact hcont_on.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
    · have hnotK : z ∉ Subtype.val '' T_r := by rintro ⟨w, _, rfl⟩; exact hint w.2
      exact st.F_cont.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(Subtype.val '' T_r)ᶜ, hKcyl_cpt.isClosed.isOpen_compl.mem_nhds hnotK, fun y hy => (hF'_out y hy).symm⟩)
  have hF'_bot : ∀ x : P, F' (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F' (cappedBottom U x) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
      have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1
      change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
    rw [show F' (cappedBottom U x) = st.F (cappedBottom U x) by dsimp only [F']; exact dite_eq_right hnot]
    exact st.F_bot x
  have hF'_top : ∀ u : U, F' (cappedTop U u) ≤ A_bot ∨ B_top ≤ F' (cappedTop U u) := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
      have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2
      change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
    rw [show F' (cappedTop U u) = st.F (cappedTop U u) by dsimp only [F']; exact dite_eq_right hnot]
    exact st.F_top u
  have hg'_le : ∀ w, g w ≤ a' → g' w = g w := fun w hw => by dsimp only [g']; rw [hφ1d_le (g w) hw]; ring
  have hg'_ge : ∀ w, b' ≤ g w → g' w = g w := fun w hw => by dsimp only [g']; rw [hφ1d_ge (g w) hw]; ring
  have hF'_int_bounds : ∀ w : CappedInterior U, A_bot < F' w.1 ∧ F' w.1 < B_top := fun w => by
    rw [hF'_int w]
    by_cases h1 : g w ≤ a'
    · rw [hg'_le w h1]; exact st.F_int_bounds w
    · by_cases h2 : b' ≤ g w
      · rw [hg'_ge w h2]; exact st.F_int_bounds w
      · push Not at h1 h2
        have hφ_lo : a' < φ_1d (g w) := by rw [← hφ1d_le a' le_rfl]; exact hφ1d_strict h1
        have hφ_hi : φ_1d (g w) < b' := by rw [← hφ1d_ge b' le_rfl]; exact hφ1d_strict h2
        have hρ := hρ_Icc w
        dsimp only [g']
        rcases eq_or_lt_of_le hρ.1 with h0 | hpos
        · rw [← h0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact st.F_int_bounds w
        · have h1m : 0 ≤ 1 - ρ w := sub_nonneg.mpr hρ.2
          have hlo1 : 0 ≤ (1 - ρ w) * (g w - a') := mul_nonneg h1m (sub_pos.mpr h1).le
          have hlo2 : 0 < ρ w * (φ_1d (g w) - a') := mul_pos hpos (sub_pos.mpr hφ_lo)
          have hhi1 : 0 ≤ (1 - ρ w) * (b' - g w) := mul_nonneg h1m (sub_pos.mpr h2).le
          have hhi2 : 0 < ρ w * (b' - φ_1d (g w)) := mul_pos hpos (sub_pos.mpr hφ_hi)
          exact ⟨by linarith, by linarith⟩
  have hg'_ev_out : ∀ w ∉ T_r, g' =ᶠ[𝓝 w] g := fun w hw => by
    filter_upwards [hTr_cpt.isClosed.isOpen_compl.mem_nhds hw] with z hz; exact hg'_out z hz
  have hg'_ev_pi : g' =ᶠ[𝓝 p_i] fun w => g w + (c_new - g p_i) := by
    have hg_nhds : ∀ᶠ w in 𝓝 p_i, g w ∈ Set.Ioo (g p_i - η_1d) (g p_i + η_1d) :=
      st.g_sm.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρ_one, hg_nhds] with w hρw hgw
    simp only [g', hρw, sub_self, zero_mul, zero_add, one_mul]
    exact hφ1d_mid (g w) ⟨hgw.1.le, hgw.2.le⟩
  have hg'_pi : g' p_i = c_new := by have h1 := hg'_ev_pi.eq_of_nhds; linarith
  have hF'_pi : F' p_i.1 = c_new := by rw [hF'_int, hg'_pi]
  have hF'_other : ∀ q ∈ critSet, q ≠ p_i → F' q.1 = st.F q.1 := fun q hq hne => by
    rw [hF'_int, hg'_out q (hother_Tr q hq hne)]; rfl
  -- Exact Lie derivative of `g'` along `X_new` EVERYWHERE!
  have hXnew_lie_g' : ∀ w : CappedInterior U,
      ∃ c > 0, X_new.lieDeriv g' w = c * X_new.lieDeriv g w := fun w => by
    by_cases hwT : w ∈ T_r
    · by_cases hgw : g w ∈ Set.Ioo a₀ b₀
      · refine ⟨(1 - ρ w) + ρ w * deriv φ_1d (g w), ?_, ?_⟩
        · have hρm := hρ_Icc w; have hp := hφ1d_pos (g w)
          rcases eq_or_lt_of_le hρm.1 with h0 | hpos
          · rw [← h0]; norm_num
          · linarith [sub_nonneg.mpr hρm.2, mul_pos hpos hp]
        · change mfderivReal 5 g' w (X_new.toFun w) = _
          rw [mfderivReal_milnor_mod st.g_sm hρ_sm hφ1d_sm w (X_new.toFun w),
            show mfderivReal 5 ρ w (X_new.toFun w) = 0 from hρ_inv w hwT hgw, mul_zero, zero_add]
          rfl
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hgw
        have hev : g' =ᶠ[𝓝 w] g := by
          rcases hgw with hle | hge
          · filter_upwards [(isOpen_lt st.g_sm.continuous continuous_const).mem_nhds (show g w < a' by linarith)]
              with z hz; exact hg'_le z hz.le
          · filter_upwards [(isOpen_lt continuous_const st.g_sm.continuous).mem_nhds (show b' < g w by linarith)]
              with z hz; exact hg'_ge z hz.le
        refine ⟨1, zero_lt_one, ?_⟩
        change mfderivReal 5 g' w (X_new.toFun w) = 1 * mfderivReal 5 g w (X_new.toFun w)
        rw [mfderivReal_congr_of_eventuallyEq hev, one_mul]
    · refine ⟨1, zero_lt_one, ?_⟩
      change mfderivReal 5 g' w (X_new.toFun w) = 1 * mfderivReal 5 g w (X_new.toFun w)
      rw [mfderivReal_congr_of_eventuallyEq (hg'_ev_out w hwT), one_mul]
  have hcrit_eq : {w : CappedInterior U | IsCriticalPt 5 g' w} = critSet := by
    rw [← st.crit_eq]; ext w; simp only [Set.mem_ofPred_eq]
    by_cases hwT : w ∈ T_r
    · by_cases hwp : w = p_i
      · rcases hwp.symm with rfl
        have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g p_i := (st.g_sm p_i).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g z + (c_new - g p_i)) p_i :=
          h1.add (mdifferentiableAt_const (c := c_new - g p_i))
        rw [isCriticalPt_congr_of_eventuallyEq hg'_ev_pi, isCriticalPt_iff_localRep h2, isCriticalPt_iff_localRep h1]
        have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun y => localRep 5 g p_i y + (c_new - g p_i) := rfl
        rw [hloc, fderiv_add_const]
      · have hnot_g : ¬ IsCriticalPt 5 g w := fun hc =>
          hother_Tr w (by rw [← st.crit_eq]; exact hc) hwp hwT
        obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
        have hpos_g' : 0 < X_new.lieDeriv g' w := by rw [hlie]; exact mul_pos hc_pos ((hXnew_pos w).mpr hnot_g)
        have hnot_g' : ¬ IsCriticalPt 5 g' w := fun hc' => by
          rw [← mfderivReal_eq_zero_iff 5] at hc'
          have h0 : X_new.lieDeriv g' w = 0 := by change mfderivReal 5 g' w (X_new.toFun w) = 0; rw [hc']; rfl
          linarith
        exact iff_of_false hnot_g' hnot_g
    · exact isCriticalPt_congr_of_eventuallyEq (hg'_ev_out w hwT)
  have hg'_morse : IsMorse 5 g' := by
    intro w _ hcw
    have hcw_g : IsCriticalPt 5 g w := by
      have hm : w ∈ {z | IsCriticalPt 5 g' z} := hcw; rw [hcrit_eq, ← st.crit_eq] at hm; exact hm
    by_cases hwT : w ∈ T_r
    · have hwp : w = p_i := by
        by_contra hne; exact hother_Tr w (by rw [← st.crit_eq]; exact hcw_g) hne hwT
      rcases hwp.symm with rfl
      rw [isNondegenerateCrit_congr_of_eventuallyEq hg'_ev_pi]
      have hnd := st.g_morse p_i (Set.mem_univ _) hcw_g
      refine ⟨?_, ?_⟩
      · have h1 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g p_i := (st.g_sm p_i).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun z => g z + (c_new - g p_i)) p_i :=
          h1.add (mdifferentiableAt_const (c := c_new - g p_i))
        rw [isCriticalPt_iff_localRep h2]
        have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun y => localRep 5 g p_i y + (c_new - g p_i) := rfl
        rw [hloc, fderiv_add_const, ← isCriticalPt_iff_localRep h1]; exact hcw_g
      · have hfd : fderiv ℝ (localRep 5 (fun z => g z + (c_new - g p_i)) p_i) = fderiv ℝ (localRep 5 g p_i) := by
          ext y v
          have hloc : localRep 5 (fun z => g z + (c_new - g p_i)) p_i = fun z => localRep 5 g p_i z + (c_new - g p_i) := rfl
          rw [hloc, fderiv_add_const]
        rw [hfd]; exact hnd.2
    · rw [isNondegenerateCrit_congr_of_eventuallyEq (hg'_ev_out w hwT)]
      exact st.g_morse w (Set.mem_univ _) hcw_g
  have hchart_ex' : ∀ p ∈ critSet, ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, F' (φ.symm y).1 = F' p.1 + morseQuad (critIdx p).1 5 y := by
    intro p hp
    obtain ⟨φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ := st.chart_ex p hp
    by_cases hpi : p = p_i
    · rcases hpi with rfl
      obtain ⟨φ', h1, h2, h3, h4, h5⟩ :=
        restrict_morse_chart_of_eventuallyEq_add_wt (g := g) (g' := g') hp_src hφp hφ_sm hφs_sm hquad hg'_ev_pi
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
    · obtain ⟨φ', h1, h2, h3, h4, h5⟩ :=
        restrict_morse_chart_of_eventuallyEq_add_wt (g := g) (g' := g') (c := 0) hp_src hφp hφ_sm hφs_sm hquad
          (by filter_upwards [hg'_ev_out p (hother_Tr p hp hpi)] with z hz; linarith)
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hF'_int] using h5 y hy⟩
  have hinj_B5' : ∀ k : ℕ, Set.InjOn (F' ∘ Subtype.val) (critSet ∩ slabB5 r_sm slabCut k) := by
    intro k p hp q hq hEq
    change F' p.1 = F' q.1 at hEq
    by_cases h1 : p = p_i
    · by_cases h2 : q = p_i
      · rw [h1, h2]
      · exfalso; subst h1
        rw [hF'_pi, hF'_other q hq.1 h2] at hEq
        exact hc_avoid q hq.1 h2 (slabO1_share_slabB5_le hslab_mono hpi_O1 hp.2 hq.2) hEq
    · by_cases h2 : q = p_i
      · exfalso; subst h2
        rw [hF'_pi, hF'_other p hp.1 h1] at hEq
        exact hc_avoid p hp.1 h1 (slabO1_share_slabB5_le hslab_mono hpi_O1 hq.2 hp.2) hEq.symm
      · rw [hF'_other p hp.1 h1, hF'_other q hq.1 h2] at hEq
        exact st.inj_B5 k hp hq hEq
  refine ⟨{
    F := F'
    X := X_new
    F_cont := hF'_cont
    F_bot := hF'_bot
    F_top := hF'_top
    F_int_bounds := hF'_int_bounds
    g_sm := by rw [hF'_comp]; exact hg'_sm
    g_morse := by rw [hF'_comp]; exact hg'_morse
    crit_eq := by rw [hF'_comp]; exact hcrit_eq
    chart_ex := hchart_ex'
    inj_B5 := hinj_B5'
    X_nn := fun w => by
      rw [hF'_comp]; obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
      rw [hlie]; exact mul_nonneg hc_pos.le (hXnew_nn w)
    X_pos := fun w => by
      rw [hF'_comp]; obtain ⟨c, hc_pos, hlie⟩ := hXnew_lie_g' w
      rw [hlie, mul_pos_iff_of_pos_left hc_pos, hXnew_pos w]
      have hiff : IsCriticalPt 5 g' w ↔ IsCriticalPt 5 g w := by
        have h1 := Set.ext_iff.mp hcrit_eq w; have h2 := Set.ext_iff.mp st.crit_eq w
        simp only [Set.mem_ofPred_eq] at h1 h2; exact h1.trans h2.symm
      exact not_congr hiff.symm
    X_walls := hXnew_walls }, rfl, hF'_out, hF'_pi, hF'_other⟩

/-- Helper: given a finite set of real values disjoint from `[u, v] ⊆ (A_bot, B_top)`, find a thin
buffer `η > 0` keeping `[u - η, v + η] ⊆ (A_bot, B_top)` disjoint from the finite set! -/
private lemma exists_gap_around_Icc_wt {A_bot B_top u v : ℝ}
    (huA : A_bot < u) (huv : u ≤ v) (hvB : v < B_top)
    (S : Finset ℝ) (hdisj : ∀ x ∈ S, x ∉ Set.Icc u v) :
    ∃ η > 0, A_bot < u - η ∧ v + η < B_top ∧ ∀ x ∈ S, x < u - η ∨ v + η < x := by
  let d₀ : ℝ := min ((u - A_bot) / 2) ((B_top - v) / 2)
  have hd₀_pos : 0 < d₀ := lt_min (by linarith) (by linarith)
  by_cases hne : S.Nonempty
  · let distIcc : ℝ → ℝ := fun x => max (u - x) (x - v)
    obtain ⟨x₀, hx₀, hmin⟩ := S.exists_min_image distIcc hne
    have hx₀_pos : 0 < distIcc x₀ := by
      have hnot := hdisj x₀ hx₀
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
      · exact lt_of_lt_of_le (sub_pos.mpr hgt) (le_max_right _ _)
    refine ⟨min d₀ (distIcc x₀ / 2), lt_min hd₀_pos (half_pos hx₀_pos), ?_, ?_, fun x hx => ?_⟩
    · have : min d₀ (distIcc x₀ / 2) ≤ (u - A_bot) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    · have : min d₀ (distIcc x₀ / 2) ≤ (B_top - v) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    · have hle : distIcc x₀ ≤ distIcc x := hmin x hx
      have hηd : min d₀ (distIcc x₀ / 2) ≤ distIcc x₀ / 2 := min_le_right _ _
      have hnot := hdisj x hx
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · left; have hdx : distIcc x = u - x := max_eq_left (by linarith)
        rw [hdx] at hle; linarith
      · right; have hdx : distIcc x = x - v := max_eq_right (by linarith)
        rw [hdx] at hle; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨d₀, hd₀_pos, ?_, ?_, fun x hx => by rw [hne] at hx; exact (Finset.notMem_empty x hx).elim⟩
    · have : d₀ ≤ (u - A_bot) / 2 := min_le_left _ _; linarith
    · have : d₀ ≤ (B_top - v) / 2 := min_le_right _ _; linarith

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Single-Critical-Point Wall-Trapped Downward Move (`move_single_crit_down_wallTrapped`)**:
Moves ONE critical point `p_i ∈ slabO1 m` DOWN into `(lo, hi)` (assuming every critical point `q`
in `slabB5 m` strictly between `lo` and `st.F p_i.1` has `critIdx p_i ≤ critIdx q`), modifying `F`
and `X` ONLY inside compact subsets `K_f, K_x ⊆ slabO5 m`, leaving ALL other critical values fixed,
and preserving `WallTrappedMorseState`! -/
private theorem move_single_crit_down_wallTrapped
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {lo hi : ℝ} (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (_hhi_top : hi < B_top)
    (hpi_gt_lo : lo < st.F p_i.1)
    (hidx_le : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      lo < st.F q.1 → st.F q.1 < st.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) :
    ∃ (st' : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 ∈ Set.Ioo lo hi ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hpi_B5 : p_i ∈ slabB5 r_sm slabCut m := slabO1_subset_slabB5 hslab_mono m hpi_O1
  have hSB5_fin : (critSet ∩ slabB5 r_sm slabCut m).Finite :=
    (hcrit_fin (m + 2)).subset fun w hw => ⟨hw.1, slabB5_r_le m hw.2⟩
  let S_B5 : Finset (CappedInterior U) := hSB5_fin.toFinset
  have hmem_SB5 : ∀ q, q ∈ S_B5 ↔ q ∈ critSet ∧ q ∈ slabB5 r_sm slabCut m := fun q => hSB5_fin.mem_toFinset
  let S_avoid : Finset (CappedInterior U) := (hcrit_fin (m + 4)).toFinset
  let S_between : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx →
      Finset (CappedInterior U) := fun st0 =>
    S_B5.filter (fun q => lo < st0.F q.1 ∧ st0.F q.1 < st0.F p_i.1)
  have hind : ∀ n : ℕ, ∀ st0 : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      lo < st0.F p_i.1 →
      (∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        lo < st0.F q.1 → st0.F q.1 < st0.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1) →
      (S_between st0).card = n →
      ∃ (st' : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
        (K_f K_x : Set (CappedInterior U)),
        IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
        IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st0.F z) ∧
        (∀ w ∉ K_x, st'.X.toFun w = st0.X.toFun w) ∧
        st'.F p_i.1 ∈ Set.Ioo lo hi ∧
        (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st0.F q.1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st0 hpi_lo0 hidx0 hcard
      by_cases hlt_hi : st0.F p_i.1 < hi
      · exact ⟨st0, ∅, ∅, isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
          fun _ _ => rfl, fun _ _ => rfl, ⟨hpi_lo0, hlt_hi⟩, fun _ _ _ => rfl⟩
      · push Not at hlt_hi
        have hpi_Btop : st0.F p_i.1 < B_top := (st0.F_int_bounds p_i).2
        let badVals : Finset ℝ := S_avoid.image (fun q => st0.F q.1)
        -- Find `b₀ ∈ (st0.F p_i, B_top)` strictly below every `q ∈ S_B5` with `st0.F p_i < st0.F q`!
        let S_above : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F p_i.1 < st0.F q.1)
        have hb₀_ex : ∃ b₀ : ℝ, st0.F p_i.1 < b₀ ∧ b₀ < B_top ∧ ∀ q ∈ S_above, b₀ < st0.F q.1 := by
          by_cases hne : S_above.Nonempty
          · obtain ⟨q₀, hq₀, hmin⟩ := S_above.exists_min_image (fun q => st0.F q.1) hne
            have hgt : st0.F p_i.1 < st0.F q₀.1 := (Finset.mem_filter.mp hq₀).2
            refine ⟨(st0.F p_i.1 + st0.F q₀.1) / 2, by linarith, by linarith [(st0.F_int_bounds q₀).2], fun q hq => ?_⟩
            linarith [hmin q hq]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨(st0.F p_i.1 + B_top) / 2, by linarith, by linarith,
              fun q hq => by rw [hne] at hq; exact (Finset.notMem_empty q hq).elim⟩
        obtain ⟨b₀, hb₀_gt, hb₀_top, hb₀_above⟩ := hb₀_ex
        obtain ⟨φ_i, hpi_src, hφip, hφi_sm, hφis_sm, hquad_i⟩ := st0.chart_ex p_i hpi_crit
        by_cases hne_bet : (S_between st0).Nonempty
        · -- Swap `p_i` past the highest intervening critical point `p_j ∈ S_between st0`!
          obtain ⟨p_j, hpj_mem, hpj_max⟩ := (S_between st0).exists_max_image (fun q => st0.F q.1) hne_bet
          have hpj_SB5 : p_j ∈ S_B5 := (Finset.mem_filter.mp hpj_mem).1
          have hpj_crit : p_j ∈ critSet := ((hmem_SB5 p_j).mp hpj_SB5).1
          have hpj_B5 : p_j ∈ slabB5 r_sm slabCut m := ((hmem_SB5 p_j).mp hpj_SB5).2
          have hpj_lo : lo < st0.F p_j.1 := (Finset.mem_filter.mp hpj_mem).2.1
          have hgp_lt : st0.F p_j.1 < st0.F p_i.1 := (Finset.mem_filter.mp hpj_mem).2.2
          have hk_le : (critIdx p_i).1 ≤ (critIdx p_j).1 := hidx0 p_j ⟨hpj_crit, hpj_B5⟩ hpj_lo hgp_lt
          let S_below : Finset (CappedInterior U) := S_B5.filter (fun q => st0.F q.1 < st0.F p_j.1)
          have ha₀_ex : ∃ a₀ : ℝ, lo < a₀ ∧ a₀ < st0.F p_j.1 ∧ ∀ q ∈ S_below, st0.F q.1 < a₀ := by
            by_cases hne_b : S_below.Nonempty
            · obtain ⟨q₀, hq₀, hmax⟩ := S_below.exists_max_image (fun q => st0.F q.1) hne_b
              have hlt : st0.F q₀.1 < st0.F p_j.1 := (Finset.mem_filter.mp hq₀).2
              let lb : ℝ := max lo (st0.F q₀.1)
              have hlb_lt : lb < st0.F p_j.1 := max_lt hpj_lo hlt
              refine ⟨(lb + st0.F p_j.1) / 2, by linarith [le_max_left lo (st0.F q₀.1)], by linarith, fun q hq => ?_⟩
              linarith [hmax q hq, le_max_right lo (st0.F q₀.1)]
            · rw [Finset.not_nonempty_iff_eq_empty] at hne_b
              exact ⟨(lo + st0.F p_j.1) / 2, by linarith, by linarith,
                fun q hq => by rw [hne_b] at hq; exact (Finset.notMem_empty q hq).elim⟩
          obtain ⟨a₀, ha₀_lo, ha₀_lt, ha₀_below⟩ := ha₀_ex
          let others_vals : Finset ℝ := ((S_B5.erase p_i).erase p_j).image (fun q => st0.F q.1)
          have hdisj_other : ∀ x ∈ others_vals, x ∉ Set.Icc a₀ b₀ := by
            intro x hx hIcc
            rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
            have hq_nej : q ≠ p_j := (Finset.mem_erase.mp hq).1
            have hq_nei : q ≠ p_i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
            have hq_mem := (hmem_SB5 q).mp hq_SB5
            have hne_i : st0.F q.1 ≠ st0.F p_i.1 := fun h => hq_nei (st0.inj_B5 m hq_mem ⟨hpi_crit, hpi_B5⟩ h)
            have hne_j : st0.F q.1 ≠ st0.F p_j.1 := fun h => hq_nej (st0.inj_B5 m hq_mem ⟨hpj_crit, hpj_B5⟩ h)
            rcases lt_or_gt_of_ne hne_j with hltj | hgtj
            · linarith [ha₀_below q (Finset.mem_filter.mpr ⟨hq_SB5, hltj⟩), hIcc.1]
            · rcases lt_or_gt_of_ne hne_i with hlti | hgti
              · have hmem_bet : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨hq_SB5, ⟨lt_trans hpj_lo hgtj, hlti⟩⟩
                linarith [hpj_max q hmem_bet]
              · linarith [hb₀_above q (Finset.mem_filter.mpr ⟨hq_SB5, hgti⟩), hIcc.2]
          obtain ⟨η, hη_pos, hη_Abot, hη_Btop, hη_gap⟩ :=
            exists_gap_around_Icc_wt (lt_trans hlo_bot ha₀_lo) (by linarith) hb₀_top others_vals hdisj_other
          have honly_two : ∀ w ∈ slabB5 r_sm slabCut m,
              a₀ - η ≤ st0.F w.1 → st0.F w.1 ≤ b₀ + η → IsCriticalPt 5 (st0.F ∘ Subtype.val) w →
              w = p_i ∨ w = p_j := by
            intro w hwB hlo_w hhi_w hcw
            by_contra hnot; push Not at hnot
            have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
            have hw_val : st0.F w.1 ∈ others_vals := Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, (hmem_SB5 w).mpr ⟨hw_crit, hwB⟩⟩⟩, rfl⟩
            rcases hη_gap _ hw_val with hlt | hgt <;> linarith
          obtain ⟨φ_j, hpj_src, hφjp, hφj_sm, hφjs_sm, hquad_j⟩ := st0.chart_ex p_j hpj_crit
          obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O5, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
              hTr_cpt, hTr_O5, hTr_band, hpi_Tr, hpj_not_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
            exists_wall_trapped_downward_swap_tube_5d hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
              st0.F_cont st0.F_bot st0.F_top (fun _ => rfl) st0.g_sm st0.X_nn st0.X_pos st0.X_walls
              hk_le (Nat.le_of_lt_succ (critIdx p_j).2) hpi_O1 (hcrit_no_wall p_i hpi_crit)
              (hcrit_no_wall p_j hpj_crit) hgp_lt hpi_src hφip hφi_sm hφis_sm hquad_i
              hpj_src hφjp hφj_sm hφjs_sm hquad_j hη_pos ha₀_lt hb₀_gt hη_Abot hη_Btop honly_two
          have hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r := fun q hq hne hqT => by
            have hqB5 : q ∈ slabB5 r_sm slabCut m := openWallWindow_subset_closed _ _ _ _ (hTr_O5 hqT)
            have hqb := hTr_band hqT
            have hcq : IsCriticalPt 5 (st0.F ∘ Subtype.val) q := by rwa [← st0.crit_eq] at hq
            rcases honly_two q hqB5 hqb.1 hqb.2 hcq with rfl | rfl
            · exact hne rfl
            · exact hpj_not_Tr hqT
          obtain ⟨c_new, hc_Ioo, hc_not_bad⟩ := (Set.Ioo_infinite ha₀_lt).exists_notMem_finset badVals
          have hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st0.F q.1 := by
            intro q hq _ hrle hEq; apply hc_not_bad
            exact Finset.mem_image.mpr ⟨q, (hcrit_fin (m + 4)).mem_toFinset.mpr ⟨hq, hrle⟩, hEq.symm⟩
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
            milnor_wall_trapped_shift_step hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
              ⟨lt_trans ha₀_lt hgp_lt, hb₀_gt⟩ ⟨hc_Ioo.1, lt_trans (lt_trans hc_Ioo.2 hgp_lt) hb₀_gt⟩
              hc_avoid hXnew_nn hXnew_pos hXnew_walls hTr_cpt hpi_Tr hother_Tr
              hρ_sm hρ_Icc hρ_van hρ_one hρ_inv
          have hsub_bet : S_between st₁ ⊆ (S_between st0).erase p_j := by
            intro q hq
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_filter.mp hq).1
            have hq_lo : lo < st₁.F q.1 := (Finset.mem_filter.mp hq).2.1
            have hq_lt : st₁.F q.1 < st₁.F p_i.1 := (Finset.mem_filter.mp hq).2.2
            have hq_nei : q ≠ p_i := fun h => by rw [h] at hq_lt; exact lt_irrefl _ hq_lt
            have hq_eq : st₁.F q.1 = st0.F q.1 := hst₁_other q ((hmem_SB5 q).mp hq_SB5).1 hq_nei
            rw [hq_eq] at hq_lo hq_lt
            rw [hst₁_pi] at hq_lt
            have hq_nej : q ≠ p_j := fun h => by rw [h] at hq_lt; linarith [hc_Ioo.2]
            exact Finset.mem_erase.mpr ⟨hq_nej, Finset.mem_filter.mpr ⟨hq_SB5, hq_lo, lt_trans (lt_trans hq_lt hc_Ioo.2) hgp_lt⟩⟩
          have hcard_lt : (S_between st₁).card < n := by
            have h1 := Finset.card_le_card hsub_bet
            have h2 := Finset.card_erase_lt_of_mem hpj_mem
            omega
          have hidx₁ : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
              lo < st₁.F q.1 → st₁.F q.1 < st₁.F p_i.1 → (critIdx p_i).1 ≤ (critIdx q).1 := by
            intro q hq hqlo hqlt
            have hq_bet : q ∈ S_between st₁ := Finset.mem_filter.mpr ⟨(hmem_SB5 q).mpr hq, hqlo, hqlt⟩
            have hq_bet0 : q ∈ S_between st0 := (Finset.mem_erase.mp (hsub_bet hq_bet)).2
            exact hidx0 q hq (Finset.mem_filter.mp hq_bet0).2.1 (Finset.mem_filter.mp hq_bet0).2.2
          obtain ⟨st₂, K_f₂, K_x₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_pi, hst₂_other⟩ :=
            ih (S_between st₁).card hcard_lt st₁ (by rw [hst₁_pi]; exact lt_trans ha₀_lo hc_Ioo.1) hidx₁ rfl
          refine ⟨st₂, T_r ∪ K_f₂, K_x ∪ K_x₂, hTr_cpt.union hKf₂_cpt, Set.union_subset hTr_O5 hKf₂_O5,
            hKx_cpt.union hKx₂_cpt, Set.union_subset hKx_O5 hKx₂_O5, ?_, ?_, hst₂_pi, ?_⟩
          · intro z hz
            rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
              hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
          · intro w hw
            rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_X, hXnew_out w (fun h => hw (Or.inl h))]
          · intro q hq hne; rw [hst₂_other q hq hne, hst₁_other q hq hne]
        · -- No intervening critical points in `(lo, st0.F p_i)`! Single-crit tube shift via Part 1!
          rw [Finset.not_nonempty_iff_eq_empty] at hne_bet
          obtain ⟨c_new, hc_Ioo, hc_not_bad⟩ :=
            (Set.Ioo_infinite (show (lo + hi) / 2 < hi by linarith)).exists_notMem_finset badVals
          let a₀ : ℝ := (lo + c_new) / 2
          have ha₀_lo : lo < a₀ := by dsimp [a₀]; linarith [hc_Ioo.1]
          have ha₀_c : a₀ < c_new := by dsimp [a₀]; linarith [hc_Ioo.1]
          let others_vals : Finset ℝ := (S_B5.erase p_i).image (fun q => st0.F q.1)
          have hdisj_other : ∀ x ∈ others_vals, x ∉ Set.Icc a₀ b₀ := by
            intro x hx hIcc
            rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
            have hq_nei : q ≠ p_i := (Finset.mem_erase.mp hq).1
            have hq_SB5 : q ∈ S_B5 := (Finset.mem_erase.mp hq).2
            have hne_i : st0.F q.1 ≠ st0.F p_i.1 := fun h => hq_nei (st0.inj_B5 m ((hmem_SB5 q).mp hq_SB5) ⟨hpi_crit, hpi_B5⟩ h)
            rcases lt_or_gt_of_ne hne_i with hlti | hgti
            · by_cases hlo_q : lo < st0.F q.1
              · have hmem : q ∈ S_between st0 := Finset.mem_filter.mpr ⟨hq_SB5, hlo_q, hlti⟩
                rw [hne_bet] at hmem; exact Finset.notMem_empty q hmem
              · linarith [hIcc.1]
            · linarith [hb₀_above q (Finset.mem_filter.mpr ⟨hq_SB5, hgti⟩), hIcc.2]
          obtain ⟨η, hη_pos, hη_Abot, hη_Btop, hη_gap⟩ :=
            exists_gap_around_Icc_wt (lt_trans hlo_bot ha₀_lo) (by linarith [hc_Ioo.2]) hb₀_top others_vals hdisj_other
          have hB3_B5 : closedWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1) ⊆ slabB5 r_sm slabCut m := fun w hw => by
            rcases m with _ | _ | _ | k
            · exact le_trans hw (hslab_mono (by omega)).le
            · exact le_trans hw (hslab_mono (by omega)).le
            · exact le_trans hw.2 (hslab_mono (by omega)).le
            · exact ⟨le_trans (hslab_mono (by omega)).le hw.1, le_trans hw.2 (hslab_mono (by omega)).le⟩
          have honly_one : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1),
              a₀ - η ≤ st0.F w.1 → st0.F w.1 ≤ b₀ + η → IsCriticalPt 5 (st0.F ∘ Subtype.val) w → w = p_i := by
            intro w hw3 hlo_w hhi_w hcw
            by_contra hne
            have hw_crit : w ∈ critSet := by rw [← st0.crit_eq]; exact hcw
            have hw_val : st0.F w.1 ∈ others_vals := Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hne, (hmem_SB5 w).mpr ⟨hw_crit, hB3_B5 hw3⟩⟩, rfl⟩
            rcases hη_gap _ hw_val with hlt | hgt <;> linarith
          have hO1_O5 : slabO1 r_sm slabCut m ⊆ slabO5 r_sm slabCut m :=
            (openWallWindow_subset_expand r_sm hslab_mono _ _).trans (openWallWindow_subset_expand r_sm hslab_mono _ _)
          have hO3_O5 : openWallWindow r_sm slabCut (expandLo (slabLo1 m)) (m + 1) ⊆ slabO5 r_sm slabCut m :=
            openWallWindow_subset_expand r_sm hslab_mono _ _
          obtain ⟨X_new, K_x, T_r, ρ, hKx_cpt, hKx_O1, hXnew_out, hXnew_nn, hXnew_pos, hXnew_walls,
              hTr_cpt, hTr_O3, hTr_band, hpi_Tr, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
            exists_wall_trapped_normalized_tube_in_3slab_block hr_cont hr_int hr_prop hslab_step hδ_pos hδ_le
              st0.F_cont st0.F_bot st0.F_top st0.g_sm (fun _ => rfl) st0.X_nn st0.X_pos st0.X_walls
              hpi_O1 (hcrit_no_wall p_i hpi_crit) hpi_src hφip hφi_sm hφis_sm hquad_i
              (a₀ := a₀) (b₀ := b₀) hη_pos hη_Abot (show a₀ < st0.F p_i.1 by linarith [hc_Ioo.2]) hb₀_gt hη_Btop honly_one
          have hother_Tr : ∀ q ∈ critSet, q ≠ p_i → q ∉ T_r := fun q hq hne hqT =>
            hne (honly_one q (openWallWindow_subset_closed _ _ _ _ (hTr_O3 hqT))
              (hTr_band hqT).1 (hTr_band hqT).2 (by rwa [← st0.crit_eq] at hq))
          have hc_avoid : ∀ q ∈ critSet, q ≠ p_i → r_sm q.1 ≤ slabCut (m + 4) → c_new ≠ st0.F q.1 := by
            intro q hq _ hrle hEq; apply hc_not_bad
            exact Finset.mem_image.mpr ⟨q, (hcrit_fin (m + 4)).mem_toFinset.mpr ⟨hq, hrle⟩, hEq.symm⟩
          obtain ⟨st₁, hst₁_X, hst₁_out, hst₁_pi, hst₁_other⟩ :=
            milnor_wall_trapped_shift_step hslab_mono st0 hpi_crit hpi_O1 (lt_trans hlo_bot ha₀_lo) hb₀_top
              ⟨by linarith [hc_Ioo.2], hb₀_gt⟩ ⟨ha₀_c, by linarith [hc_Ioo.2]⟩
              hc_avoid hXnew_nn hXnew_pos hXnew_walls hTr_cpt hpi_Tr hother_Tr
              hρ_sm hρ_Icc hρ_van hρ_one (fun w _ hgw => hρ_inv w hgw)
          exact ⟨st₁, T_r, K_x, hTr_cpt, hTr_O3.trans hO3_O5, hKx_cpt, hKx_O1.trans hO1_O5,
            hst₁_out, fun w hw => by rw [hst₁_X, hXnew_out w hw],
            by rw [hst₁_pi]; exact ⟨by linarith [hc_Ioo.1], hc_Ioo.2⟩, hst₁_other⟩
  exact hind (S_between st).card st hpi_gt_lo hidx_le rfl

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Single-Critical-Point Wall-Trapped Upward Move (`move_single_crit_up_wallTrapped`)**:
Exact dual of `move_single_crit_down_wallTrapped` via `WallTrappedMorseState.neg` / `.unneg`!
Moves ONE critical point `p_i ∈ slabO1 m` UP into `(lo, hi)` (assuming every critical point `q`
in `slabB5 m` strictly between `st.F p_i.1` and `hi` has `critIdx q ≤ critIdx p_i`). -/
private theorem move_single_crit_up_wallTrapped
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (m : ℕ) (p_i : CappedInterior U) (hpi_crit : p_i ∈ critSet)
    (hpi_O1 : p_i ∈ slabO1 r_sm slabCut m)
    {lo hi : ℝ} (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hpi_lt_hi : st.F p_i.1 < hi)
    (hidx_ge : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
      st.F p_i.1 < st.F q.1 → st.F q.1 < hi → (critIdx q).1 ≤ (critIdx p_i).1) :
    ∃ (st' : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      st'.F p_i.1 ∈ Set.Ioo lo hi ∧
      (∀ q ∈ critSet, q ≠ p_i → st'.F q.1 = st.F q.1) := by
  obtain ⟨st_neg', K_f, K_x, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout, hpi_in, hother⟩ :=
    move_single_crit_down_wallTrapped hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
      hcrit_no_wall st.neg m p_i hpi_crit hpi_O1 (lo := -hi) (hi := -lo)
      (by linarith) (by linarith) (by linarith)
      (show -hi < -st.F p_i.1 by linarith)
      (fun q hq h1 h2 => by
        change 5 - (critIdx p_i).1 ≤ 5 - (critIdx q).1
        have hle := hidx_ge q hq (by change -st.F q.1 < -st.F p_i.1 at h2; linarith)
          (by change -hi < -st.F q.1 at h1; linarith)
        omega)
  refine ⟨st_neg'.unneg, K_f, K_x, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5,
    fun z hz => by change -st_neg'.F z = st.F z; rw [hout z hz]; change -(-st.F z) = st.F z; ring,
    fun w hw => by
      change (-1 : ℝ) • st_neg'.X.toFun w = st.X.toFun w
      rw [hXout w hw]
      change (-1 : ℝ) • ((-1 : ℝ) • st.X.toFun w) = st.X.toFun w
      rw [smul_smul]; norm_num,
    ⟨show lo < -st_neg'.F p_i.1 by linarith [hpi_in.2],
     show -st_neg'.F p_i.1 < hi by linarith [hpi_in.1]⟩,
    fun q hq hne => by
      change -st_neg'.F q.1 = st.F q.1
      rw [hother q hq hne]; change -(-st.F q.1) = st.F q.1; ring⟩

/-! ### Part 2C — Global Slab-by-Slab Passes, 3-Slab ODE Trapping & Unconditional 12-Pass Global Wall-Trapped Self-Indexing -/

omit [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Pairwise disjointness of distinct open 1-slab windows `slabO1 m₁` and `slabO1 m₂`. -/
lemma slabO1_pairwise_disjoint {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut : ℕ → ℝ}
    (hmono : StrictMono slabCut) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (slabO1 r_sm slabCut m₁) (slabO1 r_sm slabCut m₂) := by
  have hlt_disj : ∀ a b : ℕ, a < b → Disjoint (slabO1 r_sm slabCut a) (slabO1 r_sm slabCut b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro w hwa hwb
    have h1 : r_sm w.1 < slabCut a := slabO1_r_lt a hwa
    cases b with
    | zero => omega
    | succ k =>
      have h2 : slabCut k < r_sm w.1 := hwb.1
      have h3 : slabCut a ≤ slabCut k := hmono.monotone (by omega)
      linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_disj m₁ m₂ hlt
  · exact (hlt_disj m₂ m₁ hgt).symm

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Move a finite set `S ⊆ critSet ∩ slabO1 m` of index-`k_tgt` critical points DOWN into `(lo, hi)`
while modifying `F` and `X` ONLY inside compact subsets of `slabO5 m`! -/
private lemma move_finset_down_in_slab_wallTrapped
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (m : ℕ) (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (S : Finset (CappedInterior U))
    (hS_sub : ∀ p ∈ S, p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt)
    (st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (hS_gt_lo : ∀ p ∈ S, lo < st.F p.1)
    (hbarrier : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st.F q.1 ≤ lo) :
    ∃ (st' : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 r_sm slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → st'.F z = st.F z) ∧
      (∀ w ∉ K_x, st'.X.toFun w = st.X.toFun w) ∧
      (∀ p ∈ S, st'.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, q ∉ S → st'.F q.1 = st.F q.1) := by
  classical
  induction S using Finset.induction_on generalizing st with
  | empty =>
    exact ⟨st, ∅, ∅, isCompact_empty, Set.empty_subset _, isCompact_empty, Set.empty_subset _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => rfl⟩
  | @insert p₀ S' hp₀_not ih =>
    have hp₀_spec := hS_sub p₀ (Finset.mem_insert_self p₀ S')
    have hidx_le : ∀ q ∈ critSet ∩ slabB5 r_sm slabCut m,
        lo < st.F q.1 → st.F q.1 < st.F p₀.1 → (critIdx p₀).1 ≤ (critIdx q).1 := by
      intro q hq hlo_q _
      rw [hp₀_spec.2.2]
      by_contra hlt; push Not at hlt
      linarith [hbarrier q hq.1 hlt]
    obtain ⟨st₁, Kf₁, Kx₁, hKf₁_cpt, hKf₁_O5, hKx₁_cpt, hKx₁_O5, hst₁_out, hst₁_Xout, hst₁_p₀, hst₁_other⟩ :=
      move_single_crit_down_wallTrapped hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
        hcrit_no_wall st m p₀ hp₀_spec.1 hp₀_spec.2.1 hlo_bot hlo_hi hhi_top
        (hS_gt_lo p₀ (Finset.mem_insert_self p₀ S')) hidx_le
    have hS'_sub : ∀ p ∈ S', p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt :=
      fun p hp => hS_sub p (Finset.mem_insert_of_mem hp)
    have hS'_gt : ∀ p ∈ S', lo < st₁.F p.1 := fun p hp => by
      have hne : p ≠ p₀ := fun h => hp₀_not (h ▸ hp)
      rw [hst₁_other p (hS'_sub p hp).1 hne]
      exact hS_gt_lo p (Finset.mem_insert_of_mem hp)
    have hbar₁ : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st₁.F q.1 ≤ lo := fun q hq hlt => by
      have hne : q ≠ p₀ := fun h => by rw [h, hp₀_spec.2.2] at hlt; exact lt_irrefl _ hlt
      rw [hst₁_other q hq hne]; exact hbarrier q hq hlt
    obtain ⟨st₂, Kf₂, Kx₂, hKf₂_cpt, hKf₂_O5, hKx₂_cpt, hKx₂_O5, hst₂_out, hst₂_Xout, hst₂_S', hst₂_other⟩ :=
      ih hS'_sub st₁ hS'_gt hbar₁
    refine ⟨st₂, Kf₁ ∪ Kf₂, Kx₁ ∪ Kx₂, hKf₁_cpt.union hKf₂_cpt, Set.union_subset hKf₁_O5 hKf₂_O5,
      hKx₁_cpt.union hKx₂_cpt, Set.union_subset hKx₁_O5 hKx₂_O5, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hst₂_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inr hw, hEq⟩),
        hst₁_out z (fun ⟨w, hw, hEq⟩ => hz ⟨w, Or.inl hw, hEq⟩)]
    · intro w hw
      rw [hst₂_Xout w (fun h => hw (Or.inr h)), hst₁_Xout w (fun h => hw (Or.inl h))]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rw [hst₂_other p hp₀_spec.1 hp₀_not]; exact hst₁_p₀
      · exact hst₂_S' p hp'
    · intro q hq hnot
      have hne : q ≠ p₀ := fun h => hnot (h ▸ Finset.mem_insert_self p₀ S')
      have hnot' : q ∉ S' := fun h => hnot (Finset.mem_insert_of_mem h)
      rw [hst₂_other q hq hnot', hst₁_other q hq hne]

/-- **Global Slab-by-Slab Wall-Trapped Downward Pass (`global_downward_pass_wallTrapped`)**:
Given a global `WallTrappedMorseState` `st₀` where every critical point `q` of index `< k_tgt`
already satisfies `st₀.F q.1 ≤ lo`, pushes EVERY index-`k_tgt` critical point with `lo < st₀.F p.1`
into `Ioo lo hi` across ALL infinitely many slabs `m = 0, 1, 2, ...` via locally finite compact-support
modifications, leaving all critical points of index `≠ k_tgt` and the boundary `M₀ ∪ M₁` untouched! -/
private theorem global_downward_pass_wallTrapped
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st₀ : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hbarrier : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st₀.F q.1 ≤ lo) :
    ∃ st_inf : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      (∀ p ∈ critSet, critIdx p = k_tgt → st_inf.F p.1 < hi) ∧
      (∀ p ∈ critSet, critIdx p = k_tgt → lo < st₀.F p.1 → st_inf.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, critIdx q ≠ k_tgt → st_inf.F q.1 = st₀.F q.1) ∧
      (∀ z : CappedCylinder U, z ∉ CappedInterior U → st_inf.F z = st₀.F z) := by
  classical
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  -- Finite active set of index-`k_tgt` critical points above `lo` in each slab `m`.
  have hO1_fin : ∀ m : ℕ, (critSet ∩ slabO1 r_sm slabCut m).Finite := fun m =>
    (hcrit_fin m).subset fun w hw => ⟨hw.1, (slabO1_r_lt m hw.2).le⟩
  let S_m : ℕ → Finset (CappedInterior U) := fun m =>
    (hO1_fin m).toFinset.filter (fun p => critIdx p = k_tgt ∧ lo < st₀.F p.1)
  have hSm_mem : ∀ m p, p ∈ S_m m ↔ p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt ∧ lo < st₀.F p.1 := by
    intro m p; simp only [S_m, Finset.mem_filter, (hO1_fin m).mem_toFinset, Set.mem_inter_iff]; tauto
  -- Step invariant for the slab-by-slab recursion.
  let Inv : ℕ → WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx → Prop := fun m st =>
    (∀ q ∈ critSet, (∀ r < m, q ∉ S_m r) → st.F q.1 = st₀.F q.1) ∧
    (∀ r < m, ∀ p ∈ S_m r, st.F p.1 ∈ Set.Ioo lo hi)
  have hstep : ∀ (m : ℕ) (cur : {st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv m st}),
      ∃ (nxt : {st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv (m + 1) st})
        (Kf Kx : Set (CappedInterior U)),
        IsCompact Kf ∧ Kf ⊆ slabO5 r_sm slabCut m ∧
        IsCompact Kx ∧ Kx ⊆ slabO5 r_sm slabCut m ∧
        (∀ z : CappedCylinder U, z ∉ Subtype.val '' Kf → nxt.1.F z = cur.1.F z) ∧
        (∀ w ∉ Kx, nxt.1.X.toFun w = cur.1.X.toFun w) := by
    intro m ⟨st, hnot_yet, hdone⟩
    have hSm_sub : ∀ p ∈ S_m m, p ∈ critSet ∧ p ∈ slabO1 r_sm slabCut m ∧ critIdx p = k_tgt := fun p hp => by
      have h := (hSm_mem m p).mp hp; exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hSm_gt : ∀ p ∈ S_m m, lo < st.F p.1 := fun p hp => by
      have h := (hSm_mem m p).mp hp
      have hnot_prev : ∀ r < m, p ∉ S_m r := fun r hr hpr =>
        Set.disjoint_left.mp (slabO1_pairwise_disjoint hslab_mono (Nat.ne_of_lt hr)) ((hSm_mem r p).mp hpr).2.1 h.2.1
      rw [hnot_yet p h.1 hnot_prev]; exact h.2.2.2
    have hbar_cur : ∀ q ∈ critSet, (critIdx q).1 < k_tgt.1 → st.F q.1 ≤ lo := fun q hq hlt => by
      have hnot_prev : ∀ r < m, q ∉ S_m r := fun r _ hqr => by
        rw [((hSm_mem r q).mp hqr).2.2.1] at hlt; exact lt_irrefl _ hlt
      rw [hnot_yet q hq hnot_prev]; exact hbarrier q hq hlt
    obtain ⟨st', Kf, Kx, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout, hSm_in, hother⟩ :=
      move_finset_down_in_slab_wallTrapped hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
        hcrit_no_wall m k_tgt hlo_bot hlo_hi hhi_top (S_m m) hSm_sub st hSm_gt hbar_cur
    refine ⟨⟨st', ?_, ?_⟩, Kf, Kx, hKf_cpt, hKf_O5, hKx_cpt, hKx_O5, hout, hXout⟩
    · intro q hq hnot
      rw [hother q hq (hnot m (Nat.lt_succ_self m)), hnot_yet q hq (fun r hr => hnot r (Nat.lt_succ_of_lt hr))]
    · intro r hr p hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · have hnot_m : p ∉ S_m m := fun hpm =>
          Set.disjoint_left.mp (slabO1_pairwise_disjoint hslab_mono (Nat.ne_of_lt hlt))
            ((hSm_mem r p).mp hp).2.1 ((hSm_mem m p).mp hpm).2.1
        rw [hother p ((hSm_mem r p).mp hp).1 hnot_m]; exact hdone r hlt p hp
      · exact hSm_in p hp
  let seq : (m : ℕ) → {st : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx // Inv m st} :=
    Nat.rec ⟨st₀, fun _ _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩ (fun m cur => (hstep m cur).choose)
  let stSeq : ℕ → WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx := fun m => (seq m).1
  let KfSeq : ℕ → Set (CappedInterior U) := fun m => (hstep m (seq m)).choose_spec.choose
  let KxSeq : ℕ → Set (CappedInterior U) := fun m => (hstep m (seq m)).choose_spec.choose_spec.choose
  have hspec : ∀ m : ℕ,
      IsCompact (KfSeq m) ∧ KfSeq m ⊆ slabO5 r_sm slabCut m ∧
      IsCompact (KxSeq m) ∧ KxSeq m ⊆ slabO5 r_sm slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' KfSeq m → (stSeq (m + 1)).F z = (stSeq m).F z) ∧
      (∀ w ∉ KxSeq m, (stSeq (m + 1)).X.toFun w = (stSeq m).X.toFun w) := fun m =>
    (hstep m (seq m)).choose_spec.choose_spec.choose_spec
  have hKf_B5 : ∀ m, KfSeq m ⊆ slabB5 r_sm slabCut m := fun m =>
    (hspec m).2.1.trans (openWallWindow_subset_closed _ _ _ _)
  have hKx_B5 : ∀ m, KxSeq m ⊆ slabB5 r_sm slabCut m := fun m =>
    (hspec m).2.2.2.1.trans (openWallWindow_subset_closed _ _ _ _)
  have hKf_lf_int : LocallyFinite KfSeq := (locallyFinite_slabB5_int hr_cont hslab_step).subset hKf_B5
  have hKx_lf_int : LocallyFinite KxSeq := (locallyFinite_slabB5_int hr_cont hslab_step).subset hKx_B5
  have hKf_lf_cyl : LocallyFinite (fun m => (Subtype.val : CappedInterior U → CappedCylinder U) '' KfSeq m) :=
    (locallyFinite_slabB5_cyl hr_cont hslab_step).subset fun m => Set.image_mono (hKf_B5 m)
  -- Take locally finite limits `g_inf`, `F_inf`, and `X_inf` via Part 1!
  obtain ⟨g_inf, hg_loc, hginf_sm, hginf_morse, hginf_crit_pres, hginf_chart_pres⟩ :=
    exists_locally_finite_limit_of_morse_sequence (n := 5) (fun m => (stSeq m).F ∘ Subtype.val) KfSeq
      (fun m => (stSeq m).g_sm) (fun m => (stSeq m).g_morse) (fun m => (hspec m).1) hKf_lf_int
      (fun m w hw => (hspec m).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hw (Subtype.ext hEq ▸ hz)))
  obtain ⟨F_inf, hFinf_cont, hFinf_int, hFinf_bdry⟩ :=
    exists_continuous_cappedCylinder_extension_of_locallyFinite st₀.F_cont
      (g := fun m => (stSeq m).F ∘ Subtype.val) (fun _ => rfl) hginf_sm.continuous
      (fun m => (hspec m).1) hKf_lf_cyl
      (fun m w hw => (hspec m).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hw (Subtype.ext hEq ▸ hz)))
      (fun w => by obtain ⟨N, _, _, hwU, hEq, _⟩ := hg_loc w; exact ⟨N, hEq w hwU⟩)
  obtain ⟨X_inf, hX_loc⟩ :=
    exists_locally_finite_limit_of_vf_sequence (fun m => (stSeq m).X) KxSeq hKx_lf_int
      (fun m w hw => (hspec m).2.2.2.2.2 w hw)
  have hFinf_comp : (F_inf ∘ Subtype.val : CappedInterior U → ℝ) = g_inf := funext hFinf_int
  have hFinf_bdry_eq : ∀ z : CappedCylinder U, z ∉ CappedInterior U → F_inf z = st₀.F z := fun z hz => by
    obtain ⟨V, _, hzV, hVeq⟩ := hFinf_bdry z hz; exact hVeq z hzV
  -- Simultaneous local agreement of `(g_inf, X_inf)` with `(stSeq N)` at any `w : CappedInterior U`!
  have hsim_loc : ∀ w : CappedInterior U, ∃ (N : ℕ) (U_w : Set (CappedInterior U)),
      IsOpen U_w ∧ w ∈ U_w ∧ (∀ y ∈ U_w, g_inf y = (stSeq N).F y.1) ∧
      (∀ y ∈ U_w, X_inf.toFun y = (stSeq N).X.toFun y) := fun w => by
    obtain ⟨Nf, Uf, hUf, hwUf, hEqf, hstabf⟩ := hg_loc w
    obtain ⟨Nx, Ux, hUx, hwUx, hEqx, hstabx⟩ := hX_loc w
    refine ⟨max Nf Nx, Uf ∩ Ux, hUf.inter hUx, ⟨hwUf, hwUx⟩,
      fun y hy => by rw [hEqf y hy.1, ← hstabf (max Nf Nx) (le_max_left _ _) y hy.1]; rfl,
      fun y hy => by rw [hEqx y hy.2, ← hstabx (max Nf Nx) (le_max_right _ _) y hy.2]⟩
  -- Eventual constancy on ALL of `slabB5 k` after step `k + 6`!
  have hB5_stable : ∀ (k : ℕ) (w : CappedInterior U), w ∈ slabB5 r_sm slabCut k →
      ∀ m ≥ k + 6, (stSeq m).F w.1 = (stSeq (k + 6)).F w.1 := by
    intro k w hwk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hnot : w ∉ KfSeq (k + 6 + d) := fun hmem =>
        Set.disjoint_left.mp (slabB5_disjoint_of_add_six hslab_mono (by omega : k + 6 ≤ k + 6 + d))
          hwk (hKf_B5 _ hmem)
      rw [(hspec (k + 6 + d)).2.2.2.2.1 w.1 (fun ⟨z, hz, hEq⟩ => hnot (Subtype.ext hEq ▸ hz)), ih (by omega)]
  have hFinf_eq_B5 : ∀ (k : ℕ) (w : CappedInterior U), w ∈ slabB5 r_sm slabCut k →
      F_inf w.1 = (stSeq (k + 6)).F w.1 := by
    intro k w hwk
    obtain ⟨N, U_w, _, hwU, hEq, hstab⟩ := hg_loc w
    have hM : (stSeq (max N (k + 6))).F w.1 = (stSeq N).F w.1 := hstab (max N (k + 6)) (le_max_left _ _) w hwU
    have hM2 : (stSeq (max N (k + 6))).F w.1 = (stSeq (k + 6)).F w.1 := hB5_stable k w hwk _ (le_max_right _ _)
    rw [hFinf_int w, hEq w hwU]; change (stSeq N).F w.1 = (stSeq (k + 6)).F w.1; rw [← hM, hM2]
  have hcrit_eq_inf : {w : CappedInterior U | IsCriticalPt 5 g_inf w} = critSet := by
    rw [hginf_crit_pres (fun m => (stSeq m).crit_eq.trans st₀.crit_eq.symm)]; exact st₀.crit_eq
  let st_inf : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx := {
    F := F_inf
    X := X_inf
    F_cont := hFinf_cont
    F_bot := fun x => by
      have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
        have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
      rw [hFinf_bdry_eq _ hnot]; exact st₀.F_bot x
    F_top := fun u => by
      have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
        have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
      rw [hFinf_bdry_eq _ hnot]; exact st₀.F_top u
    F_int_bounds := fun w => by
      obtain ⟨N, U_w, _, hwU, hEq, _⟩ := hg_loc w
      rw [hFinf_int w, hEq w hwU]; exact (stSeq N).F_int_bounds w
    g_sm := by rw [hFinf_comp]; exact hginf_sm
    g_morse := by rw [hFinf_comp]; exact hginf_morse
    crit_eq := by rw [hFinf_comp]; exact hcrit_eq_inf
    chart_ex := fun p hp => by
      obtain ⟨φ', h1, h2, h3, h4, h5⟩ := hginf_chart_pres p (critIdx p).1 (fun m => (stSeq m).chart_ex p hp)
      exact ⟨φ', h1, h2, h3, h4, fun y hy => by simpa only [hFinf_int] using h5 y hy⟩
    inj_B5 := fun k p hp q hq hEq => by
      change F_inf p.1 = F_inf q.1 at hEq
      rw [hFinf_eq_B5 k p hp.2, hFinf_eq_B5 k q hq.2] at hEq
      exact (stSeq (k + 6)).inj_B5 k hp hq hEq
    X_nn := fun w => by
      rw [hFinf_comp]
      obtain ⟨N, U_w, hUw, hwU, hEqf, hEqx⟩ := hsim_loc w
      have hev : g_inf =ᶠ[𝓝 w] (stSeq N).F ∘ Subtype.val := by
        filter_upwards [hUw.mem_nhds hwU] with y hy; exact hEqf y hy
      change 0 ≤ mfderivReal 5 g_inf w (X_inf.toFun w)
      rw [mfderivReal_congr_of_eventuallyEq hev, hEqx w hwU]
      exact (stSeq N).X_nn w
    X_pos := fun w => by
      rw [hFinf_comp]
      obtain ⟨N, U_w, hUw, hwU, hEqf, hEqx⟩ := hsim_loc w
      have hev : g_inf =ᶠ[𝓝 w] (stSeq N).F ∘ Subtype.val := by
        filter_upwards [hUw.mem_nhds hwU] with y hy; exact hEqf y hy
      change 0 < mfderivReal 5 g_inf w (X_inf.toFun w) ↔ _
      rw [mfderivReal_congr_of_eventuallyEq hev, hEqx w hwU, isCriticalPt_congr_of_eventuallyEq hev]
      exact (stSeq N).X_pos w
    X_walls := ⟨fun k w hwall => by
        obtain ⟨N, U_w, _, hwU, _, hEqx⟩ := hsim_loc w
        change if s then 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w)
          else mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w) < 0
        rw [hEqx w hwU]; exact (stSeq N).X_walls.1 k w hwall,
      fun k w hwall => by
        obtain ⟨N, U_w, _, hwU, _, hEqx⟩ := hsim_loc w
        change if s then mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w) < 0
          else 0 < mfderivReal 5 (r_sm ∘ Subtype.val) w (X_inf.toFun w)
        rw [hEqx w hwU]; exact (stSeq N).X_walls.2 k w hwall⟩ }
  refine ⟨st_inf, ?_, ?_, ?_, hFinf_bdry_eq⟩
  · intro p hp hidx
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall p hp)
    change F_inf p.1 < hi
    rw [hFinf_eq_B5 m p (slabO1_subset_slabB5 hslab_mono m hm)]
    by_cases hgt : lo < st₀.F p.1
    · exact ((seq (m + 6)).2.2 m (by omega) p ((hSm_mem m p).mpr ⟨hp, hm, hidx, hgt⟩)).2
    · have hnot_all : ∀ r < m + 6, p ∉ S_m r := fun r _ hpr => hgt ((hSm_mem r p).mp hpr).2.2.2
      rw [(seq (m + 6)).2.1 p hp hnot_all]; linarith
  · intro p hp hidx hgt
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall p hp)
    change F_inf p.1 ∈ Set.Ioo lo hi
    rw [hFinf_eq_B5 m p (slabO1_subset_slabB5 hslab_mono m hm)]
    exact (seq (m + 6)).2.2 m (by omega) p ((hSm_mem m p).mpr ⟨hp, hm, hidx, hgt⟩)
  · intro q hq hne
    obtain ⟨m, hm⟩ := exists_slabO1_of_no_wall hslab_step hδ_pos (hcrit_no_wall q hq)
    change F_inf q.1 = st₀.F q.1
    rw [hFinf_eq_B5 m q (slabO1_subset_slabB5 hslab_mono m hm)]
    exact (seq (m + 6)).2.1 q hq (fun r _ hqr => hne ((hSm_mem r q).mp hqr).2.2.1)

/-- **Global Slab-by-Slab Wall-Trapped Upward Pass (`global_upward_pass_wallTrapped`)**:
Exact 15-line dual of `global_downward_pass_wallTrapped` via `WallTrappedMorseState.neg` / `.unneg`! -/
private theorem global_upward_pass_wallTrapped
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k) (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {A_bot B_top : ℝ} {s : Bool}
    {critSet : Set (CappedInterior U)} {critIdx : CappedInterior U → Fin 6}
    (hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite)
    (hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|)
    (st₀ : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx)
    (k_tgt : Fin 6) {lo hi : ℝ}
    (hlo_bot : A_bot < lo) (hlo_hi : lo < hi) (hhi_top : hi < B_top)
    (hbarrier : ∀ q ∈ critSet, k_tgt.1 < (critIdx q).1 → hi ≤ st₀.F q.1) :
    ∃ st_inf : WallTrappedMorseState r_sm slabCut δ_wall A_bot B_top s critSet critIdx,
      (∀ p ∈ critSet, critIdx p = k_tgt → lo < st_inf.F p.1) ∧
      (∀ p ∈ critSet, critIdx p = k_tgt → st₀.F p.1 < hi → st_inf.F p.1 ∈ Set.Ioo lo hi) ∧
      (∀ q ∈ critSet, critIdx q ≠ k_tgt → st_inf.F q.1 = st₀.F q.1) ∧
      (∀ z : CappedCylinder U, z ∉ CappedInterior U → st_inf.F z = st₀.F z) := by
  let k' : Fin 6 := ⟨5 - k_tgt.1, by omega⟩
  obtain ⟨st_neg', hlt, hIoo, hother, hbdry⟩ :=
    global_downward_pass_wallTrapped hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
      hcrit_no_wall st₀.neg k' (lo := -hi) (hi := -lo)
      (by linarith) (by linarith) (by linarith)
      (fun q hq hlt' => by
        change -st₀.F q.1 ≤ -hi
        have hgt : k_tgt.1 < (critIdx q).1 := by
          change 5 - (critIdx q).1 < 5 - k_tgt.1 at hlt'; omega
        linarith [hbarrier q hq hgt])
  refine ⟨st_neg'.unneg, ?_, ?_, ?_, ?_⟩
  · intro p hp hidx
    have h1 := hlt p hp (Fin.ext (by change 5 - (critIdx p).1 = 5 - k_tgt.1; rw [hidx]))
    change lo < -st_neg'.F p.1; linarith
  · intro p hp hidx hlt0
    have h1 := hIoo p hp (Fin.ext (by change 5 - (critIdx p).1 = 5 - k_tgt.1; rw [hidx]))
      (show -hi < -st₀.F p.1 by linarith)
    exact ⟨show lo < -st_neg'.F p.1 by linarith [h1.2], show -st_neg'.F p.1 < hi by linarith [h1.1]⟩
  · intro q hq hne
    have hne' : (⟨5 - (critIdx q).1, by omega⟩ : Fin 6) ≠ k' := fun h => hne (Fin.ext (by
      have := congrArg Fin.val h; dsimp [k'] at this; omega))
    change -st_neg'.F q.1 = st₀.F q.1
    rw [hother q hq hne']; change -(-st₀.F q.1) = st₀.F q.1; ring
  · intro z hz
    change -st_neg'.F z = st₀.F z
    rw [hbdry z hz]; change -(-st₀.F z) = st₀.F z; ring

/-- **UNCONDITIONAL Global Wall-Trapped Self-Indexing on `CappedCylinder U` (ZERO external oracles!)**:
Starting from ONLY `(P, U, hU, D, eU, Wctrl)`, constructs:
1. Smooth proper control map `r_sm` within `< 1 / 8` of `Wctrl.r` and strictly spaced cuts
   `slabCut k ∈ Ioo (k + 3/4, k + 5/4)` (`slabCut k + 1/4 ≤ slabCut (k + 1)`) with wall collars
   `δ_wall k ∈ (0, 1/16]` avoiding EVERY critical point;
2. Global continuous cobordism function `F_self : CappedCylinder U → ℝ` (`-1/2` on `M₀`, `11/2` on `M₁`),
   `C^∞` Morse on `CappedInterior U`, finitely many critical points per sublevel `r_sm ≤ slabCut k`,
   with unique Sylvester-inertia Morse indices `critIdx : CappedInterior U → Fin 6`;
3. **Global self-indexing**: EVERY critical point `w` satisfies
   `F_self w.1 ∈ Ioo ((critIdx w : ℝ) - 1/4) ((critIdx w : ℝ) + 1/4)`;
4. **All five intermediate levels `1/2, 3/2, 5/2, 7/2, 9/2`** are regular smooth, metrizable,
   second-countable 4-manifolds;
5. **6 closed handle layers** `layer : Fin 6 → Set (CappedCylinder U)` covering `CappedCylinder U`,
   and **`Topology.IsClosedEmbedding midEmb`** of `M_{5/2}` into
   `(layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5)`;
6. **Global wall-trapped gradient vector field `X_self`** for `F_self ∘ Subtype.val` with strict
   `HasAlternatingWallSigns` AND global compact 3-slab trajectory trapping for BOTH upward and
   downward integral curves in EVERY slab! -/
theorem exists_wall_trapped_self_indexed_morse_on_cappedCylinder
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ) :
    ∃ (r_sm : CappedCylinder U → ℝ) (slabCut δ_wall : ℕ → ℝ)
      (F_self : CappedCylinder U → ℝ) (X_self : SmoothVectorField 5 (CappedInterior U))
      (critIdx : CappedInterior U → Fin 6)
      (layer : Fin 6 → Set (CappedCylinder U)),
      -- Control map & wall cuts
      Continuous r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Icc (slabCut k) (slabCut (k + 1)))) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Iic (slabCut k))) ∧
      (∀ k : ℕ, 0 < δ_wall k ∧ δ_wall k ≤ 1 / 16) ∧
      -- Global continuous `C^∞` self-indexed Morse cobordism function
      Continuous F_self ∧
      (∀ x : P, F_self (cappedBottom U x) = -(1 / 2 : ℝ)) ∧
      (∀ u : U, F_self (cappedTop U u) = (11 / 2 : ℝ)) ∧
      (∀ w : CappedInterior U, -(1 / 2 : ℝ) < F_self w.1 ∧ F_self w.1 < (11 / 2 : ℝ)) ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_self ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsMorse 5 (F_self ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 (F_self ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
        ∀ k : ℕ, δ_wall k < |r_sm w.1 - slabCut k|) ∧
      (∀ p : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) p →
        ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
          p ∈ φ'.source → φ' p = 0 →
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
          (∀ y ∈ φ'.target, F_self (φ'.symm y).1 = F_self p.1 + morseQuad k' 5 y) →
          k' = (critIdx p).1) ∧
      -- Self-indexing & all 5 regular smooth 4-manifold intermediate levels
      (∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
        F_self w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4)) ∧
      (∀ (j : Fin 5) (w : CappedInterior U), F_self w.1 = (j.1 : ℝ) + 1 / 2 →
        ¬ IsCriticalPt 5 (F_self ∘ Subtype.val) w) ∧
      -- 6 closed handle layers & closed embedding of `M_{5/2}`
      (∀ k : Fin 6, IsClosed (layer k)) ∧
      (⋃ k : Fin 6, layer k) = Set.univ ∧
      Topology.IsClosedEmbedding
        (fun w : {w : CappedInterior U // F_self w.1 = 5 / 2} => w.1.1) ∧
      Set.range (fun w : {w : CappedInterior U // F_self w.1 = 5 / 2} => w.1.1) ⊆
        (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) ∧
      -- Global wall-trapped gradient vector field & compact 3-slab trajectory trapping
      (∀ w : CappedInterior U, 0 ≤ X_self.lieDeriv (F_self ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U, 0 < X_self.lieDeriv (F_self ∘ Subtype.val) w ↔
        ¬ IsCriticalPt 5 (F_self ∘ Subtype.val) w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall true X_self ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ (γ : ℝ → CappedInterior U),
        (X_self.IsIntegralCurve γ Set.univ ∨ X_self.neg.IsIntegralCurve γ Set.univ) →
        r_sm (γ 0).1 ∈ Set.Icc (slabCut m) (slabCut (m + 1)) →
        ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ∈ Set.Icc (slabCut (m - 1)) (slabCut (m + 2))) ∧
      (∀ (m : ℕ) (γ : ℝ → CappedInterior U),
        (X_self.IsIntegralCurve γ Set.univ ∨ X_self.neg.IsIntegralCurve γ Set.univ) →
        r_sm (γ 0).1 ≤ slabCut (m + 1) →
        ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ≤ slabCut (m + 2)) := by
  classical
  -- Step 1: Unconditional wall-trapped Morse function & gradient from `WallTrappedMorseFlow5D`.
  let _ := cappedChartedSpace hU
  obtain ⟨r_sm, slabCut₀, F_morse, _, _, X_trap, δ_wall₀,
    hr_cyl, hr_int, hr_close, hr_prop, _, hslab₀_Ioo, hslab₀_step,
    _, _, _, hFm_cyl, hFm_int, _, _, _, _, _, _, hFm_bot, hFm_top, hFm_bounds, _,
    hFm_morse, hFm_inj, _, hFm_crit_fin, hδ₀_pos, hXtrap_nn, hXtrap_pos,
    hwall₀_even, hwall₀_odd, _, _, _, _⟩ :=
    exists_wall_trapped_gradient_on_cappedCylinder hU D eU Wctrl (a := fun k : ℕ => (k : ℝ) + 1)
      (fun k => by push_cast; linarith)
  have hr_cont : Continuous r_sm := hr_cyl.continuous
  have hFm_cont : Continuous F_morse := hFm_cyl.continuous
  -- Step 2: Slightly perturb `slabCut₀ ↦ slabCut` and shrink `δ_wall₀ ↦ δ_wall` to avoid ALL critical points!
  have hpert_wall : ∀ k : ℕ, ∃ (t d : ℝ),
      t ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4) ∧
      |t - slabCut₀ k| < min (δ_wall₀ k / 4) (1 / 32) ∧
      0 < d ∧ d ≤ min (δ_wall₀ k / 4) (1 / 16) ∧
      ∀ w : CappedInterior U, IsCriticalPt 5 (F_morse ∘ Subtype.val) w → d < |r_sm w.1 - t| := by
    intro k
    have hk_Ioo := hslab₀_Ioo k
    have hlo_k : (k : ℝ) + 3 / 4 < slabCut₀ k := by linarith [hk_Ioo.1]
    have hhi_k : slabCut₀ k < (k : ℝ) + 5 / 4 := by linarith [hk_Ioo.2]
    let ε_k : ℝ := min (min (δ_wall₀ k / 4) (1 / 32))
      (min ((slabCut₀ k - ((k : ℝ) + 3 / 4)) / 2) ((((k : ℝ) + 5 / 4) - slabCut₀ k) / 2))
    have hεk_pos : 0 < ε_k := lt_min (lt_min (by linarith [hδ₀_pos k]) (by norm_num)) (lt_min (by linarith) (by linarith))
    let Crit_k : Finset (CappedInterior U) := (hFm_crit_fin (k + 1)).toFinset
    let S_k : Finset ℝ := Crit_k.image (fun w => r_sm w.1)
    obtain ⟨t, ht_Ioo, ht_not⟩ := (Set.Ioo_infinite (show slabCut₀ k - ε_k < slabCut₀ k + ε_k by linarith)).exists_notMem_finset S_k
    have ht_dist : |t - slabCut₀ k| < ε_k := abs_lt.mpr ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    have ht_min : |t - slabCut₀ k| < min (δ_wall₀ k / 4) (1 / 32) :=
      lt_of_lt_of_le ht_dist (min_le_left _ _)
    have ht_band : t ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4) := by
      have h1 : ε_k ≤ (slabCut₀ k - ((k : ℝ) + 3 / 4)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε_k ≤ (((k : ℝ) + 5 / 4) - slabCut₀ k) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    have hd_ex : ∃ d > 0, d ≤ min (δ_wall₀ k / 4) (1 / 16) ∧ ∀ x ∈ S_k, d < |x - t| := by
      let d₀ : ℝ := min (δ_wall₀ k / 4) (1 / 16)
      have hd₀_pos : 0 < d₀ := lt_min (by linarith [hδ₀_pos k]) (by norm_num)
      by_cases hne : S_k.Nonempty
      · obtain ⟨x₀, hx₀, hmin⟩ := S_k.exists_min_image (fun x => |x - t|) hne
        have hpos : 0 < |x₀ - t| := abs_pos.mpr (sub_ne_zero.mpr fun hEq => ht_not (hEq ▸ hx₀))
        refine ⟨min d₀ (|x₀ - t| / 2), lt_min hd₀_pos (half_pos hpos), min_le_left _ _, fun x hx => ?_⟩
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hpos) (hmin x hx))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨d₀, hd₀_pos, le_rfl, fun x hx => by rw [hne] at hx; exact (Finset.notMem_empty x hx).elim⟩
    obtain ⟨d, hd_pos, hd_le, hd_gap⟩ := hd_ex
    refine ⟨t, d, ht_band, ht_min, hd_pos, hd_le, fun w hcw => ?_⟩
    by_cases hle : r_sm w.1 ≤ slabCut₀ (k + 1)
    · exact hd_gap (r_sm w.1) (Finset.mem_image.mpr ⟨w, (hFm_crit_fin (k + 1)).mem_toFinset.mpr ⟨hcw, hle⟩, rfl⟩)
    · push Not at hle
      have h1 : t - slabCut₀ k < 1 / 32 := (abs_lt.mp (lt_of_lt_of_le ht_min (min_le_right _ _))).2
      have h2 : d ≤ 1 / 16 := hd_le.trans (min_le_right _ _)
      have h3 := hslab₀_step k
      rw [abs_of_pos (by linarith)]; linarith
  choose slabCut δ_wall hslab_Ioo hslab_near hδ_pos hδ_le_min hcrit_no_wall₀ using hpert_wall
  have hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1) := fun k => by
    have h1 := (hslab_Ioo k).2; have h2 := (hslab_Ioo (k + 1)).1; push_cast at h2; linarith
  have hslab_mono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16 := fun k => (hδ_le_min k).trans (min_le_right _ _)
  have hXtrap_walls : HasAlternatingWallSigns r_sm slabCut δ_wall true X_trap := by
    have hclose : ∀ (k : ℕ) (w : CappedInterior U), |r_sm w.1 - slabCut k| ≤ δ_wall k → |r_sm w.1 - slabCut₀ k| < δ_wall₀ k := fun k w hw => by
      have h1 : |slabCut k - slabCut₀ k| < δ_wall₀ k / 4 := lt_of_lt_of_le (hslab_near k) (min_le_left _ _)
      have h2 : δ_wall k ≤ δ_wall₀ k / 4 := (hδ_le_min k).trans (min_le_left _ _)
      have htri : |r_sm w.1 - slabCut₀ k| ≤ |r_sm w.1 - slabCut k| + |slabCut k - slabCut₀ k| := by
        simpa [sub_add_sub_cancel] using abs_add_le (r_sm w.1 - slabCut k) (slabCut k - slabCut₀ k)
      linarith [hδ₀_pos k]
    exact ⟨fun k w hw => by simpa using hwall₀_even k w (hclose (2 * k) w hw),
      fun k w hw => by simpa using hwall₀_odd k w (hclose (2 * k + 1) w hw)⟩
  -- Step 3: Rescale `F₀ := 6 * F_morse - 1 / 2` into `(-1/2, 11/2)` and assemble initial `WallTrappedMorseState`!
  let F₀ : CappedCylinder U → ℝ := fun z => 6 * F_morse z - 1 / 2
  have hF₀_comp : (F₀ ∘ Subtype.val : CappedInterior U → ℝ) = fun w => 6 * (F_morse ∘ Subtype.val) w + (-(1 / 2 : ℝ)) := by
    funext w; dsimp [F₀]; ring
  have hF₀_cont : Continuous F₀ := (continuous_const.mul hFm_cont).sub continuous_const
  have hF₀_int_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F₀ ∘ Subtype.val : CappedInterior U → ℝ) :=
    (contMDiff_const.mul hFm_int).sub contMDiff_const
  have haff := isCriticalPt_and_isMorse_affine_5d hFm_int (a := 6) (b := -(1 / 2 : ℝ)) (by norm_num)
  have hcrit_iff₀ : ∀ w, IsCriticalPt 5 (F₀ ∘ Subtype.val) w ↔ IsCriticalPt 5 (F_morse ∘ Subtype.val) w := fun w => by
    rw [hF₀_comp]; exact haff.1 w
  have hF₀_morse : IsMorse 5 (F₀ ∘ Subtype.val : CappedInterior U → ℝ) := by
    rw [hF₀_comp]; exact haff.2 hFm_morse
  let critSet : Set (CappedInterior U) := {w : CappedInterior U | IsCriticalPt 5 (F₀ ∘ Subtype.val) w}
  have hcrit_fin : ∀ k : ℕ, (critSet ∩ {w | r_sm w.1 ≤ slabCut k}).Finite := fun k =>
    (hFm_crit_fin (k + 1)).subset fun w ⟨hcw, hrle⟩ => by
      have hrle' : r_sm w.1 ≤ slabCut k := hrle
      have h1 : slabCut k - slabCut₀ k < 1 / 32 := (abs_lt.mp (lt_of_lt_of_le (hslab_near k) (min_le_right _ _))).2
      exact ⟨(hcrit_iff₀ w).mp hcw, by linarith [hslab₀_step k]⟩
  have hcrit_no_wall : ∀ p ∈ critSet, ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j| := fun p hp j =>
    hcrit_no_wall₀ j p ((hcrit_iff₀ p).mp hp)
  -- Extract unique Sylvester-inertia Morse indices `critIdx` AND `C^∞` Morse charts at every critical point!
  have hidx_chart : ∀ p : CappedInterior U, ∃ j : Fin 6,
      p ∈ critSet →
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        p ∈ φ.source ∧ φ p = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, F₀ (φ.symm y).1 = F₀ p.1 + morseQuad j.1 5 y) ∧
      (∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, F₀ (φ'.symm y).1 = F₀ p.1 + morseQuad k' 5 y) →
        k' = j.1) := by
    intro p
    by_cases hp : p ∈ critSet
    · obtain ⟨k, hk5, φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩ := exists_smooth_morse_chart hF₀_int_sm hF₀_morse p hp
      obtain ⟨k₀, hk₀5, huniq₀, _⟩ := morse_critical_point_chart_and_index hF₀_int_sm hF₀_morse p hp
      have hk_eq : k = k₀ := huniq₀ k hk5 φ hps hφp (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      subst hk_eq
      exact ⟨⟨k, Nat.lt_succ_of_le hk5⟩, fun _ => ⟨⟨φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩, huniq₀⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose critIdx hcritIdx_spec using hidx_chart
  have hXtrap_lie₀ : ∀ w, X_trap.lieDeriv (F₀ ∘ Subtype.val) w = 6 * X_trap.lieDeriv (F_morse ∘ Subtype.val) w := by
    intro w
    let f_aff : ℝ → ℝ := fun t => 6 * t - 1 / 2
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) w
      (f := F_morse ∘ Subtype.val) (g := f_aff)
      (mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_id.const_mul 6).sub (differentiableAt_const _)))
      ((hFm_int w).mdifferentiableAt (by simp))
    have hlin_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1) = fderiv ℝ f_aff (F_morse w.1) := by
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1) :=
        mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_id.const_mul 6).sub (differentiableAt_const _))
      ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (f_aff ∘ (F_morse ∘ Subtype.val)) w (X_trap.toFun w) : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f_aff (F_morse w.1)
          ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (F_morse ∘ Subtype.val) w) (X_trap.toFun w)) : ℝ) :=
      congrArg (fun L => (L (X_trap.toFun w) : ℝ)) hcomp
    have h2 : fderiv ℝ f_aff (F_morse w.1) (X_trap.lieDeriv (F_morse ∘ Subtype.val) w) =
        6 * X_trap.lieDeriv (F_morse ∘ Subtype.val) w := by
      have hd : HasDerivAt f_aff 6 (F_morse w.1) := by
        simpa [f_aff] using ((hasDerivAt_id (F_morse w.1)).const_mul (6 : ℝ)).sub_const (1 / 2 : ℝ)
      rw [hd.hasFDerivAt.fderiv]; simp [mul_comm]
    exact h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (F_morse ∘ Subtype.val) w) (X_trap.toFun w)) : ℝ)) hlin_d).trans h2)
  let st₀ : WallTrappedMorseState r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx := {
    F := F₀
    X := X_trap
    F_cont := hF₀_cont
    F_bot := fun x => Or.inl (by dsimp [F₀]; rw [hFm_bot x]; norm_num)
    F_top := fun u => Or.inr (by dsimp [F₀]; rw [hFm_top u]; norm_num)
    F_int_bounds := fun w => ⟨by dsimp [F₀]; linarith [(hFm_bounds w).1], by dsimp [F₀]; linarith [(hFm_bounds w).2]⟩
    g_sm := hF₀_int_sm
    g_morse := hF₀_morse
    crit_eq := rfl
    chart_ex := fun p hp => (hcritIdx_spec p hp).1
    inj_B5 := fun _ p hp q hq hEq => hFm_inj ((hcrit_iff₀ p).mp hp.1) ((hcrit_iff₀ q).mp hq.1)
      (by change 6 * F_morse p.1 - 1 / 2 = 6 * F_morse q.1 - 1 / 2 at hEq; change F_morse p.1 = F_morse q.1; linarith)
    X_nn := fun w => by rw [hXtrap_lie₀ w]; linarith [hXtrap_nn w]
    X_pos := fun w => by
      rw [hXtrap_lie₀ w, hcrit_iff₀ w]
      constructor
      · intro h; exact (hXtrap_pos w).mp (by linarith)
      · intro h; linarith [(hXtrap_pos w).mpr h]
    X_walls := hXtrap_walls }
  -- Step 4: Execute the 6 global UP passes (`j = 5, 4, 3, 2, 1, 0`)!
  have hup_passes : ∀ d : ℕ, d ≤ 6 →
      ∃ st : WallTrappedMorseState r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx,
        (∀ p ∈ critSet, 6 - d ≤ (critIdx p).1 → ((critIdx p).1 : ℝ) - 1 / 4 < st.F p.1) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U → st.F z = F₀ z) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st₀, fun p _ h => by have := (critIdx p).2; omega, fun _ _ => rfl⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hge_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨6 - (d + 1), by omega⟩
      have hbar : ∀ q ∈ critSet, j.1 < (critIdx q).1 → (j.1 : ℝ) + 1 / 4 ≤ st.F q.1 := fun q hq hlt => by
        have hstep_q : (j.1 : ℝ) + 1 ≤ ((critIdx q).1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hq_lo := hge_prev q hq (by dsimp [j] at hlt; omega)
        linarith
      obtain ⟨st', hgt_j, _, hother_j, hbdry_j⟩ :=
        global_upward_pass_wallTrapped hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
          hcrit_no_wall st j (lo := (j.1 : ℝ) - 1 / 4) (hi := (j.1 : ℝ) + 1 / 4)
          (by have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; linarith)
          (by linarith)
          (by have : (j.1 : ℝ) ≤ 5 := (by exact_mod_cast Nat.le_of_lt_succ j.2); linarith)
          hbar
      refine ⟨st', fun p hp hge => ?_, fun z hz => by rw [hbdry_j z hz, hbdry_prev z hz]⟩
      by_cases heq : critIdx p = j
      · rw [heq]; exact hgt_j p hp heq
      · rw [hother_j p hp heq]
        exact hge_prev p hp (by have hne : (critIdx p).1 ≠ j.1 := fun h => heq (Fin.ext h); dsimp [j] at hne; omega)
  obtain ⟨st_up, hup_all, hup_bdry⟩ := hup_passes 6 le_rfl
  -- Step 5: Execute the 6 global DOWN passes (`j = 0, 1, 2, 3, 4, 5`)!
  have hdn_passes : ∀ d : ℕ, d ≤ 6 →
      ∃ st : WallTrappedMorseState r_sm slabCut δ_wall (-(1 / 2 : ℝ)) (11 / 2 : ℝ) true critSet critIdx,
        (∀ p ∈ critSet, ((critIdx p).1 : ℝ) - 1 / 4 < st.F p.1) ∧
        (∀ p ∈ critSet, (critIdx p).1 < d → st.F p.1 < ((critIdx p).1 : ℝ) + 1 / 4) ∧
        (∀ z : CappedCylinder U, z ∉ CappedInterior U → st.F z = F₀ z) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨st_up, fun p hp => hup_all p hp (by omega), fun _ _ h => (Nat.not_lt_zero _ h).elim, hup_bdry⟩
    | succ d ih =>
      intro hd6
      obtain ⟨st, hlo_all, hhi_prev, hbdry_prev⟩ := ih (Nat.le_of_succ_le hd6)
      let j : Fin 6 := ⟨d, by omega⟩
      have hbar : ∀ q ∈ critSet, (critIdx q).1 < j.1 → st.F q.1 ≤ (j.1 : ℝ) - 1 / 4 := fun q hq hlt => by
        have hstep_q : ((critIdx q).1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hq_hi := hhi_prev q hq hlt
        linarith
      obtain ⟨st', hlt_j, hIoo_j, hother_j, hbdry_j⟩ :=
        global_downward_pass_wallTrapped hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le hcrit_fin
          hcrit_no_wall st j (lo := (j.1 : ℝ) - 1 / 4) (hi := (j.1 : ℝ) + 1 / 4)
          (by have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _; linarith)
          (by linarith)
          (by have : (j.1 : ℝ) ≤ 5 := (by exact_mod_cast Nat.le_of_lt_succ j.2); linarith)
          hbar
      refine ⟨st', fun p hp => ?_, fun p hp hlt => ?_, fun z hz => by rw [hbdry_j z hz, hbdry_prev z hz]⟩
      · by_cases heq : critIdx p = j
        · rw [heq]; exact (hIoo_j p hp heq (by rw [← heq]; exact hlo_all p hp)).1
        · rw [hother_j p hp heq]; exact hlo_all p hp
      · by_cases heq : critIdx p = j
        · rw [heq]; exact hlt_j p hp heq
        · rw [hother_j p hp heq]
          exact hhi_prev p hp (by have hne : (critIdx p).1 ≠ j.1 := fun h => heq (Fin.ext h); dsimp [j] at hne; omega)
  obtain ⟨st_self, hself_lo, hself_hi, hself_bdry⟩ := hdn_passes 6 le_rfl
  -- Step 6: Deduce boundary values, self-indexing, 5 regular levels, 6 closed layers, `IsClosedEmbedding`, and 3-slab trapping!
  have hFself_bot : ∀ x : P, st_self.F (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
      have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
    rw [hself_bdry _ hnot]; dsimp [F₀]; rw [hFm_bot x]; norm_num
  have hFself_top : ∀ u : U, st_self.F (cappedTop U u) = (11 / 2 : ℝ) := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
      have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
    rw [hself_bdry _ hnot]; dsimp [F₀]; rw [hFm_top u]; norm_num
  have hself_Ioo : ∀ w : CappedInterior U, IsCriticalPt 5 (st_self.F ∘ Subtype.val) w →
      st_self.F w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4) := fun w hcw => by
    have hw_c : w ∈ critSet := by rw [← st_self.crit_eq]; exact hcw
    exact ⟨hself_lo w hw_c, hself_hi w hw_c (critIdx w).2⟩
  have hreg_five : ∀ (j : Fin 5) (w : CappedInterior U), st_self.F w.1 = (j.1 : ℝ) + 1 / 2 →
      ¬ IsCriticalPt 5 (st_self.F ∘ Subtype.val) w := fun j w hw hcw => by
    have hIoo := hself_Ioo w hcw; rw [hw] at hIoo
    have hle_or_ge : (critIdx w).1 ≤ j.1 ∨ j.1 + 1 ≤ (critIdx w).1 := by omega
    rcases hle_or_ge with hle | hge
    · have : ((critIdx w).1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
      linarith [hIoo.2]
    · have : (j.1 : ℝ) + 1 ≤ ((critIdx w).1 : ℝ) := by exact_mod_cast hge
      linarith [hIoo.1]
  have hidx_uniq : ∀ p : CappedInterior U, IsCriticalPt 5 (st_self.F ∘ Subtype.val) p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, st_self.F (φ'.symm y).1 = st_self.F p.1 + morseQuad k' 5 y) →
        k' = (critIdx p).1 := fun p hp k' hk' φ' h1 h2 h3 h4 h5 => by
    have hp_c : p ∈ critSet := by rw [← st_self.crit_eq]; exact hp
    obtain ⟨k₀, hk₀5, huniq, _⟩ := morse_critical_point_chart_and_index st_self.g_sm st_self.g_morse p hp
    obtain ⟨φ₀, hp0, hφ0p, hφ0_sm, hφ0s_sm, hquad0⟩ := st_self.chart_ex p hp_c
    have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
    have h2_eq := huniq (critIdx p).1 (Nat.le_of_lt_succ (critIdx p).2) φ₀ hp0 hφ0p
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  -- 6 closed layers & `IsClosedEmbedding` of `M_{5/2}`
  let layer : Fin 6 → Set (CappedCylinder U) := fun k =>
    if k.1 = 0 then {w | st_self.F w ≤ 1 / 2}
    else if k.1 = 5 then {w | 9 / 2 ≤ st_self.F w}
    else {w | (k.1 : ℝ) - 1 / 2 ≤ st_self.F w ∧ st_self.F w ≤ (k.1 : ℝ) + 1 / 2}
  have hlayer_closed : ∀ k : Fin 6, IsClosed (layer k) := by
    intro k; fin_cases k
    · exact isClosed_le st_self.F_cont continuous_const
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact (isClosed_le continuous_const st_self.F_cont).inter (isClosed_le st_self.F_cont continuous_const)
    · exact isClosed_le continuous_const st_self.F_cont
  have hlayer_cover : (⋃ k : Fin 6, layer k) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : st_self.F w ≤ 1 / 2
    · exact ⟨⟨0, by omega⟩, by simpa [layer] using h0⟩
    · by_cases h1 : st_self.F w ≤ 3 / 2
      · exact ⟨⟨1, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h1⟩⟩
      · by_cases h2 : st_self.F w ≤ 5 / 2
        · exact ⟨⟨2, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h2⟩⟩
        · by_cases h3 : st_self.F w ≤ 7 / 2
          · exact ⟨⟨3, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h3⟩⟩
          · by_cases h4 : st_self.F w ≤ 9 / 2
            · exact ⟨⟨4, by omega⟩, by simp only [layer]; norm_num; exact ⟨by linarith, h4⟩⟩
            · exact ⟨⟨5, by omega⟩, by simp only [layer]; norm_num; linarith⟩
  let midEmb : {w : CappedInterior U // st_self.F w.1 = 5 / 2} → CappedCylinder U := fun w => w.1.1
  have hmid_range : Set.range midEmb = st_self.F ⁻¹' {5 / 2} := by
    ext z; simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, midEmb]
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact hw
    · intro hz
      have hint : z ∈ CappedInterior U := by
        rw [cappedInterior_eq_compl_ends]
        rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
        · linarith [hFself_bot x]
        · linarith [hFself_top u]
      exact ⟨⟨⟨z, hint⟩, hz⟩, rfl⟩
  have hmid_closedEmb : Topology.IsClosedEmbedding midEmb := by
    refine ⟨⟨Topology.IsInducing.subtypeVal'.comp Topology.IsInducing.subtypeVal',
      Subtype.val_injective.comp Subtype.val_injective⟩, ?_⟩
    rw [hmid_range]; exact isClosed_singleton.preimage st_self.F_cont
  have hmid_iface : Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5) := by
    rw [hmid_range]
    intro z (hz : st_self.F z = 5 / 2)
    refine ⟨Or.inr ?_, Or.inl (Or.inl ?_)⟩
    · simp only [layer]; norm_num; constructor <;> linarith
    · simp only [layer]; norm_num; constructor <;> linarith
  obtain ⟨htrap_Icc, htrap_Iic⟩ :=
    wall_trapping_3slab_of_alternatingSigns hr_int hslab_mono hδ_pos st_self.X_walls
  exact ⟨r_sm, slabCut, δ_wall, st_self.F, st_self.X, critIdx, layer,
    hr_cont, hr_int, hr_close, hr_prop, hslab_mono, hslab_Ioo, hslab_step,
    fun k => isCompact_slab_of_tendsto_atTop hr_cont hr_prop (slabCut k) (slabCut (k + 1)),
    fun k => isCompact_sublevel_of_tendsto_atTop hr_cont hr_prop (slabCut k),
    fun k => ⟨hδ_pos k, hδ_le k⟩,
    st_self.F_cont, hFself_bot, hFself_top, st_self.F_int_bounds, st_self.g_sm, st_self.g_morse,
    fun k => (hcrit_fin k).subset fun w ⟨h1, h2⟩ => ⟨(Set.ext_iff.mp st_self.crit_eq w).mp h1, h2⟩,
    fun w hcw => hcrit_no_wall w ((Set.ext_iff.mp st_self.crit_eq w).mp hcw),
    hidx_uniq, hself_Ioo, hreg_five, hlayer_closed, hlayer_cover, hmid_closedEmb, hmid_iface,
    st_self.X_nn, st_self.X_pos, st_self.X_walls, htrap_Icc, htrap_Iic⟩

end WallTrappedSwapAndMoves

/-! ## Part 3 — Bounded-Spread Handle-Chain Complex (`spread ≤ s`, `s = 2`) & `Controlled5DHandleDecomp` Assembly -/

section BoundedSpreadHandleComplex

/-- Build a single spread-`≤ s` `ℤ`-linear boundary map `GradedFreeZ a →ₗ[ℤ] GradedFreeZ b` from
signed transverse descending/ascending sphere intersection counts `inc n i m j : ℤ` that vanish
whenever `(s : ℤ) < |(m : ℤ) - (n : ℤ)|` (matching `s = 2` for 3-slab wall trapping!). -/
def mkBoundedSpreadBoundary (s : ℕ) {a b : ℕ → ℕ}
    (inc : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ) :
    GradedFreeZ a →ₗ[ℤ] GradedFreeZ b :=
  mkGradedLinearMap fun n i =>
    ∑ m ∈ Finset.Icc (n - s) (n + s),
      DirectSum.of (fun k => Fin (b k) → ℤ) m (fun j => inc n i m j)

lemma mkBoundedSpreadBoundary_eval (s : ℕ) {a b : ℕ → ℕ}
    (inc : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ)
    (htrap : ∀ (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m)),
      (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc n i m j = 0)
    (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m)) :
    mkBoundedSpreadBoundary s inc (slabGen a n i) m j = inc n i m j := by
  unfold mkBoundedSpreadBoundary
  rw [mkGradedLinearMap_slabGen, DFinsupp.finsetSum_apply, Finset.sum_apply]
  by_cases hm : m ∈ Finset.Icc (n - s) (n + s)
  · rw [Finset.sum_eq_single m]
    · rw [DirectSum.of_eq_same]
    · intro k _ hkm
      rw [DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) k m _ hkm.symm, Pi.zero_apply]
    · intro hnot; exact False.elim (hnot hm)
  · rw [Finset.mem_Icc] at hm
    have hgt : (s : ℤ) < |(m : ℤ) - (n : ℤ)| := by
      rcases lt_or_ge m (n - s) with hlt | hge
      · have hneg : (m : ℤ) - (n : ℤ) < 0 := by omega
        rw [abs_of_neg hneg]; omega
      · have hgt' : n + s < m := by omega
        have hpos : 0 < (m : ℤ) - (n : ℤ) := by omega
        rw [abs_of_pos hpos]; omega
    rw [htrap n i m j hgt]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≠ m := fun h => hm (Finset.mem_Icc.mp (h ▸ hk))
    rw [DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) k m _ hkm.symm, Pi.zero_apply]

lemma hasSpread_mkBoundedSpreadBoundary (s : ℕ) {a b : ℕ → ℕ}
    (inc : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ) :
    HasSpread s (mkBoundedSpreadBoundary s inc) := by
  unfold mkBoundedSpreadBoundary
  refine hasSpread_mkGradedLinearMap _ fun n i m hm => ?_
  rw [DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hkm : k ≠ m := by
    intro h; subst h
    have hle : |(k : ℤ) - (n : ℤ)| ≤ (s : ℤ) := by rw [abs_le]; constructor <;> omega
    linarith
  exact DirectSum.of_eq_of_ne (β := fun r => Fin (b r) → ℤ) k m _ hkm.symm

/-- Boundary composition vanishing criterion at arbitrary spread `s : ℕ`: `∂_a ∘ ∂_b = 0` iff for
every generator `(n, i)` and target `(r, l)`, the finite spread-`s` incidence sum vanishes! -/
lemma mkBoundedSpreadBoundary_comp_eq_zero (s : ℕ) {a b c : ℕ → ℕ}
    (inc₁ : ∀ (m : ℕ), Fin (b m) → ∀ (r : ℕ), Fin (c r) → ℤ)
    (htrap₁ : ∀ (m : ℕ) (j : Fin (b m)) (r : ℕ) (l : Fin (c r)),
      (s : ℤ) < |(r : ℤ) - (m : ℤ)| → inc₁ m j r l = 0)
    (inc₂ : ∀ (n : ℕ), Fin (a n) → ∀ (m : ℕ), Fin (b m) → ℤ)
    (_htrap₂ : ∀ (n : ℕ) (i : Fin (a n)) (m : ℕ) (j : Fin (b m)),
      (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₂ n i m j = 0)
    (hcomp : ∀ (n : ℕ) (i : Fin (a n)) (r : ℕ) (l : Fin (c r)),
      (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (b m), inc₂ n i m j * inc₁ m j r l) = 0) :
    (mkBoundedSpreadBoundary s inc₁).comp (mkBoundedSpreadBoundary s inc₂) = 0 := by
  refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
  ext r l
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.zero_apply, Pi.zero_apply]
  unfold mkBoundedSpreadBoundary
  rw [mkGradedLinearMap_slabGen, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
  rw [← hcomp n i r l]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mkGradedLinearMap_of, DFinsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hev := mkBoundedSpreadBoundary_eval s inc₁ htrap₁ m j r l
  unfold mkBoundedSpreadBoundary at hev
  rw [mkGradedLinearMap_slabGen] at hev
  exact hev

/-- **Bounded-Spread Handle-Filtration Chain Complex (`mkBoundedSpreadHandleComplex`)**:
Generalizes `HandleHomologyAndSlides5D.mkChamberHandleComplex` to arbitrary spread `s : ℕ`,
constructing `Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ s` directly from signed transverse
descending/ascending sphere intersection counts `inc₁..inc₅` vanishing for `|m - n| > s`! -/
def mkBoundedSpreadHandleComplex (s : ℕ) {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ}
    (inc₁ : ∀ n, Fin (c₁ n) → ∀ m, Fin (c₀ m) → ℤ)
    (inc₂ : ∀ n, Fin (c₂ n) → ∀ m, Fin (c₁ m) → ℤ)
    (inc₃ : ∀ n, Fin (c₃ n) → ∀ m, Fin (c₂ m) → ℤ)
    (inc₄ : ∀ n, Fin (c₄ n) → ∀ m, Fin (c₃ m) → ℤ)
    (inc₅ : ∀ n, Fin (c₅ n) → ∀ m, Fin (c₄ m) → ℤ)
    (htrap₁ : ∀ (n : ℕ) (i : Fin (c₁ n)) (m : ℕ) (j : Fin (c₀ m)),
      (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₁ n i m j = 0)
    (htrap₂ : ∀ (n : ℕ) (i : Fin (c₂ n)) (m : ℕ) (j : Fin (c₁ m)),
      (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₂ n i m j = 0)
    (htrap₃ : ∀ (n : ℕ) (i : Fin (c₃ n)) (m : ℕ) (j : Fin (c₂ m)),
      (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₃ n i m j = 0)
    (htrap₄ : ∀ (n : ℕ) (i : Fin (c₄ n)) (m : ℕ) (j : Fin (c₃ m)),
      (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₄ n i m j = 0)
    (htrap₅ : ∀ (n : ℕ) (i : Fin (c₅ n)) (m : ℕ) (j : Fin (c₄ m)),
      (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₅ n i m j = 0)
    (hd₁₂ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (c₁ m), inc₂ n i m j * inc₁ m j r l) = 0)
    (hd₂₃ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (c₂ m), inc₃ n i m j * inc₂ m j r l) = 0)
    (hd₃₄ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (c₃ m), inc₄ n i m j * inc₃ m j r l) = 0)
    (hd₄₅ : ∀ n i r l, (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (c₄ m), inc₅ n i m j * inc₄ m j r l) = 0) :
    Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ s where
  d₁ := mkBoundedSpreadBoundary s inc₁
  d₂ := mkBoundedSpreadBoundary s inc₂
  d₃ := mkBoundedSpreadBoundary s inc₃
  d₄ := mkBoundedSpreadBoundary s inc₄
  d₅ := mkBoundedSpreadBoundary s inc₅
  d₁₂ := mkBoundedSpreadBoundary_comp_eq_zero s inc₁ htrap₁ inc₂ htrap₂ hd₁₂
  d₂₃ := mkBoundedSpreadBoundary_comp_eq_zero s inc₂ htrap₂ inc₃ htrap₃ hd₂₃
  d₃₄ := mkBoundedSpreadBoundary_comp_eq_zero s inc₃ htrap₃ inc₄ htrap₄ hd₃₄
  d₄₅ := mkBoundedSpreadBoundary_comp_eq_zero s inc₄ htrap₄ inc₅ htrap₅ hd₄₅
  spread_d₁ := hasSpread_mkBoundedSpreadBoundary s inc₁
  spread_d₂ := hasSpread_mkBoundedSpreadBoundary s inc₂
  spread_d₃ := hasSpread_mkBoundedSpreadBoundary s inc₃
  spread_d₄ := hasSpread_mkBoundedSpreadBoundary s inc₄
  spread_d₅ := hasSpread_mkBoundedSpreadBoundary s inc₅

/-- Specialization of `mkBoundedSpreadHandleComplex` to **`s = 2`** (exact spread matching compact
3-slab wall-trapped Morse trajectory blocks `|m - n| ≤ 2`!). -/
abbrev mkSpreadTwoHandleComplex {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} :=
  @mkBoundedSpreadHandleComplex 2 c₀ c₁ c₂ c₃ c₄ c₅

/-- Combining any spread-`s` `Controlled5DChainComplex` with `IsLocallyAcyclic5D C D` yields a
`Controlled5DContraction` at uniform spread `4 * s + 5 * D` (for `s = 2`: `8 + 5 * D`)! -/
theorem exists_contraction_of_boundedSpreadComplex_localAcyclic
    {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {s D : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ s)
    (hAc : IsLocallyAcyclic5D C D) :
    Nonempty (Controlled5DContraction (C.castSpread (show s ≤ 4 * s + 5 * D by omega))) :=
  exists_controlled5DContraction_of_local_acyclicity C hAc

end BoundedSpreadHandleComplex

section WallTrappedHandleDecompAssembly

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Unconditional Wall-Trapped Self-Indexed 5D Morse Structure on `CappedCylinder U`**:
Bundles ALL geometric data produced unconditionally by `exists_wall_trapped_self_indexed_morse_on_cappedCylinder`
from ONLY `(P, U, hU, D, eU, δ)`. -/
structure WallTrappedSelfIndexedStructure
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4) (δ : ControlRadius) where
  Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ
  r_sm : CappedCylinder U → ℝ
  slabCut : ℕ → ℝ
  δ_wall : ℕ → ℝ
  F_self : CappedCylinder U → ℝ
  X_self : SmoothVectorField 5 (CappedInterior U)
  critIdx : CappedInterior U → Fin 6
  layer : Fin 6 → Set (CappedCylinder U)
  r_sm_continuous : Continuous r_sm
  r_sm_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ)
  r_sm_close : ∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8
  r_sm_proper : Tendsto r_sm (cocompact (CappedCylinder U)) atTop
  slabCut_strictMono : StrictMono slabCut
  slabCut_Ioo : ∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)
  slabCut_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)
  slab_compact : ∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Icc (slabCut k) (slabCut (k + 1)))
  sublevel_compact : ∀ k : ℕ, IsCompact (r_sm ⁻¹' Set.Iic (slabCut k))
  δ_wall_bounds : ∀ k : ℕ, 0 < δ_wall k ∧ δ_wall k ≤ 1 / 16
  F_self_continuous : Continuous F_self
  F_self_bot : ∀ x : P, F_self (cappedBottom U x) = -(1 / 2 : ℝ)
  F_self_top : ∀ u : U, F_self (cappedTop U u) = (11 / 2 : ℝ)
  F_self_int_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < F_self w.1 ∧ F_self w.1 < (11 / 2 : ℝ)
  F_self_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  F_self_isMorse : IsMorse 5 (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  crit_in_sublevel_finite : ∀ k : ℕ,
    {w : CappedInterior U | IsCriticalPt 5 (F_self ∘ Subtype.val) w ∧ r_sm w.1 ≤ slabCut k}.Finite
  crit_no_wall : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    ∀ k : ℕ, δ_wall k < |r_sm w.1 - slabCut k|
  critIdx_unique : ∀ p : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) p →
    ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
      p ∈ φ'.source → φ' p = 0 →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, F_self (φ'.symm y).1 = F_self p.1 + morseQuad k' 5 y) →
      k' = (critIdx p).1
  self_indexed : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    F_self w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4)
  regular_five_levels : ∀ (j : Fin 5) (w : CappedInterior U),
    F_self w.1 = (j.1 : ℝ) + 1 / 2 → ¬ IsCriticalPt 5 (F_self ∘ Subtype.val) w
  isClosed_layer : ∀ k : Fin 6, IsClosed (layer k)
  cover_layers : (⋃ k : Fin 6, layer k) = Set.univ
  isClosedEmbedding_midEmb : Topology.IsClosedEmbedding
    (fun w : {w : CappedInterior U // F_self w.1 = 5 / 2} => w.1.1)
  mid_in_interface : Set.range (fun w : {w : CappedInterior U // F_self w.1 = 5 / 2} => w.1.1) ⊆
    (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5)
  X_self_nn : ∀ w : CappedInterior U, 0 ≤ X_self.lieDeriv (F_self ∘ Subtype.val) w
  X_self_pos : ∀ w : CappedInterior U, 0 < X_self.lieDeriv (F_self ∘ Subtype.val) w ↔
    ¬ IsCriticalPt 5 (F_self ∘ Subtype.val) w
  X_self_walls : HasAlternatingWallSigns r_sm slabCut δ_wall true X_self
  X_self_trapping_Icc : ∀ (m : ℕ), 1 ≤ m → ∀ (γ : ℝ → CappedInterior U),
    (X_self.IsIntegralCurve γ Set.univ ∨ X_self.neg.IsIntegralCurve γ Set.univ) →
    r_sm (γ 0).1 ∈ Set.Icc (slabCut m) (slabCut (m + 1)) →
    ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ∈ Set.Icc (slabCut (m - 1)) (slabCut (m + 2))
  X_self_trapping_Iic : ∀ (m : ℕ) (γ : ℝ → CappedInterior U),
    (X_self.IsIntegralCurve γ Set.univ ∨ X_self.neg.IsIntegralCurve γ Set.univ) →
    r_sm (γ 0).1 ≤ slabCut (m + 1) →
    ∀ τ : ℝ, 0 ≤ τ → r_sm (γ τ).1 ≤ slabCut (m + 2)

/-- Per-slab critical points of index `j : Fin 6` in slab `k : ℕ`. -/
def WallTrappedSelfIndexedStructure.slabCritSet
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (j : Fin 6) : ℕ → Set (CappedInterior U)
  | 0 => {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧
      S.critIdx w = j ∧ S.r_sm w.1 ≤ S.slabCut 0}
  | n + 1 => {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧
      S.critIdx w = j ∧ S.slabCut n < S.r_sm w.1 ∧ S.r_sm w.1 ≤ S.slabCut (n + 1)}

omit [SecondCountableTopology P] in
lemma WallTrappedSelfIndexedStructure.slabCritSet_finite
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (j : Fin 6) (k : ℕ) :
    (S.slabCritSet j k).Finite := by
  cases k with
  | zero => exact (S.crit_in_sublevel_finite 0).subset fun w hw => ⟨hw.1, hw.2.2⟩
  | succ n => exact (S.crit_in_sublevel_finite (n + 1)).subset fun w hw => ⟨hw.1, hw.2.2.2⟩

/-- Concrete finite number of index-`j` Morse critical points in slab `k` of `S`. -/
def WallTrappedSelfIndexedStructure.slabCount
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (j : Fin 6) (k : ℕ) : ℕ :=
  (S.slabCritSet_finite j k).toFinset.card

/-- All five intermediate regular levels `1/2, 3/2, 5/2, 7/2, 9/2` of `S` are genuine smooth,
metrizable, second-countable 4-manifolds! -/
theorem WallTrappedSelfIndexedStructure.intermediate_level_smooth_4manifold
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (j : Fin 5) :
    let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = (j.1 : ℝ) + 1 / 2} :=
      regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_five_levels j)
    Nonempty (MetricSpace {w : CappedInterior U // S.F_self w.1 = (j.1 : ℝ) + 1 / 2}) ∧
      SecondCountableTopology {w : CappedInterior U // S.F_self w.1 = (j.1 : ℝ) + 1 / 2} ∧
      IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = (j.1 : ℝ) + 1 / 2} := by
  intro _
  exact ⟨⟨inferInstance⟩, inferInstance,
    (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_five_levels j)).1⟩

/-- **UNCONDITIONAL Existence of `WallTrappedSelfIndexedStructure hU D eU δ`**:
Constructs the complete Freedman–Quinn controlled wall-trapped self-indexed 5D Morse structure on
`CappedCylinder U` from ONLY `(P, U, hU, D, eU, δ)`! -/
theorem exists_wall_trapped_self_indexed_structure
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4) (δ : ControlRadius) :
    Nonempty (WallTrappedSelfIndexedStructure hU D eU δ) := by
  classical
  have hCtrl := exists_proper_control_map_cappedCylinder hU D eU δ
  let Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ :=
    { r := hCtrl.choose
      continuous_r := hCtrl.choose_spec.1
      proper_r := hCtrl.choose_spec.2.1
      track_H₀ := hCtrl.choose_spec.2.2.1
      track_H₁ := hCtrl.choose_spec.2.2.2.1
      loop_fill := hCtrl.choose_spec.2.2.2.2 }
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
    X_self_trapping_Iic := h30 }⟩

/-- **Complete `Controlled5DHandleDecomp` Assembly from `WallTrappedSelfIndexedStructure` at Arbitrary Spread `s`**:
Directly assembles `Controlled5DHandleDecomp (CappedCylinder U) P` with EXACT handle counts
`decomp.c_j = S.slabCount j` and uniform spread `4 * s + 5 * D_acyc` (specifically `8 + 5 * D_acyc`
at `s = 2`) from the unconditional wall-trapped self-indexed Morse structure `S`, spread-`s`
transverse intersection counts `inc₁..inc₅`, local acyclicity `IsLocallyAcyclic5D`, and folded
belt/attaching 2-spheres on the smooth regular middle level `M_{5/2}`! -/
def mkControlled5DHandleDecomp_of_wallTrappedSelfIndexed (s : ℕ)
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (inc₁ : ∀ n, Fin (S.slabCount 1 n) → ∀ m, Fin (S.slabCount 0 m) → ℤ)
    (inc₂ : ∀ n, Fin (S.slabCount 2 n) → ∀ m, Fin (S.slabCount 1 m) → ℤ)
    (inc₃ : ∀ n, Fin (S.slabCount 3 n) → ∀ m, Fin (S.slabCount 2 m) → ℤ)
    (inc₄ : ∀ n, Fin (S.slabCount 4 n) → ∀ m, Fin (S.slabCount 3 m) → ℤ)
    (inc₅ : ∀ n, Fin (S.slabCount 5 n) → ∀ m, Fin (S.slabCount 4 m) → ℤ)
    (htrap₁ : ∀ (n : ℕ) i (m : ℕ) j, (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₁ n i m j = 0)
    (htrap₂ : ∀ (n : ℕ) i (m : ℕ) j, (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₂ n i m j = 0)
    (htrap₃ : ∀ (n : ℕ) i (m : ℕ) j, (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₃ n i m j = 0)
    (htrap₄ : ∀ (n : ℕ) i (m : ℕ) j, (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₄ n i m j = 0)
    (htrap₅ : ∀ (n : ℕ) i (m : ℕ) j, (s : ℤ) < |(m : ℤ) - (n : ℤ)| → inc₅ n i m j = 0)
    (hcomp₁₂ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (S.slabCount 1 m), inc₂ n i m j * inc₁ m j r l) = 0)
    (hcomp₂₃ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (S.slabCount 2 m), inc₃ n i m j * inc₂ m j r l) = 0)
    (hcomp₃₄ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (S.slabCount 3 m), inc₄ n i m j * inc₃ m j r l) = 0)
    (hcomp₄₅ : ∀ n i r l,
      (∑ m ∈ Finset.Icc (n - s) (n + s), ∑ j : Fin (S.slabCount 4 m), inc₅ n i m j * inc₄ m j r l) = 0)
    (D_acyc : ℕ)
    (hAcyc : IsLocallyAcyclic5D
      (mkBoundedSpreadHandleComplex s inc₁ inc₂ inc₃ inc₄ inc₅
        htrap₁ htrap₂ htrap₃ htrap₄ htrap₅ hcomp₁₂ hcomp₂₃ hcomp₃₄ hcomp₄₅) D_acyc)
    (beltSphere : (Σ n : ℕ, Fin (foldedRank2 (S.slabCount 0) (S.slabCount 2) (S.slabCount 4) (4 * s + 5 * D_acyc) n)) →
      Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (attachingSphere : (Σ m : ℕ, Fin (foldedRank3 (S.slabCount 1) (S.slabCount 3) (S.slabCount 5) (4 * s + 5 * D_acyc) m)) →
      Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (hbelt_disj : Pairwise (Disjoint on beltSphere))
    (hbelt_lf : LocallyFinite beltSphere)
    (hatt_disj : Pairwise (Disjoint on attachingSphere))
    (hatt_lf : LocallyFinite attachingSphere) :
    { decomp : Controlled5DHandleDecomp (CappedCylinder U) P //
      decomp.c₀ = S.slabCount 0 ∧ decomp.c₁ = S.slabCount 1 ∧ decomp.c₂ = S.slabCount 2 ∧
      decomp.c₃ = S.slabCount 3 ∧ decomp.c₄ = S.slabCount 4 ∧ decomp.c₅ = S.slabCount 5 ∧
      decomp.spread = 4 * s + 5 * D_acyc } := by
  have hreg_mid : ∀ w : CappedInterior U, (S.F_self ∘ Subtype.val) w = 5 / 2 →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := fun w hw =>
    S.regular_five_levels ⟨2, by omega⟩ w (by change S.F_self w.1 = (2 : ℝ) + 1 / 2; change S.F_self w.1 = 5 / 2 at hw; linarith)
  let _ : ChartedSpace Euc4 {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
    regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int hreg_mid
  have hman : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // S.F_self w.1 = 5 / 2} :=
    (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int hreg_mid).1
  let C := mkBoundedSpreadHandleComplex s inc₁ inc₂ inc₃ inc₄ inc₅
    htrap₁ htrap₂ htrap₃ htrap₄ htrap₅ hcomp₁₂ hcomp₂₃ hcomp₃₄ hcomp₄₅
  let C' : Controlled5DChainComplex (S.slabCount 0) (S.slabCount 1) (S.slabCount 2)
      (S.slabCount 3) (S.slabCount 4) (S.slabCount 5) (4 * s + 5 * D_acyc) :=
    C.castSpread (by omega)
  let contr : Controlled5DContraction C' :=
    (exists_contraction_of_boundedSpreadComplex_localAcyclic C hAcyc).some
  exact ⟨{
    MiddleLevel := {w : CappedInterior U // S.F_self w.1 = 5 / 2}
    metricMiddle := inferInstance
    scMiddle := inferInstance
    chartedMiddle := regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int hreg_mid
    smoothMiddle := hman
    rW := S.Wctrl.r
    continuous_rW := S.Wctrl.continuous_r
    proper_rW := S.Wctrl.proper_r
    layer := S.layer
    isClosed_layer := S.isClosed_layer
    cover_layers := S.cover_layers
    midEmb := fun w => w.1.1
    isClosedEmbedding_midEmb := S.isClosedEmbedding_midEmb
    mid_in_interface := S.mid_in_interface
    c₀ := S.slabCount 0
    c₁ := S.slabCount 1
    c₂ := S.slabCount 2
    c₃ := S.slabCount 3
    c₄ := S.slabCount 4
    c₅ := S.slabCount 5
    spread := 4 * s + 5 * D_acyc
    chainComplex := C'
    contraction := contr
    beltSphere := beltSphere
    attachingSphere := attachingSphere
    belt_disjoint := hbelt_disj
    belt_locallyFinite := hbelt_lf
    attaching_disjoint := hatt_disj
    attaching_locallyFinite := hatt_lf },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Spread-`2` specialization (`|m - n| ≤ 2`, matching compact 3-slab wall trapping!) of
`mkControlled5DHandleDecomp_of_wallTrappedSelfIndexed`. -/
abbrev mkControlled5DHandleDecomp_spreadTwo_of_wallTrappedSelfIndexed
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) :=
  mkControlled5DHandleDecomp_of_wallTrappedSelfIndexed 2 S

end WallTrappedHandleDecompAssembly

end Poincare4DModern.Outer
