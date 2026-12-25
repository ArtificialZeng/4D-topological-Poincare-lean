import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundaryCollarAndPure23Assembly5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1B — Bounded-Spread 1/4-Handle Trading & Exact Same-Leveling in 5D

This module develops the **Uniform Bounded-Spread Trapping** framework for 5D controlled Morse
handle trading on `CappedCylinder U`:

1. **Part 1 — `BoundedSpreadMorseStructure5D`, Boundary Collars, Coercions & Spread-Preservation Lemmas**:
   - `IsPosCollinearCurve`: positive-scalar collinear curve predicate unifying forward, backward,
     normalized `(X.lieDeriv F)⁻¹ • X`, and cutoff `χ • X` trajectories.
   - `BoundedSpreadMorseStructure5D` & `BoundedSpreadBoundaryCollar5D`: replaces pointwise
     `HasAlternatingWallSigns` post-trading with uniform bounded-spread trajectory trapping
     `|r_sm (γ b) - r_sm (γ a)| ≤ R_spread`, with canonical coercions from
     `WallTrappedSelfIndexedStructure` (`R_spread = 4`) and `CappedBoundaryCollarData5D`.
   - `spread_of_gap_isolated_blocks`, `spread_of_height_band_edit`, `spread_of_two_height_bands_edit`:
     pure 1D real-analysis lemmas proving uniform spread preservation across pairwise-disjoint
     gap-isolated surgery blocks and height-band edits (independent of per-block handle multiplicity!).
   - `exists_boundedSpread_height_reparam_5d`: exact 1D height reparametrization preserving `X_self`,
     `R_spread`, Morse indices, and boundary collars.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Positive-Collinear Curves, `BoundedSpreadMorseStructure5D`, and Spread Lemmas -/

section PosCollinearCurves

/-- A curve `γ : ℝ → M` is positive-collinear with `X : SmoothVectorField 5 M` on `[a, b]` if it is
continuous on `[a, b]` and at every interior time `t ∈ (a, b)` its velocity is a strictly positive
scalar multiple of `X (γ t)` in every chart of the maximal atlas. -/
def IsPosCollinearCurve {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : SmoothVectorField 5 M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧
  ∀ t ∈ Set.Ioo a b, ∃ c : ℝ, 0 < c ∧
    ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, γ t ∈ e.source →
      HasDerivAt (fun τ => e (γ τ)) (c • chartVec e X.toFun (e (γ t))) t

lemma isPosCollinearCurve_of_isIntegralCurve {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hcurve : X.IsIntegralCurve γ (Set.Ioo a b)) :
    IsPosCollinearCurve X γ a b :=
  ⟨hcont, fun t ht => ⟨1, zero_lt_one, fun e he hsrc => by
    simpa only [one_smul] using hcurve.2 t ht e he hsrc⟩⟩

lemma isPosCollinearCurve_of_isIntegralCurve_univ {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hcurve : X.IsIntegralCurve γ Set.univ) :
    IsPosCollinearCurve X γ a b :=
  ⟨hcurve.1.mono (Set.subset_univ _), fun t _ => ⟨1, zero_lt_one, fun e he hsrc => by
    simpa only [one_smul] using hcurve.2 t (Set.mem_univ t) e he hsrc⟩⟩

lemma isPosCollinearCurve_mono {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b a' b' : ℝ}
    (hγ : IsPosCollinearCurve X γ a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPosCollinearCurve X γ a' b' :=
  ⟨hγ.1.mono (Set.Icc_subset_Icc ha hb),
   fun t ht => hγ.2 t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩⟩

lemma isPosCollinearCurve_congr_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X₁ X₂ : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurve X₁ γ a b)
    (heq : ∀ t ∈ Set.Ioo a b, X₁.toFun (γ t) = X₂.toFun (γ t)) :
    IsPosCollinearCurve X₂ γ a b := by
  refine ⟨hγ.1, fun t ht => ?_⟩
  obtain ⟨c, hc, hd⟩ := hγ.2 t ht
  refine ⟨c, hc, fun e he hsrc => ?_⟩
  have hcv : chartVec e X₁.toFun (e (γ t)) = chartVec e X₂.toFun (e (γ t)) := by
    unfold chartVec
    rw [e.left_inv hsrc, heq t ht]
  rw [← hcv]
  exact hd e he hsrc

lemma isPosCollinearCurve_of_collinear {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X Y : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurve Y γ a b)
    (hcol : ∀ t ∈ Set.Ioo a b, ∃ lam : ℝ, 0 < lam ∧ Y.toFun (γ t) = lam • X.toFun (γ t)) :
    IsPosCollinearCurve X γ a b := by
  refine ⟨hγ.1, fun t ht => ?_⟩
  obtain ⟨c, hc, hd⟩ := hγ.2 t ht
  obtain ⟨lam, hlam, hY⟩ := hcol t ht
  refine ⟨c * lam, mul_pos hc hlam, fun e he hsrc => ?_⟩
  have hcv : chartVec e Y.toFun (e (γ t)) = lam • chartVec e X.toFun (e (γ t)) := by
    unfold chartVec
    rw [e.left_inv hsrc, hY, map_smul, map_smul]
  rw [mul_smul, ← hcv]
  exact hd e he hsrc

lemma isPosCollinearCurve_neg_reverse {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurve X.neg γ a b) :
    IsPosCollinearCurve X (fun t => γ (a + b - t)) a b := by
  refine ⟨hγ.1.comp (continuous_const.sub continuous_id).continuousOn (fun t ht => ?_), fun t ht => ?_⟩
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · have ht' : a + b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨c, hc, hd⟩ := hγ.2 (a + b - t) ht'
    refine ⟨c, hc, fun e he hsrc => ?_⟩
    have hd_sub : HasDerivAt (fun τ : ℝ => a + b - τ) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (a + b)
    have hcomp := (hd e he hsrc).scomp t hd_sub
    have hcv_neg : chartVec e X.neg.toFun (e (γ (a + b - t))) =
        -chartVec e X.toFun (e (γ (a + b - t))) := by
      unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
      rw [e.left_inv hsrc, map_smul, map_smul, neg_one_smul]
    rw [hcv_neg, smul_neg, neg_one_smul, neg_neg] at hcomp
    exact hcomp

lemma isPosCollinearCurve_hasDerivAt_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurve X γ a b)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (fun τ => f (γ τ)) (c * X.lieDeriv f (γ t)) t := by
  obtain ⟨c, hc, hd⟩ := hγ.2 t ht
  let e := chartAt Euc5 (γ t)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas (γ t)
  have hsrc : γ t ∈ e.source := mem_chart_source Euc5 (γ t)
  have htgt : e (γ t) ∈ e.target := e.map_source hsrc
  have hfe_fd : HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e (γ t))) (e (γ t)) :=
    ((contDiffOn_comp_chart_symm le_rfl he hf).contDiffAt
      (e.open_target.mem_nhds htgt)).differentiableAt (by simp) |>.hasFDerivAt
  have hcomp := hfe_fd.comp_hasDerivAt t (hd e he hsrc)
  have hlie := X.lieDeriv_chart hf he htgt
  rw [e.left_inv hsrc] at hlie
  rw [map_smul, smul_eq_mul, ← hlie] at hcomp
  refine ⟨c, hc, hcomp.congr_of_eventuallyEq ?_⟩
  have hcontAt : ContinuousAt γ t :=
    (hγ.1.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hcontAt.eventually (e.open_source.mem_nhds hsrc)] with τ hτ
  simp only [Function.comp_apply, e.left_inv hτ]

lemma isPosCollinearCurve_monotoneOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPosCollinearCurve X γ a b)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f)
    (hnn : ∀ x : M, 0 ≤ X.lieDeriv f x) :
    MonotoneOn (fun t => f (γ t)) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hf.continuous.comp_continuousOn hγ.1) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨c, _, hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ hf ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨c, hc, hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ hf ht
    rw [hd.deriv]
    exact mul_nonneg hc.le (hnn (γ t))

end PosCollinearCurves

/-! ### Bounded-Spread Morse & Boundary-Collar Structures on `CappedCylinder U` -/

section BoundedSpreadStructures5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Uniform Bounded-Spread Self-Indexed 5D Morse Structure on `CappedCylinder U`**:
Retains all geometric, control, Morse, and self-indexing fields of `WallTrappedSelfIndexedStructure`,
replacing pointwise `HasAlternatingWallSigns` with the uniform bounded-spread trajectory-trapping
bound `|r_sm (γ b) - r_sm (γ a)| ≤ R_spread` along all positive-collinear curves of `X_self`
(which automatically covers forward, backward, normalized, and cutoff flows!). -/
structure BoundedSpreadMorseStructure5D
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4) (δ : ControlRadius) where
  Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ
  r_sm : CappedCylinder U → ℝ
  F_self : CappedCylinder U → ℝ
  X_self : SmoothVectorField 5 (CappedInterior U)
  critIdx : CappedInterior U → Fin 6
  R_spread : ℝ
  R_spread_pos : 0 < R_spread
  r_sm_continuous : Continuous r_sm
  r_sm_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ)
  r_sm_close : ∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8
  r_sm_proper : Tendsto r_sm (cocompact (CappedCylinder U)) atTop
  F_self_continuous : Continuous F_self
  F_self_bot : ∀ x : P, F_self (cappedBottom U x) = -(1 / 2 : ℝ)
  F_self_top : ∀ u : U, F_self (cappedTop U u) = (11 / 2 : ℝ)
  F_self_int_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < F_self w.1 ∧ F_self w.1 < (11 / 2 : ℝ)
  F_self_smooth_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  F_self_isMorse : IsMorse 5 (F_self ∘ Subtype.val : CappedInterior U → ℝ)
  crit_in_sublevel_finite : ∀ R : ℝ,
    {w : CappedInterior U | IsCriticalPt 5 (F_self ∘ Subtype.val) w ∧ r_sm w.1 ≤ R}.Finite
  critIdx_unique : ∀ p : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) p →
    ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
      p ∈ φ'.source → φ' p = 0 →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, F_self (φ'.symm y).1 = F_self p.1 + morseQuad k' 5 y) →
      k' = (critIdx p).1
  self_indexed : ∀ w : CappedInterior U, IsCriticalPt 5 (F_self ∘ Subtype.val) w →
    F_self w.1 ∈ Set.Ioo (((critIdx w).1 : ℝ) - 1 / 4) (((critIdx w).1 : ℝ) + 1 / 4)
  X_self_nn : ∀ w : CappedInterior U, 0 ≤ X_self.lieDeriv (F_self ∘ Subtype.val) w
  X_self_pos : ∀ w : CappedInterior U, 0 < X_self.lieDeriv (F_self ∘ Subtype.val) w ↔
    ¬ IsCriticalPt 5 (F_self ∘ Subtype.val) w
  X_self_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → CappedInterior U),
    IsPosCollinearCurve X_self γ a b →
    |r_sm (γ b).1 - r_sm (γ a).1| ≤ R_spread

/-- Natural boundary collar data on `BoundedSpreadMorseStructure5D` (exact mirror of
`CappedBoundaryCollarData5D`, preserved by all compactly supported interior edits). -/
structure BoundedSpreadBoundaryCollar5D
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : BoundedSpreadMorseStructure5D hU D eU δ) where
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

/-- Controlled path-connectivity of both ends `M₀ = P` and `M₁ = U` with respect to `S.r_sm`:
any two boundary points joined by a path in `CappedCylinder U` staying in `r_sm ∈ [a, b]` are
joined by a path inside that boundary end staying in `r_sm ∈ [a - C_end, b + C_end]`. -/
structure HasControlledEndPaths5D
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : BoundedSpreadMorseStructure5D hU D eU δ) (C_end : ℝ) : Prop where
  hC_pos : 0 < C_end
  hBot : ∀ (x₁ x₂ : P) (a b : ℝ) (γ : Path (cappedBottom U x₁) (cappedBottom U x₂)),
    (∀ t : unitInterval, a ≤ S.r_sm (γ t) ∧ S.r_sm (γ t) ≤ b) →
    ∃ α : Path x₁ x₂, ∀ t : unitInterval,
      a - C_end ≤ S.r_sm (cappedBottom U (α t)) ∧ S.r_sm (cappedBottom U (α t)) ≤ b + C_end
  hTop : ∀ (u₁ u₂ : U) (a b : ℝ) (γ : Path (cappedTop U u₁) (cappedTop U u₂)),
    (∀ t : unitInterval, a ≤ S.r_sm (γ t) ∧ S.r_sm (γ t) ≤ b) →
    ∃ α : Path u₁ u₂, ∀ t : unitInterval,
      a - C_end ≤ S.r_sm (cappedTop U (α t)) ∧ S.r_sm (cappedTop U (α t)) ≤ b + C_end

namespace BoundedSpreadMorseStructure5D

variable {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

omit [SecondCountableTopology P] in
lemma r_sm_gt_neg_eighth (S : BoundedSpreadMorseStructure5D hU D eU δ) (w : CappedCylinder U) :
    -(1 / 8 : ℝ) < S.r_sm w := by
  have h1 := (abs_lt.mp (S.r_sm_close w)).1
  have h2 : (0 : ℝ) ≤ (S.Wctrl.r w).1 := (S.Wctrl.r w).2
  linarith

omit [SecondCountableTopology P] in
lemma sublevel_compact (S : BoundedSpreadMorseStructure5D hU D eU δ) (R : ℝ) :
    IsCompact (S.r_sm ⁻¹' Set.Iic R) := by
  have hmem : S.r_sm ⁻¹' Set.Ioi R ∈ cocompact (CappedCylinder U) :=
    S.r_sm_proper.eventually (Filter.eventually_gt_atTop R)
  rw [Filter.mem_cocompact] at hmem
  rcases hmem with ⟨K, hK_cpt, hK_sub⟩
  refine hK_cpt.of_isClosed_subset (isClosed_Iic.preimage S.r_sm_continuous) ?_
  intro w hw
  by_contra hnotK
  have hgt : R < S.r_sm w := hK_sub hnotK
  exact not_lt.mpr hw hgt

omit [SecondCountableTopology P] in
lemma slab_compact (S : BoundedSpreadMorseStructure5D hU D eU δ) (A B : ℝ) :
    IsCompact (S.r_sm ⁻¹' Set.Icc A B) :=
  (S.sublevel_compact B).of_isClosed_subset (isClosed_Icc.preimage S.r_sm_continuous)
    (fun _ hw => hw.2)

omit [SecondCountableTopology P] in
lemma regular_five_levels (S : BoundedSpreadMorseStructure5D hU D eU δ) (j : Fin 5)
    (w : CappedInterior U) (hw : S.F_self w.1 = (j.1 : ℝ) + 1 / 2) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
  intro hcw
  have hIoo := S.self_indexed w hcw
  rw [hw] at hIoo
  have hle_or_ge : (S.critIdx w).1 ≤ j.1 ∨ j.1 + 1 ≤ (S.critIdx w).1 := by omega
  rcases hle_or_ge with hle | hge
  · have : ((S.critIdx w).1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle
    linarith [hIoo.2]
  · have : (j.1 : ℝ) + 1 ≤ ((S.critIdx w).1 : ℝ) := by exact_mod_cast hge
    linarith [hIoo.1]

omit [SecondCountableTopology P] in
lemma X_self_spread_neg (S : BoundedSpreadMorseStructure5D hU D eU δ)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurve S.X_self.neg γ a b) :
    |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ S.R_spread := by
  have hrev := isPosCollinearCurve_neg_reverse hγ
  have hsp := S.X_self_spread a b hab (fun t => γ (a + b - t)) hrev
  have h1 : a + b - b = a := by ring
  have h2 : a + b - a = b := by ring
  rw [h1, h2, abs_sub_comm] at hsp
  exact hsp

omit [SecondCountableTopology P] in
lemma mem_cappedInterior_of_F_Ioo (S : BoundedSpreadMorseStructure5D hU D eU δ)
    {w : CappedCylinder U} (hlo : -(1 / 2 : ℝ) < S.F_self w) (hhi : S.F_self w < 11 / 2) :
    w ∈ CappedInterior U := by
  rw [cappedInterior_eq_compl_ends]
  rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
  · linarith [S.F_self_bot x]
  · linarith [S.F_self_top u]

omit [SecondCountableTopology P] in
lemma compact_int_band_sublevel (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (R a b : ℝ) (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2) :
    IsCompact {w : CappedInterior U | S.r_sm w.1 ≤ R ∧ a ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ b} := by
  let K_cyl : Set (CappedCylinder U) :=
    S.r_sm ⁻¹' Set.Iic R ∩ {z | a ≤ S.F_self z ∧ S.F_self z ≤ b}
  have hKcyl_cpt : IsCompact K_cyl :=
    (S.sublevel_compact R).inter_right
      ((isClosed_le continuous_const S.F_self_continuous).inter
        (isClosed_le S.F_self_continuous continuous_const))
  have hsub : K_cyl ⊆ Set.range (Subtype.val : CappedInterior U → CappedCylinder U) := fun z hz =>
    ⟨⟨z, S.mem_cappedInterior_of_F_Ioo (lt_of_lt_of_le ha hz.2.1) (lt_of_le_of_lt hz.2.2 hb)⟩, rfl⟩
  have hEq : (Subtype.val : CappedInterior U → CappedCylinder U) ''
      {w : CappedInterior U | S.r_sm w.1 ≤ R ∧ a ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ b} = K_cyl := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw.1, hw.2.1, hw.2.2⟩
    · intro hz
      obtain ⟨w, rfl⟩ := hsub hz
      exact ⟨w, ⟨hz.1, hz.2.1, hz.2.2⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (by rwa [hEq])

/-- Intermediate smooth 4-manifold level `M_{j + 1/2} = {w ∈ CappedInterior U // F_self w = j + 1/2}`. -/
abbrev intermediateLevel (S : BoundedSpreadMorseStructure5D hU D eU δ) (j : Fin 5) :=
  {w : CappedInterior U // S.F_self w.1 = (j.1 : ℝ) + 1 / 2}

@[instance_reducible]
def intermediateLevelChartedSpace (S : BoundedSpreadMorseStructure5D hU D eU δ) (j : Fin 5) :
    ChartedSpace Euc4 (S.intermediateLevel j) :=
  regularLevelChartedSpace (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int (S.regular_five_levels j)

lemma intermediateLevel_isManifold (S : BoundedSpreadMorseStructure5D hU D eU δ) (j : Fin 5) :
    letI := S.intermediateLevelChartedSpace j
    IsManifold (𝓘(ℝ, Euc4)) ∞ (S.intermediateLevel j) :=
  (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int
    (S.regular_five_levels j)).1

omit [SecondCountableTopology P] in
lemma crit_countable (S : BoundedSpreadMorseStructure5D hU D eU δ) :
    {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}.Countable := by
  let f : ℕ → Set (CappedInterior U) :=
    fun n => {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.r_sm w.1 ≤ (n : ℝ)}
  have hcov : {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w} ⊆ ⋃ n : ℕ, f n := by
    intro w hw
    obtain ⟨n, hn⟩ := exists_nat_ge (S.r_sm w.1)
    exact Set.mem_iUnion.mpr ⟨n, hw, hn⟩
  have hunion : (⋃ n : ℕ, f n).Countable :=
    Set.countable_iUnion (t := f) fun n => (S.crit_in_sublevel_finite (n : ℝ)).countable
  exact hunion.mono hcov

end BoundedSpreadMorseStructure5D

/-! ### Canonical Coercions from `WallTrappedSelfIndexedStructure` & `CappedBoundaryCollarData5D` -/

/-- One-sided barrier lemma for continuous functions on `[0, T]` with strictly negative derivative
near `L`: if `g 0 < L`, then `g t < L` for all `t ∈ [0, T]`. -/
private lemma oneSided_upper_barrier_Icc {g : ℝ → ℝ} {T L η : ℝ} (_hT : 0 ≤ T) (hη : 0 < η)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_neg : ∀ t ∈ Set.Ioo 0 T, |g t - L| ≤ η → ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t)
    (h0 : g 0 < L) :
    ∀ t ∈ Set.Icc 0 T, g t < L := by
  intro t ht
  by_contra hge
  push Not at hge
  let A : Set ℝ := Set.Icc 0 T ∩ g ⁻¹' Set.Ici L
  have hA_cl : IsClosed A := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hA_cpt : IsCompact A := isCompact_Icc.of_isClosed_subset hA_cl Set.inter_subset_left
  obtain ⟨t₀, ht₀A, ht₀_min⟩ := hA_cpt.exists_isMinOn ⟨t, ht, hge⟩ continuousOn_id
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀A.1.1 fun hEq => by
    have : L ≤ g 0 := hEq ▸ ht₀A.2
    linarith
  have hgt₀_eq : g t₀ = L := by
    refine le_antisymm ?_ ht₀A.2
    by_contra hgt
    push Not at hgt
    have hcontWithin := (hg_cont t₀ ht₀A.1).eventually (Ioi_mem_nhds hgt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcontWithin
    rcases hcontWithin with ⟨r, hr_pos, hr⟩
    let s := max 0 (t₀ - r / 2)
    have hs_lt : s < t₀ := max_lt ht₀_pos (by linarith)
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨le_max_left _ _, le_trans hs_lt.le ht₀A.1.2⟩
    have hs_dist : dist s t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have : t₀ - r / 2 ≤ s := le_max_right _ _
      linarith
    have hgs : L < g s := hr hs_dist hs_Icc
    exact not_lt.mpr (ht₀_min ⟨hs_Icc, hgs.le⟩) hs_lt
  -- Near `t₀` on the left, `|g s - L| ≤ η`, so `g` has strictly negative derivative on `(t₁, t₀)`.
  have hnear := (hg_cont t₀ ht₀A.1).eventually
    (Metric.ball_mem_nhds (g t₀) hη)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  rcases hnear with ⟨r, hr_pos, hr⟩
  let t₁ : ℝ := max (t₀ / 2) (t₀ - r / 2)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀_pos) (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀_pos) (by linarith)
  have ht₁_Icc : t₁ ∈ Set.Icc 0 T := ⟨ht₁_pos.le, le_trans ht₁_lt.le ht₀A.1.2⟩
  have hgt₁_lt : g t₁ < L := by
    by_contra hge1; push Not at hge1
    exact not_lt.mpr (ht₀_min ⟨ht₁_Icc, hge1⟩) ht₁_lt
  have hsub_Icc : Set.Icc t₁ t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₁_pos.le ht₀A.1.2
  have hmvt := exists_hasDerivAt_eq_slope g (fun x => deriv g x) ht₁_lt (hg_cont.mono hsub_Icc) ?_
  · rcases hmvt with ⟨c, hc, hslope⟩
    have hc_Ioo : c ∈ Set.Ioo 0 T := ⟨lt_trans ht₁_pos hc.1, lt_of_lt_of_le hc.2 ht₀A.1.2⟩
    have hc_dist : dist c t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      have : t₀ - r / 2 ≤ t₁ := le_max_right _ _
      linarith [hc.1]
    have hgc_ball : |g c - L| ≤ η := by
      have hb := hr hc_dist (hsub_Icc ⟨hc.1.le, hc.2.le⟩)
      rw [Real.dist_eq, hgt₀_eq] at hb
      exact hb.le
    obtain ⟨d, hd_neg, hgd⟩ := hg_neg c hc_Ioo hgc_ball
    rw [hgd.deriv] at hslope
    have hpos_slope : 0 < (g t₀ - g t₁) / (t₀ - t₁) :=
      div_pos (by linarith [hgt₀_eq, hgt₁_lt]) (sub_pos.mpr ht₁_lt)
    linarith
  · intro c hc
    have hc_Ioo : c ∈ Set.Ioo 0 T := ⟨lt_trans ht₁_pos hc.1, lt_of_lt_of_le hc.2 ht₀A.1.2⟩
    have hc_dist : dist c t₀ < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      have : t₀ - r / 2 ≤ t₁ := le_max_right _ _
      linarith [hc.1]
    have hgc_ball : |g c - L| ≤ η := by
      have hb := hr hc_dist (hsub_Icc ⟨hc.1.le, hc.2.le⟩)
      rw [Real.dist_eq, hgt₀_eq] at hb
      exact hb.le
    obtain ⟨d, _, hgd⟩ := hg_neg c hc_Ioo hgc_ball
    rwa [hgd.deriv]

omit [SecondCountableTopology P] in
/-- Any positive-collinear curve of a wall-trapped vector field `X` with `HasAlternatingWallSigns`
has uniform `r_sm`-spread `≤ 4`! -/
theorem wallTrapped_posCollinear_spread_le_four
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurve S.X_self γ a b) :
    |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ 4 := by
  let g : ℝ → ℝ := fun t => S.r_sm (γ (a + t)).1
  have hg_cont : ContinuousOn g (Set.Icc 0 (b - a)) := by
    refine (S.r_sm_smooth_int.continuous.comp_continuousOn hγ.1).comp
      (continuous_const.add continuous_id).continuousOn ?_
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg_deriv : ∀ t ∈ Set.Ioo 0 (b - a), ∃ c : ℝ, 0 < c ∧
      HasDerivAt g (c * S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t))) t := by
    intro t ht
    have hat : a + t ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ S.r_sm_smooth_int hat
    refine ⟨c, hc, ?_⟩
    have hshift : HasDerivAt (fun τ : ℝ => a + τ) (1 : ℝ) t := (hasDerivAt_id t).const_add a
    have hcomp := hd.comp t hshift
    rw [mul_one] at hcomp
    exact hcomp
  have hright_barrier : ∀ k : ℕ, g 0 < S.slabCut (2 * k + 1) →
      g (b - a) < S.slabCut (2 * k + 1) := by
    intro k h0
    refine oneSided_upper_barrier_Icc (sub_nonneg.mpr hab) (S.δ_wall_bounds (2 * k + 1)).1 hg_cont ?_ h0
      (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    intro t ht hwal
    obtain ⟨c, hc, hd⟩ := hg_deriv t ht
    have hneg : S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t)) < 0 :=
      S.X_self_walls.2 k (γ (a + t)) hwal
    exact ⟨c * S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t)), mul_neg_of_pos_of_neg hc hneg, hd⟩
  have hleft_barrier : ∀ k : ℕ, S.slabCut (2 * k) < g 0 →
      S.slabCut (2 * k) < g (b - a) := by
    intro k h0
    have hneg_lt := oneSided_upper_barrier_Icc (g := fun t => -g t) (L := -S.slabCut (2 * k))
      (sub_nonneg.mpr hab) (S.δ_wall_bounds (2 * k)).1 hg_cont.neg ?_ (neg_lt_neg h0)
      (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    · linarith
    · intro t ht hwal
      obtain ⟨c, hc, hd⟩ := hg_deriv t ht
      have hwal' : |S.r_sm (γ (a + t)).1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) := by
        simpa [g, abs_sub_comm, sub_neg_eq_add, neg_add_eq_sub] using hwal
      have hpos : 0 < S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t)) :=
        S.X_self_walls.1 k (γ (a + t)) hwal'
      exact ⟨-(c * S.X_self.lieDeriv (S.r_sm ∘ Subtype.val) (γ (a + t))),
        neg_neg_of_pos (mul_pos hc hpos), hd.neg⟩
  have hex : ∃ m : ℕ, g 0 < S.slabCut (2 * m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (g 0)
    refine ⟨m, lt_trans hm ?_⟩
    have hI := (S.slabCut_Ioo (2 * m + 1)).1; push_cast at hI; linarith
  let m := Nat.find hex
  have hm_lt : g 0 < S.slabCut (2 * m + 1) := Nat.find_spec hex
  have hgb_lt : g (b - a) < S.slabCut (2 * m + 1) := hright_barrier m hm_lt
  have hga_eq : g 0 = S.r_sm (γ a).1 := by simp [g]
  have hgb_eq : g (b - a) = S.r_sm (γ b).1 := by simp [g, add_sub_cancel]
  rw [← hga_eq, ← hgb_eq]
  have hhi_bound : S.slabCut (2 * m + 1) < (2 * (m : ℝ) + 1) + 5 / 4 := by
    have := (S.slabCut_Ioo (2 * m + 1)).2; push_cast at this; linarith
  by_cases hm0 : m = 0
  · rw [hm0] at hhi_bound hm_lt hgb_lt
    have hlow_a : -(1 / 8 : ℝ) < g 0 := by
      rw [hga_eq]; linarith [(abs_lt.mp (S.r_sm_close (γ a).1)).1, (S.Wctrl.r (γ a).1).2]
    have hlow_b : -(1 / 8 : ℝ) < g (b - a) := by
      rw [hgb_eq]; linarith [(abs_lt.mp (S.r_sm_close (γ b).1)).1, (S.Wctrl.r (γ b).1).2]
    norm_num at hhi_bound
    rw [abs_le]; constructor <;> linarith
  · have hm1 : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.zero_lt_one
    have hge_prev : S.slabCut (2 * (m - 1) + 1) ≤ g 0 := not_lt.mp (Nat.find_min hex hm1)
    have hgt_even : S.slabCut (2 * (m - 1)) < g 0 :=
      lt_of_lt_of_le (S.slabCut_strictMono (by omega)) hge_prev
    have hgb_gt : S.slabCut (2 * (m - 1)) < g (b - a) := hleft_barrier (m - 1) hgt_even
    have hlo_bound : (2 * ((m - 1 : ℕ) : ℝ)) + 3 / 4 < S.slabCut (2 * (m - 1)) := by
      have := (S.slabCut_Ioo (2 * (m - 1))).1; push_cast at this; linarith
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hm0)
    rw [hm_cast] at hlo_bound
    rw [abs_le]; constructor <;> linarith

/-- Canonical coercion from `WallTrappedSelfIndexedStructure` to `BoundedSpreadMorseStructure5D`
with uniform spread `R_spread = 4`! -/
def WallTrappedSelfIndexedStructure.toBoundedSpread
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    BoundedSpreadMorseStructure5D hU D eU δ where
  Wctrl := S.Wctrl
  r_sm := S.r_sm
  F_self := S.F_self
  X_self := S.X_self
  critIdx := S.critIdx
  R_spread := 4
  R_spread_pos := by norm_num
  r_sm_continuous := S.r_sm_continuous
  r_sm_smooth_int := S.r_sm_smooth_int
  r_sm_close := S.r_sm_close
  r_sm_proper := S.r_sm_proper
  F_self_continuous := S.F_self_continuous
  F_self_bot := S.F_self_bot
  F_self_top := S.F_self_top
  F_self_int_bounds := S.F_self_int_bounds
  F_self_smooth_int := S.F_self_smooth_int
  F_self_isMorse := S.F_self_isMorse
  crit_in_sublevel_finite := fun R => by
    obtain ⟨k, hk⟩ := exists_nat_gt R
    refine (S.crit_in_sublevel_finite k).subset fun w hw => ⟨hw.1, le_trans hw.2 ?_⟩
    have hI := (S.slabCut_Ioo k).1; linarith
  critIdx_unique := S.critIdx_unique
  self_indexed := S.self_indexed
  X_self_nn := S.X_self_nn
  X_self_pos := S.X_self_pos
  X_self_spread := fun _ _ hab _ hγ => wallTrapped_posCollinear_spread_le_four S hab hγ

/-- Canonical coercion from `CappedBoundaryCollarData5D S` to
`BoundedSpreadBoundaryCollar5D S.toBoundedSpread`! -/
def CappedBoundaryCollarData5D.toBoundedSpread
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (C : CappedBoundaryCollarData5D S) :
    BoundedSpreadBoundaryCollar5D S.toBoundedSpread where
  V₀ := C.V₀
  V₁ := C.V₁
  β := C.β
  hV₀_open := C.hV₀_open
  hV₁_open := C.hV₁_open
  hV₀₁_disj := C.hV₀₁_disj
  hM₀_V₀ := C.hM₀_V₀
  hM₁_V₁ := C.hM₁_V₁
  hV₁_sub := C.hV₁_sub
  hβ_sm := C.hβ_sm
  hβ_bound := C.hβ_bound
  hF_collar := C.hF_collar
  hr_bot_indep := C.hr_bot_indep
  hr_top_indep := C.hr_top_indep
  hr_bot_sm := C.hr_bot_sm
  hr_top_sm := C.hr_top_sm

/-- Transfer `BoundedSpreadBoundaryCollar5D` across any locally finite family of compact interior
edits (identical `r_sm`, `F_self` agreeing outside `⋃ i, K i`). -/
def boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S)
    (S' : BoundedSpreadMorseStructure5D hU D eU δ)
    {ι : Type*} (K : ι → Set (CappedInterior U))
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (hr_eq : S'.r_sm = S.r_sm)
    (hF_out : ∀ z : CappedCylinder U,
      (∀ i, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) →
      S'.F_self z = S.F_self z) :
    BoundedSpreadBoundaryCollar5D S' := by
  let Z : Set (CappedCylinder U) := ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K i
  have hZ_cl : IsClosed Z :=
    hK_lf.isClosed_iUnion fun i => ((hK_cpt i).image continuous_subtype_val).isClosed
  have hM₀_compl : Set.range (cappedBottom U) ⊆ Zᶜ := by
    rintro _ ⟨x, rfl⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, w, _, hwEq⟩
    have h0 : (0 : ℝ) < (w.1.1.2 : ℝ) := w.2.1
    have hv : (w.1.1.2 : ℝ) = 0 := congrArg (fun z : CappedCylinder U => (z.1.2 : ℝ)) hwEq
    linarith
  have hM₁_compl : Set.range (cappedTop U) ⊆ Zᶜ := by
    rintro _ ⟨u, rfl⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, w, _, hwEq⟩
    have h1 : (w.1.1.2 : ℝ) < 1 := w.2.2
    have hv : (w.1.1.2 : ℝ) = 1 := congrArg (fun z : CappedCylinder U => (z.1.2 : ℝ)) hwEq
    linarith
  exact
    { V₀ := C.V₀ ∩ Zᶜ
      V₁ := C.V₁ ∩ Zᶜ
      β := C.β
      hV₀_open := C.hV₀_open.inter hZ_cl.isOpen_compl
      hV₁_open := C.hV₁_open.inter hZ_cl.isOpen_compl
      hV₀₁_disj := C.hV₀₁_disj.mono Set.inter_subset_left Set.inter_subset_left
      hM₀_V₀ := Set.subset_inter C.hM₀_V₀ hM₀_compl
      hM₁_V₁ := Set.subset_inter C.hM₁_V₁ hM₁_compl
      hV₁_sub := Set.inter_subset_left.trans C.hV₁_sub
      hβ_sm := C.hβ_sm
      hβ_bound := C.hβ_bound
      hF_collar := fun w hw => by
        have hwV : w ∈ C.V₀ ∪ C.V₁ := by rcases hw with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
        have hwZ : w ∉ Z := by rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        rw [hF_out w fun i hi => hwZ (Set.mem_iUnion.mpr ⟨i, hi⟩), hr_eq]
        exact C.hF_collar w hwV
      hr_bot_indep := fun w hw => by rw [hr_eq]; exact C.hr_bot_indep w hw.1
      hr_top_indep := fun w hw hu => by rw [hr_eq]; exact C.hr_top_indep w hw.1 hu
      hr_bot_sm := by rw [hr_eq]; exact C.hr_bot_sm
      hr_top_sm := by rw [hr_eq]; exact C.hr_top_sm }

/-- Transfer `BoundedSpreadBoundaryCollar5D` across any height-band interior edit
(`S'.F_self z = S.F_self z` outside `{a ≤ S.F_self z ≤ b}` for `-1/2 < a`, `b < 11/2`). -/
def boundedSpreadBoundaryCollar5D_of_height_band_edit
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S)
    (S' : BoundedSpreadMorseStructure5D hU D eU δ)
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2)
    (hr_eq : S'.r_sm = S.r_sm)
    (hF_out : ∀ z : CappedCylinder U, (S.F_self z < a ∨ b < S.F_self z) → S'.F_self z = S.F_self z) :
    BoundedSpreadBoundaryCollar5D S' where
  V₀ := C.V₀ ∩ {z | S.F_self z < a}
  V₁ := C.V₁ ∩ {z | b < S.F_self z}
  β := C.β
  hV₀_open := C.hV₀_open.inter (isOpen_lt S.F_self_continuous continuous_const)
  hV₁_open := C.hV₁_open.inter (isOpen_lt continuous_const S.F_self_continuous)
  hV₀₁_disj := C.hV₀₁_disj.mono Set.inter_subset_left Set.inter_subset_left
  hM₀_V₀ := Set.subset_inter C.hM₀_V₀ (by rintro _ ⟨x, rfl⟩; change S.F_self (cappedBottom U x) < a; rw [S.F_self_bot]; exact ha)
  hM₁_V₁ := Set.subset_inter C.hM₁_V₁ (by rintro _ ⟨u, rfl⟩; change b < S.F_self (cappedTop U u); rw [S.F_self_top]; exact hb)
  hV₁_sub := Set.inter_subset_left.trans C.hV₁_sub
  hβ_sm := C.hβ_sm
  hβ_bound := C.hβ_bound
  hF_collar := fun w hw => by
    rcases hw with ⟨hw0, hlt⟩ | ⟨hw1, hgt⟩
    · rw [hF_out w (Or.inl hlt), hr_eq]; exact C.hF_collar w (Or.inl hw0)
    · rw [hF_out w (Or.inr hgt), hr_eq]; exact C.hF_collar w (Or.inr hw1)
  hr_bot_indep := fun w hw => by rw [hr_eq]; exact C.hr_bot_indep w hw.1
  hr_top_indep := fun w hw hu => by rw [hr_eq]; exact C.hr_top_indep w hw.1 hu
  hr_bot_sm := by rw [hr_eq]; exact C.hr_bot_sm
  hr_top_sm := by rw [hr_eq]; exact C.hr_top_sm

/-- Master builder lifting ANY locally finite compact interior edit on `CappedInterior U` to a
complete `(BoundedSpreadMorseStructure5D, BoundedSpreadBoundaryCollar5D)` with identical `Wctrl`
and `r_sm`! -/
def mkBoundedSpreadMorseOfInteriorEdit_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C_col : BoundedSpreadBoundaryCollar5D S)
    {ι : Type*} (K : ι → Set (CappedInterior U))
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (g_new : CappedInterior U → ℝ)
    (X_new : SmoothVectorField 5 (CappedInterior U))
    (critIdx_new : CappedInterior U → Fin 6)
    (R_new : ℝ) (hR_pos : 0 < R_new)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_new)
    (hg_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → g_new w = S.F_self w.1)
    (hg_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < g_new w ∧ g_new w < 11 / 2)
    (hg_morse : IsMorse 5 g_new)
    (hcrit_fin : ∀ R : ℝ, {w : CappedInterior U | IsCriticalPt 5 g_new w ∧ S.r_sm w.1 ≤ R}.Finite)
    (hcritIdx_uniq : ∀ p : CappedInterior U, IsCriticalPt 5 g_new p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g_new (φ'.symm y) = g_new p + morseQuad k' 5 y) →
        k' = (critIdx_new p).1)
    (hself : ∀ w : CappedInterior U, IsCriticalPt 5 g_new w →
      g_new w ∈ Set.Ioo (((critIdx_new w).1 : ℝ) - 1 / 4) (((critIdx_new w).1 : ℝ) + 1 / 4))
    (hX_nn : ∀ w : CappedInterior U, 0 ≤ X_new.lieDeriv g_new w)
    (hX_pos : ∀ w : CappedInterior U, 0 < X_new.lieDeriv g_new w ↔ ¬ IsCriticalPt 5 g_new w)
    (hX_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → CappedInterior U),
      IsPosCollinearCurve X_new γ a b → |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ R_new) :
    { p : BoundedSpreadMorseStructure5D hU D eU δ ×
        Σ S' : BoundedSpreadMorseStructure5D hU D eU δ, BoundedSpreadBoundaryCollar5D S' //
      p.2.1 = p.1 ∧ p.1.Wctrl = S.Wctrl ∧ p.1.r_sm = S.r_sm ∧
      (p.1.F_self ∘ Subtype.val) = g_new ∧ p.1.X_self = X_new ∧
      p.1.critIdx = critIdx_new ∧ p.1.R_spread = R_new } := by
  let Z : Set (CappedCylinder U) := ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K i
  have hZ_cl : IsClosed Z :=
    hK_lf.isClosed_iUnion fun i => ((hK_cpt i).image continuous_subtype_val).isClosed
  let F_new : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then g_new ⟨z, hz⟩ else S.F_self z
  have hFnew_int : ∀ w : CappedInterior U, F_new w.1 = g_new w := fun w => by simp [F_new, w.2]
  have hFnew_comp : (F_new ∘ Subtype.val : CappedInterior U → ℝ) = g_new := funext hFnew_int
  have hFnew_out : ∀ z : CappedCylinder U,
      (∀ i, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) →
      F_new z = S.F_self z := fun z hz => by
    dsimp only [F_new]
    split_ifs with hint
    · exact hg_out ⟨z, hint⟩ fun i hi => hz i ⟨⟨z, hint⟩, hi, rfl⟩
    · rfl
  have hFnew_cont : Continuous F_new := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z ∈ CappedInterior U
    · have hcont_on : ContinuousOn F_new (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (CappedInterior U).domRestrict F_new = g_new := funext hFnew_int
        rw [hEq]; exact hg_sm.continuous
      exact hcont_on.continuousAt ((isOpen_cappedInterior U).mem_nhds hint)
    · have hnotZ : z ∉ Z := by
        intro hzZ; rcases Set.mem_iUnion.mp hzZ with ⟨i, w, _, hwEq⟩; exact hint (hwEq ▸ w.2)
      exact S.F_self_continuous.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Zᶜ, hZ_cl.isOpen_compl.mem_nhds hnotZ, fun y hy =>
          (hFnew_out y fun i hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)).symm⟩)
  have hFnew_bot : ∀ x : P, F_new (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := fun h => by
      have : (0 : ℝ) < (cappedBottom U x).1.2 := h.1; change (0 : ℝ) < 0 at this; exact lt_irrefl _ this
    rw [show F_new (cappedBottom U x) = S.F_self (cappedBottom U x) by simp [F_new, hnot], S.F_self_bot x]
  have hFnew_top : ∀ u : U, F_new (cappedTop U u) = (11 / 2 : ℝ) := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := fun h => by
      have : ((cappedTop U u).1.2 : ℝ) < 1 := h.2; change (1 : ℝ) < 1 at this; exact lt_irrefl _ this
    rw [show F_new (cappedTop U u) = S.F_self (cappedTop U u) by simp [F_new, hnot], S.F_self_top u]
  let S' : BoundedSpreadMorseStructure5D hU D eU δ := {
    Wctrl := S.Wctrl
    r_sm := S.r_sm
    F_self := F_new
    X_self := X_new
    critIdx := critIdx_new
    R_spread := R_new
    R_spread_pos := hR_pos
    r_sm_continuous := S.r_sm_continuous
    r_sm_smooth_int := S.r_sm_smooth_int
    r_sm_close := S.r_sm_close
    r_sm_proper := S.r_sm_proper
    F_self_continuous := hFnew_cont
    F_self_bot := hFnew_bot
    F_self_top := hFnew_top
    F_self_int_bounds := fun w => by rw [hFnew_int w]; exact hg_bounds w
    F_self_smooth_int := by rw [hFnew_comp]; exact hg_sm
    F_self_isMorse := by rw [hFnew_comp]; exact hg_morse
    crit_in_sublevel_finite := fun R => by rw [hFnew_comp]; exact hcrit_fin R
    critIdx_unique := fun p hp k' hk' φ' h1 h2 h3 h4 h5 => by
      rw [hFnew_comp] at hp
      exact hcritIdx_uniq p hp k' hk' φ' h1 h2 h3 h4
        (fun y hy => by simpa only [hFnew_int] using h5 y hy)
    self_indexed := fun w hcw => by rw [hFnew_comp] at hcw; rw [hFnew_int w]; exact hself w hcw
    X_self_nn := fun w => by rw [hFnew_comp]; exact hX_nn w
    X_self_pos := fun w => by rw [hFnew_comp]; exact hX_pos w
    X_self_spread := hX_spread }
  let C_col' : BoundedSpreadBoundaryCollar5D S' :=
    boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C_col S' K hK_cpt hK_lf rfl hFnew_out
  exact ⟨(S', ⟨S', C_col'⟩), rfl, rfl, rfl, hFnew_comp, rfl, rfl, rfl⟩

/-! ### Pure 1D Spread-Preservation Lemmas (Gap-Isolated Blocks & Disjoint Height Bands) -/

/-- **Gap-Isolated Block Spread Lemma (`spread_of_gap_isolated_blocks`)**:
If `X_old` has positive-collinear spread `≤ R` with respect to `r_sm`, and `X_new` agrees with
`X_old` outside a sequence of blocks `K m ⊆ {A m < r_sm < B m}` of uniform width `B m - A m ≤ L`
separated by gaps `B m + R < A (m + 1)`, then **no** positive-collinear curve of `X_new` can cross
any gap `[B m, A (m + 1)]`, so it visits at most ONE block `K m` and has uniform spread `≤ L + 2 * R`
(completely independent of how many handles or surgeries occur inside each block `K m`!). -/
theorem spread_of_gap_isolated_blocks
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm : M → ℝ} (hr_cont : Continuous r_sm)
    {X_old X_new : SmoothVectorField 5 M} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hXold_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → M),
      IsPosCollinearCurve X_old γ a b → |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {K : ℕ → Set M} {A B : ℕ → ℝ}
    (hAB_le : ∀ m, A m ≤ B m)
    (hAB_width : ∀ m, B m - A m ≤ L)
    (hAB_gap : ∀ m, B m + R < A (m + 1))
    (hK_sub : ∀ m, ∀ w ∈ K m, A m < r_sm w ∧ r_sm w < B m)
    (hX_out : ∀ w : M, (∀ m : ℕ, w ∉ K m) → X_new.toFun w = X_old.toFun w)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve X_new γ a b) :
    |r_sm (γ b) - r_sm (γ a)| ≤ L + 2 * R := by
  have hA_mono : StrictMono A := strictMono_nat_of_lt_succ fun m => by linarith [hAB_le m, hAB_gap m]
  have hB_mono : StrictMono B := strictMono_nat_of_lt_succ fun m => by linarith [hAB_le (m + 1), hAB_gap m]
  let h : ℝ → ℝ := fun t => r_sm (γ t)
  have hh_cont : ContinuousOn h (Set.Icc a b) := hr_cont.comp_continuousOn hγ.1
  -- Core sublemma: if `h` stays strictly inside `(B m, A (m + 1))` on `(s₁, s₂)`, then `|h s₂ - h s₁| ≤ R`.
  have hgap_inside : ∀ (m : ℕ) {s₁ s₂ : ℝ}, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      (∀ t ∈ Set.Ioo s₁ s₂, B m < h t ∧ h t < A (m + 1)) →
      |h s₂ - h s₁| ≤ R := by
    intro m s₁ s₂ ha1 h12 h2b hins
    have hγ_old : IsPosCollinearCurve X_old γ s₁ s₂ :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ ha1 h2b) fun t ht =>
        hX_out (γ t) fun j hj => by
          have hj_b := hK_sub j (γ t) hj
          have hti := hins t ht
          by_cases hjm : j ≤ m
          · have : B j ≤ B m := hB_mono.monotone hjm
            linarith [hj_b.2, hti.1]
          · have : A (m + 1) ≤ A j := hA_mono.monotone (by omega)
            linarith [hj_b.1, hti.2]
    exact hXold_spread s₁ s₂ h12 γ hγ_old
  -- No left-to-right gap crossing:
  have hno_lr : ∀ (m : ℕ) {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      h u ≤ B m → A (m + 1) ≤ h v → False := by
    intro m u v hu hv huv hhu hhv
    have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hh_uv : ContinuousOn h (Set.Icc u v) := hh_cont.mono hsub_uv
    let S₁ : Set ℝ := Set.Icc u v ∩ h ⁻¹' Set.Iic (B m)
    have hS₁_cpt : IsCompact S₁ :=
      isCompact_Icc.of_isClosed_subset (hh_uv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        Set.inter_subset_left
    obtain ⟨t₁, ht₁S, ht₁_max⟩ := hS₁_cpt.exists_isMaxOn ⟨u, ⟨le_rfl, huv⟩, hhu⟩ continuousOn_id
    have hsub_t1v : Set.Icc t₁ v ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_trans hu.1 ht₁S.1.1) hv.2
    have hh_t1v : ContinuousOn h (Set.Icc t₁ v) := hh_cont.mono hsub_t1v
    let S₂ : Set ℝ := Set.Icc t₁ v ∩ h ⁻¹' Set.Ici (A (m + 1))
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset (hh_t1v.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        Set.inter_subset_left
    obtain ⟨t₂, ht₂S, ht₂_min⟩ := hS₂_cpt.exists_isMinOn ⟨v, ⟨ht₁S.1.2, le_rfl⟩, hhv⟩ continuousOn_id
    have ht₁_le : h t₁ ≤ B m := ht₁S.2
    have ht₂_ge : A (m + 1) ≤ h t₂ := ht₂S.2
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂S.1.1 fun hEq => by
      rw [← hEq] at ht₂_ge; linarith [hAB_gap m]
    have hins : ∀ t ∈ Set.Ioo t₁ t₂, B m < h t ∧ h t < A (m + 1) := fun t ht => by
      constructor
      · by_contra hle; push Not at hle
        exact not_lt.mpr (ht₁_max ⟨⟨le_trans ht₁S.1.1 ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hle⟩) ht.1
      · by_contra hge; push Not at hge
        exact not_lt.mpr (ht₂_min ⟨⟨ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hge⟩) ht.2
    have hsp := hgap_inside m (le_trans hu.1 ht₁S.1.1) ht₁_lt_t₂.le (le_trans ht₂S.1.2 hv.2) hins
    have hdiff : A (m + 1) - B m ≤ |h t₂ - h t₁| := le_trans (by linarith) (le_abs_self _)
    linarith [hAB_gap m]
  -- No right-to-left gap crossing:
  have hno_rl : ∀ (m : ℕ) {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      A (m + 1) ≤ h u → h v ≤ B m → False := by
    intro m u v hu hv huv hhu hhv
    have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hh_uv : ContinuousOn h (Set.Icc u v) := hh_cont.mono hsub_uv
    let S₁ : Set ℝ := Set.Icc u v ∩ h ⁻¹' Set.Ici (A (m + 1))
    have hS₁_cpt : IsCompact S₁ :=
      isCompact_Icc.of_isClosed_subset (hh_uv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        Set.inter_subset_left
    obtain ⟨t₁, ht₁S, ht₁_max⟩ := hS₁_cpt.exists_isMaxOn ⟨u, ⟨le_rfl, huv⟩, hhu⟩ continuousOn_id
    have hsub_t1v : Set.Icc t₁ v ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_trans hu.1 ht₁S.1.1) hv.2
    have hh_t1v : ContinuousOn h (Set.Icc t₁ v) := hh_cont.mono hsub_t1v
    let S₂ : Set ℝ := Set.Icc t₁ v ∩ h ⁻¹' Set.Iic (B m)
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset (hh_t1v.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        Set.inter_subset_left
    obtain ⟨t₂, ht₂S, ht₂_min⟩ := hS₂_cpt.exists_isMinOn ⟨v, ⟨ht₁S.1.2, le_rfl⟩, hhv⟩ continuousOn_id
    have ht₁_ge : A (m + 1) ≤ h t₁ := ht₁S.2
    have ht₂_le : h t₂ ≤ B m := ht₂S.2
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂S.1.1 fun hEq => by
      rw [← hEq] at ht₂_le; linarith [hAB_gap m]
    have hins : ∀ t ∈ Set.Ioo t₁ t₂, B m < h t ∧ h t < A (m + 1) := fun t ht => by
      constructor
      · by_contra hle; push Not at hle
        exact not_lt.mpr (ht₂_min ⟨⟨ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hle⟩) ht.2
      · by_contra hge; push Not at hge
        exact not_lt.mpr (ht₁_max ⟨⟨le_trans ht₁S.1.1 ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hge⟩) ht.1
    have hsp := hgap_inside m (le_trans hu.1 ht₁S.1.1) ht₁_lt_t₂.le (le_trans ht₂S.1.2 hv.2) hins
    have hdiff : A (m + 1) - B m ≤ |h t₂ - h t₁| := le_trans (by linarith) (neg_le_abs _)
    linarith [hAB_gap m]
  -- Now split on whether `γ` visits any block `K m` on `(a, b)`:
  by_cases hvis : ∃ m : ℕ, ∃ t ∈ Set.Ioo a b, γ t ∈ K m
  · rcases hvis with ⟨m, t₀, ht₀, hγt₀⟩
    -- `γ` cannot visit any `K j` with `j ≠ m` on `(a, b)`:
    have honly_m : ∀ j : ℕ, ∀ t ∈ Set.Ioo a b, γ t ∈ K j → j = m := by
      intro j t ht hγt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hhj : h t ≤ B (m - 1) := le_trans (hK_sub j (γ t) hγt).2.le (hB_mono.monotone (by omega))
        have hhm : A m ≤ h t₀ := (hK_sub m (γ t₀) hγt₀).1.le
        have hEqm : m - 1 + 1 = m := by omega
        rw [← hEqm] at hhm
        rcases le_total t t₀ with hle | hle
        · exact hno_lr (m - 1) ⟨ht.1.le, ht.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ hle hhj hhm
        · exact hno_rl (m - 1) ⟨ht₀.1.le, ht₀.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hle hhm hhj
      · have hhm : h t₀ ≤ B m := (hK_sub m (γ t₀) hγt₀).2.le
        have hhj : A (m + 1) ≤ h t := le_trans (hA_mono.monotone (by omega)) (hK_sub j (γ t) hγt).1.le
        rcases le_total t₀ t with hle | hle
        · exact hno_lr m ⟨ht₀.1.le, ht₀.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hle hhm hhj
        · exact hno_rl m ⟨ht.1.le, ht.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ hle hhj hhm
    let E : Set ℝ := Set.Icc a b ∩ h ⁻¹' Set.Icc (A m) (B m)
    have hE_cpt : IsCompact E :=
      isCompact_Icc.of_isClosed_subset (hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc)
        Set.inter_subset_left
    have ht₀E : t₀ ∈ E := ⟨⟨ht₀.1.le, ht₀.2.le⟩, (hK_sub m (γ t₀) hγt₀).1.le, (hK_sub m (γ t₀) hγt₀).2.le⟩
    obtain ⟨t_lo, htloE, htlo_min⟩ := hE_cpt.exists_isMinOn ⟨t₀, ht₀E⟩ continuousOn_id
    obtain ⟨t_hi, hthiE, hthi_max⟩ := hE_cpt.exists_isMaxOn ⟨t₀, ht₀E⟩ continuousOn_id
    have hlo_old : IsPosCollinearCurve X_old γ a t_lo :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ le_rfl htloE.1.2) fun t ht =>
        hX_out (γ t) fun j hj => by
          have ht_ab : t ∈ Set.Ioo a b := ⟨ht.1, lt_of_lt_of_le ht.2 htloE.1.2⟩
          have hjm := honly_m j t ht_ab hj
          subst hjm
          have hmem : t ∈ E := ⟨⟨ht_ab.1.le, ht_ab.2.le⟩, (hK_sub j (γ t) hj).1.le, (hK_sub j (γ t) hj).2.le⟩
          exact not_lt.mpr (htlo_min hmem) ht.2
    have hhi_old : IsPosCollinearCurve X_old γ t_hi b :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ hthiE.1.1 le_rfl) fun t ht =>
        hX_out (γ t) fun j hj => by
          have ht_ab : t ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hthiE.1.1 ht.1, ht.2⟩
          have hjm := honly_m j t ht_ab hj
          subst hjm
          have hmem : t ∈ E := ⟨⟨ht_ab.1.le, ht_ab.2.le⟩, (hK_sub j (γ t) hj).1.le, (hK_sub j (γ t) hj).2.le⟩
          exact not_lt.mpr (hthi_max hmem) ht.1
    have h1 : |h t_lo - h a| ≤ R := hXold_spread a t_lo htloE.1.1 γ hlo_old
    have h2 : |h t_hi - h t_lo| ≤ L := by
      rw [abs_le]; constructor <;> linarith [htloE.2.1, htloE.2.2, hthiE.2.1, hthiE.2.2, hAB_width m]
    have h3 : |h b - h t_hi| ≤ R := hXold_spread t_hi b hthiE.1.2 γ hhi_old
    calc |h b - h a| = |(h b - h t_hi) + (h t_hi - h t_lo) + (h t_lo - h a)| := by ring_nf
      _ ≤ |(h b - h t_hi) + (h t_hi - h t_lo)| + |h t_lo - h a| := abs_add_le _ _
      _ ≤ |h b - h t_hi| + |h t_hi - h t_lo| + |h t_lo - h a| := by linarith [abs_add_le (h b - h t_hi) (h t_hi - h t_lo)]
      _ ≤ R + L + R := by linarith
      _ = L + 2 * R := by ring
  · push Not at hvis
    have hγ_old : IsPosCollinearCurve X_old γ a b :=
      isPosCollinearCurve_congr_eq hγ fun t ht => hX_out (γ t) fun m hm => hvis m t ht hm
    linarith [hXold_spread a b hab γ hγ_old]

/-- **Single Height-Band Spread Lemma (`spread_of_height_band_edit`)**:
If `X_new` is gradient-like for `g_new` (`0 ≤ X_new.lieDeriv g_new`), agrees with `X_old` (spread `R`)
outside `{a_h < g_new < b_h}`, AND inside `{a_h < g_new < b_h}` every positive-collinear curve of
`X_new` has `r_sm`-spread `≤ R_band`, then GLOBALLY every positive-collinear curve of `X_new` has
spread `≤ R_band + 2 * R`! -/
theorem spread_of_height_band_edit
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm g_new : M → ℝ} (_hr_cont : Continuous r_sm)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_new)
    {X_old X_new : SmoothVectorField 5 M} {R R_band a_h b_h : ℝ} (hR : 0 ≤ R) (hRb : 0 ≤ R_band)
    (hXnew_nn : ∀ x : M, 0 ≤ X_new.lieDeriv g_new x)
    (hXold_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → M),
      IsPosCollinearCurve X_old γ a b → |r_sm (γ b) - r_sm (γ a)| ≤ R)
    (hX_out_band : ∀ x : M, (g_new x ≤ a_h ∨ b_h ≤ g_new x) → X_new.toFun x = X_old.toFun x)
    (hX_in_band : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → M),
      IsPosCollinearCurve X_new γ a b →
      (∀ t ∈ Set.Ioo a b, a_h < g_new (γ t) ∧ g_new (γ t) < b_h) →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_band)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve X_new γ a b) :
    |r_sm (γ b) - r_sm (γ a)| ≤ R_band + 2 * R := by
  have hmono : MonotoneOn (fun t => g_new (γ t)) (Set.Icc a b) :=
    isPosCollinearCurve_monotoneOn hγ hg_sm hXnew_nn
  have hfg_cont : ContinuousOn (fun t => g_new (γ t)) (Set.Icc a b) :=
    hg_sm.continuous.comp_continuousOn hγ.1
  by_cases hvis : ∃ t ∈ Set.Ioo a b, a_h < g_new (γ t) ∧ g_new (γ t) < b_h
  · rcases hvis with ⟨t₀, ht₀, hgt₀_lo, hgt₀_hi⟩
    let E : Set ℝ := Set.Icc a b ∩ (fun t => g_new (γ t)) ⁻¹' Set.Icc a_h b_h
    have hE_cpt : IsCompact E :=
      isCompact_Icc.of_isClosed_subset
        (hfg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc) Set.inter_subset_left
    have ht₀E : t₀ ∈ E := ⟨⟨ht₀.1.le, ht₀.2.le⟩, hgt₀_lo.le, hgt₀_hi.le⟩
    -- Take `t₁ := sup {t ∈ [a, b] | g_new (γ t) ≤ a_h}` (or `a`), and `t₂ := inf {t ∈ [a, b] | b_h ≤ g_new (γ t)}` (or `b`).
    have ht₁_ex : ∃ t₁ ∈ Set.Icc a t₀,
        (∀ t ∈ Set.Ioo a t₁, g_new (γ t) ≤ a_h) ∧
        (∀ t ∈ Set.Ioo t₁ b, a_h < g_new (γ t)) := by
      by_cases hle : g_new (γ a) ≤ a_h
      · let S₁ : Set ℝ := Set.Icc a b ∩ (fun t => g_new (γ t)) ⁻¹' Set.Iic a_h
        have hS₁_cpt : IsCompact S₁ :=
          isCompact_Icc.of_isClosed_subset
            (hfg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
        obtain ⟨t₁, ht₁S, ht₁_max⟩ := hS₁_cpt.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩, hle⟩ continuousOn_id
        have ht₁_le_t₀ : t₁ ≤ t₀ := by
          by_contra hgt; push Not at hgt
          have h1 : g_new (γ t₁) ≤ a_h := ht₁S.2
          have : g_new (γ t₀) ≤ g_new (γ t₁) := hmono ⟨ht₀.1.le, ht₀.2.le⟩ ht₁S.1 hgt.le
          linarith
        refine ⟨t₁, ⟨ht₁S.1.1, ht₁_le_t₀⟩, fun t ht => ?_, fun t ht => ?_⟩
        · exact le_trans (hmono ⟨ht.1.le, le_trans ht.2.le ht₁S.1.2⟩ ht₁S.1 ht.2.le) ht₁S.2
        · by_contra hle'; push Not at hle'
          exact not_lt.mpr (ht₁_max ⟨⟨le_trans ht₁S.1.1 ht.1.le, ht.2.le⟩, hle'⟩) ht.1
      · push Not at hle
        refine ⟨a, ⟨le_rfl, ht₀.1.le⟩, fun t ht => (not_lt.mpr ht.2.le ht.1).elim, fun t ht => ?_⟩
        exact lt_of_lt_of_le hle (hmono ⟨le_rfl, hab⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)
    have ht₂_ex : ∃ t₂ ∈ Set.Icc t₀ b,
        (∀ t ∈ Set.Ioo a t₂, g_new (γ t) < b_h) ∧
        (∀ t ∈ Set.Ioo t₂ b, b_h ≤ g_new (γ t)) := by
      by_cases hge : b_h ≤ g_new (γ b)
      · let S₂ : Set ℝ := Set.Icc a b ∩ (fun t => g_new (γ t)) ⁻¹' Set.Ici b_h
        have hS₂_cpt : IsCompact S₂ :=
          isCompact_Icc.of_isClosed_subset
            (hfg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
        obtain ⟨t₂, ht₂S, ht₂_min⟩ := hS₂_cpt.exists_isMinOn ⟨b, ⟨hab, le_rfl⟩, hge⟩ continuousOn_id
        have ht₀_le_t₂ : t₀ ≤ t₂ := by
          by_contra hgt; push Not at hgt
          have h2 : b_h ≤ g_new (γ t₂) := ht₂S.2
          have : g_new (γ t₂) ≤ g_new (γ t₀) := hmono ht₂S.1 ⟨ht₀.1.le, ht₀.2.le⟩ hgt.le
          linarith
        refine ⟨t₂, ⟨ht₀_le_t₂, ht₂S.1.2⟩, fun t ht => ?_, fun t ht => ?_⟩
        · by_contra hge'; push Not at hge'
          exact not_lt.mpr (ht₂_min ⟨⟨ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hge'⟩) ht.2
        · exact le_trans ht₂S.2 (hmono ht₂S.1 ⟨le_trans ht₂S.1.1 ht.1.le, ht.2.le⟩ ht.1.le)
      · push Not at hge
        refine ⟨b, ⟨ht₀.2.le, le_rfl⟩, fun t ht => ?_, fun t ht => (not_lt.mpr ht.2.le ht.1).elim⟩
        exact lt_of_le_of_lt (hmono ⟨ht.1.le, ht.2.le⟩ ⟨hab, le_rfl⟩ ht.2.le) hge
    obtain ⟨t₁, ht₁, hlo₁, hhi₁⟩ := ht₁_ex
    obtain ⟨t₂, ht₂, hlo₂, hhi₂⟩ := ht₂_ex
    have ht₁_le_t₂ : t₁ ≤ t₂ := le_trans ht₁.2 ht₂.1
    have ht₁_le_b : t₁ ≤ b := le_trans ht₁_le_t₂ ht₂.2
    have ha_le_t₂ : a ≤ t₂ := le_trans ht₁.1 ht₁_le_t₂
    have h1 : |r_sm (γ t₁) - r_sm (γ a)| ≤ R :=
      hXold_spread a t₁ ht₁.1 γ
        (isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ le_rfl ht₁_le_b)
          fun t ht => hX_out_band (γ t) (Or.inl (hlo₁ t ht)))
    have h2 : |r_sm (γ t₂) - r_sm (γ t₁)| ≤ R_band :=
      hX_in_band t₁ t₂ ht₁_le_t₂ γ (isPosCollinearCurve_mono hγ ht₁.1 ht₂.2)
        fun t ht => ⟨hhi₁ t ⟨ht.1, lt_of_lt_of_le ht.2 ht₂.2⟩, hlo₂ t ⟨lt_of_le_of_lt ht₁.1 ht.1, ht.2⟩⟩
    have h3 : |r_sm (γ b) - r_sm (γ t₂)| ≤ R :=
      hXold_spread t₂ b ht₂.2 γ
        (isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ ha_le_t₂ le_rfl)
          fun t ht => hX_out_band (γ t) (Or.inr (hhi₂ t ht)))
    calc |r_sm (γ b) - r_sm (γ a)|
        = |(r_sm (γ b) - r_sm (γ t₂)) + (r_sm (γ t₂) - r_sm (γ t₁)) + (r_sm (γ t₁) - r_sm (γ a))| := by ring_nf
      _ ≤ |(r_sm (γ b) - r_sm (γ t₂)) + (r_sm (γ t₂) - r_sm (γ t₁))| + |r_sm (γ t₁) - r_sm (γ a)| := abs_add_le _ _
      _ ≤ |r_sm (γ b) - r_sm (γ t₂)| + |r_sm (γ t₂) - r_sm (γ t₁)| + |r_sm (γ t₁) - r_sm (γ a)| := by
          linarith [abs_add_le (r_sm (γ b) - r_sm (γ t₂)) (r_sm (γ t₂) - r_sm (γ t₁))]
      _ ≤ R + R_band + R := by linarith
      _ = R_band + 2 * R := by ring
  · push Not at hvis
    have hγ_old : IsPosCollinearCurve X_old γ a b :=
      isPosCollinearCurve_congr_eq hγ fun t ht =>
        hX_out_band (γ t) (by
          by_cases hle : g_new (γ t) ≤ a_h
          · exact Or.inl hle
          · exact Or.inr (hvis t ht (not_le.mp hle)))
    linarith [hXold_spread a b hab γ hγ_old]

/-- **Height-Band + Gap-Isolated Blocks Corollary**:
Combining `spread_of_height_band_edit` and `spread_of_gap_isolated_blocks`: if `X_new` agrees with
`X_old` (spread `R`) outside `{a_h < g_new < b_h}` AND inside `{a_h < g_new < b_h}` agrees with
`X_old` outside gap-isolated blocks `K m ⊆ {A m < r_sm < B m}` (`B m - A m ≤ L`, `B m + R < A (m + 1)`),
then `X_new` has global spread `≤ L + 4 * R`! -/
theorem spread_of_height_band_gap_blocks
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm g_new : M → ℝ} (hr_cont : Continuous r_sm)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_new)
    {X_old X_new : SmoothVectorField 5 M} {R L a_h b_h : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hXnew_nn : ∀ x : M, 0 ≤ X_new.lieDeriv g_new x)
    (hXold_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → M),
      IsPosCollinearCurve X_old γ a b → |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {K : ℕ → Set M} {A B : ℕ → ℝ}
    (hAB_le : ∀ m, A m ≤ B m)
    (hAB_width : ∀ m, B m - A m ≤ L)
    (hAB_gap : ∀ m, B m + R < A (m + 1))
    (hK_sub : ∀ m, ∀ w ∈ K m, A m < r_sm w ∧ r_sm w < B m)
    (hX_out : ∀ x : M, (g_new x ≤ a_h ∨ b_h ≤ g_new x ∨ ∀ m : ℕ, x ∉ K m) →
      X_new.toFun x = X_old.toFun x)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve X_new γ a b) :
    |r_sm (γ b) - r_sm (γ a)| ≤ L + 4 * R := by
  have h1 := spread_of_height_band_edit (R := R) (R_band := L + 2 * R) hr_cont hg_sm hR (by linarith)
    hXnew_nn hXold_spread (fun x hx => hX_out x (by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inl h)))
    (fun s₁ s₂ h12 γ' hγ' _ =>
      spread_of_gap_isolated_blocks hr_cont hR hL hXold_spread hAB_le hAB_width hAB_gap hK_sub
        (fun w hw => hX_out w (Or.inr (Or.inr hw))) h12 hγ')
    hab hγ
  linarith

/-! ### Exact 1D Height Reparametrization on `BoundedSpreadMorseStructure5D` -/

/-- **1D Height Reparametrization (`exists_boundedSpread_height_reparam_5d`)**:
Post-composing `S.F_self` with ANY smooth strictly increasing `φ : ℝ → ℝ` equal to `id` outside
`(a, b) ⊆ (-1/2, 11/2)` preserves `X_self`, `R_spread`, `critIdx`, `IsMorse`, and
`BoundedSpreadBoundaryCollar5D` identically! -/
theorem exists_boundedSpread_height_reparam_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C_col : BoundedSpreadBoundaryCollar5D S)
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2)
    (φ : ℝ → ℝ) (hφ_sm : ContDiff ℝ ∞ φ)
    (hφ_deriv_pos : ∀ s : ℝ, 0 < deriv φ s)
    (hφ_out : ∀ s : ℝ, (s ≤ a ∨ b ≤ s) → φ s = s)
    (hφ_self : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      φ (S.F_self w.1) ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1 / 4) (((S.critIdx w).1 : ℝ) + 1 / 4)) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (_ : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.X_self = S.X_self ∧
      S'.critIdx = S.critIdx ∧ S'.R_spread = S.R_spread ∧
      S'.F_self = φ ∘ S.F_self ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) := by
  have hφ_strict : StrictMono φ :=
    strictMono_of_deriv_pos hφ_deriv_pos
  have hφ_bot : φ (-(1 / 2 : ℝ)) = -(1 / 2 : ℝ) := hφ_out _ (Or.inl ha.le)
  have hφ_top : φ (11 / 2 : ℝ) = 11 / 2 := hφ_out _ (Or.inr hb.le)
  let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
  let g' : CappedInterior U → ℝ := φ ∘ g
  have hg'_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g' := hφ_sm.contMDiff.comp S.F_self_smooth_int
  have hfd_φ : ∀ (s u : ℝ), fderiv ℝ φ s u = deriv φ s * u := fun s u => by
    have h1 := ((hφ_sm.differentiable (by simp) s).hasDerivAt.hasFDerivAt).fderiv
    rw [h1]
    simp [mul_comm]
  have hmfderivReal_g' : ∀ (w : CappedInterior U) (v : TangentSpace (𝓘(ℝ, Euc5)) w),
      mfderivReal 5 g' w v = deriv φ (g w) * mfderivReal 5 g w v := by
    intro w v
    unfold mfderivReal
    have h1 := mfderiv_comp w (hφ_sm.contMDiff.mdifferentiable (by simp) (g w))
      (S.F_self_smooth_int.mdifferentiable (by simp) w)
    change (tangentSpaceCastModel 𝓘(ℝ, ℝ) (g' w)) ((mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) (φ ∘ g) w) v) = _
    rw [h1, ContinuousLinearMap.comp_apply]
    have hmf_φ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (g w) = fderiv ℝ φ (g w) := by
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (g w) :=
        hφ_sm.contMDiff.mdifferentiable (by simp) (g w)
      ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (g w)) ((mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) g w) v) = _
    rw [hmf_φ]
    exact hfd_φ (g w) _
  have hcrit_iff : ∀ w : CappedInterior U, IsCriticalPt 5 g' w ↔ IsCriticalPt 5 g w := fun w => by
    rw [← mfderivReal_eq_zero_iff 5, ← mfderivReal_eq_zero_iff 5]
    constructor
    · intro h0
      ext v
      have hv := congrArg (fun L : TangentSpace (𝓘(ℝ, Euc5)) w →L[ℝ] ℝ => L v) h0
      simp only [zero_apply] at hv ⊢
      rw [hmfderivReal_g' w v] at hv
      exact (mul_eq_zero.mp hv).resolve_left (hφ_deriv_pos (g w)).ne'
    · intro h0
      ext v
      have hv := congrArg (fun L : TangentSpace (𝓘(ℝ, Euc5)) w →L[ℝ] ℝ => L v) h0
      simp only [zero_apply] at hv ⊢
      rw [hmfderivReal_g' w v, hv, mul_zero]
  have hlie_g' : ∀ w : CappedInterior U,
      S.X_self.lieDeriv g' w = deriv φ (g w) * S.X_self.lieDeriv g w := fun w =>
    hmfderivReal_g' w (S.X_self.toFun w)
  -- Nondegeneracy preservation via exact Hessian formula `D²(φ ∘ f)(0) = φ'(f 0) • D²f(0)` at critical points!
  have hMorse' : IsMorse 5 g' := by
    intro w _ hcw'
    have hcw : IsCriticalPt 5 g w := (hcrit_iff w).mp hcw'
    have hnd := (S.F_self_isMorse w (Set.mem_univ w) hcw).2
    refine ⟨hcw', ?_⟩
    let e := chartAt Euc5 w
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) :=
      IsManifold.chart_mem_maximalAtlas w
    have hw_src : w ∈ e.source := mem_chart_source Euc5 w
    have hgw_tgt : e w ∈ e.target := e.map_source hw_src
    have hl_sm : ContDiffAt ℝ ∞ (localRep 5 g w) (extChartAt (𝓘(ℝ, Euc5)) w w) :=
      (contDiffOn_comp_chart_symm le_rfl he_ma S.F_self_smooth_int).contDiffAt (e.open_target.mem_nhds hgw_tgt)
    have hzero : fderiv ℝ (localRep 5 g w) (extChartAt (𝓘(ℝ, Euc5)) w w) = 0 :=
      (isCriticalPt_iff_localRep (S.F_self_smooth_int.mdifferentiable (by simp) w)).mp hcw
    have hl'_eq : localRep 5 g' w = φ ∘ localRep 5 g w := rfl
    have hfderiv_loc : fderiv ℝ (localRep 5 g' w) =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) w w)]
        (fun y => deriv φ (localRep 5 g w y) • fderiv ℝ (localRep 5 g w) y) := by
      filter_upwards [e.open_target.mem_nhds hgw_tgt] with y hy
      have hdy : DifferentiableAt ℝ (localRep 5 g w) y :=
        ((contDiffOn_comp_chart_symm le_rfl he_ma S.F_self_smooth_int).contDiffAt
          (e.open_target.mem_nhds hy)).differentiableAt (by simp)
      have hdφ : DifferentiableAt ℝ φ (localRep 5 g w y) :=
        hφ_sm.differentiable (by simp) _
      rw [hl'_eq, fderiv_comp y hdφ hdy]
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
      exact hfd_φ (localRep 5 g w y) _
    have hhess_eq : fderiv ℝ (fderiv ℝ (localRep 5 g' w)) (extChartAt (𝓘(ℝ, Euc5)) w w) =
        deriv φ (g w) • fderiv ℝ (fderiv ℝ (localRep 5 g w)) (extChartAt (𝓘(ℝ, Euc5)) w w) := by
      rw [hfderiv_loc.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (fun y => deriv φ (localRep 5 g w y)) (extChartAt (𝓘(ℝ, Euc5)) w w) :=
        (((contDiff_infty_iff_deriv.mp hφ_sm).2.differentiable (by simp) _)).comp _
          (hl_sm.differentiableAt (by simp))
      have hd2 : DifferentiableAt ℝ (fderiv ℝ (localRep 5 g w)) (extChartAt (𝓘(ℝ, Euc5)) w w) :=
        ((hl_sm.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
      have hsm_fd := (hd1.hasFDerivAt.smul hd2.hasFDerivAt).fderiv
      change fderiv ℝ ((fun y => deriv φ (localRep 5 g w y)) • fderiv ℝ (localRep 5 g w))
        (extChartAt (𝓘(ℝ, Euc5)) w w) = _
      rw [hsm_fd, hzero, ContinuousLinearMap.smulRight_zero, add_zero]
      have heval : localRep 5 g w (extChartAt (𝓘(ℝ, Euc5)) w w) = g w := by
        change g (e.symm (e w)) = g w; rw [e.left_inv hw_src]
      rw [heval]
    rw [hhess_eq]
    have hpos : deriv φ (g w) ≠ 0 := (hφ_deriv_pos (g w)).ne'
    constructor
    · intro v₁ v₂ hEq
      apply hnd.1
      have hEq' : deriv φ (g w) • fderiv ℝ (fderiv ℝ (localRep 5 g w)) (extChartAt (𝓘(ℝ, Euc5)) w w) v₁ =
          deriv φ (g w) • fderiv ℝ (fderiv ℝ (localRep 5 g w)) (extChartAt (𝓘(ℝ, Euc5)) w w) v₂ := by
        simpa using hEq
      exact smul_right_injective _ hpos hEq'
    · intro L
      obtain ⟨v, hv⟩ := hnd.2 ((deriv φ (g w))⁻¹ • L)
      refine ⟨v, ?_⟩
      change deriv φ (g w) • fderiv ℝ (fderiv ℝ (localRep 5 g w)) (extChartAt (𝓘(ℝ, Euc5)) w w) v = L
      rw [hv, smul_inv_smul₀ hpos]
  -- Exact Sylvester inertia index preservation:
  have hcritIdx_uniq : ∀ p : CappedInterior U, IsCriticalPt 5 g' p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g' (φ'.symm y) = g' p + morseQuad k' 5 y) →
        k' = (S.critIdx p).1 := by
    intro p hcp' k' hk' φ' hp_src hφp hφ_sm' hφs_sm' hquad'
    have hcp : IsCriticalPt 5 g p := (hcrit_iff p).mp hcp'
    obtain ⟨k_g, hk_g, _, ψ, hp_ψsrc, hψp, hψ_sm, hψs_sm, hψ_quad, _⟩ :=
      morse_critical_point_chart_and_index (f := S.F_self) S.F_self_smooth_int S.F_self_isMorse p hcp
    have hkg_eq : k_g = (S.critIdx p).1 :=
      S.critIdx_unique p hcp k_g hk_g ψ hp_ψsrc hψp hψ_sm hψs_sm hψ_quad
    rw [← hkg_eq]
    -- Compare via `morse_index_unique_manifold` using rescaled chart `y ↦ √(deriv φ (g p))⁻¹ • y`?
    -- Actually, apply `φ⁻¹` locally around `g' p = φ (g p)` to `hquad'`!
    -- Even simpler: since `φ' (φ'.symm y) = y`, `g (φ'.symm y) = φ⁻¹ (φ (g p) + morseQuad k' 5 y)` has
    -- exact second derivative `(deriv φ (g p))⁻¹ • morseQuad k' 5`, and we can check index via Sylvester!
    -- Wait: let's construct a `C^1` Morse chart for `g` at `p` directly from `φ'` by radial rescaling!
    -- Wait: `g' (φ'.symm y) = φ (g p) + morseQuad k' 5 y`. Look at `S.critIdx_unique`: it asks for exact `morseQuad`.
    -- Better: compute the `C^1` coordinate change `u ↦ c(u) • u`? NO — `morse_index_unique_manifold` only needs
    -- two charts for the SAME function `g'`! Wait: does `g'` have a Morse chart of index `k_g`?!
    -- YES! Let `h := fun s => φ (g p + s) - φ (g p)` (smooth, `h 0 = 0`, `h' 0 = deriv φ (g p) > 0`).
    -- By Hadamard's lemma, `h s = s * q s` with `q : ℝ → ℝ` smooth, `q 0 = deriv φ (g p) > 0`!
    -- Then `ρ(s) := √(q s)` is smooth and `> 0` near `0`, and `y ↦ ρ (morseQuad k_g 5 y) • y` is a `C^∞`
    -- local diffeomorphism near `0` mapping `morseQuad k_g 5 y` to `ρ² * morseQuad k_g 5 y = h (morseQuad k_g 5 y)`!
    let c₀ : ℝ := deriv φ (g p)
    have hc₀_pos : 0 < c₀ := hφ_deriv_pos (g p)
    let q : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, deriv φ (g p + t * s)
    have hφ_d1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ_sm).2
    have hφ_d2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ_d1).2
    have hq_cont : Continuous q := by
      have hcont2 : Continuous (fun p' : ℝ × ℝ => deriv φ (g p + p'.2 * p'.1)) :=
        hφ_d1.continuous.comp (continuous_const.add (continuous_snd.mul continuous_fst))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
    have hq0 : q 0 = c₀ := by simp [q, c₀]
    have hq_mul : ∀ s : ℝ, s * q s = φ (g p + s) - φ (g p) := fun s => by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ => φ (g p + τ * s)) (deriv φ (g p + t * s) * s) t := fun t _ => by
        have h1 : HasDerivAt (fun τ : ℝ => g p + τ * s) s t := by
          simpa using ((hasDerivAt_id t).mul_const s).const_add (g p)
        exact ((hφ_sm.differentiable (by simp) _).hasDerivAt.comp t h1)
      have hint : IntervalIntegrable (fun t => deriv φ (g p + t * s) * s) MeasureTheory.volume 0 1 :=
        (hφ_d1.continuous.comp
          (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
          |>.intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [one_mul, zero_mul, add_zero] at hftc
      rw [intervalIntegral.integral_mul_const] at hftc
      linarith
    have hq_ev : ∀ᶠ s in 𝓝 (0 : ℝ), c₀ / 2 < q s :=
      hq_cont.continuousAt.eventually (Ioi_mem_nhds (by rw [hq0]; linarith))
    obtain ⟨ε_q, hεq_pos, hεq⟩ := Metric.eventually_nhds_iff.mp hq_ev
    have hq_c1 : ContDiff ℝ 1 q := by
      have hderiv_q : ∀ s : ℝ, HasDerivAt q (∫ t in (0 : ℝ)..1, t * deriv (deriv φ) (g p + t * s)) s := by
        intro s
        let F : ℝ → ℝ → ℝ := fun s' t => deriv φ (g p + t * s')
        let F' : ℝ → ℝ → ℝ := fun s' t => t * deriv (deriv φ) (g p + t * s')
        have hF_meas : ∀ᶠ s' in 𝓝 s, MeasureTheory.AEStronglyMeasurable (F s') (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
          Filter.Eventually.of_forall fun s' =>
            (hφ_d1.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
        have hF_int : IntervalIntegrable (F s) MeasureTheory.volume 0 1 :=
          (hφ_d1.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
        have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
          (continuous_id.mul (hφ_d2.continuous.comp (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable
        have hK_cpt : IsCompact (Metric.closedBall s 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          (isCompact_closedBall s 1).prod isCompact_Icc
        have hF'_cont2 : Continuous (fun p' : ℝ × ℝ => ‖F' p'.1 p'.2‖) :=
          (continuous_snd.mul (hφ_d2.continuous.comp (continuous_const.add (continuous_snd.mul continuous_fst)))).norm
        obtain ⟨M_b, hMb⟩ := hK_cpt.exists_bound_of_continuousOn hF'_cont2.continuousOn
        have hbound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
            ∀ s' ∈ Metric.ball s 1, ‖F' s' t‖ ≤ M_b :=
          Filter.Eventually.of_forall fun t ht s' hs' => by
            have hmem : (s', t) ∈ Metric.closedBall s 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
              ⟨Metric.ball_subset_closedBall hs', by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩⟩
            simpa [Real.norm_eq_abs, abs_norm] using hMb (s', t) hmem
        have hhasd : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
            ∀ s' ∈ Metric.ball s 1, HasDerivAt (fun x => F x t) (F' s' t) s' :=
          Filter.Eventually.of_forall fun t _ s' _ => by
            have h1 : HasDerivAt (fun x : ℝ => g p + t * x) t s' := by
              simpa using ((hasDerivAt_id s').const_mul t).const_add (g p)
            have h2 := (hφ_d1.differentiable (by simp) _).hasDerivAt.comp s' h1
            have h2' : HasDerivAt (fun x => F x t) (deriv (deriv φ) (g p + t * s') * t) s' := h2
            rwa [mul_comm] at h2'
        exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
          hF_meas hF_int hF'_meas hbound intervalIntegrable_const hhasd).2
      rw [contDiff_one_iff_deriv]
      refine ⟨fun s => (hderiv_q s).differentiableAt, ?_⟩
      have hEq : deriv q = fun s => ∫ t in (0 : ℝ)..1, t * deriv (deriv φ) (g p + t * s) :=
        funext fun s => (hderiv_q s).deriv
      rw [hEq]
      have hcont2 : Continuous (fun p' : ℝ × ℝ => p'.2 * deriv (deriv φ) (g p + p'.2 * p'.1)) :=
        continuous_snd.mul (hφ_d2.continuous.comp (continuous_const.add (continuous_snd.mul continuous_fst)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
    have hmq_sm : ContDiff ℝ ∞ (morseQuad k_g 5) := by
      unfold morseQuad
      exact (ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.pow 2)).neg.add
        (ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff.pow 2))
    have hmq0 : morseQuad k_g 5 0 = 0 := by simp [morseQuad]
    have hmq_smul : ∀ (r : ℝ) (y : Euc5), morseQuad k_g 5 (r • y) = r ^ 2 * morseQuad k_g 5 y := fun r y => by
      unfold morseQuad
      have h1 : ∀ s : Finset (Fin 5),
          ∑ i ∈ s, ((r • y) i) ^ 2 = r ^ 2 * ∑ i ∈ s, (y i) ^ 2 := fun s => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_pow]
      rw [h1, h1]; ring
    let α : Euc5 → Euc5 := fun y => Real.sqrt (q (morseQuad k_g 5 y)) • y
    have hmq_c1 : ContDiff ℝ 1 (morseQuad k_g 5) := hmq_sm.of_le (by simp)
    have hα_c1 : ContDiffAt ℝ 1 α 0 := by
      have hq_pos0 : q (morseQuad k_g 5 0) ≠ 0 := by rw [hmq0, hq0]; exact hc₀_pos.ne'
      exact ((ContDiffAt.sqrt (hq_c1.contDiffAt.comp 0 hmq_c1.contDiffAt) hq_pos0).smul contDiffAt_id)
    have hα_deriv0 : HasFDerivAt α (Real.sqrt c₀ • ContinuousLinearMap.id ℝ Euc5) 0 := by
      have hq_pos0 : q (morseQuad k_g 5 0) ≠ 0 := by rw [hmq0, hq0]; exact hc₀_pos.ne'
      have hsq_d : DifferentiableAt ℝ (fun y => Real.sqrt (q (morseQuad k_g 5 y))) 0 :=
        ((ContDiffAt.sqrt (hq_c1.contDiffAt.comp 0 hmq_c1.contDiffAt) hq_pos0).differentiableAt (by simp))
      have hsm := hsq_d.hasFDerivAt.smul (hasFDerivAt_id (0 : Euc5))
      simp only [hmq0, hq0, id_eq, ContinuousLinearMap.smulRight_zero, add_zero] at hsm
      exact hsm
    let L_α : Euc5 ≃L[ℝ] Euc5 :=
      { toFun := fun v => Real.sqrt c₀ • v
        invFun := fun v => (Real.sqrt c₀)⁻¹ • v
        map_add' := fun u v => smul_add _ u v
        map_smul' := fun r v => smul_comm _ r v
        left_inv := fun v => inv_smul_smul₀ (Real.sqrt_pos.mpr hc₀_pos).ne' v
        right_inv := fun v => smul_inv_smul₀ (Real.sqrt_pos.mpr hc₀_pos).ne' v
        continuous_toFun := continuous_const_smul _
        continuous_invFun := continuous_const_smul _ }
    have hLα_eq : L_α.toContinuousLinearMap = Real.sqrt c₀ • ContinuousLinearMap.id ℝ Euc5 := by
      ext v; rfl
    have hα_strict : HasStrictFDerivAt α L_α.toContinuousLinearMap 0 := by
      rw [hLα_eq]
      exact (hα_c1.hasStrictFDerivAt_fderiv (by simp)).congr_fderiv
        (hα_deriv0.unique (hα_c1.hasStrictFDerivAt_fderiv (by simp)).hasFDerivAt).symm
    have hα0 : α 0 = 0 := by simp [α]
    have hloc_ex : ∃ loc : OpenPartialHomeomorph Euc5 Euc5,
        (∀ y, loc y = α y) ∧ (0 : Euc5) ∈ loc.source ∧ ContDiffAt ℝ 1 loc.symm 0 := by
      refine ⟨hα_c1.toOpenPartialHomeomorph α hα_strict.hasFDerivAt (by simp),
        fun _ => rfl,
        hα_c1.mem_toOpenPartialHomeomorph_source hα_strict.hasFDerivAt (by simp), ?_⟩
      have h1 := hα_c1.to_localInverse hα_strict.hasFDerivAt (by simp)
      rwa [hα0] at h1
    obtain ⟨loc, hloc_eq, h0_src, hα_c1_loc⟩ := hloc_ex
    obtain ⟨U_f, hUf_nhds, hUf_c1⟩ := hα_c1.contDiffOn le_rfl (by simp)
    obtain ⟨U_b, hUb_nhds, hUb_c1⟩ := hα_c1_loc.contDiffOn le_rfl (by simp)
    obtain ⟨V_f, hVf_sub, hVf_open, h0_Vf⟩ := _root_.mem_nhds_iff.mp hUf_nhds
    obtain ⟨V_b, hVb_sub, hVb_open, h0_Vb⟩ := _root_.mem_nhds_iff.mp hUb_nhds
    let V_y : Set Euc5 :=
      ψ.target ∩ loc.source ∩ V_f ∩ (loc ⁻¹' V_b) ∩ (morseQuad k_g 5) ⁻¹' Metric.ball 0 ε_q
    have hVy_open : IsOpen V_y := by
      have hloc_pre : IsOpen (loc.source ∩ loc ⁻¹' V_b) :=
        loc.continuousOn.isOpen_inter_preimage loc.open_source hVb_open
      have hEq : V_y = ψ.target ∩ (loc.source ∩ loc ⁻¹' V_b) ∩ V_f ∩
          (morseQuad k_g 5) ⁻¹' Metric.ball 0 ε_q := by
        ext y
        exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨⟨⟨h1, ⟨h2, h4⟩⟩, h3⟩, h5⟩,
               fun ⟨⟨⟨h1, ⟨h2, h4⟩⟩, h3⟩, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
      rw [hEq]
      exact ((ψ.open_target.inter hloc_pre).inter hVf_open).inter
        (Metric.isOpen_ball.preimage hmq_sm.continuous)
    have h0_Vy : (0 : Euc5) ∈ V_y := by
      refine ⟨⟨⟨⟨by rw [← hψp]; exact ψ.map_source hp_ψsrc, h0_src⟩, h0_Vf⟩, ?_⟩, ?_⟩
      · change loc 0 ∈ V_b; rw [hloc_eq 0, hα0]; exact h0_Vb
      · change morseQuad k_g 5 0 ∈ Metric.ball (0 : ℝ) ε_q
        rw [hmq0]
        exact Metric.mem_ball_self hεq_pos
    have hloc'_ex : ∃ loc' : OpenPartialHomeomorph Euc5 Euc5,
        (∀ y, loc' y = loc y) ∧ (∀ z, loc'.symm z = loc.symm z) ∧
        loc'.source = loc.source ∩ V_y ∧
        loc'.target = loc.target ∩ loc.symm ⁻¹' V_y :=
      ⟨loc.restrOpen V_y hVy_open, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    obtain ⟨loc', hloc'_to, hloc'_symm, hloc'_src, hloc'_tgt⟩ := hloc'_ex
    have hloc'_fwd : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 loc' loc'.source := by
      rw [contMDiffOn_iff_contDiffOn]
      refine (hUf_c1.mono fun y hy => ?_).congr fun y _ => by rw [hloc'_to y, hloc_eq y]
      rw [hloc'_src] at hy; exact hVf_sub hy.2.1.1.2
    have hloc'_bwd : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 loc'.symm loc'.target := by
      rw [contMDiffOn_iff_contDiffOn]
      refine (hUb_c1.mono fun z hz => ?_).congr fun z _ => hloc'_symm z
      rw [hloc'_tgt] at hz
      have hmem : loc (loc.symm z) ∈ V_b := hz.2.1.2
      rw [loc.right_inv hz.1] at hmem
      exact hVb_sub hmem
    let χ : OpenPartialHomeomorph (CappedInterior U) Euc5 := ψ.trans loc'
    have hp_χsrc : p ∈ χ.source := by
      refine ⟨hp_ψsrc, ?_⟩
      change ψ p ∈ loc'.source
      rw [hψp, hloc'_src]
      exact ⟨h0_src, h0_Vy⟩
    have hχp : χ p = 0 := by change loc' (ψ p) = 0; rw [hψp, hloc'_to 0, hloc_eq 0]; exact hα0
    have hχ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 χ χ.source := by
      dsimp only [χ]
      rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source]
      exact hloc'_fwd.comp (hψ_sm.mono Set.inter_subset_left) (fun x hx => hx.2)
    have hχs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 χ.symm χ.target := by
      dsimp only [χ]
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_target]
      exact hψs_sm.comp (hloc'_bwd.mono Set.inter_subset_left) (fun z hz => hz.2)
    have hχ_quad : ∀ z ∈ χ.target, g' (χ.symm z) = g' p + morseQuad k_g 5 z := by
      intro z hz
      have hz' : z ∈ loc'.target ∧ loc'.symm z ∈ ψ.target := by
        simpa only [χ, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage] using hz
      have hz_loc' : z ∈ loc'.target := hz'.1
      rw [hloc'_tgt] at hz_loc'
      let y : Euc5 := loc.symm z
      have hy_tgt : y ∈ ψ.target := hz_loc'.2.1.1.1.1
      have hy_ball : morseQuad k_g 5 y ∈ Metric.ball (0 : ℝ) ε_q := hz_loc'.2.2
      have hqy_pos : 0 < q (morseQuad k_g 5 y) := by
        have h := hεq hy_ball
        linarith
      have hαy : α y = z := by
        rw [← hloc_eq y]; exact loc.right_inv hz_loc'.1
      have hmq_z : morseQuad k_g 5 z = q (morseQuad k_g 5 y) * morseQuad k_g 5 y := by
        rw [← hαy]
        dsimp only [α]
        rw [hmq_smul, Real.sq_sqrt hqy_pos.le]
      have hsymm_eq : χ.symm z = ψ.symm y := by
        dsimp only [χ]
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
          Function.comp_apply, hloc'_symm z]
      rw [hsymm_eq]
      change φ (g (ψ.symm y)) = φ (g p) + morseQuad k_g 5 z
      rw [show g (ψ.symm y) = g p + morseQuad k_g 5 y from hψ_quad y hy_tgt, hmq_z]
      have hm := hq_mul (morseQuad k_g 5 y)
      linarith
    obtain ⟨k_u, _, hku_uniq, _⟩ :=
      morse_critical_point_chart_and_index (f := φ ∘ S.F_self) hg'_sm hMorse' p hcp'
    have h1 := hku_uniq k' hk' φ' hp_src hφp hφ_sm' hφs_sm' hquad'
    have h2 := hku_uniq k_g hk_g χ hp_χsrc hχp hχ_sm hχs_sm hχ_quad
    omega
  let S' : BoundedSpreadMorseStructure5D hU D eU δ := {
    Wctrl := S.Wctrl
    r_sm := S.r_sm
    F_self := φ ∘ S.F_self
    X_self := S.X_self
    critIdx := S.critIdx
    R_spread := S.R_spread
    R_spread_pos := S.R_spread_pos
    r_sm_continuous := S.r_sm_continuous
    r_sm_smooth_int := S.r_sm_smooth_int
    r_sm_close := S.r_sm_close
    r_sm_proper := S.r_sm_proper
    F_self_continuous := hφ_sm.continuous.comp S.F_self_continuous
    F_self_bot := fun x => by change φ (S.F_self (cappedBottom U x)) = _; rw [S.F_self_bot x, hφ_bot]
    F_self_top := fun u => by change φ (S.F_self (cappedTop U u)) = _; rw [S.F_self_top u, hφ_top]
    F_self_int_bounds := fun w => by
      have hb' := S.F_self_int_bounds w
      exact ⟨by rw [← hφ_bot]; exact hφ_strict hb'.1, by rw [← hφ_top]; exact hφ_strict hb'.2⟩
    F_self_smooth_int := hg'_sm
    F_self_isMorse := hMorse'
    crit_in_sublevel_finite := fun R => by
      have hEq : {w : CappedInterior U | IsCriticalPt 5 g' w ∧ S.r_sm w.1 ≤ R} =
          {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ R} := by
        ext w; simp [hcrit_iff w]
      exact hEq ▸ S.crit_in_sublevel_finite R
    critIdx_unique := hcritIdx_uniq
    self_indexed := fun w hcw' => hφ_self w ((hcrit_iff w).mp hcw')
    X_self_nn := fun w => by
      change 0 ≤ S.X_self.lieDeriv g' w
      rw [hlie_g' w]; exact mul_nonneg (hφ_deriv_pos (g w)).le (S.X_self_nn w)
    X_self_pos := fun w => by
      change 0 < S.X_self.lieDeriv g' w ↔ ¬ IsCriticalPt 5 g' w
      rw [hlie_g' w, hcrit_iff w, mul_pos_iff_of_pos_left (hφ_deriv_pos (g w))]
      exact S.X_self_pos w
    X_self_spread := S.X_self_spread }
  let C_col' : BoundedSpreadBoundaryCollar5D S' :=
    boundedSpreadBoundaryCollar5D_of_height_band_edit C_col S' ha hb rfl
      fun z hz => by change φ (S.F_self z) = S.F_self z; exact hφ_out _ (by rcases hz with h | h; exact Or.inl h.le; exact Or.inr h.le)
  exact ⟨S', C_col', rfl, rfl, rfl, rfl, rfl, rfl, hcrit_iff⟩

end BoundedSpreadStructures5D

/-! ## Part 2 — Piecewise Coarse Wall Trapping, Regular Band Collars & Controlled End Paths -/

section BoundedSpreadRegularCollarsAndPiecewiseWalls5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-! ### Part 2A — `CoarseWallBand5D` & `PiecewiseWallTrapped5D` -/

/-- A coarse alternating wall-trapping structure on a single closed height band `[a_b, b_b]`:
a strictly increasing wall sequence `slabCut : ℕ → ℝ` with step in `[1/4, B_step]` and collar
half-widths `δ_wall k ∈ (0, 1/16]` on which `X` has strict alternating radial signs whenever
`a_b ≤ g w ≤ b_b`. -/
structure CoarseWallBand5D
    {U : Set P} (r_sm : CappedCylinder U → ℝ) (g : CappedInterior U → ℝ)
    (X : SmoothVectorField 5 (CappedInterior U)) where
  a_b : ℝ
  b_b : ℝ
  B_step : ℝ
  slabCut : ℕ → ℝ
  δ_wall : ℕ → ℝ
  s : Bool
  hB_pos : 0 < B_step
  hslab_zero : slabCut 0 ≤ B_step
  hslab_step_lo : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)
  hslab_step_hi : ∀ k : ℕ, slabCut (k + 1) ≤ slabCut k + B_step
  hδ_pos : ∀ k : ℕ, 0 < δ_wall k
  hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16
  heven : ∀ (k : ℕ) (w : CappedInterior U),
    a_b ≤ g w → g w ≤ b_b → |r_sm w.1 - slabCut (2 * k)| ≤ δ_wall (2 * k) →
    if s then 0 < X.lieDeriv (r_sm ∘ Subtype.val) w
    else X.lieDeriv (r_sm ∘ Subtype.val) w < 0
  hodd : ∀ (k : ℕ) (w : CappedInterior U),
    a_b ≤ g w → g w ≤ b_b → |r_sm w.1 - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) →
    if s then X.lieDeriv (r_sm ∘ Subtype.val) w < 0
    else 0 < X.lieDeriv (r_sm ∘ Subtype.val) w

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
lemma CoarseWallBand5D.slabCut_strictMono
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ}
    {X : SmoothVectorField 5 (CappedInterior U)}
    (B : CoarseWallBand5D r_sm g X) : StrictMono B.slabCut :=
  strictMono_nat_of_lt_succ fun k => by linarith [B.hslab_step_lo k]

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
lemma CoarseWallBand5D.slabCut_ge_quarter_mul
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ}
    {X : SmoothVectorField 5 (CappedInterior U)}
    (B : CoarseWallBand5D r_sm g X) (k : ℕ) :
    B.slabCut 0 + (k : ℝ) / 4 ≤ B.slabCut k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    linarith [B.hslab_step_lo k]

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Any positive-collinear curve of `X` staying inside `[B.a_b, B.b_b]` has `r_sm`-spread
bounded by `3 * B.B_step + 1 / 4`! -/
theorem CoarseWallBand5D.spread_on_band
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_gt : ∀ w : CappedCylinder U, -(1 / 8 : ℝ) < r_sm w)
    {X : SmoothVectorField 5 (CappedInterior U)}
    (B : CoarseWallBand5D r_sm g X)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurve X γ a b)
    (hband : ∀ t ∈ Set.Icc a b, B.a_b ≤ g (γ t) ∧ g (γ t) ≤ B.b_b) :
    |r_sm (γ b).1 - r_sm (γ a).1| ≤ 3 * B.B_step + 1 / 4 := by
  let h : ℝ → ℝ := fun t => r_sm (γ (a + t)).1
  have hh_cont : ContinuousOn h (Set.Icc 0 (b - a)) := by
    refine (hr_int.continuous.comp_continuousOn hγ.1).comp
      (continuous_const.add continuous_id).continuousOn ?_
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (b - a),
      ∃ c > 0, HasDerivAt h (c * X.lieDeriv (r_sm ∘ Subtype.val) (γ (a + t))) t := by
    intro t ht
    have hat : a + t ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc_pos, hd⟩ := isPosCollinearCurve_hasDerivAt_comp hγ hr_int hat
    have hshift : HasDerivAt (fun τ : ℝ => a + τ) 1 t := by
      simpa using (hasDerivAt_id t).const_add a
    have hcomp := hd.comp t hshift
    rw [mul_one] at hcomp
    exact ⟨c, hc_pos, hcomp⟩
  have hneg_bar : ∀ (j : ℕ),
      (∀ w : CappedInterior U, B.a_b ≤ g w → g w ≤ B.b_b →
        |r_sm w.1 - B.slabCut j| ≤ B.δ_wall j → X.lieDeriv (r_sm ∘ Subtype.val) w < 0) →
      r_sm (γ a).1 < B.slabCut j → r_sm (γ b).1 < B.slabCut j := by
    intro j hwall h0
    have hbar := oneSided_upper_barrier_Icc (g := h) (T := b - a) (L := B.slabCut j) (η := B.δ_wall j)
      (sub_nonneg.mpr hab) (B.hδ_pos j) hh_cont
      (fun t ht hnear => by
        obtain ⟨c, hc_pos, hdt⟩ := hderiv t ht
        have hband_t := hband (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact ⟨c * X.lieDeriv (r_sm ∘ Subtype.val) (γ (a + t)),
          mul_neg_of_pos_of_neg hc_pos (hwall _ hband_t.1 hband_t.2 hnear), hdt⟩)
      (by simpa [h] using h0)
    simpa [h, add_sub_cancel] using hbar (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
  have hpos_bar : ∀ (j : ℕ),
      (∀ w : CappedInterior U, B.a_b ≤ g w → g w ≤ B.b_b →
        |r_sm w.1 - B.slabCut j| ≤ B.δ_wall j → 0 < X.lieDeriv (r_sm ∘ Subtype.val) w) →
      B.slabCut j < r_sm (γ a).1 → B.slabCut j < r_sm (γ b).1 := by
    intro j hwall h0
    have hbar := oneSided_upper_barrier_Icc (g := fun t => -h t) (T := b - a) (L := -B.slabCut j)
      (η := B.δ_wall j) (sub_nonneg.mpr hab) (B.hδ_pos j) hh_cont.neg
      (fun t ht hnear => by
        obtain ⟨c, hc_pos, hdt⟩ := hderiv t ht
        have hnear' : |h t - B.slabCut j| ≤ B.δ_wall j := by
          have h1 : -h t - -B.slabCut j = -(h t - B.slabCut j) := by ring
          rwa [h1, abs_neg] at hnear
        have hband_t := hband (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact ⟨-(c * X.lieDeriv (r_sm ∘ Subtype.val) (γ (a + t))),
          neg_lt_zero.mpr (mul_pos hc_pos (hwall _ hband_t.1 hband_t.2 hnear')), hdt.neg⟩)
      (by change -r_sm (γ (a + 0)).1 < -B.slabCut j; rw [add_zero]; linarith)
    have hb := hbar (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    change -r_sm (γ (a + (b - a))).1 < -B.slabCut j at hb
    rw [add_sub_cancel] at hb
    linarith
  have hstep_le : ∀ k : ℕ, B.slabCut (k + 2) ≤ B.slabCut k + 2 * B.B_step := fun k => by
    linarith [B.hslab_step_hi k, B.hslab_step_hi (k + 1)]
  have hstep3_le : ∀ k : ℕ, B.slabCut (k + 3) ≤ B.slabCut k + 3 * B.B_step := fun k => by
    linarith [hstep_le k, B.hslab_step_hi (k + 2)]
  cases hs : B.s with
  | true =>
    have hex : ∃ m : ℕ, r_sm (γ a).1 < B.slabCut (2 * m + 1) := by
      obtain ⟨M, hM⟩ := exists_nat_gt (4 * (r_sm (γ a).1 - B.slabCut 0) + 1)
      refine ⟨M, ?_⟩
      have hge := B.slabCut_ge_quarter_mul (2 * M + 1)
      push_cast at hge; linarith
    let m : ℕ := Nat.find hex
    have hm_lt : r_sm (γ a).1 < B.slabCut (2 * m + 1) := Nat.find_spec hex
    have hhi_b : r_sm (γ b).1 < B.slabCut (2 * m + 1) :=
      hneg_bar (2 * m + 1) (fun w h1 h2 h3 => by have := B.hodd m w h1 h2 h3; simpa [hs] using this) hm_lt
    by_cases hm0 : m = 0
    · rw [hm0] at hm_lt hhi_b
      have h1 : B.slabCut 1 ≤ 2 * B.B_step := by linarith [B.hslab_zero, B.hslab_step_hi 0]
      have hga := hr_gt (γ a).1
      have hgb := hr_gt (γ b).1
      rw [abs_le]; constructor <;> linarith [B.hB_pos]
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hge : B.slabCut (2 * (m - 1) + 1) ≤ r_sm (γ a).1 := not_lt.mp (Nat.find_min hex (by omega))
      have hlo_a : B.slabCut (2 * (m - 1)) < r_sm (γ a).1 :=
        lt_of_lt_of_le (B.slabCut_strictMono (by omega)) hge
      have hlo_b : B.slabCut (2 * (m - 1)) < r_sm (γ b).1 :=
        hpos_bar (2 * (m - 1)) (fun w h1 h2 h3 => by have := B.heven (m - 1) w h1 h2 h3; simpa [hs] using this) hlo_a
      have hspan : B.slabCut (2 * m + 1) ≤ B.slabCut (2 * (m - 1)) + 3 * B.B_step := by
        have hEq : 2 * m + 1 = 2 * (m - 1) + 3 := by omega
        rw [hEq]; exact hstep3_le (2 * (m - 1))
      rw [abs_le]; constructor <;> linarith
  | false =>
    have hex : ∃ m : ℕ, r_sm (γ a).1 < B.slabCut (2 * m) := by
      obtain ⟨M, hM⟩ := exists_nat_gt (4 * (r_sm (γ a).1 - B.slabCut 0) + 1)
      refine ⟨M, ?_⟩
      have hge := B.slabCut_ge_quarter_mul (2 * M)
      push_cast at hge; linarith
    let m : ℕ := Nat.find hex
    have hm_lt : r_sm (γ a).1 < B.slabCut (2 * m) := Nat.find_spec hex
    have hhi_b : r_sm (γ b).1 < B.slabCut (2 * m) :=
      hneg_bar (2 * m) (fun w h1 h2 h3 => by have := B.heven m w h1 h2 h3; simpa [hs] using this) hm_lt
    cases hm_eq : m with
    | zero =>
      rw [hm_eq] at hm_lt hhi_b
      have h0 : B.slabCut 0 ≤ B.B_step := B.hslab_zero
      have hga := hr_gt (γ a).1
      have hgb := hr_gt (γ b).1
      rw [abs_le]; constructor <;> linarith [B.hB_pos]
    | succ m' =>
      cases hm_eq' : m' with
      | zero =>
        rw [hm_eq, hm_eq'] at hm_lt hhi_b
        have h2 : B.slabCut 2 ≤ 3 * B.B_step := by linarith [B.hslab_zero, hstep_le 0]
        have hga := hr_gt (γ a).1
        have hgb := hr_gt (γ b).1
        rw [abs_le]; constructor <;> linarith [B.hB_pos]
      | succ m'' =>
        have hlt_find : m'' + 1 < Nat.find hex := by
          have : Nat.find hex = m'' + 1 + 1 := by rw [← hm_eq', ← hm_eq]
          omega
        have hge : B.slabCut (2 * (m'' + 1)) ≤ r_sm (γ a).1 := not_lt.mp (Nat.find_min hex hlt_find)
        have hlo_a : B.slabCut (2 * m'' + 1) < r_sm (γ a).1 :=
          lt_of_lt_of_le (B.slabCut_strictMono (by omega)) hge
        have hlo_b : B.slabCut (2 * m'' + 1) < r_sm (γ b).1 :=
          hpos_bar (2 * m'' + 1) (fun w h1 h2 h3 => by have := B.hodd m'' w h1 h2 h3; simpa [hs] using this) hlo_a
        have hspan : B.slabCut (2 * (m'' + 1 + 1)) ≤ B.slabCut (2 * m'' + 1) + 3 * B.B_step := by
          have hEq : 2 * (m'' + 1 + 1) = (2 * m'' + 1) + 3 := by omega
          rw [hEq]; exact hstep3_le (2 * m'' + 1)
        rw [hm_eq, hm_eq'] at hm_lt hhi_b
        rw [abs_le]; constructor <;> linarith

/-- **Piecewise Coarse Wall Trapping (`PiecewiseWallTrapped5D`)**:
A finite partition `-(1/2) = cut 0 < cut 1 < ... < cut m = 11/2` of `[-1/2, 11/2]` such that on
each closed band `[cut i, cut (i+1)]`, `S.X_self` has coarse alternating wall trapping (and no
critical point lies on any wall collar of any band containing it).
This is an OPEN condition preserved under small perturbations, Morse-ball alignments, gap-isolated
block surgeries (by passing to surviving alternating wall subsequences), height reparametrizations,
and upside-down flips! -/
structure PiecewiseWallTrapped5D
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) where
  m : ℕ
  hm_pos : 0 < m
  cut : Fin (m + 1) → ℝ
  hcut_zero : cut ⟨0, Nat.zero_lt_succ m⟩ = -(1 / 2 : ℝ)
  hcut_last : cut ⟨m, Nat.lt_succ_self m⟩ = 11 / 2
  hcut_mono : StrictMono cut
  band : Fin m → CoarseWallBand5D S.r_sm (S.F_self ∘ Subtype.val) S.X_self
  hband_a : ∀ i : Fin m, (band i).a_b = cut ⟨i.1, by omega⟩
  hband_b : ∀ i : Fin m, (band i).b_b = cut ⟨i.1 + 1, by omega⟩
  hcrit_no_wall : ∀ (i : Fin m) (w : CappedInterior U),
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    (band i).a_b ≤ S.F_self w.1 → S.F_self w.1 ≤ (band i).b_b →
    ∀ k : ℕ, (band i).δ_wall k < |S.r_sm w.1 - (band i).slabCut k|

omit [SecondCountableTopology P] in
/-- Canonical `PiecewiseWallTrapped5D` (`m = 1` single band) inherited from any
`WallTrappedSelfIndexedStructure`! -/
def WallTrappedSelfIndexedStructure.toPiecewiseWallTrapped
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    PiecewiseWallTrapped5D S.toBoundedSpread where
  m := 1
  hm_pos := zero_lt_one
  cut := fun i => if i.1 = 0 then -(1 / 2 : ℝ) else 11 / 2
  hcut_zero := rfl
  hcut_last := rfl
  hcut_mono := by
    intro i j hij
    have hi : i.1 = 0 := by omega
    have hj : j.1 = 1 := by omega
    simp [hi, hj]; norm_num
  band := fun _ =>
    { a_b := -(1 / 2 : ℝ)
      b_b := 11 / 2
      B_step := 2
      slabCut := S.slabCut
      δ_wall := S.δ_wall
      s := true
      hB_pos := by norm_num
      hslab_zero := by linarith [(S.slabCut_Ioo 0).2]
      hslab_step_lo := S.slabCut_step
      hslab_step_hi := fun k => by
        have h1 := (S.slabCut_Ioo k).1
        have h2 := (S.slabCut_Ioo (k + 1)).2
        push_cast at h2; linarith
      hδ_pos := fun k => (S.δ_wall_bounds k).1
      hδ_le := fun k => (S.δ_wall_bounds k).2
      heven := fun k w _ _ hwal => S.X_self_walls.1 k w hwal
      hodd := fun k w _ _ hwal => S.X_self_walls.2 k w hwal }
  hband_a := fun i => by
    have hi : i.1 = 0 := by omega
    dsimp only; simp
  hband_b := fun i => by
    have hi : i.1 = 0 := by omega
    dsimp only; simp
  hcrit_no_wall := fun _ w hcw _ _ k => S.crit_no_wall w hcw k

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Global Spread from Finite Height-Band Coarse Walls**:
If `X` is gradient-like (`0 ≤ X.lieDeriv g`) and satisfies `CoarseWallBand5D` on each closed
subinterval `[cut i, cut (i+1)]` of a finite partition `-(1/2) = cut 0 < ... < cut m = 11/2`,
then EVERY positive-collinear curve of `X` has global `r_sm`-spread
`≤ ∑ i : Fin m, (3 * (band i).B_step + 1 / 4)`! -/
theorem spread_of_piecewise_coarse_walls_5d
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    (hr_gt : ∀ w : CappedCylinder U, -(1 / 8 : ℝ) < r_sm w)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    (hg_bds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < g w ∧ g w < 11 / 2)
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    {m : ℕ} (cut : Fin (m + 1) → ℝ)
    (hcut_zero : cut ⟨0, Nat.zero_lt_succ m⟩ = -(1 / 2 : ℝ))
    (hcut_last : cut ⟨m, Nat.lt_succ_self m⟩ = 11 / 2)
    (hcut_mono : StrictMono cut)
    (band : Fin m → CoarseWallBand5D r_sm g X)
    (hband_a : ∀ i : Fin m, (band i).a_b = cut ⟨i.1, by omega⟩)
    (hband_b : ∀ i : Fin m, (band i).b_b = cut ⟨i.1 + 1, by omega⟩)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurve X γ a b) :
    |r_sm (γ b).1 - r_sm (γ a).1| ≤ ∑ i : Fin m, (3 * (band i).B_step + 1 / 4) := by
  have hmono : MonotoneOn (g ∘ γ) (Set.Icc a b) :=
    isPosCollinearCurve_monotoneOn hγ hg_sm hX_nn
  have hcont_g : ContinuousOn (g ∘ γ) (Set.Icc a b) := hg_sm.continuous.comp_continuousOn hγ.1
  -- Define monotone breakpoints `t_pt : Fin (m + 1) → ℝ` in `[a, b]` by hitting `cut i`!
  let hitSet : Fin (m + 1) → Set ℝ := fun i => {t ∈ Set.Icc a b | cut i ≤ g (γ t)}
  let t_pt : Fin (m + 1) → ℝ := fun i =>
    if (hitSet i).Nonempty then sInf (hitSet i) else b
  have ht_Icc : ∀ i, t_pt i ∈ Set.Icc a b := fun i => by
    dsimp only [t_pt]
    split_ifs with hne
    · have hcl : IsClosed (hitSet i) :=
        hcont_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact (hcl.csInf_mem hne ⟨a, fun t ht => ht.1.1⟩).1
    · exact ⟨hab, le_rfl⟩
  have ht_zero : t_pt ⟨0, Nat.zero_lt_succ m⟩ = a := by
    have hmem : a ∈ hitSet ⟨0, Nat.zero_lt_succ m⟩ :=
      ⟨⟨le_rfl, hab⟩, by rw [hcut_zero]; exact (hg_bds (γ a)).1.le⟩
    dsimp only [t_pt]
    simp only [show (hitSet ⟨0, Nat.zero_lt_succ m⟩).Nonempty from ⟨a, hmem⟩, ↓reduceIte]
    exact le_antisymm (csInf_le ⟨a, fun t ht => ht.1.1⟩ hmem) (le_csInf ⟨a, hmem⟩ fun t ht => ht.1.1)
  have ht_last : t_pt ⟨m, Nat.lt_succ_self m⟩ = b := by
    have hempty : ¬ (hitSet ⟨m, Nat.lt_succ_self m⟩).Nonempty := by
      rintro ⟨t, _, hge⟩; rw [hcut_last] at hge; linarith [(hg_bds (γ t)).2]
    dsimp only [t_pt]; simp only [hempty, ↓reduceIte]
  have ht_mono : Monotone t_pt := by
    intro i j hij
    dsimp only [t_pt]
    split_ifs with h1 h2 h2
    · exact csInf_le_csInf ⟨a, fun t ht => ht.1.1⟩ h2 fun t ht =>
        ⟨ht.1, le_trans (hcut_mono.monotone hij) ht.2⟩
    · have hcl : IsClosed (hitSet i) := hcont_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact (hcl.csInf_mem h1 ⟨a, fun t ht => ht.1.1⟩).1.2
    · exfalso; apply h1
      rcases h2 with ⟨t, ht1, ht2⟩
      exact ⟨t, ht1, le_trans (hcut_mono.monotone hij) ht2⟩
    · exact le_rfl
  have hseg : ∀ i : Fin m,
      |r_sm (γ (t_pt ⟨i.1 + 1, by omega⟩)).1 - r_sm (γ (t_pt ⟨i.1, by omega⟩)).1| ≤
        3 * (band i).B_step + 1 / 4 := by
    intro i
    let t₁ : ℝ := t_pt ⟨i.1, by omega⟩
    let t₂ : ℝ := t_pt ⟨i.1 + 1, by omega⟩
    have ht12 : t₁ ≤ t₂ := ht_mono (show (⟨i.1, by omega⟩ : Fin (m + 1)) ≤ ⟨i.1 + 1, by omega⟩ by
      exact Fin.mk_le_mk.mpr (Nat.le_succ i.1))
    change |r_sm (γ t₂).1 - r_sm (γ t₁).1| ≤ 3 * (band i).B_step + 1 / 4
    rcases eq_or_lt_of_le ht12 with heq | hlt
    · rw [heq, sub_self, abs_zero]; linarith [(band i).hB_pos]
    · have ht1_Icc := ht_Icc ⟨i.1, by omega⟩
      have ht2_Icc := ht_Icc ⟨i.1 + 1, by omega⟩
      have hband_seg : ∀ t ∈ Set.Icc t₁ t₂, (band i).a_b ≤ g (γ t) ∧ g (γ t) ≤ (band i).b_b := by
        intro t ht
        have ht_ab : t ∈ Set.Icc a b := ⟨ht1_Icc.1.trans ht.1, ht.2.trans ht2_Icc.2⟩
        rw [hband_a i, hband_b i]
        constructor
        · have hne1 : (hitSet ⟨i.1, by omega⟩).Nonempty := by
            by_contra hempty
            have ht1_b : t₁ = b := by dsimp only [t₁, t_pt]; simp only [hempty, ↓reduceIte]
            linarith [ht2_Icc.2]
          have hcl1 : IsClosed (hitSet ⟨i.1, by omega⟩) :=
            hcont_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          have ht1_mem : t₁ ∈ hitSet ⟨i.1, by omega⟩ := by
            have hEq : t₁ = sInf (hitSet ⟨i.1, by omega⟩) := by dsimp only [t₁, t_pt]; simp only [hne1, ↓reduceIte]
            rw [hEq]; exact hcl1.csInf_mem hne1 ⟨a, fun s hs => hs.1.1⟩
          exact ht1_mem.2.trans (hmono ht1_Icc ht_ab ht.1)
        · have hlt_left : ∀ s ∈ Set.Ico t₁ t₂, g (γ s) ≤ cut ⟨i.1 + 1, by omega⟩ := by
            intro s hs
            by_contra hgt; push Not at hgt
            have hs_hit : s ∈ hitSet ⟨i.1 + 1, by omega⟩ :=
              ⟨⟨ht1_Icc.1.trans hs.1, hs.2.le.trans ht2_Icc.2⟩, hgt.le⟩
            have hle : t₂ ≤ s := by
              have hEq : t₂ = sInf (hitSet ⟨i.1 + 1, by omega⟩) := by
                dsimp only [t₂, t_pt]; simp only [show (hitSet ⟨i.1 + 1, by omega⟩).Nonempty from ⟨s, hs_hit⟩, ↓reduceIte]
              rw [hEq]; exact csInf_le ⟨a, fun u hu => hu.1.1⟩ hs_hit
            linarith [hs.2]
          rcases eq_or_lt_of_le ht.2 with rfl | hst2
          · have hIco_mem : Set.Ico t₁ t₂ ∈ 𝓝[<] t₂ := Ico_mem_nhdsLT hlt
            have htend : Filter.Tendsto (g ∘ γ) (𝓝[<] t₂) (𝓝 ((g ∘ γ) t₂)) :=
              (hcont_g t₂ ht2_Icc).tendsto.mono_left (nhdsWithin_le_iff.mpr
                (Filter.mem_of_superset hIco_mem fun s hs => ⟨ht1_Icc.1.trans hs.1, hs.2.le.trans ht2_Icc.2⟩))
            exact isClosed_Iic.mem_of_tendsto htend (Filter.mem_of_superset hIco_mem fun s hs => hlt_left s hs)
          · exact hlt_left t ⟨ht.1, hst2⟩
      exact (band i).spread_on_band hr_int hr_gt ht12
        (isPosCollinearCurve_mono hγ ht1_Icc.1 ht2_Icc.2) hband_seg
  -- Telescope `|r_sm (γ b) - r_sm (γ a)|` across `t_pt 0, t_pt 1, ..., t_pt m`!
  have htel : ∀ k (hk : k ≤ m),
      |r_sm (γ (t_pt ⟨k, by omega⟩)).1 - r_sm (γ a).1| ≤
        ∑ i : Fin m, if i.1 < k then (3 * (band i).B_step + 1 / 4) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : t_pt ⟨0, by omega⟩ = a := ht_zero
      rw [h0, sub_self, abs_zero]
      exact Finset.sum_nonneg fun i _ => by simp
    | succ k ih =>
      intro hk
      have htri : |r_sm (γ (t_pt ⟨k + 1, by omega⟩)).1 - r_sm (γ a).1| ≤
          |r_sm (γ (t_pt ⟨k, by omega⟩)).1 - r_sm (γ a).1| +
            |r_sm (γ (t_pt ⟨k + 1, by omega⟩)).1 - r_sm (γ (t_pt ⟨k, by omega⟩)).1| := by
        have h1 := abs_add_le (r_sm (γ (t_pt ⟨k, by omega⟩)).1 - r_sm (γ a).1)
          (r_sm (γ (t_pt ⟨k + 1, by omega⟩)).1 - r_sm (γ (t_pt ⟨k, by omega⟩)).1)
        simpa [sub_add_sub_cancel'] using h1
      have hprev := ih (by omega)
      have hcur := hseg ⟨k, by omega⟩
      have hsum_eq : (∑ i : Fin m, if i.1 < k + 1 then (3 * (band i).B_step + 1 / 4) else 0) =
          (∑ i : Fin m, if i.1 < k then (3 * (band i).B_step + 1 / 4) else 0) +
            (3 * (band ⟨k, by omega⟩).B_step + 1 / 4) := by
        have hsingle : (3 * (band ⟨k, by omega⟩).B_step + 1 / 4) =
            ∑ i : Fin m, if i = ⟨k, by omega⟩ then (3 * (band i).B_step + 1 / 4) else 0 := by
          simp
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i.1 < k
        · have hne : i ≠ ⟨k, by omega⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hlt, hne, show i.1 < k + 1 by omega]
        · by_cases heq : i = ⟨k, by omega⟩
          · rw [heq]; simp
          · have hne_val : i.1 ≠ k := fun hv => heq (Fin.ext hv)
            have hnot : ¬ (i.1 < k + 1) := by omega
            simp [hlt, heq, hnot]
      linarith
  have hfin := htel m le_rfl
  rw [ht_last] at hfin
  have hsum_full : (∑ i : Fin m, if i.1 < m then (3 * (band i).B_step + 1 / 4) else 0) =
      ∑ i : Fin m, (3 * (band i).B_step + 1 / 4) :=
    Finset.sum_congr rfl fun i _ => by simp [i.2]
  linarith

/-! ### Part 2B — Global Smooth Regular Band Collars on `BoundedSpreadMorseStructure5D` -/

/-- Factored ODE-uniqueness agreement lemma for two flows agreeing on open `W₁ ∩ W₂`. -/
lemma flow_agree_on_open_inter_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X₁ X₂ : SmoothVectorField 5 M} {W₁ W₂ : Set M} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hX_eq : ∀ w ∈ W₁ ∩ W₂, X₁.toFun w = X₂.toFun w)
    {Φ₁ Φ₂ : ℝ → M → M} (hΦ10 : ∀ w, Φ₁ 0 w = w) (hΦ20 : ∀ w, Φ₂ 0 w = w)
    (hΦ1_cont : Continuous (Function.uncurry Φ₁)) (hΦ2_cont : Continuous (Function.uncurry Φ₂))
    (hΦ1_curve : ∀ w, X₁.IsIntegralCurve (fun τ => Φ₁ τ w) Set.univ)
    (hΦ2_curve : ∀ w, X₂.IsIntegralCurve (fun τ => Φ₂ τ w) Set.univ)
    {z : M} {t : ℝ} (hstay : ∀ τ ∈ Set.uIcc 0 t, Φ₁ τ z ∈ W₁ ∩ W₂) :
    Φ₁ t z = Φ₂ t z := by
  let V_open : Set ℝ := (fun τ => Φ₁ τ z) ⁻¹' (W₁ ∩ W₂)
  have hV_open : IsOpen V_open :=
    (hW₁.inter hW₂).preimage (hΦ1_cont.comp (continuous_id.prodMk continuous_const))
  have hex_r : ∀ s : Set.uIcc 0 t, ∃ r : ℝ, 0 < r ∧ Metric.ball s.1 r ⊆ V_open :=
    fun s => Metric.isOpen_iff.mp hV_open s.1 (hstay s.1 s.2)
  choose r_pt hr_pos hr_sub using hex_r
  obtain ⟨S_fin, hS_cov⟩ := isCompact_uIcc.elim_finite_subcover
    (fun s : Set.uIcc 0 t => Metric.ball s.1 (r_pt s / 2)) (fun _ => Metric.isOpen_ball)
    (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨s, hs⟩))⟩)
  have hS_ne : S_fin.Nonempty := by
    obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.left_mem_uIcc (a := (0 : ℝ)) (b := t)))
    exact ⟨s, hs⟩
  let η : ℝ := S_fin.inf' hS_ne fun s => r_pt s / 2
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => half_pos (hr_pos s)
  let loI : ℝ := min 0 t - η
  let hiI : ℝ := max 0 t + η
  have hIoo_sub : Set.Ioo loI hiI ⊆ V_open := by
    intro τ hτ
    let s₀ : ℝ := max (min 0 t) (min (max 0 t) τ)
    have hs₀_mem : s₀ ∈ Set.uIcc 0 t := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
    have hdist_s₀ : dist τ s₀ < η := by
      rw [Real.dist_eq, abs_lt]
      dsimp only [s₀, loI, hiI] at hτ ⊢
      rcases lt_or_ge τ (min 0 t) with hlt | hge
      · rw [min_eq_right (hlt.le.trans min_le_max), max_eq_left hlt.le]; exact ⟨by linarith [hτ.1], by linarith⟩
      · rcases le_or_gt τ (max 0 t) with hle2 | hgt2
        · rw [min_eq_right hle2, max_eq_right hge]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_left hgt2.le, max_eq_right min_le_max]; exact ⟨by linarith, by linarith [hτ.2]⟩
    obtain ⟨s, hsS, hs₀_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hs₀_mem)
    have htr := dist_triangle τ s₀ s.1; rw [Metric.mem_ball] at hs₀_ball
    exact hr_sub s (Metric.mem_ball.mpr (by linarith [Finset.inf'_le (fun u => r_pt u / 2) hsS]))
  have hcurve1 : X₂.IsIntegralCurve (fun τ => Φ₁ τ z) (Set.Ioo loI hiI) := by
    refine ⟨(hΦ1_cont.comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
    intro τ hτ e he hsrc
    have hch : chartVec e X₂.toFun (e (Φ₁ τ z)) = chartVec e X₁.toFun (e (Φ₁ τ z)) := by
      unfold chartVec; rw [e.left_inv hsrc, hX_eq _ (hIoo_sub hτ)]
    rw [hch]; exact (hΦ1_curve z).2 τ (Set.mem_univ τ) e he hsrc
  have hcurve2 : X₂.IsIntegralCurve (fun τ => Φ₂ τ z) (Set.Ioo loI hiI) :=
    ⟨(hΦ2_cont.comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun τ _ e he hsrc => (hΦ2_curve z).2 τ (Set.mem_univ τ) e he hsrc⟩
  exact SmoothVectorField.integralCurve_unique_of_Ioo X₂ (a := loI) (b := hiI) (t₀ := 0)
    ⟨by dsimp only [loI]; linarith [min_le_left (0 : ℝ) t],
     by dsimp only [hiI]; linarith [le_max_left (0 : ℝ) t]⟩
    hcurve1 hcurve2 (by rw [hΦ10, hΦ20]) t
    ⟨by dsimp only [loI]; linarith [min_le_right (0 : ℝ) t],
     by dsimp only [hiI]; linarith [le_max_right (0 : ℝ) t]⟩

/-- **Global Smooth Regular-Band Product Collar (`exists_boundedSpread_regular_band_collar_5d`)**:
On ANY `S : BoundedSpreadMorseStructure5D hU D eU δ` and ANY open regular band
`(a_open, b_open) ⊆ (-1/2, 11/2)` containing `c_ref`, glues `exists_compact_normalized_collinear_flow_5d`
using `S.X_self_spread` to construct ONE globally smooth product diffeomorphism
`Ψ : M_{c_ref} × (a_open, b_open) ≃ U_col` with inverse `(π_M4, S.F_self)`, matching ALL collar
hypotheses of `exists_simultaneous_collar_twist_of_circle_isotopies_5d` AND uniform spread
`|S.r_sm (Ψ (y, s)).1 - S.r_sm y.1.1| ≤ S.R_spread`! -/
theorem exists_boundedSpread_regular_band_collar_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    {a_open c_ref b_open : ℝ}
    (ha_lo : -(1 / 2 : ℝ) < a_open) (ha_c : a_open < c_ref) (hc_b : c_ref < b_open) (hb_hi : b_open < 11 / 2)
    (hreg_band : ∀ w : CappedInterior U, S.F_self w.1 ∈ Set.Ioo a_open b_open →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) :
    let g : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
    have hreg_c : ∀ w : CappedInterior U, g w = c_ref → ¬ IsCriticalPt 5 g w :=
      fun w hw => hreg_band w (by rw [show S.F_self w.1 = c_ref from hw]; exact ⟨ha_c, hc_b⟩)
    letI : ChartedSpace Euc4 {w : CappedInterior U // g w = c_ref} :=
      regularLevelChartedSpace S.F_self_smooth_int hreg_c
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // g w = c_ref} :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int hreg_c).1
    let U_col : Set (CappedInterior U) := {w : CappedInterior U | g w ∈ Set.Ioo a_open b_open}
    ∃ (Ψ : {w : CappedInterior U // g w = c_ref} × ℝ → CappedInterior U)
      (π_M4 : CappedInterior U → {w : CappedInterior U // g w = c_ref}),
      IsOpen U_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo a_open b_open) ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 U_col ∧
      (∀ y s, s ∈ Set.Ioo a_open b_open → Ψ (y, s) ∈ U_col) ∧
      (∀ y s, s ∈ Set.Ioo a_open b_open → π_M4 (Ψ (y, s)) = y ∧ g (Ψ (y, s)) = s) ∧
      (∀ y, Ψ (y, c_ref) = y.1) ∧
      (∀ x ∈ U_col, g x ∈ Set.Ioo a_open b_open ∧ Ψ (π_M4 x, g x) = x) ∧
      (∀ x ∈ U_col, 0 < S.X_self.lieDeriv g x) ∧
      (∀ y s, s ∈ Set.Ioo a_open b_open →
        ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U), Ψ (y, s) ∈ e.source →
          HasDerivAt (fun τ => e (Ψ (y, τ)))
            ((S.X_self.lieDeriv g (Ψ (y, s)))⁻¹ • chartVec e S.X_self.toFun (e (Ψ (y, s)))) s) ∧
      (∀ y s, s ∈ Set.Ioo a_open b_open → |S.r_sm (Ψ (y, s)).1 - S.r_sm y.1.1| ≤ S.R_spread) ∧
      (∀ x ∈ U_col, |S.r_sm (π_M4 x).1.1 - S.r_sm x.1| ≤ S.R_spread) := by
  classical
  intro g hreg_c
  let : ChartedSpace Euc4 {w : CappedInterior U // g w = c_ref} :=
    regularLevelChartedSpace S.F_self_smooth_int hreg_c
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // g w = c_ref} :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int hreg_c).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞
      (Subtype.val : {w : CappedInterior U // g w = c_ref} → CappedInterior U) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int hreg_c).2
  let U_col : Set (CappedInterior U) := {w : CappedInterior U | g w ∈ Set.Ioo a_open b_open}
  have hUcol_open : IsOpen U_col := isOpen_Ioo.preimage S.F_self_smooth_int.continuous
  have hX_pos_col : ∀ x ∈ U_col, 0 < S.X_self.lieDeriv g x :=
    fun x hx => (S.X_self_pos x).mpr (hreg_band x hx)
  -- Exhaustion `a_N N ↓ a_open`, `b_N N ↑ b_open`, `R_N N ↑ ∞`:
  let a_N : ℕ → ℝ := fun N => a_open + (c_ref - a_open) / ((N : ℝ) + 2)
  let b_N : ℕ → ℝ := fun N => b_open - (b_open - c_ref) / ((N : ℝ) + 2)
  let R_N : ℕ → ℝ := fun N => (N : ℝ) + S.R_spread + 2
  have haN_bds : ∀ N, a_open < a_N N ∧ a_N N < c_ref := fun N => by
    have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hdiv_pos : 0 < (c_ref - a_open) / ((N : ℝ) + 2) := div_pos (sub_pos.mpr ha_c) hpos
    have hdiv_lt : (c_ref - a_open) / ((N : ℝ) + 2) < c_ref - a_open := by
      rw [div_lt_iff₀ hpos]; nlinarith
    dsimp only [a_N]; exact ⟨by linarith, by linarith⟩
  have hbN_bds : ∀ N, c_ref < b_N N ∧ b_N N < b_open := fun N => by
    have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hdiv_pos : 0 < (b_open - c_ref) / ((N : ℝ) + 2) := div_pos (sub_pos.mpr hc_b) hpos
    have hdiv_lt : (b_open - c_ref) / ((N : ℝ) + 2) < b_open - c_ref := by
      rw [div_lt_iff₀ hpos]; nlinarith
    dsimp only [b_N]; exact ⟨by linarith, by linarith⟩
  have haN_anti : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → a_N N₂ ≤ a_N N₁ := fun {N₁ N₂} h => by
    dsimp only [a_N]
    have hle : (N₁ : ℝ) + 2 ≤ (N₂ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right h 2
    have hdiv := div_le_div_of_nonneg_left (sub_pos.mpr ha_c).le (by positivity : (0 : ℝ) < (N₁ : ℝ) + 2) hle
    linarith
  have hbN_mono : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → b_N N₁ ≤ b_N N₂ := fun {N₁ N₂} h => by
    dsimp only [b_N]
    have hle : (N₁ : ℝ) + 2 ≤ (N₂ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right h 2
    have hdiv := div_le_div_of_nonneg_left (sub_pos.mpr hc_b).le (by positivity : (0 : ℝ) < (N₁ : ℝ) + 2) hle
    linarith
  have hRN_mono : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → R_N N₁ ≤ R_N N₂ := fun {N₁ N₂} h => by
    dsimp only [R_N]; have : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr h; linarith
  let K_N : ℕ → Set (CappedInterior U) := fun N =>
    {w | S.r_sm w.1 ≤ R_N N + S.R_spread + 1 ∧ a_N N ≤ g w ∧ g w ≤ b_N N}
  have hKN_cpt : ∀ N, IsCompact (K_N N) := fun N =>
    S.compact_int_band_sublevel (R_N N + S.R_spread + 1) (a_N N) (b_N N)
      (ha_lo.trans (haN_bds N).1) ((hbN_bds N).2.trans hb_hi)
  have hKN_sub : ∀ N, K_N N ⊆ U_col := fun N w hw =>
    ⟨lt_of_lt_of_le (haN_bds N).1 hw.2.1, lt_of_le_of_lt hw.2.2 (hbN_bds N).2⟩
  have hflow_N : ∀ N : ℕ,
      ∃ (X_N : SmoothVectorField 5 (CappedInterior U)) (W_N : Set (CappedInterior U))
        (Φ_N : ℝ → CappedInterior U → CappedInterior U),
        IsOpen W_N ∧ K_N N ⊆ W_N ∧ W_N ⊆ U_col ∧
        (∀ w ∈ W_N, X_N.toFun w = (S.X_self.lieDeriv g w)⁻¹ • S.X_self.toFun w) ∧
        (∀ w ∈ W_N, X_N.lieDeriv g w = 1) ∧
        (∀ w, Φ_N 0 w = w) ∧
        (∀ s t w, Φ_N s (Φ_N t w) = Φ_N (s + t) w) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_N) ∧
        (∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ) ∧
        (∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_N τ w)) (X_N.lieDeriv h (Φ_N t w)) t) := by
    intro N
    obtain ⟨X_N, W_N, K_supp, Φ_N, hW_open, hKW, hWK, _, hKsupp_U, _, hXn_col, hXn_g,
      hΦ0, hΦ_add, _, hΦ_sm, hΦ_curve, hΦ_deriv⟩ :=
      exists_compact_normalized_collinear_flow_5d S.F_self_smooth_int S.X_self
        (hKN_cpt N) hUcol_open (hKN_sub N) hX_pos_col
    exact ⟨X_N, W_N, Φ_N, hW_open, hKW, hWK.trans hKsupp_U, hXn_col, hXn_g,
      hΦ0, hΦ_add, hΦ_sm, hΦ_curve, hΦ_deriv⟩
  choose X_N W_N Φ_N hWN_open hKN_WN hWN_Ucol hXN_col hXN_g hΦN0 hΦN_add hΦN_sm hΦN_curve hΦN_deriv
    using hflow_N
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (Φ_N N)) := fun N => (hΦN_sm N).continuous
  -- Core bounded-spread trapping lemma for `Φ_N N`!
  have htrap_N : ∀ (N : ℕ) (z : CappedInterior U) (t : ℝ),
      S.r_sm z.1 ≤ R_N N → a_N N ≤ g z → g z ≤ b_N N → a_N N ≤ g z + t → g z + t ≤ b_N N →
      ∀ τ ∈ Set.uIcc 0 t,
        Φ_N N τ z ∈ K_N N ∧ g (Φ_N N τ z) = g z + τ ∧
        |S.r_sm (Φ_N N τ z).1 - S.r_sm z.1| ≤ S.R_spread := by
    intro N z t hzr hza hzb hta htb
    let Good : Set (CappedInterior U) := {w | S.r_sm w.1 < R_N N + S.R_spread + 1 ∧ w ∈ W_N N}
    have hGood_open : IsOpen Good :=
      (isOpen_lt S.r_sm_smooth_int.continuous continuous_const).inter (hWN_open N)
    have hz_Good : z ∈ Good :=
      ⟨by linarith [S.R_spread_pos], hKN_WN N ⟨by linarith [S.R_spread_pos], hza, hzb⟩⟩
    rcases le_total 0 t with ht0 | ht0
    · have hcol_of_good : ∀ s₀ ∈ Set.Icc 0 t, (∀ s ∈ Set.Ioo 0 s₀, Φ_N N s z ∈ W_N N) →
          IsPosCollinearCurve S.X_self (fun s => Φ_N N s z) 0 s₀ ∧
          g (Φ_N N s₀ z) = g z + s₀ := by
        intro s₀ hs₀ hW
        have hcont_s : Continuous (fun s => Φ_N N s z) :=
          (hΦN_cont N).comp (continuous_id.prodMk continuous_const)
        have hcol : IsPosCollinearCurve S.X_self (fun s => Φ_N N s z) 0 s₀ := by
          refine ⟨hcont_s.continuousOn, fun s hs => ?_⟩
          have hsW : Φ_N N s z ∈ W_N N := hW s hs
          refine ⟨(S.X_self.lieDeriv g (Φ_N N s z))⁻¹, inv_pos.mpr (hX_pos_col _ (hWN_Ucol N hsW)), ?_⟩
          intro e he hsrc
          have hd := (hΦN_curve N z).2 s (Set.mem_univ s) e he hsrc
          have hch : chartVec e (X_N N).toFun (e (Φ_N N s z)) =
              (S.X_self.lieDeriv g (Φ_N N s z))⁻¹ • chartVec e S.X_self.toFun (e (Φ_N N s z)) := by
            unfold chartVec
            rw [e.left_inv hsrc, hXN_col N _ hsW, map_smul, map_smul]
          rwa [hch] at hd
        have hg_eq : g (Φ_N N s₀ z) = g z + s₀ := by
          rcases eq_or_lt_of_le hs₀.1 with rfl | hs0_pos
          · rw [hΦN0, add_zero]
          · let diff : ℝ → ℝ := fun s => g (Φ_N N s z) - (g z + s)
            have hdiff_cont : ContinuousOn diff (Set.Icc 0 s₀) :=
              ((S.F_self_smooth_int.continuous.comp hcont_s).sub (continuous_const.add continuous_id)).continuousOn
            have hdiff_d : ∀ s ∈ Set.Ioo 0 s₀, HasDerivAt diff 0 s := fun s hs => by
              have h1 := hΦN_deriv N g S.F_self_smooth_int s z
              rw [hXN_g N _ (hW s hs)] at h1
              have h2 : HasDerivAt (fun τ : ℝ => g z + τ) 1 s := by
                simpa using (hasDerivAt_id s).const_add (g z)
              have hsub := h1.sub h2
              rw [sub_self] at hsub
              exact hsub
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope diff (fun _ => 0) hs0_pos hdiff_cont hdiff_d
            have h0 : diff s₀ - diff 0 = 0 := by
              have h1 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hs0_pos).ne'
              exact h1
            have hd0 : diff 0 = 0 := by simp [diff, hΦN0]
            dsimp only [diff] at h0 hd0; linarith
        exact ⟨hcol, hg_eq⟩
      have hall_good : ∀ τ ∈ Set.Icc 0 t, Φ_N N τ z ∈ Good := by
        by_contra hnot; push Not at hnot
        let Bad : Set ℝ := {τ ∈ Set.Icc 0 t | Φ_N N τ z ∉ Good}
        have hBad_ne : Bad.Nonempty := hnot
        have hBad_cl : IsClosed Bad :=
          (hGood_open.isClosed_compl.preimage
            ((hΦN_cont N).comp (continuous_id.prodMk continuous_const))).inter isClosed_Icc
          |> fun h => by rwa [Set.inter_comm] at h
        let τs : ℝ := sInf Bad
        have hτs_mem : τs ∈ Bad := hBad_cl.csInf_mem hBad_ne ⟨0, fun s hs => hs.1.1⟩
        have hτs_pos : 0 < τs := lt_of_le_of_ne hτs_mem.1.1 fun h0 => by
          have := hτs_mem.2; rw [← h0, hΦN0] at this; exact this hz_Good
        have hW_lt : ∀ s ∈ Set.Ioo 0 τs, Φ_N N s z ∈ W_N N := fun s hs => by
          have hnotB : s ∉ Bad := fun hB => not_lt.mpr (csInf_le ⟨0, fun u hu => (by exact hu.1.1)⟩ hB) hs.2
          have hsIcc : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.le.trans hτs_mem.1.2⟩
          by_contra hnotW; exact hnotB ⟨hsIcc, fun hG => hnotW hG.2⟩
        obtain ⟨hcol, hgeq⟩ := hcol_of_good τs hτs_mem.1 hW_lt
        have hsp := S.X_self_spread 0 τs hτs_pos.le _ hcol
        rw [hΦN0] at hsp
        have hr_le : S.r_sm (Φ_N N τs z).1 ≤ R_N N + S.R_spread := by
          linarith [(abs_le.mp hsp).2]
        have hK : Φ_N N τs z ∈ K_N N :=
          ⟨by linarith, by rw [hgeq]; linarith [hτs_mem.1.1], by rw [hgeq]; linarith [hτs_mem.1.2]⟩
        exact hτs_mem.2 ⟨by linarith, hKN_WN N hK⟩
      intro τ hτ
      have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht0] at hτ
      obtain ⟨hcol, hgeq⟩ := hcol_of_good τ hτ' fun s hs =>
        (hall_good s ⟨hs.1.le, hs.2.le.trans hτ'.2⟩).2
      have hsp := S.X_self_spread 0 τ hτ'.1 _ hcol
      rw [hΦN0] at hsp
      have hK : Φ_N N τ z ∈ K_N N :=
        ⟨by linarith [(abs_le.mp hsp).2], by rw [hgeq]; linarith [hτ'.1], by rw [hgeq]; linarith [hτ'.2]⟩
      exact ⟨hK, hgeq, hsp⟩
    · have hcol_of_good_neg : ∀ s₀ ∈ Set.Icc 0 (-t), (∀ s ∈ Set.Ioo 0 s₀, Φ_N N (-s) z ∈ W_N N) →
          IsPosCollinearCurve S.X_self.neg (fun s => Φ_N N (-s) z) 0 s₀ ∧
          g (Φ_N N (-s₀) z) = g z - s₀ := by
        intro s₀ hs₀ hW
        have hcont_s : Continuous (fun s => Φ_N N (-s) z) :=
          (hΦN_cont N).comp (continuous_neg.prodMk continuous_const)
        have hcol : IsPosCollinearCurve S.X_self.neg (fun s => Φ_N N (-s) z) 0 s₀ := by
          refine ⟨hcont_s.continuousOn, fun s hs => ?_⟩
          have hsW : Φ_N N (-s) z ∈ W_N N := hW s hs
          refine ⟨(S.X_self.lieDeriv g (Φ_N N (-s) z))⁻¹, inv_pos.mpr (hX_pos_col _ (hWN_Ucol N hsW)), ?_⟩
          intro e he hsrc
          have hd := (hΦN_curve N z).2 (-s) (Set.mem_univ (-s)) e he hsrc
          have hd_neg := hd.scomp s (hasDerivAt_neg s)
          have hch : (-1 : ℝ) • chartVec e (X_N N).toFun (e (Φ_N N (-s) z)) =
              (S.X_self.lieDeriv g (Φ_N N (-s) z))⁻¹ • chartVec e S.X_self.neg.toFun (e (Φ_N N (-s) z)) := by
            unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
            rw [e.left_inv hsrc, hXN_col N _ hsW, map_smul, map_smul, map_smul, map_smul, smul_comm]
          rw [hch] at hd_neg
          exact hd_neg
        have hg_eq : g (Φ_N N (-s₀) z) = g z - s₀ := by
          rcases eq_or_lt_of_le hs₀.1 with rfl | hs0_pos
          · rw [neg_zero, hΦN0, sub_zero]
          · let diff : ℝ → ℝ := fun s => g (Φ_N N (-s) z) - (g z - s)
            have hdiff_cont : ContinuousOn diff (Set.Icc 0 s₀) :=
              ((S.F_self_smooth_int.continuous.comp hcont_s).sub (continuous_const.sub continuous_id)).continuousOn
            have hdiff_d : ∀ s ∈ Set.Ioo 0 s₀, HasDerivAt diff 0 s := fun s hs => by
              have h1 := (hΦN_deriv N g S.F_self_smooth_int (-s) z).comp s (hasDerivAt_neg s)
              rw [hXN_g N _ (hW s hs)] at h1
              have h2 : HasDerivAt (fun τ : ℝ => g z - τ) (-1) s := by
                simpa using (hasDerivAt_id s).const_sub (g z)
              have hsub := h1.sub h2
              rw [show (1 : ℝ) * -1 - -1 = 0 by ring] at hsub
              exact hsub
            obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope diff (fun _ => 0) hs0_pos hdiff_cont hdiff_d
            have h0 : diff s₀ - diff 0 = 0 :=
              (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hs0_pos).ne'
            have hd0 : diff 0 = 0 := by simp [diff, hΦN0]
            dsimp only [diff] at h0 hd0; linarith
        exact ⟨hcol, hg_eq⟩
      have hall_good_neg : ∀ s ∈ Set.Icc 0 (-t), Φ_N N (-s) z ∈ Good := by
        by_contra hnot; push Not at hnot
        let Bad : Set ℝ := {s ∈ Set.Icc 0 (-t) | Φ_N N (-s) z ∉ Good}
        have hBad_ne : Bad.Nonempty := hnot
        have hBad_cl : IsClosed Bad :=
          (hGood_open.isClosed_compl.preimage
            ((hΦN_cont N).comp (continuous_neg.prodMk continuous_const))).inter isClosed_Icc
          |> fun h => by rwa [Set.inter_comm] at h
        let τs : ℝ := sInf Bad
        have hτs_mem : τs ∈ Bad := hBad_cl.csInf_mem hBad_ne ⟨0, fun s hs => hs.1.1⟩
        have hτs_pos : 0 < τs := lt_of_le_of_ne hτs_mem.1.1 fun h0 => by
          have := hτs_mem.2; rw [← h0, neg_zero, hΦN0] at this; exact this hz_Good
        have hW_lt : ∀ s ∈ Set.Ioo 0 τs, Φ_N N (-s) z ∈ W_N N := fun s hs => by
          have hnotB : s ∉ Bad := fun hB => not_lt.mpr (csInf_le ⟨0, fun u hu => (by exact hu.1.1)⟩ hB) hs.2
          have hsIcc : s ∈ Set.Icc 0 (-t) := ⟨hs.1.le, hs.2.le.trans hτs_mem.1.2⟩
          by_contra hnotW; exact hnotB ⟨hsIcc, fun hG => hnotW hG.2⟩
        obtain ⟨hcol, hgeq⟩ := hcol_of_good_neg τs hτs_mem.1 hW_lt
        have hsp := S.X_self_spread_neg hτs_pos.le hcol
        rw [neg_zero, hΦN0] at hsp
        have hr_le : S.r_sm (Φ_N N (-τs) z).1 ≤ R_N N + S.R_spread := by linarith [(abs_le.mp hsp).2]
        have hK : Φ_N N (-τs) z ∈ K_N N :=
          ⟨by linarith, by rw [hgeq]; linarith [hτs_mem.1.2], by rw [hgeq]; linarith [hτs_mem.1.1]⟩
        exact hτs_mem.2 ⟨by linarith, hKN_WN N hK⟩
      intro τ hτ
      have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
      have hneg_Icc : -τ ∈ Set.Icc 0 (-t) := ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
      obtain ⟨hcol, hgeq⟩ := hcol_of_good_neg (-τ) hneg_Icc fun s hs =>
        (hall_good_neg s ⟨hs.1.le, hs.2.le.trans hneg_Icc.2⟩).2
      have hsp := S.X_self_spread_neg hneg_Icc.1 hcol
      rw [neg_zero, neg_neg, hΦN0] at hsp
      rw [neg_neg] at hgeq
      have hgeq' : g (Φ_N N τ z) = g z + τ := by linarith
      have hK : Φ_N N τ z ∈ K_N N :=
        ⟨by linarith [(abs_le.mp hsp).2], by rw [hgeq']; linarith [hτ'.1], by rw [hgeq']; linarith [hτ'.2]⟩
      exact ⟨hK, hgeq', hsp⟩
  -- Monotone agreement of `Φ_N N₁` and `Φ_N N₂`!
  have hagree : ∀ (N₁ N₂ : ℕ) (z : CappedInterior U) (t : ℝ),
      S.r_sm z.1 ≤ R_N N₁ → a_N N₁ ≤ g z → g z ≤ b_N N₁ → a_N N₁ ≤ g z + t → g z + t ≤ b_N N₁ →
      S.r_sm z.1 ≤ R_N N₂ → a_N N₂ ≤ g z → g z ≤ b_N N₂ → a_N N₂ ≤ g z + t → g z + t ≤ b_N N₂ →
      Φ_N N₁ t z = Φ_N N₂ t z := by
    intro N₁ N₂ z t hr1 ha1 hb1 hta1 htb1 hr2 ha2 hb2 hta2 htb2
    let Nmax := max N₁ N₂
    have hK_sub : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → K_N M₁ ⊆ K_N M₂ := fun hle x hx =>
      ⟨hx.1.trans (by linarith [hRN_mono hle]), (haN_anti hle).trans hx.2.1, hx.2.2.trans (hbN_mono hle)⟩
    have h1 := flow_agree_on_open_inter_5d (hWN_open N₁) (hWN_open Nmax)
      (fun w hw => by rw [hXN_col N₁ w hw.1, hXN_col Nmax w hw.2])
      (hΦN0 N₁) (hΦN0 Nmax) (hΦN_cont N₁) (hΦN_cont Nmax) (hΦN_curve N₁) (hΦN_curve Nmax)
      (fun τ hτ => let hK := (htrap_N N₁ z t hr1 ha1 hb1 hta1 htb1 τ hτ).1
        ⟨hKN_WN N₁ hK, hKN_WN Nmax (hK_sub (le_max_left _ _) hK)⟩)
    have h2 := flow_agree_on_open_inter_5d (hWN_open N₂) (hWN_open Nmax)
      (fun w hw => by rw [hXN_col N₂ w hw.1, hXN_col Nmax w hw.2])
      (hΦN0 N₂) (hΦN0 Nmax) (hΦN_cont N₂) (hΦN_cont Nmax) (hΦN_curve N₂) (hΦN_curve Nmax)
      (fun τ hτ => let hK := (htrap_N N₂ z t hr2 ha2 hb2 hta2 htb2 τ hτ).1
        ⟨hKN_WN N₂ hK, hKN_WN Nmax (hK_sub (le_max_right _ _) hK)⟩)
    exact h1.trans h2.symm
  -- Existence of sufficient exhaustion index `N_of z s` for any `z ∈ U_col` and `s ∈ Ioo a_open b_open`:
  have hN_ex : ∀ (z : CappedInterior U) (s : ℝ), z ∈ U_col → s ∈ Set.Ioo a_open b_open →
      ∃ N : ℕ, S.r_sm z.1 < R_N N ∧ a_N N < g z ∧ g z < b_N N ∧ a_N N < s ∧ s < b_N N := by
    intro z s hz hs
    obtain ⟨N1, hN1⟩ := exists_nat_gt (S.r_sm z.1)
    let m_lo : ℝ := min (g z - a_open) (s - a_open)
    let m_hi : ℝ := min (b_open - g z) (b_open - s)
    have hmlo_pos : 0 < m_lo := lt_min (sub_pos.mpr hz.1) (sub_pos.mpr hs.1)
    have hmhi_pos : 0 < m_hi := lt_min (sub_pos.mpr hz.2) (sub_pos.mpr hs.2)
    obtain ⟨N2, hN2⟩ := exists_nat_gt ((c_ref - a_open) / m_lo)
    obtain ⟨N3, hN3⟩ := exists_nat_gt ((b_open - c_ref) / m_hi)
    let N : ℕ := max N1 (max N2 N3)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlo_lt : (c_ref - a_open) / ((N : ℝ) + 2) < m_lo := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : (N2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
      have h2 := (div_lt_iff₀ hmlo_pos).mp hN2
      nlinarith
    have hhi_lt : (b_open - c_ref) / ((N : ℝ) + 2) < m_hi := by
      rw [div_lt_iff₀ hN_pos]
      have h1 : (N3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
      have h2 := (div_lt_iff₀ hmhi_pos).mp hN3
      nlinarith
    refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (N1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      dsimp only [R_N]; linarith [S.R_spread_pos]
    · dsimp only [a_N]; linarith [min_le_left (g z - a_open) (s - a_open)]
    · dsimp only [b_N]; linarith [min_le_left (b_open - g z) (b_open - s)]
    · dsimp only [a_N]; linarith [min_le_right (g z - a_open) (s - a_open)]
    · dsimp only [b_N]; linarith [min_le_right (b_open - g z) (b_open - s)]
  -- Define global `Ψ` and `π_M4`!
  have hy_col : ∀ y : {w : CappedInterior U // g w = c_ref}, y.1 ∈ U_col := fun y => by
    change g y.1 ∈ Set.Ioo a_open b_open; rw [y.2]; exact ⟨ha_c, hc_b⟩
  let Ψ : {w : CappedInterior U // g w = c_ref} × ℝ → CappedInterior U := fun p =>
    if hs : p.2 ∈ Set.Ioo a_open b_open then
      let N := (hN_ex p.1.1 p.2 (hy_col p.1) hs).choose
      Φ_N N (p.2 - c_ref) p.1.1
    else p.1.1
  have hΨ_eq_N : ∀ (N : ℕ) (y : {w : CappedInterior U // g w = c_ref}) (s : ℝ),
      S.r_sm y.1.1 ≤ R_N N → a_N N ≤ s → s ≤ b_N N →
      Ψ (y, s) = Φ_N N (s - c_ref) y.1 := by
    intro N y s hry hsa hsb
    have hs_Ioo : s ∈ Set.Ioo a_open b_open := ⟨(haN_bds N).1.trans_le hsa, hsb.trans_lt (hbN_bds N).2⟩
    dsimp only [Ψ]; simp only [hs_Ioo, ↓reduceDIte]
    let hex := hN_ex y.1 s (hy_col y) hs_Ioo
    have hsp := hex.choose_spec
    exact hagree hex.choose N y.1 (s - c_ref)
      hsp.1.le hsp.2.1.le hsp.2.2.1.le (by linarith [y.2, hsp.2.2.2.1]) (by linarith [y.2, hsp.2.2.2.2])
      hry (by linarith [y.2, (haN_bds N).2]) (by linarith [y.2, (hbN_bds N).1])
      (by linarith [y.2]) (by linarith [y.2])
  have hΨ_g_spread : ∀ (y : {w : CappedInterior U // g w = c_ref}) (s : ℝ), s ∈ Set.Ioo a_open b_open →
      Ψ (y, s) ∈ U_col ∧ g (Ψ (y, s)) = s ∧ |S.r_sm (Ψ (y, s)).1 - S.r_sm y.1.1| ≤ S.R_spread := by
    intro y s hs
    obtain ⟨N, hrN, hga, hgb, hsa, hsb⟩ := hN_ex y.1 s (hy_col y) hs
    rw [hΨ_eq_N N y s hrN.le hsa.le hsb.le]
    have ht := htrap_N N y.1 (s - c_ref) hrN.le hga.le hgb.le (by rw [y.2]; linarith) (by rw [y.2]; linarith)
      (s - c_ref) Set.right_mem_uIcc
    exact ⟨hKN_sub N ht.1, by rw [ht.2.1, y.2]; ring, ht.2.2⟩
  have hπ_ex : ∀ x : CappedInterior U, x ∈ U_col →
      ∃ N : ℕ, S.r_sm x.1 < R_N N ∧ a_N N < g x ∧ g x < b_N N ∧ a_N N < c_ref ∧ c_ref < b_N N :=
    fun x hx => hN_ex x c_ref hx ⟨ha_c, hc_b⟩
  have hy₀_ex : Nonempty {w : CappedInterior U // g w = c_ref} := by
    let u₀ : U := eU.symm 0
    let path_t : ℝ → CappedCylinder U := fun t =>
      ⟨(u₀.1, ⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩), Or.inr u₀.2⟩
    have hp_cont : Continuous path_t :=
      (continuous_const.prodMk ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)).subtype_mk _
    have hp0 : path_t 0 = cappedBottom U u₀.1 := by
      apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
      change max (0 : ℝ) (min 0 1) = 0; norm_num
    have hp1 : path_t 1 = cappedTop U u₀ := by
      apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
      change max (0 : ℝ) (min 1 1) = 1; norm_num
    have hcont_F : ContinuousOn (S.F_self ∘ path_t) (Set.Icc 0 1) :=
      (S.F_self_continuous.comp hp_cont).continuousOn
    have hmem_Icc : c_ref ∈ Set.Icc ((S.F_self ∘ path_t) 0) ((S.F_self ∘ path_t) 1) := by
      rw [Function.comp_apply, hp0, S.F_self_bot, Function.comp_apply, hp1, S.F_self_top]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc zero_le_one hcont_F hmem_Icc
    have ht₀' : S.F_self (path_t t₀) = c_ref := ht₀
    have hint : path_t t₀ ∈ CappedInterior U :=
      S.mem_cappedInterior_of_F_Ioo (by linarith) (by linarith)
    exact ⟨⟨⟨path_t t₀, hint⟩, ht₀'⟩⟩
  let y₀ : {w : CappedInterior U // g w = c_ref} := Classical.choice hy₀_ex
  let π_M4 : CappedInterior U → {w : CappedInterior U // g w = c_ref} := fun x =>
    if hx : x ∈ U_col then
      let N := (hπ_ex x hx).choose
      have hsp := (hπ_ex x hx).choose_spec
      ⟨Φ_N N (c_ref - g x) x, by
        have ht := htrap_N N x (c_ref - g x) hsp.1.le hsp.2.1.le hsp.2.2.1.le
          (by linarith [hsp.2.2.2.1]) (by linarith [hsp.2.2.2.2]) (c_ref - g x) Set.right_mem_uIcc
        rw [ht.2.1]; ring⟩
    else y₀
  have hπ_eq_N : ∀ (N : ℕ) (x : CappedInterior U),
      S.r_sm x.1 ≤ R_N N → a_N N ≤ g x → g x ≤ b_N N →
      (π_M4 x).1 = Φ_N N (c_ref - g x) x := by
    intro N x hrx hga hgb
    have hx_col : x ∈ U_col := ⟨(haN_bds N).1.trans_le hga, hgb.trans_lt (hbN_bds N).2⟩
    dsimp only [π_M4]; simp only [hx_col, ↓reduceDIte]
    let hex := hπ_ex x hx_col
    have hsp := hex.choose_spec
    exact hagree hex.choose N x (c_ref - g x)
      hsp.1.le hsp.2.1.le hsp.2.2.1.le (by linarith [hsp.2.2.2.1]) (by linarith [hsp.2.2.2.2])
      hrx hga hgb (by linarith [(haN_bds N).2]) (by linarith [(hbN_bds N).1])
  -- Smoothness of `Ψ` on `univ × Ioo a_open b_open`:
  have hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo a_open b_open) := by
    rintro ⟨y, s⟩ ⟨_, hs⟩
    obtain ⟨N, hrN, _, _, hsa, hsb⟩ := hN_ex y.1 s (hy_col y) hs
    let O : Set ({w : CappedInterior U // g w = c_ref} × ℝ) :=
      {p | S.r_sm p.1.1.1 < R_N N ∧ a_N N < p.2 ∧ p.2 < b_N N}
    have hO_open : IsOpen O :=
      (isOpen_lt (S.r_sm_smooth_int.continuous.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    have hO_mem : (y, s) ∈ O := ⟨hrN, hsa, hsb⟩
    have hloc_sm : ContMDiff (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞
        (fun p : {w : CappedInterior U // g w = c_ref} × ℝ => Φ_N N (p.2 - c_ref) p.1.1) :=
      (hΦN_sm N).comp ((contMDiff_snd.sub contMDiff_const).prodMk (hval_sm.comp contMDiff_fst))
    refine ((hloc_sm (y, s)).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hO_open.mem_nhds hO_mem] with p hp
    exact hΨ_eq_N N p.1 p.2 hp.1.le hp.2.1.le hp.2.2.le
  -- Smoothness of `π_M4` on `U_col` via `contMDiffOn_regularLevel_subtype_mk`:
  have hπ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 U_col := by
    refine contMDiffOn_regularLevel_subtype_mk S.F_self_smooth_int hreg_c hUcol_open ?_
    intro x hx
    obtain ⟨N, hrN, hga, hgb, _, _⟩ := hπ_ex x hx
    let O : Set (CappedInterior U) := {z | S.r_sm z.1 < R_N N ∧ a_N N < g z ∧ g z < b_N N}
    have hO_open : IsOpen O :=
      (isOpen_lt S.r_sm_smooth_int.continuous continuous_const).inter
        ((isOpen_lt continuous_const S.F_self_smooth_int.continuous).inter
          (isOpen_lt S.F_self_smooth_int.continuous continuous_const))
    have hloc_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun z : CappedInterior U => Φ_N N (c_ref - g z) z) :=
      (hΦN_sm N).comp ((contMDiff_const.sub S.F_self_smooth_int).prodMk contMDiff_id)
    refine ((hloc_sm x).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hO_open.mem_nhds ⟨hrN, hga, hgb⟩] with z hz
    exact hπ_eq_N N z hz.1.le hz.2.1.le hz.2.2.le
  -- Inverse identities `π_M4 (Ψ (y, s)) = y` and `Ψ (π_M4 x, g x) = x`:
  have hΨ_inv : ∀ y s, s ∈ Set.Ioo a_open b_open → π_M4 (Ψ (y, s)) = y ∧ g (Ψ (y, s)) = s := by
    intro y s hs
    have hgs := hΨ_g_spread y s hs
    refine ⟨Subtype.ext ?_, hgs.2.1⟩
    obtain ⟨N1, hr1, _, _, hsa1, hsb1⟩ := hN_ex y.1 s (hy_col y) hs
    obtain ⟨N2, hr2, _, _, hsa2, hsb2⟩ := hN_ex (Ψ (y, s)) s hgs.1 hs
    let N := max N1 N2
    have hryN : S.r_sm y.1.1 ≤ R_N N := hr1.le.trans (hRN_mono (le_max_left _ _))
    have hrΨN : S.r_sm (Ψ (y, s)).1 ≤ R_N N := hr2.le.trans (hRN_mono (le_max_right _ _))
    have hsaN : a_N N ≤ s := (haN_anti (le_max_left _ _)).trans hsa1.le
    have hsbN : s ≤ b_N N := hsb1.le.trans (hbN_mono (le_max_left _ _))
    rw [hπ_eq_N N (Ψ (y, s)) hrΨN (by rw [hgs.2.1]; exact hsaN) (by rw [hgs.2.1]; exact hsbN), hgs.2.1,
      hΨ_eq_N N y s hryN hsaN hsbN, hΦN_add]
    have h0 : (c_ref - s) + (s - c_ref) = 0 := by ring
    rw [h0, hΦN0]
  have hUcol_inv : ∀ x ∈ U_col, g x ∈ Set.Ioo a_open b_open ∧ Ψ (π_M4 x, g x) = x := by
    intro x hx
    refine ⟨hx, ?_⟩
    obtain ⟨N1, hr1, hga1, hgb1, _, _⟩ := hπ_ex x hx
    obtain ⟨N2, hr2, _, _, _, _⟩ := hπ_ex (π_M4 x).1 (hy_col (π_M4 x))
    let N := max N1 N2
    have hrxN : S.r_sm x.1 ≤ R_N N := hr1.le.trans (hRN_mono (le_max_left _ _))
    have hrπN : S.r_sm (π_M4 x).1.1 ≤ R_N N := hr2.le.trans (hRN_mono (le_max_right _ _))
    have hgaN : a_N N ≤ g x := (haN_anti (le_max_left _ _)).trans hga1.le
    have hgbN : g x ≤ b_N N := hgb1.le.trans (hbN_mono (le_max_left _ _))
    rw [hΨ_eq_N N (π_M4 x) (g x) hrπN hgaN hgbN, hπ_eq_N N x hrxN hgaN hgbN, hΦN_add]
    have h0 : (g x - c_ref) + (c_ref - g x) = 0 := by ring
    rw [h0, hΦN0]
  have hΨ_cref : ∀ y, Ψ (y, c_ref) = y.1 := fun y => by
    obtain ⟨N, hrN, _, _, hsa, hsb⟩ := hN_ex y.1 c_ref (hy_col y) ⟨ha_c, hc_b⟩
    rw [hΨ_eq_N N y c_ref hrN.le hsa.le hsb.le, sub_self, hΦN0]
  -- Exact normalized flow derivative `hΨ_flow`:
  have hΨ_flow : ∀ y s, s ∈ Set.Ioo a_open b_open →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U), Ψ (y, s) ∈ e.source →
        HasDerivAt (fun τ => e (Ψ (y, τ)))
          ((S.X_self.lieDeriv g (Ψ (y, s)))⁻¹ • chartVec e S.X_self.toFun (e (Ψ (y, s)))) s := by
    intro y s hs e he hsrc
    obtain ⟨N, hrN, _, _, hsa, hsb⟩ := hN_ex y.1 s (hy_col y) hs
    have hev : (fun τ => e (Ψ (y, τ))) =ᶠ[𝓝 s] (fun τ => e (Φ_N N (τ - c_ref) y.1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hsa, hsb⟩] with τ hτ
      rw [hΨ_eq_N N y τ hrN.le hτ.1.le hτ.2.le]
    have hEq_s : Ψ (y, s) = Φ_N N (s - c_ref) y.1 := hΨ_eq_N N y s hrN.le hsa.le hsb.le
    have hsrc' : Φ_N N (s - c_ref) y.1 ∈ e.source := hEq_s ▸ hsrc
    have hd_curve := (hΦN_curve N y.1).2 (s - c_ref) (Set.mem_univ _) e he hsrc'
    have hshift : HasDerivAt (fun τ : ℝ => τ - c_ref) 1 s := by
      simpa using (hasDerivAt_id s).sub_const c_ref
    have hd_comp := hd_curve.scomp s hshift
    rw [one_smul] at hd_comp
    have hmem_W : Φ_N N (s - c_ref) y.1 ∈ W_N N :=
      hKN_WN N (htrap_N N y.1 (s - c_ref) hrN.le (by rw [y.2]; exact (haN_bds N).2.le)
        (by rw [y.2]; exact (hbN_bds N).1.le) (by rw [y.2]; linarith) (by rw [y.2]; linarith)
        (s - c_ref) Set.right_mem_uIcc).1
    have hch : chartVec e (X_N N).toFun (e (Φ_N N (s - c_ref) y.1)) =
        (S.X_self.lieDeriv g (Φ_N N (s - c_ref) y.1))⁻¹ •
          chartVec e S.X_self.toFun (e (Φ_N N (s - c_ref) y.1)) := by
      unfold chartVec
      rw [e.left_inv hsrc', hXN_col N _ hmem_W, map_smul, map_smul]
    rw [hch, ← hEq_s] at hd_comp
    exact hd_comp.congr_of_eventuallyEq hev
  have hπ_spread : ∀ x ∈ U_col, |S.r_sm (π_M4 x).1.1 - S.r_sm x.1| ≤ S.R_spread := fun x hx => by
    have h1 := (hΨ_g_spread (π_M4 x) (g x) hx).2.2
    rw [(hUcol_inv x hx).2, abs_sub_comm] at h1
    exact h1
  exact ⟨Ψ, π_M4, hUcol_open, hΨ_sm, hπ_sm, fun y s hs => (hΨ_g_spread y s hs).1,
    hΨ_inv, hΨ_cref, hUcol_inv, hX_pos_col, hΨ_flow, fun y s hs => (hΨ_g_spread y s hs).2.2, hπ_spread⟩

/-! ### Part 2C — Boundary Collar Path Lifting (`M_{1/2}` & `M_{9/2}`) -/

private lemma collar_poly_strictMono {b : ℝ} (hb : |b| ≤ 1) :
    StrictMonoOn (fun t : ℝ => 6 * (t + (1 / 4 : ℝ) * t * (1 - t) * b) - 1 / 2) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : 0 ≤ t₁ + t₂ ∧ t₁ + t₂ ≤ 2 := ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
  have h2 : |1 - (t₁ + t₂)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h3 : |(1 / 4 : ℝ) * (1 - (t₁ + t₂)) * b| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hmul : |1 - (t₁ + t₂)| * |b| ≤ 1 * 1 := mul_le_mul h2 hb (abs_nonneg _) zero_le_one
    linarith
  have hfactor : 3 / 4 ≤ 1 + (1 / 4 : ℝ) * (1 - (t₁ + t₂)) * b := by linarith [(abs_le.mp h3).1]
  have hdiff : (6 * (t₂ + (1 / 4 : ℝ) * t₂ * (1 - t₂) * b) - 1 / 2) -
      (6 * (t₁ + (1 / 4 : ℝ) * t₁ * (1 - t₁) * b) - 1 / 2) =
      6 * (t₂ - t₁) * (1 + (1 / 4 : ℝ) * (1 - (t₁ + t₂)) * b) := by ring
  nlinarith [sub_pos.mpr hlt]

private lemma collar_poly_bounds_bot {b t : ℝ} (hb : |b| ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    -(1 / 2 : ℝ) + (9 / 2 : ℝ) * t ≤ 6 * (t + (1 / 4 : ℝ) * t * (1 - t) * b) - 1 / 2 ∧
    6 * (t + (1 / 4 : ℝ) * t * (1 - t) * b) - 1 / 2 ≤ -(1 / 2 : ℝ) + (15 / 2 : ℝ) * t := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h2 : t * (1 - t) ≤ t := by nlinarith [ht.1, ht.2]
  have hb' := abs_le.mp hb
  constructor <;> nlinarith

private lemma collar_poly_bounds_top {b t : ℝ} (hb : |b| ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (11 / 2 : ℝ) - (15 / 2 : ℝ) * (1 - t) ≤ 6 * (t + (1 / 4 : ℝ) * t * (1 - t) * b) - 1 / 2 ∧
    6 * (t + (1 / 4 : ℝ) * t * (1 - t) * b) - 1 / 2 ≤ (11 / 2 : ℝ) - (9 / 2 : ℝ) * (1 - t) := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h2 : t * (1 - t) ≤ 1 - t := by nlinarith [ht.1, ht.2]
  have hb' := abs_le.mp hb
  constructor <;> nlinarith

set_option maxHeartbeats 1500000 in
/-- **Controlled Bottom-Level Path Lifting (`exists_botLevel_controlled_path_5d`)**:
When `S` has NO index-0 critical points, any two points `a₀, a₁ ∈ S.intermediateLevel 0` (`F = 1/2`)
connected by a path in `CappedCylinder U` inside `r_sm⁻¹([A, B])` are connected by a continuous path
inside `S.intermediateLevel 0` staying in `r_sm⁻¹([A - 2*R_spread - C_end, B + 2*R_spread + C_end])`! -/
theorem exists_botLevel_controlled_path_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C_col : BoundedSpreadBoundaryCollar5D S)
    {C_end : ℝ} (H_end : HasControlledEndPaths5D S C_end)
    (hNo0 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → (S.critIdx w).1 ≠ 0)
    (a₀ a₁ : S.intermediateLevel 0) {A B : ℝ}
    (γ_W : Path a₀.1.1 a₁.1.1)
    (hγ_bds : ∀ s : unitInterval, A ≤ S.r_sm (γ_W s) ∧ S.r_sm (γ_W s) ≤ B) :
    ∃ α : Path a₀ a₁, ∀ s : unitInterval,
      A - (2 * S.R_spread + C_end) ≤ S.r_sm (α s).1.1 ∧
      S.r_sm (α s).1.1 ≤ B + (2 * S.R_spread + C_end) := by
  classical
  have hreg_bot : ∀ w : CappedInterior U, S.F_self w.1 ∈ Set.Ioo (-(1 / 2 : ℝ)) (3 / 4) →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
    intro w hw hcw
    have hidx0 : (S.critIdx w).1 ≠ 0 := hNo0 w hcw
    have hge1 : (1 : ℝ) ≤ ((S.critIdx w).1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hidx0
    linarith [(S.self_indexed w hcw).1, hw.2]
  -- Big radius covering the whole operation:
  let R_max : ℝ := B + 2 * S.R_spread + C_end + 1
  -- Compact subset `K_bot ⊆ P` where `r_sm (cappedBottom U x) ≤ R_max`:
  let K_bot : Set P := {x : P | S.r_sm (cappedBottom U x) ≤ R_max}
  have hKbot_cpt : IsCompact K_bot := by
    have hKbot_eq : K_bot = (fun z : CappedCylinder U => z.1.1) ''
        (S.r_sm ⁻¹' Set.Iic R_max ∩ Set.range (cappedBottom U)) := by
      ext x; constructor
      · intro hx; exact ⟨cappedBottom U x, ⟨hx, x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨hz, y, rfl⟩, rfl⟩; exact hz
    rw [hKbot_eq]
    exact ((S.sublevel_compact R_max).inter_right (isClosed_range_cappedBottom U)).image
      (continuous_fst.comp continuous_subtype_val)
  -- Find uniform `t₀ ∈ (0, 1/8)` so `K_bot × [0, t₀] ⊆ C_col.V₀`!
  let mkBotPt : P × ℝ → CappedCylinder U := fun p =>
    ⟨(p.1, ⟨max 0 (min p.2 (1 / 2)), le_max_left _ _,
      max_le zero_le_one ((min_le_right _ _).trans (by norm_num))⟩),
      Or.inl (Subtype.mk_lt_mk.mpr (max_lt zero_lt_one ((min_le_right _ _).trans_lt (by norm_num))))⟩
  have hmk_cont : Continuous mkBotPt :=
    (continuous_fst.prodMk ((continuous_const.max (continuous_snd.min continuous_const)).subtype_mk _)).subtype_mk _
  have hmk0 : ∀ x : P, mkBotPt (x, 0) = cappedBottom U x := fun x => by
    apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
    change max (0 : ℝ) (min 0 (1 / 2)) = 0; norm_num
  have htube : ∀ x ∈ K_bot, ∃ (W_x : Set P) (δ_x : ℝ), IsOpen W_x ∧ x ∈ W_x ∧ 0 < δ_x ∧
      ∀ y ∈ W_x, ∀ t ∈ Set.Icc (0 : ℝ) δ_x, mkBotPt (y, t) ∈ C_col.V₀ := by
    intro x _
    have hmem : (x, (0 : ℝ)) ∈ mkBotPt ⁻¹' C_col.V₀ := by
      change mkBotPt (x, 0) ∈ C_col.V₀; rw [hmk0]; exact C_col.hM₀_V₀ ⟨x, rfl⟩
    obtain ⟨W_x, V_t, hWx_op, hVt_op, hxW, h0V, hprod⟩ :=
      isOpen_prod_iff.mp (C_col.hV₀_open.preimage hmk_cont) x 0 hmem
    obtain ⟨δ_x, hδx_pos, hball⟩ := Metric.isOpen_iff.mp hVt_op 0 h0V
    refine ⟨W_x, δ_x / 2, hWx_op, hxW, half_pos hδx_pos, fun y hy t ht => hprod ⟨hy, hball ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  choose W_x δ_x hWx_op hxW hδx_pos hWx_V₀ using htube
  obtain ⟨S_fin, hS_cov⟩ := hKbot_cpt.elim_finite_subcover
    (fun x : K_bot => W_x x.1 x.2) (fun x => hWx_op x.1 x.2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW x hx⟩)
  let t₀ : ℝ := if hne : S_fin.Nonempty then min (1 / 8) (S_fin.inf' hne fun x => δ_x x.1 x.2) else 1 / 8
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]; split_ifs with hne
    · exact lt_min (by norm_num) ((Finset.lt_inf'_iff hne).mpr fun x _ => hδx_pos x.1 x.2)
    · norm_num
  have ht₀_le : t₀ ≤ 1 / 8 := by dsimp only [t₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hKbot_V₀ : ∀ x ∈ K_bot, ∀ t ∈ Set.Icc (0 : ℝ) t₀, mkBotPt (x, t) ∈ C_col.V₀ := by
    intro x hx t ht
    obtain ⟨q, hqS, hxq⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
    have hne : S_fin.Nonempty := ⟨q, hqS⟩
    have ht_le : t ≤ δ_x q.1 q.2 := by
      have h1 : t₀ ≤ δ_x q.1 q.2 := by
        dsimp only [t₀]; rw [dite_eq_left hne]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun u : K_bot => δ_x u.1 u.2) hqS)
      exact ht.2.trans h1
    exact hWx_V₀ q.1 q.2 x hxq t ⟨ht.1, ht_le⟩
  -- Pick `ε_0 ∈ (-1/2, 1/2)` strictly below `F_self` on `(r_sm⁻¹(Iic R_max)) \ V₀` AND `< -1/2 + (9/2) * t₀`:
  let K_out : Set (CappedCylinder U) := S.r_sm ⁻¹' Set.Iic R_max \ C_col.V₀
  have hKout_cpt : IsCompact K_out := (S.sublevel_compact R_max).diff C_col.hV₀_open
  have hKout_gt : ∀ z ∈ K_out, -(1 / 2 : ℝ) < S.F_self z := fun z hz => by
    by_contra hle; push Not at hle
    rcases z with ⟨⟨x, t⟩, hw⟩
    by_cases ht0 : (t : ℝ) = 0
    · exact hz.2 (C_col.hM₀_V₀ ⟨x, Subtype.ext (Prod.ext rfl (Subtype.ext ht0.symm))⟩)
    · by_cases ht1 : (t : ℝ) = 1
      · have hxU : x ∈ U := hw.resolve_left (fun h => by have : (t : ℝ) < 1 := h; linarith)
        have hEq' : (⟨(x, t), hw⟩ : CappedCylinder U) = cappedTop U ⟨x, hxU⟩ :=
          Subtype.ext (Prod.ext rfl (Subtype.ext ht1))
        rw [hEq', S.F_self_top] at hle; norm_num at hle
      · have hint : (⟨(x, t), hw⟩ : CappedCylinder U) ∈ CappedInterior U :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        linarith [(S.F_self_int_bounds ⟨⟨(x, t), hw⟩, hint⟩).1]
  have hε0_ex : ∃ ε₀ : ℝ, -(1 / 2 : ℝ) < ε₀ ∧ ε₀ < 1 / 2 ∧ ε₀ < -(1 / 2 : ℝ) + (9 / 2 : ℝ) * t₀ ∧
      ∀ z ∈ K_out, ε₀ < S.F_self z := by
    by_cases hne : K_out.Nonempty
    · obtain ⟨z₀, hz₀, hz₀_min⟩ := hKout_cpt.exists_isMinOn hne S.F_self_continuous.continuousOn
      let m_hi : ℝ := min (1 / 2) (min (-(1 / 2 : ℝ) + (9 / 2 : ℝ) * t₀) (S.F_self z₀))
      have hm_gt : -(1 / 2 : ℝ) < m_hi :=
        lt_min (by norm_num) (lt_min (by linarith) (hKout_gt z₀ hz₀))
      have hm_le_half : m_hi ≤ 1 / 2 := min_le_left _ _
      have hm_le_t0 : m_hi ≤ -(1 / 2 : ℝ) + (9 / 2 : ℝ) * t₀ := (min_le_right _ _).trans (min_le_left _ _)
      have hm_le_z0 : m_hi ≤ S.F_self z₀ := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨(-(1 / 2 : ℝ) + m_hi) / 2, by linarith, by linarith, by linarith, fun z hz => ?_⟩
      have hle_z : S.F_self z₀ ≤ S.F_self z := hz₀_min hz
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      let m_hi : ℝ := min (1 / 2 : ℝ) (-(1 / 2 : ℝ) + (9 / 2 : ℝ) * t₀)
      have hm_gt : -(1 / 2 : ℝ) < m_hi := lt_min (by norm_num) (by linarith)
      exact ⟨(-(1 / 2 : ℝ) + m_hi) / 2, by linarith,
        by linarith [min_le_left (1 / 2 : ℝ) (-(1 / 2 : ℝ) + (9 / 2 : ℝ) * t₀)],
        by linarith [min_le_right (1 / 2 : ℝ) (-(1 / 2 : ℝ) + (9 / 2 : ℝ) * t₀)],
        fun z hz => by rw [hne] at hz; exact hz.elim⟩
  obtain ⟨ε₀, hε0_lo, hε0_half, hε0_t0, hε0_out⟩ := hε0_ex
  -- Build global regular band collar on `((-1/2 + ε₀)/2, 5/8)` containing both `ε₀` and `1/2`!
  let a_open : ℝ := (-(1 / 2 : ℝ) + ε₀) / 2
  have ha_lo : -(1 / 2 : ℝ) < a_open := by dsimp [a_open]; linarith
  have ha_ε : a_open < ε₀ := by dsimp [a_open]; linarith
  have hhalf_in : (1 / 2 : ℝ) ∈ Set.Ioo a_open (5 / 8) := ⟨by linarith, by norm_num⟩
  have hε_in : ε₀ ∈ Set.Ioo a_open (5 / 8) := ⟨ha_ε, by linarith⟩
  have hreg_half : ∀ w : CappedInterior U, (S.F_self ∘ Subtype.val) w = 1 / 2 →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w :=
    fun w hw => hreg_bot w (by change S.F_self w.1 ∈ _; rw [show S.F_self w.1 = 1 / 2 from hw]; norm_num)
  let : ChartedSpace Euc4 {w : CappedInterior U // (S.F_self ∘ Subtype.val) w = 1 / 2} :=
    regularLevelChartedSpace S.F_self_smooth_int hreg_half
  obtain ⟨Ψ, π_M4, _, hΨ_sm, hπ_sm, _, hΨ_inv, hΨ_cref, hUcol_inv, _, _, hΨ_spread, _⟩ :=
    exists_boundedSpread_regular_band_collar_5d S ha_lo (by linarith : a_open < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5 / 8)
      (by norm_num) (fun w hw => hreg_bot w ⟨ha_lo.trans hw.1, hw.2.trans (by norm_num)⟩)
  -- Flow `a₀, a₁` down from `1/2` to `ε₀`:
  have ha₀_eq : (S.F_self ∘ Subtype.val) a₀.1 = 1 / 2 := by simpa using a₀.2
  have ha₁_eq : (S.F_self ∘ Subtype.val) a₁.1 = 1 / 2 := by simpa using a₁.2
  let y₀ : {w : CappedInterior U // (S.F_self ∘ Subtype.val) w = 1 / 2} := ⟨a₀.1, ha₀_eq⟩
  let y₁ : {w : CappedInterior U // (S.F_self ∘ Subtype.val) w = 1 / 2} := ⟨a₁.1, ha₁_eq⟩
  let w₀ : CappedInterior U := Ψ (y₀, ε₀)
  let w₁ : CappedInterior U := Ψ (y₁, ε₀)
  have hw₀_F : S.F_self w₀.1 = ε₀ := (hΨ_inv y₀ ε₀ hε_in).2
  have hw₁_F : S.F_self w₁.1 = ε₀ := (hΨ_inv y₁ ε₀ hε_in).2
  have ha₀_bds := hγ_bds 0; rw [γ_W.source] at ha₀_bds
  have ha₁_bds := hγ_bds 1; rw [γ_W.target] at ha₁_bds
  have hw₀_r : |S.r_sm w₀.1 - S.r_sm a₀.1.1| ≤ S.R_spread := hΨ_spread y₀ ε₀ hε_in
  have hw₁_r : |S.r_sm w₁.1 - S.r_sm a₁.1.1| ≤ S.R_spread := hΨ_spread y₁ ε₀ hε_in
  have hw₀_V₀ : w₀.1 ∈ C_col.V₀ := by
    by_contra hnot
    have hle : S.r_sm w₀.1 ≤ R_max := by
      dsimp only [R_max]; linarith [(abs_le.mp hw₀_r).2, ha₀_bds.2, S.R_spread_pos, H_end.hC_pos]
    have hmem : w₀.1 ∈ K_out := ⟨hle, hnot⟩
    linarith [hε0_out w₀.1 hmem]
  have hw₁_V₀ : w₁.1 ∈ C_col.V₀ := by
    by_contra hnot
    have hle : S.r_sm w₁.1 ≤ R_max := by
      dsimp only [R_max]; linarith [(abs_le.mp hw₁_r).2, ha₁_bds.2, S.R_spread_pos, H_end.hC_pos]
    have hmem : w₁.1 ∈ K_out := ⟨hle, hnot⟩
    linarith [hε0_out w₁.1 hmem]
  -- Extract basepoints `x₀, x₁ ∈ P` and vertical descent paths inside `C_col.V₀` (constant `r_sm`!):
  let x₀ : P := w₀.1.1.1
  let x₁ : P := w₁.1.1.1
  have hx₀_r : S.r_sm (cappedBottom U x₀) = S.r_sm w₀.1 := (C_col.hr_bot_indep w₀.1 hw₀_V₀).symm
  have hx₁_r : S.r_sm (cappedBottom U x₁) = S.r_sm w₁.1 := (C_col.hr_bot_indep w₁.1 hw₁_V₀).symm
  have hx₀_K : x₀ ∈ K_bot := by
    change S.r_sm (cappedBottom U x₀) ≤ R_max; rw [hx₀_r]
    linarith [(abs_le.mp hw₀_r).2, S.R_spread_pos, H_end.hC_pos]
  have hx₁_K : x₁ ∈ K_bot := by
    change S.r_sm (cappedBottom U x₁) ≤ R_max; rw [hx₁_r]
    linarith [(abs_le.mp hw₁_r).2, S.R_spread_pos, H_end.hC_pos]
  have hw₀_t_lt : (w₀.1.1.2 : ℝ) < t₀ := by
    have hF := C_col.hF_collar w₀.1 (Or.inl hw₀_V₀)
    have hbd := (collar_poly_bounds_bot (C_col.hβ_bound (S.r_sm w₀.1)) ⟨w₀.1.1.2.2.1, w₀.1.1.2.2.2⟩).1
    linarith
  have hw₁_t_lt : (w₁.1.1.2 : ℝ) < t₀ := by
    have hF := C_col.hF_collar w₁.1 (Or.inl hw₁_V₀)
    have hbd := (collar_poly_bounds_bot (C_col.hβ_bound (S.r_sm w₁.1)) ⟨w₁.1.1.2.2.1, w₁.1.1.2.2.2⟩).1
    linarith
  -- Construct path `γ_bot : Path (cappedBottom U x₀) (cappedBottom U x₁)` in `r_sm⁻¹([A - R_spread, B + R_spread])`!
  let vertPath : ∀ (w : CappedInterior U), w.1.1.1 ∈ K_bot → (w.1.1.2 : ℝ) < t₀ →
      Path (cappedBottom U w.1.1.1) w.1 := fun w hwK hwt =>
    { toFun := fun s => mkBotPt (w.1.1.1, (s : ℝ) * (w.1.1.2 : ℝ))
      continuous_toFun := hmk_cont.comp (continuous_const.prodMk (continuous_subtype_val.mul continuous_const))
      source' := by simp [hmk0]
      target' := by
        apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
        change max (0 : ℝ) (min (1 * (w.1.1.2 : ℝ)) (1 / 2)) = (w.1.1.2 : ℝ)
        rw [one_mul, min_eq_left (by linarith), max_eq_right w.1.1.2.2.1] }
  have hvert_r : ∀ (w : CappedInterior U) (hwK : w.1.1.1 ∈ K_bot) (hwt : (w.1.1.2 : ℝ) < t₀) (s : unitInterval),
      S.r_sm (vertPath w hwK hwt s) = S.r_sm (cappedBottom U w.1.1.1) := fun w hwK hwt s => by
    have hmem : vertPath w hwK hwt s ∈ C_col.V₀ :=
      hKbot_V₀ w.1.1.1 hwK ((s : ℝ) * (w.1.1.2 : ℝ))
        ⟨mul_nonneg s.2.1 w.1.1.2.2.1, by nlinarith [s.2.2, w.1.1.2.2.1]⟩
    exact C_col.hr_bot_indep _ hmem
  let flowPath : ∀ (y : {w : CappedInterior U // (S.F_self ∘ Subtype.val) w = 1 / 2}),
      Path (Ψ (y, ε₀)).1 y.1.1 := fun y =>
    { toFun := fun s => (Ψ (y, ε₀ + (s : ℝ) * (1 / 2 - ε₀))).1
      continuous_toFun := by
        have hsub : Set.range (fun s : unitInterval => (y, ε₀ + (s : ℝ) * (1 / 2 - ε₀))) ⊆
            Set.univ ×ˢ Set.Ioo a_open (5 / 8) := by
          rintro _ ⟨s, rfl⟩
          exact ⟨trivial, ⟨by nlinarith [s.2.1, hε0_half], by nlinarith [s.2.2, hε0_half]⟩⟩
        exact continuous_subtype_val.comp
          (hΨ_sm.continuousOn.comp_continuous
            (continuous_const.prodMk (continuous_const.add (continuous_subtype_val.mul continuous_const)))
            fun s => hsub ⟨s, rfl⟩)
      source' := by simp
      target' := by
        have h1 : ε₀ + (1 : ℝ) * (1 / 2 - ε₀) = 1 / 2 := by ring
        change (Ψ (y, ε₀ + (1 : ℝ) * (1 / 2 - ε₀))).1 = y.1.1
        rw [h1, hΨ_cref y] }
  have hflow_r : ∀ (y : {w : CappedInterior U // (S.F_self ∘ Subtype.val) w = 1 / 2}) (s : unitInterval),
      |S.r_sm (flowPath y s) - S.r_sm y.1.1| ≤ S.R_spread := fun y s =>
    hΨ_spread y (ε₀ + (s : ℝ) * (1 / 2 - ε₀)) ⟨by nlinarith [s.2.1, hε0_half], by nlinarith [s.2.2, hε0_half]⟩
  let P_bot : CappedCylinder U → Prop := fun z => A - S.R_spread ≤ S.r_sm z ∧ S.r_sm z ≤ B + S.R_spread
  have hpath_trans : ∀ {u v w : CappedCylinder U} (p₁ : Path u v) (p₂ : Path v w),
      (∀ s, P_bot (p₁ s)) → (∀ s, P_bot (p₂ s)) → ∀ s, P_bot ((p₁.trans p₂) s) := by
    intro u v w p₁ p₂ h₁ h₂ s
    rw [Path.trans_apply]; split_ifs
    · exact h₁ _
    · exact h₂ _
  have hpath_symm : ∀ {u v : CappedCylinder U} (p : Path u v),
      (∀ s, P_bot (p s)) → ∀ s, P_bot (p.symm s) := fun p hp s => by
    rw [Path.symm_apply]; exact hp _
  let γ_bot : Path (cappedBottom U x₀) (cappedBottom U x₁) :=
    ((vertPath w₀ hx₀_K hw₀_t_lt).trans (flowPath y₀)).trans
      (γ_W.trans ((flowPath y₁).symm.trans (vertPath w₁ hx₁_K hw₁_t_lt).symm))
  have hγbot_bds : ∀ s : unitInterval, A - S.R_spread ≤ S.r_sm (γ_bot s) ∧ S.r_sm (γ_bot s) ≤ B + S.R_spread := by
    refine hpath_trans _ _ (hpath_trans _ _ ?_ ?_) (hpath_trans _ _ ?_ (hpath_trans _ _ (hpath_symm _ ?_) (hpath_symm _ ?_)))
    · intro s; dsimp only [P_bot]; rw [hvert_r w₀ hx₀_K hw₀_t_lt, hx₀_r]; have h := abs_le.mp hw₀_r; exact ⟨by linarith, by linarith⟩
    · intro s; have h := abs_le.mp (hflow_r y₀ s); exact ⟨by linarith, by linarith⟩
    · intro s; have h := hγ_bds s; exact ⟨by linarith [S.R_spread_pos], by linarith [S.R_spread_pos]⟩
    · intro s; have h := abs_le.mp (hflow_r y₁ s); exact ⟨by linarith, by linarith⟩
    · intro s; dsimp only [P_bot]; rw [hvert_r w₁ hx₁_K hw₁_t_lt, hx₁_r]; have h := abs_le.mp hw₁_r; exact ⟨by linarith, by linarith⟩
  -- Apply `H_end.hBot` to get controlled path `α_P : Path x₀ x₁` in `P`!
  obtain ⟨α_P, hαP_bds⟩ := H_end.hBot x₀ x₁ (A - S.R_spread) (B + S.R_spread) γ_bot hγbot_bds
  -- Lift `α_P` vertically to `α_ε : unitInterval → CappedInterior U` at exact level `F = ε₀` (identical `r_sm`!)
  have hlift_ex : ∀ s : unitInterval, ∃ t ∈ Set.Icc (0 : ℝ) t₀,
      S.F_self (mkBotPt (α_P s, t)) = ε₀ := by
    intro s
    have hK : α_P s ∈ K_bot := by
      change S.r_sm (cappedBottom U (α_P s)) ≤ R_max
      linarith [(hαP_bds s).2, S.R_spread_pos]
    have hcont : ContinuousOn (fun t : ℝ => S.F_self (mkBotPt (α_P s, t))) (Set.Icc 0 t₀) :=
      (S.F_self_continuous.comp (hmk_cont.comp (continuous_const.prodMk continuous_id))).continuousOn
    have h0 : S.F_self (mkBotPt (α_P s, 0)) = -(1 / 2 : ℝ) := by rw [hmk0, S.F_self_bot]
    have ht0_ge : ε₀ ≤ S.F_self (mkBotPt (α_P s, t₀)) := by
      have hV := hKbot_V₀ (α_P s) hK t₀ ⟨ht₀_pos.le, le_rfl⟩
      have hF := C_col.hF_collar _ (Or.inl hV)
      have ht_eq : ((mkBotPt (α_P s, t₀)).1.2 : ℝ) = t₀ := by
        change max (0 : ℝ) (min t₀ (1 / 2)) = t₀
        rw [min_eq_left (by linarith), max_eq_right ht₀_pos.le]
      rw [hF, ht_eq]
      have hbd := (collar_poly_bounds_bot (C_col.hβ_bound (S.r_sm (mkBotPt (α_P s, t₀)))) ⟨ht₀_pos.le, by linarith⟩).1
      linarith
    obtain ⟨t, htIcc, hteq⟩ := intermediate_value_Icc ht₀_pos.le hcont ⟨by linarith, ht0_ge⟩
    exact ⟨t, htIcc, hteq⟩
  choose t_of ht_Icc ht_eq using hlift_ex
  have ht_uniq : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) t₀ →
      S.F_self (mkBotPt (α_P s, t)) = ε₀ → t = t_of s := by
    intro s t ht hFeq
    have hK : α_P s ∈ K_bot := by
      change S.r_sm (cappedBottom U (α_P s)) ≤ R_max; linarith [(hαP_bds s).2, S.R_spread_pos]
    have hV1 := hKbot_V₀ (α_P s) hK t ht
    have hV2 := hKbot_V₀ (α_P s) hK (t_of s) (ht_Icc s)
    have hr1 : S.r_sm (mkBotPt (α_P s, t)) = S.r_sm (cappedBottom U (α_P s)) := C_col.hr_bot_indep _ hV1
    have hr2 : S.r_sm (mkBotPt (α_P s, t_of s)) = S.r_sm (cappedBottom U (α_P s)) := C_col.hr_bot_indep _ hV2
    have hF1 := C_col.hF_collar _ (Or.inl hV1)
    have hF2 := C_col.hF_collar _ (Or.inl hV2)
    have hte1 : ((mkBotPt (α_P s, t)).1.2 : ℝ) = t := by
      change max (0 : ℝ) (min t (1 / 2)) = t; rw [min_eq_left (by linarith [ht.2]), max_eq_right ht.1]
    have hte2 : ((mkBotPt (α_P s, t_of s)).1.2 : ℝ) = t_of s := by
      change max (0 : ℝ) (min (t_of s) (1 / 2)) = t_of s
      rw [min_eq_left (by linarith [(ht_Icc s).2]), max_eq_right (ht_Icc s).1]
    rw [hte1, hr1] at hF1
    rw [hte2, hr2] at hF2
    have hsm := collar_poly_strictMono (C_col.hβ_bound (S.r_sm (cappedBottom U (α_P s))))
    exact hsm.injOn ⟨ht.1, by linarith [ht.2]⟩ ⟨(ht_Icc s).1, by linarith [(ht_Icc s).2]⟩
      (by linarith [ht_eq s])
  -- Continuity of `t_of : unitInterval → ℝ` via compactness of `[0, t₀]` + closed graph!
  have ht_cont : Continuous t_of := by
    rw [continuous_iff_continuousAt]
    intro s₀
    by_contra hnc
    rw [ContinuousAt, Filter.tendsto_iff_ultrafilter] at hnc
    push Not at hnc
    obtain ⟨U_f, hU_le, hU_not⟩ := hnc
    have hmem_Icc : Set.Icc (0 : ℝ) t₀ ∈ Filter.map t_of U_f :=
      Filter.mem_map.mpr (Filter.univ_mem' fun s => ht_Icc s)
    obtain ⟨t_lim, htlim_Icc, htlim_le⟩ :=
      isCompact_Icc.ultrafilter_le_nhds (U_f.map t_of) (Filter.le_principal_iff.mpr hmem_Icc)
    have hpair_tend : Filter.Tendsto (fun s => (α_P s, t_of s)) U_f (𝓝 (α_P s₀, t_lim)) := by
      rw [nhds_prod_eq]
      exact Filter.Tendsto.prodMk
        ((α_P.continuous.continuousAt (x := s₀)).mono_left hU_le) htlim_le
    have hF_tend : Filter.Tendsto (fun s => S.F_self (mkBotPt (α_P s, t_of s))) U_f
        (𝓝 (S.F_self (mkBotPt (α_P s₀, t_lim)))) :=
      (S.F_self_continuous.comp hmk_cont).continuousAt.tendsto.comp hpair_tend
    have hF_const : Filter.Tendsto (fun s => S.F_self (mkBotPt (α_P s, t_of s))) U_f (𝓝 ε₀) := by
      simp_rw [ht_eq]; exact tendsto_const_nhds
    have hlim_eq : S.F_self (mkBotPt (α_P s₀, t_lim)) = ε₀ := tendsto_nhds_unique hF_tend hF_const
    have hEq : t_lim = t_of s₀ := ht_uniq s₀ t_lim htlim_Icc hlim_eq
    exact hU_not (hEq ▸ htlim_le)
  have ht_int : ∀ s : unitInterval, mkBotPt (α_P s, t_of s) ∈ CappedInterior U := fun s =>
    S.mem_cappedInterior_of_F_Ioo (by rw [ht_eq s]; exact hε0_lo) (by rw [ht_eq s]; linarith)
  let liftPt : unitInterval → CappedInterior U := fun s => ⟨mkBotPt (α_P s, t_of s), ht_int s⟩
  have hlift_cont : Continuous liftPt :=
    continuous_induced_rng.mpr (hmk_cont.comp (α_P.continuous.prodMk ht_cont))
  have hlift_0 : liftPt 0 = w₀ := by
    apply Subtype.ext
    have hEq_t : t_of 0 = (w₀.1.1.2 : ℝ) := by
      symm; refine ht_uniq 0 (w₀.1.1.2 : ℝ) ⟨w₀.1.1.2.2.1, hw₀_t_lt.le⟩ ?_
      have hmk_eq : mkBotPt (α_P 0, (w₀.1.1.2 : ℝ)) = w₀.1 := by
        apply Subtype.ext; refine Prod.ext (by rw [α_P.source]) (Subtype.ext ?_)
        change max (0 : ℝ) (min (w₀.1.1.2 : ℝ) (1 / 2)) = (w₀.1.1.2 : ℝ)
        rw [min_eq_left (by linarith), max_eq_right w₀.1.1.2.2.1]
      rw [hmk_eq]; exact hw₀_F
    apply Subtype.ext; refine Prod.ext (by change α_P 0 = x₀; exact α_P.source) (Subtype.ext ?_)
    change max (0 : ℝ) (min (t_of 0) (1 / 2)) = (w₀.1.1.2 : ℝ)
    rw [hEq_t, min_eq_left (by linarith), max_eq_right w₀.1.1.2.2.1]
  have hlift_1 : liftPt 1 = w₁ := by
    apply Subtype.ext
    have hEq_t : t_of 1 = (w₁.1.1.2 : ℝ) := by
      symm; refine ht_uniq 1 (w₁.1.1.2 : ℝ) ⟨w₁.1.1.2.2.1, hw₁_t_lt.le⟩ ?_
      have hmk_eq : mkBotPt (α_P 1, (w₁.1.1.2 : ℝ)) = w₁.1 := by
        apply Subtype.ext; refine Prod.ext (by rw [α_P.target]) (Subtype.ext ?_)
        change max (0 : ℝ) (min (w₁.1.1.2 : ℝ) (1 / 2)) = (w₁.1.1.2 : ℝ)
        rw [min_eq_left (by linarith), max_eq_right w₁.1.1.2.2.1]
      rw [hmk_eq]; exact hw₁_F
    apply Subtype.ext; refine Prod.ext (by change α_P 1 = x₁; exact α_P.target) (Subtype.ext ?_)
    change max (0 : ℝ) (min (t_of 1) (1 / 2)) = (w₁.1.1.2 : ℝ)
    rw [hEq_t, min_eq_left (by linarith), max_eq_right w₁.1.1.2.2.1]
  -- Project `liftPt` up to `M_{1/2}` via `π_M4`!
  have hlift_Ucol : ∀ s : unitInterval, liftPt s ∈ {w : CappedInterior U | (S.F_self ∘ Subtype.val) w ∈ Set.Ioo a_open (5 / 8)} :=
    fun s => by change S.F_self (mkBotPt (α_P s, t_of s)) ∈ Set.Ioo a_open (5 / 8); rw [ht_eq s]; exact hε_in
  let α : Path a₀ a₁ :=
    { toFun := fun s => ⟨(π_M4 (liftPt s)).1, by simpa using (π_M4 (liftPt s)).2⟩
      continuous_toFun := by
        have hπ_cont : ContinuousOn (fun w => (π_M4 w).1) {w : CappedInterior U | (S.F_self ∘ Subtype.val) w ∈ Set.Ioo a_open (5 / 8)} :=
          continuous_subtype_val.comp_continuousOn hπ_sm.continuousOn
        exact continuous_induced_rng.mpr (hπ_cont.comp_continuous hlift_cont hlift_Ucol)
      source' := by
        apply Subtype.ext
        change (π_M4 (liftPt 0)).1 = a₀.1
        rw [hlift_0]; exact congrArg Subtype.val (hΨ_inv y₀ ε₀ hε_in).1
      target' := by
        apply Subtype.ext
        change (π_M4 (liftPt 1)).1 = a₁.1
        rw [hlift_1]; exact congrArg Subtype.val (hΨ_inv y₁ ε₀ hε_in).1 }
  refine ⟨α, fun s => ?_⟩
  have hK : α_P s ∈ K_bot := by
    change S.r_sm (cappedBottom U (α_P s)) ≤ R_max; linarith [(hαP_bds s).2, S.R_spread_pos]
  have hV := hKbot_V₀ (α_P s) hK (t_of s) (ht_Icc s)
  have hrl : S.r_sm (liftPt s).1 = S.r_sm (cappedBottom U (α_P s)) := C_col.hr_bot_indep _ hV
  have hsp : |S.r_sm (π_M4 (liftPt s)).1.1 - S.r_sm (liftPt s).1| ≤ S.R_spread := by
    have h1 := hΨ_spread (π_M4 (liftPt s)) (S.F_self (liftPt s).1) (hlift_Ucol s)
    have hinv : Ψ (π_M4 (liftPt s), S.F_self (liftPt s).1) = liftPt s :=
      (hUcol_inv (liftPt s) (hlift_Ucol s)).2
    rw [hinv, abs_sub_comm] at h1
    exact h1
  have hb := hαP_bds s
  have hsp' := abs_le.mp hsp
  change A - (2 * S.R_spread + C_end) ≤ S.r_sm (π_M4 (liftPt s)).1.1 ∧
    S.r_sm (π_M4 (liftPt s)).1.1 ≤ B + (2 * S.R_spread + C_end)
  rw [hrl] at hsp'
  exact ⟨by linarith, by linarith⟩

end BoundedSpreadRegularCollarsAndPiecewiseWalls5D

#print axioms wallTrapped_posCollinear_spread_le_four
#print axioms spread_of_gap_isolated_blocks
#print axioms spread_of_height_band_edit
#print axioms spread_of_height_band_gap_blocks
#print axioms exists_boundedSpread_height_reparam_5d
#print axioms CoarseWallBand5D.spread_on_band
#print axioms spread_of_piecewise_coarse_walls_5d
#print axioms exists_boundedSpread_regular_band_collar_5d
#print axioms exists_botLevel_controlled_path_5d

end Poincare4DModern.Outer
