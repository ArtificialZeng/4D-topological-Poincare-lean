import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05B_CollarFinalize
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D

/-!
# Close6 Lv0 — survivor-leveling interface for `W2PreparedLeveledTrade5D`

The directed `1 → 3` / `4 → 2` trades of a leveled wall-trapped source (birth of a
cancelling `(2,3)` pair, then cancellation of the old index-one point against the born
index-two point, and dually) leave the *born partners* that survive the cancellation at
the heights of their births: index three just above `2.40`, index two just below `2.60`.
`W2PreparedLeveledTrade5D` needs them at the exact heights `3` and `2`.

Moving them there is not a formality.  A flow line from a surviving index-three point to
an old index-three point (or from an old index-two point to a surviving index-two point)
forces a strict height inequality for *every* function the field is gradient-like for, so
the survivor can never reach the common level without first changing the field.  Such
connections are non-generic (dimension count `1 + 2 < 4` in a regular level) but nothing
in the trade construction excludes them.

This module only fixes the interface:

* `Close6LvRelaxedInterior S f X R` — the interior data consumed by the vertical-collar
  finalizer `w2_swarm_finalize_trade_with_vertical_collars_5d`, except that every critical
  point carries an *adapted* chart (exact quadratic height and exact linear model field)
  and index-three points may sit in `(2.40, 2.45)`, index-two points in `(2.55, 2.60)`;
* `Close6LvExactInterior S f X R` — the same with every critical point at its exact index;
* `Close6LvRelaxedTrade5D` — the trade without leveling;
* `Close6LvSurvivorLeveling5D` — relaxed interior ⇒ exact interior.

`close6Lv_leveledTrade_of_relaxed_and_leveling` proves the residual from the last two.
No new assumption is introduced for the residual itself: the theorem is a reduction.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

section Close6LvInterface

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- An adapted Morse chart of index `k` at `p`: a smooth chart of the maximal atlas, centred
at `p`, on whose closed `r`-ball the height is exactly `f p + morseQuad k 5` and the field is
exactly the linear model `morseGrad2 k`. -/
def Close6LvAdaptedChart (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U))
    (p : CappedInterior U) (k : ℕ) : Prop :=
  ∃ (φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)) (r : ℝ),
    φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) ∧
    p ∈ φ.source ∧ φ p = 0 ∧ 0 < r ∧ Metric.closedBall (0 : Euc 5) r ⊆ φ.target ∧
    (∀ y ∈ Metric.closedBall (0 : Euc 5) r, f (φ.symm y) = f p + morseQuad k 5 y) ∧
    (∀ y ∈ Metric.closedBall (0 : Euc 5) r, chartVec φ X.toFun y = morseGrad2 k y)

/-- The common part of the relaxed and the exact interiors: everything the vertical-collar
finalizer needs except the chart clause. -/
def Close6LvInteriorCore (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U)) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f ∧
  IsMorse 5 f ∧
  (∀ x, -(1 / 2 : ℝ) < f x ∧ f x < 11 / 2) ∧
  (∀ x, 0 ≤ X.lieDeriv f x) ∧
  (∀ x, 0 < X.lieDeriv f x ↔ ¬ IsCriticalPt 5 f x) ∧
  (∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
    IsPosCollinearCurve X γ a b → |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ R) ∧
  (∀ x : CappedInterior U, S.F_self x.1 < 1 / 4 ∨ 19 / 4 < S.F_self x.1 →
    f x = S.F_self x.1 ∧ X.toFun x = S.X_self.toFun x) ∧
  (∀ x : CappedInterior U, 0 < S.F_self x.1 → S.F_self x.1 < 5 → 0 < f x ∧ f x < 5)

/-- Relaxed interior: adapted charts everywhere; index-three points at `3` or in
`(2.40, 2.45)`, index-two points at `2` or in `(2.55, 2.60)`, and no other index. -/
def Close6LvRelaxedInterior (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U)) (R : ℝ) : Prop :=
  Close6LvInteriorCore S f X R ∧
  ∀ p, IsCriticalPt 5 f p → ∃ k : ℕ, Close6LvAdaptedChart f X p k ∧
    ((k = 2 ∧ (f p = 2 ∨ f p ∈ Set.Ioo (2.55 : ℝ) 2.60)) ∨
     (k = 3 ∧ (f p = 3 ∨ f p ∈ Set.Ioo (2.40 : ℝ) 2.45)))

/-- Exact interior: adapted charts everywhere, index two or three, height equal to index. -/
def Close6LvExactInterior (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U)) (R : ℝ) : Prop :=
  Close6LvInteriorCore S f X R ∧
  ∀ p, IsCriticalPt 5 f p → ∃ k : ℕ, Close6LvAdaptedChart f X p k ∧
    (k = 2 ∨ k = 3) ∧ f p = (k : ℝ)

end Close6LvInterface

/-- The two directed trades, without moving the surviving born partners. The output may
use any wall-trapped structure with the same control witness and smoothed radius. -/
def Close6LvRelaxedTrade5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2No05 S.toBoundedSpread → W2CapFreeSlabs5D S →
    HasControlledEndPaths5D S.toBoundedSpread 1 → W2SameLevel S.toBoundedSpread →
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U)) (R : ℝ),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ Close6LvRelaxedInterior S' f X R

/-- Moving the surviving born partners to their exact index heights. -/
def Close6LvSurvivorLeveling5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S)
    (f : CappedInterior U → ℝ) (X : SmoothVectorField 5 (CappedInterior U)) (R : ℝ),
    Close6LvRelaxedInterior S f X R →
    ∃ (f' : CappedInterior U → ℝ) (X' : SmoothVectorField 5 (CappedInterior U)) (R' : ℝ),
      Close6LvExactInterior S f' X' R'

section Close6LvReduction

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- An adapted chart restricts to a `C^1` chart on the open ball with the exact quadratic
height on its whole target, the chart form used by the vertical-collar finalizer. -/
theorem close6Lv_exactChart_of_adapted {f : CappedInterior U → ℝ}
    {X : SmoothVectorField 5 (CappedInterior U)} {p : CappedInterior U} {k : ℕ}
    (h : Close6LvAdaptedChart f X p k) :
    ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ.symm φ.target ∧
      (∀ y ∈ φ.target, f (φ.symm y) = f p + morseQuad k 5 y) := by
  obtain ⟨φ, r, hφ, hp, hp0, hr, hcb, hF, _⟩ := h
  have hsm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas hφ
  have hsms : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ
  let s : Set (CappedInterior U) := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc 5) r
  have hs : IsOpen s := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  let ψ := φ.restrOpen s hs
  have hψt : ∀ y ∈ ψ.target, y ∈ φ.target ∧ y ∈ Metric.ball (0 : Euc 5) r := by
    intro y hy
    have hy' : y ∈ φ.target ∩ φ.symm ⁻¹' s := by simpa [ψ] using hy
    refine ⟨hy'.1, ?_⟩
    have h2 := hy'.2.2
    rwa [Set.mem_preimage, φ.right_inv hy'.1] at h2
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · change p ∈ φ.source ∩ s
    refine ⟨hp, hp, ?_⟩
    simp [hp0, hr]
  · change φ p = 0
    exact hp0
  · exact (hsm.of_le (by simp)).mono (fun x hx => by
      have hx' : x ∈ φ.source ∩ s := by simpa [ψ] using hx
      exact hx'.1)
  · exact (hsms.of_le (by simp)).mono (fun y hy => (hψt y hy).1)
  · intro y hy
    exact hF y (Metric.ball_subset_closedBall (hψt y hy).2)

/-- The exact interior feeds the vertical-collar finalizer. -/
theorem close6Lv_trade_of_exactInterior
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    {f : CappedInterior U → ℝ} {X : SmoothVectorField 5 (CappedInterior U)} {R : ℝ}
    (h : Close6LvExactInterior S f X R) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧
        W2CollarVertical5D C' := by
  obtain ⟨⟨hR, hf, hm, hb, hnn, hpos, hspread, hends, hmid⟩, hcharts⟩ := h
  refine w2_swarm_finalize_trade_with_vertical_collars_5d S C f X R hR hf hm hb hnn hpos hspread
    hends hmid ?_
  intro p hp
  obtain ⟨k, hA, hk, hfp⟩ := hcharts p hp
  obtain ⟨φ, hsrc, h0, hsm, hsms, hquad⟩ := close6Lv_exactChart_of_adapted hA
  exact ⟨k, φ, hk, hfp, hsrc, h0, hsm, hsms, hquad⟩

end Close6LvReduction

/-- **Reduction.** The trade without leveling together with survivor leveling proves the
frozen residual `W2PreparedLeveledTrade5D`. -/
theorem close6Lv_leveledTrade_of_relaxed_and_leveling
    (hTrade : Close6LvRelaxedTrade5D) (hLevel : Close6LvSurvivorLeveling5D) :
    W2PreparedLeveledTrade5D := by
  intro P _ _ _ _ _ _ U hU D eU δ S C hδ hNo05 hcap hend hSame
  obtain ⟨S', C', f, X, R, hW, hr, hRel⟩ := hTrade S C hδ hNo05 hcap hend hSame
  obtain ⟨f', X', R', hExact⟩ := hLevel S' C' f X R hRel
  obtain ⟨T, CT, hTW, hTr, hPure, hSameT, hVert⟩ := close6Lv_trade_of_exactInterior S' C' hExact
  exact ⟨T, CT, hTW.trans hW, hTr.trans hr, hPure, hSameT, hVert⟩

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.close6Lv_exactChart_of_adapted
#print axioms Poincare4DModern.Outer.close6Lv_trade_of_exactInterior
#print axioms Poincare4DModern.Outer.close6Lv_leveledTrade_of_relaxed_and_leveling
