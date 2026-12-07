import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingRule4D
import Poincare4DModern.Core.BKKPR15_16Stage3ClearGuidingStrips4D
import Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D

/-! ## FAB1 — the guide equalities at a selected pending Whitney disc

The owner's compiled producer `exists_stage3_actual_master_local`
(`Core/BKKPR15_16Stage3ActualMasterLocal4D.lean:141`) demands, for the
actual framed Whitney disc `W` on the collar chart `Φ`, the two *guide
equalities*

```
hF : ∀ q : Euc 2, |q 0| ≤ 1 + d/8 → |q 1| ≤ d/8 →
      Φ (parabSheetF q) = D.clearDiscCore k b q
hG : ∀ q : Euc 2, |q 1| ≤ 1 + d/8 → |q 0| ≤ d/8 →
      Φ (parabSheetG q) = D.sphereStripCore k q
```

together with `ρ = W.ρ_c`, `Φ = W.Φ_col` and a positive width `d`.

For the **selected** mixed Whitney family `T` these two equalities are
*not* extra geometric input: they are exactly the two equations that the
selected family already carries, namely

```
T.disc_eq  k : collar k (parabSheetF ![s,t]) = D.orientedDiscStripMap k (flip k) ![s,t,0,0]
T.sphere_eq k : collar k (parabSheetG ![t,s]) = D.sphereStripMap k ![t,s,0,0]
```

together with the unfolding
`D.clearDiscCore k b q = D.orientedDiscStripMap k b ![q 0,q 1,0,0]` and
`D.sphereStripCore k q = D.sphereStripMap k ![q 0,q 1,0,0]`.

So, at the selected pending disc `k`, with

* `W := T.framed k` (so `W.ρ_c = T.radius k` and `W.Φ_col = T.collar k`),
* `Φ := T.collar k`, `b := T.flip k`, `d := T.radius k`,

both guide equalities hold verbatim, because `d/8 = T.radius k / 8`
is strictly smaller than the `T.radius k / 4` window in which
`T.disc_eq` and `T.sphere_eq` are stated.

This file compiles that fact.  It is a *reduction*: it removes one of the
geometric inputs of the owner's actual-master producer, but the producer
still needs the strict-interior clearance `hNoF`, the transversality
`htrG`, the no-double-point clause `hnoDp`, the arc avoidance `harc`,
the mixed-hit finiteness `hfinite` and the foreign Whitney patches
`β`, `L`.  Those remain open and are recorded in
`coord_lead/W2/FAB1/HANDOVER.md`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Guides
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δW : ControlRadius} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)}

/-- **The two guide equalities of the actual-master producer hold at every
selected pending Whitney disc, with `b = T.flip k` and `d = T.radius k`.**

These are exactly the two equations that the selected family carries
(`T.disc_eq`, `T.sphere_eq`), read at the narrower window `d/8`. -/
theorem P1AFAB1_pendingGuideEqualities (k : D.κ) :
    (∀ s t : ℝ, |s| ≤ 1 + T.radius k / 8 → |t| ≤ T.radius k / 8 →
      T.collar k (parabSheetF (WithLp.toLp 2 ![s,t])) =
        D.clearDiscCore k (T.flip k) (WithLp.toLp 2 ![s,t])) ∧
    (∀ t s : ℝ, |s| ≤ 1 + T.radius k / 8 → |t| ≤ T.radius k / 8 →
      T.collar k (parabSheetG (WithLp.toLp 2 ![t,s])) =
        D.sphereStripCore k (WithLp.toLp 2 ![t,s])) := by
  classical
  have hrad : 0 < T.radius k := T.radius_pos k
  constructor
  · intro s t hs ht
    have h := T.disc_eq k s t (by linarith) (by linarith)
    simp only [Stage3MixedWhitneyArcs.clearDiscCore]
    exact h
  · intro t s hs ht
    have h := T.sphere_eq k t s (by linarith) (by linarith)
    simp only [Stage3MixedWhitneyArcs.sphereStripCore]
    exact h

/-- **The two guide equalities of the actual-master producer, in the exact
shape in which `exists_stage3_actual_master_local` consumes them.**

Here `W` is the actual framed Whitney disc of the selected family at `k`,
so that `W.ρ_c = T.radius k` and `W.Φ_col = T.collar k`.  With
`d = T.radius k` the two hypotheses `hF` and `hG` of the owner's producer
are discharged by `P1AFAB1_pendingGuideEqualities`. -/
theorem P1AFAB1_actualMasterLocal_guides (k : D.κ)
    (W : FramedWhitneyDiscOnCollar4D r δW
      (K ∪ ⋃ i, Set.range (P.boundary i).map) (T.radius k) (T.collar k))
    {d : ℝ} (hd : d = T.radius k) :
    (∀ q : Euc 2, |q 0| ≤ 1 + d / 8 → |q 1| ≤ d / 8 →
      T.collar k (parabSheetF q) = D.clearDiscCore k (T.flip k) q) ∧
    (∀ q : Euc 2, |q 1| ≤ 1 + d / 8 → |q 0| ≤ d / 8 →
      T.collar k (parabSheetG q) = D.sphereStripCore k q) := by
  obtain ⟨hF, hG⟩ := P1AFAB1_pendingGuideEqualities (η := η) (S := S) (D := D) (T := T) k
  refine ⟨?_, ?_⟩
  · intro q h0 h1
    rw [hd] at h0 h1
    have hh := hF (q 0) (q 1) h0 h1
    simpa using hh
  · intro q h0 h1
    rw [hd] at h0 h1
    have hh := hG (q 0) (q 1) h0 h1
    simpa using hh

/-- **The width `d = T.radius k` is admissible for the actual-master
producer**: it is positive and it is below `1/4`, so the guide window
`|q 0| ≤ 1 + d/8` is a genuine neighbourhood of the guide arc.

The *moving* patch widths are a separate choice: the owner's
`movingPatch_old_labels` needs `0 < t ≤ D.stripRadius k` and
`1 < s ≤ 1 + D.stripRadius k`, and `D.stripRadius k` is positive, so
such widths exist. -/
theorem P1AFAB1_pendingMoveWidth (k : D.κ) :
    0 < T.radius k ∧ T.radius k < 1/4 ∧ 0 < D.stripRadius k := by
  exact ⟨T.radius_pos k, T.radius_lt k, D.stripRadius_pos k⟩

end Guides

#print axioms P1AFAB1_pendingGuideEqualities
#print axioms P1AFAB1_actualMasterLocal_guides
#print axioms P1AFAB1_pendingMoveWidth

end Poincare4DModern.Core
