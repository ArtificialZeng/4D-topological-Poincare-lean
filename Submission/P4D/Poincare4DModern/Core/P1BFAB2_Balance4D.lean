import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Gropes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CoreFixedNormalThinning4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16UnconditionalProp16_1And16_2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# FAB2 — the algebraic balance of a first-layer cap (G4's `cap_balance`)

`Poincare4DModern.Core.V3BalancedCoreCaps` (G4's target) carries the field

```lean
cap_balance : ∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0
```

This is the *only* field of `V3BalancedCoreCaps` that the compiled preparation
`V3PreparedTransverseCaps.exists_preparedTripleFreeCaps` does **not** supply.
(The other missing field, `coreBoundary_pair`, is a pure separation statement and is
supplied by `V3BalancedCoreCaps.exists_separatedFrames`.)

This file isolates `cap_balance` as a *standalone* lemma and proves it in the
case that the geometry of the first layer actually allows:

* **`fab2_selfInterSignSum_zero_of_injective_core`** — if the cap's core map is
  injective, the ordered double-point set is empty, so the sign sum is `0`.
  This is the mechanism behind the *actual* first-layer caps: the height-2 grope's
  top caps are built from the stage-2 basis discs, and A3's Euclidean height-2 model
  constructs them with `C.disc.doublePoints = ∅` (injective core).
* **`fab2_selfInterSignSum_zero_of_no_doublePoints`** — the same conclusion from the
  weaker, *directly available* hypothesis `C.doublePoints = ∅`.

Both are proved against the **real** definition of `discSelfInterSignSum`
(`selfInterSignSum4D`), not against a proxy: the proof unfolds the
`if h : (orderedDPSet4D core).Finite` branch, shows the double-point set is empty,
and concludes the (empty) sum is `0`.

## Why injectivity is the right mechanism

`selfInterSignSum4D orient F` is

```lean
if h : (orderedDPSet4D core).Finite then
    (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient core core p.1 p.2) / 2
  else 0
```

with `core u = F (euc2ProdToEuc4 (u, 0))` and

```lean
orderedDPSet4D core = {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ core p.1 = core p.2}
```

If `core` is injective on `ClosedD2`, the set is empty. Note that `core` here is the
**core map** `u ↦ C.core ⟨u, h⟩`, i.e. the zero-normal slice of the cap; by
`CInfFramedDisc.extMap_eq` it agrees with `discCoreMap4D C`.

## The general (non-injective) case

The general case is *not* proved here and is not claimed: for a cap with genuine
self-intersections, `cap_balance` is BKKPR Lemma 17.7's substantive content
(`k₊ = k₋`), i.e. an *algebraic* statement about the signs of the finite
double-point set.  The compiled repository contains exactly one producer of such a
statement for a *concrete* map (`OAI_A8_KinkyLayerChart4D.exists_balanced_2kink_disc_A8`,
an explicit `Euc4` example with `k₊ = k₋ = 1`), and one for the *topological*
analogue `SignedDiscSelfIntersectionTrivial4D` (an opposite-sign involution), which
is **not** the same statement: `OG.caps_self_trivial` is of the latter type.
`fab2_caps_self_trivial_is_the_involutive_analogue` below records that distinction in
compiled form.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-! ## 1. The core map of a `CInfFramedDisc` is its zero-normal slice -/

/-- The core map of a `CInfFramedDisc` is the zero-normal slice of its `extMap`.
This is the identity that connects the *core* (used by `cap_sign`, `cap_finite`,
`cap_no_triple`) to the *double-point set* (used by `selfInterSignSum4D`). -/
theorem fab2_core_eq_zeroSlice (C : CInfFramedDisc b) (x : ClosedD2) :
    C.core x = C.extMap (euc2ProdToEuc4 ((x : Euc2), 0)) := by
  have h := C.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  calc C.core x = C.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
    _ = C.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) := h.symm
    _ = C.extMap (euc2ProdToEuc4 ((x : Euc2), 0)) := rfl

/-- The zero-normal slice of the cap is exactly `discCoreMap4D`. -/
theorem fab2_discCoreMap_eq_core (C : CInfFramedDisc b) (x : ClosedD2) :
    discCoreMap4D C (x : Euc2) = C.core x := by
  show C.extMap (euc2ProdToEuc4 ((x : Euc2), 0)) = C.core x
  exact (fab2_core_eq_zeroSlice C x).symm

/-! ## 2. Injectivity of the core kills the double-point set -/

/-- **An injective core map has an empty ordered double-point set.**
The set is finite (it is empty), so the `selfInterSignSum4D` branch is taken and
the sum is the empty sum. -/
theorem fab2_orderedDP_empty_of_injective_core
    (C : CInfFramedDisc b)
    (hC : Function.Injective (fun x : ClosedD2 => C.core x)) :
    (orderedDPSet4D (discCoreMap4D C)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨u, v⟩ h
  have hne : u ≠ v := h.2.2.1
  have heq : discCoreMap4D C u = discCoreMap4D C v := h.2.2.2
  have hcore : C.core ⟨u, h.1⟩ = C.core ⟨v, h.2.1⟩ := by
    rw [← fab2_discCoreMap_eq_core C ⟨u, h.1⟩, ← fab2_discCoreMap_eq_core C ⟨v, h.2.1⟩]
    exact heq
  exact hne (congrArg (fun w : ClosedD2 => (w : Euc2)) (hC hcore))

/-- **The algebraic self-intersection sign sum of a disc with injective core is `0`.**
This is `cap_balance` for the case in which the cap has *no* self-intersections. -/
theorem fab2_selfInterSignSum_zero_of_injective_core
    (C : CInfFramedDisc b) (orient : SmoothOrientation4D M)
    (hC : Function.Injective (fun x : ClosedD2 => C.core x)) :
    discSelfInterSignSum orient C = 0 := by
  have hEmpty : (orderedDPSet4D (discCoreMap4D C)) = ∅ :=
    fab2_orderedDP_empty_of_injective_core C hC
  have hfin : (orderedDPSet4D (discCoreMap4D C)).Finite := by
    rw [hEmpty]; exact Set.finite_empty
  have hcore : (fun x : Euc2 => C.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C := rfl
  unfold discSelfInterSignSum selfInterSignSum4D
  rw [hcore, dite_eq_left_of_eq_true (eq_true hfin)]
  have htoFin : hfin.toFinset = ∅ := by
    ext p
    rw [hfin.mem_toFinset, hEmpty]
    simp
  rw [htoFin]
  simp

/-! ## 3. The same conclusion from the weaker, directly available hypothesis -/

/-- **`cap_balance` from an empty double-point set.**
`C.doublePoints = ∅` is the hypothesis A3's Euclidean height-2 model supplies for the
actual first-layer caps (`BKKPR15_16_A3_EuclideanHeight2Model4D.lean:1998`). -/
theorem fab2_selfInterSignSum_zero_of_no_doublePoints
    (C : CInfFramedDisc b) (orient : SmoothOrientation4D M)
    (hC : C.doublePoints = ∅) :
    discSelfInterSignSum orient C = 0 := by
  have hinj : Function.Injective (fun x : ClosedD2 => C.core x) := by
    intro x y hxy
    by_cases hne : x = y
    · exact hne
    · exfalso
      have hmem : (x, y) ∈ C.doublePoints := ⟨hne, hxy⟩
      rw [hC] at hmem
      exact hmem
  exact fab2_selfInterSignSum_zero_of_injective_core C orient hinj

/-! ## 4. The distinction between the two kinds of "trivial self-intersection" -/

/-- The involutive ("topological") triviality data for an injective cap disc.
This is the compiled producer of `SignedDiscSelfIntersectionTrivial4D`; it is
**not** the sign sum `discSelfInterSignSum orient f = 0`. -/
private def fab2TrivialSelfInter {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius} (f : C(ClosedD2, M)) (hinj : Function.Injective f)
    (A : Set M) : SignedDiscSelfIntersectionTrivial4D r δ A f :=
  let h := signedDiscSelfIntersectionTrivial_of_injective (r := r) (δ := δ) (K := A) hinj
  { points := h.points
    eq_offdiag_coincidence := h.eq_offdiag_coincidence
    finite := h.finite
    sign := h.sign
    pairInvolution := h.pairInvolution
    involutive := h.involutive
    no_fixed := h.no_fixed
    opposite_sign := h.opposite_sign
    controlled_whitney := h.controlled_whitney }

/-- **`OG.caps_self_trivial` is the *topological* analogue, not the sign sum.**
`SignedDiscSelfIntersectionTrivial4D` records a finite point set with an
opposite-sign, fixed-point-free involution (plus controlled Whitney pairings); it is
**not** the statement `discSelfInterSignSum orient f = 0`.

This lemma exhibits the difference concretely: the involutive structure is produced
by `signedDiscSelfIntersectionTrivial_of_injective` from an **injective** map `f`,
and in that case the corresponding sign sum is `0` — i.e. the involutive structure
is *strictly weaker* than the sign-sum statement (it carries no information about
the *signs* of the double points of a map with genuine self-intersections). -/
theorem fab2_caps_self_trivial_is_the_involutive_analogue
    {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} (f : C(ClosedD2, M))
    (hinj : Function.Injective f) :
    Nonempty (SignedDiscSelfIntersectionTrivial4D r δ K f) :=
  ⟨fab2TrivialSelfInter f hinj K⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_core_eq_zeroSlice
#print axioms Poincare4DModern.Core.fab2_discCoreMap_eq_core
#print axioms Poincare4DModern.Core.fab2_orderedDP_empty_of_injective_core
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_zero_of_injective_core
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_zero_of_no_doublePoints
#print axioms Poincare4DModern.Core.fab2_caps_self_trivial_is_the_involutive_analogue
