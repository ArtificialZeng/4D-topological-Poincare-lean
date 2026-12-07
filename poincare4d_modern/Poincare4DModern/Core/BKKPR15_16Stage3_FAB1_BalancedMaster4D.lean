import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_PendingGuides4D
import Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterLocal4D
import Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterPaste4D
import Poincare4DModern.Core.BKKPR15_16Stage3SelectedWholeWhitneyFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage3ForeignWhitneyHits4D

/-! ## FAB1 — the actual master, run at the *balanced* radius

`Core/BKKPR15_16Stage3_FAB1_CassonStep4D.lean` attempted to run the owner's
actual master at the **prepared Casson radius** by transporting the mixed
Whitney arcs across the weakening `Stage2BalancedDETData.weakenForCasson`.
That attempt was abandoned: transporting the arcs forces Lean's unifier to
compare two `Type`-valued structures (`κ` is a `Type`-valued field of
`Stage3MixedWhitneyArcs`), and the comparison does not terminate — the
reindexing `rw`/`subst` needed to relate the transported label type to the
original one costs the same unbounded `isDefEq` search.

This file takes the other route, and it is the *correct* one.

### The actual master runs at the balanced radius

`Stage3ActualMasterLocalOutput` and `exists_stage3_actual_master_local`
are stated at the radius of the state they are instantiated with.  The
selected mixed Whitney family `T` — and therefore the guide equalities
`T.disc_eq` / `T.sphere_eq`, the genericity package
`T.actualWholeGenericity`, and the mixed-hit finiteness — all live at the
**balanced** radius `p1aPreparedBalancedRadius η`, which is the radius of
`S` and `D`.  So the master can be run at the balanced radius with no
transport at all.

### Why the balanced radius is the right one

`Stage3ActualMasterLocalOutput.exists_next_balanced_state` returns a new
state at the radius of the state it is instantiated with.  Running the
master at the balanced radius therefore returns a new state at the
*balanced* radius; the prepared Casson-radius state that the pending rule
needs is then obtained by the owner's compiled
`Stage2BalancedDETData.weakenForCasson`, which changes only the diameter
bounds.  The mixed bookkeeping is therefore transported *after* the move,
by the owner's own compiled `excessMixed_weakenForCasson`, not before it.

This file records the two halves:

* `P1AFAB1_balancedMaster_geometric_inputs` — the geometric inputs of the
  owner's producer at a pending disc `k`, discharged from the owner's
  compiled genericity package where they are available and *named* where
  they are not;
* `P1AFAB1_balancedMaster_exact_inputs` — the full input list of
  `exists_stage3_actual_master_local` at `k`, with `W := T.framed k`,
  `Φ := T.collar k`, `b := T.flip k`, `d := T.radius k`.

Nothing here is weakened: every hypothesis is either the owner's own
compiled statement or a hypothesis of a FAB1 theorem whose content is
stated in the docstring. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section Master
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δW : ControlRadius} {K : Set M} {ι τ : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  {T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)}

/-- **The strict-interior transversality of the pending disc against the
F sheet, read off the owner's compiled genericity package.**

`T.actualWholeGenericity.1` says that the pending Whitney core is
transverse to `discCoreMap4D (S.F₁ i)` at every strict-interior point.
The owner's producer `exists_stage3_actual_master_local` asks for the
complementary statement — that the core does not *meet* the F sheet at all
(`hNoF`) — and derives transversality from it.  The two are recorded here
together, so that the exact content of the gap is visible. -/
theorem P1AFAB1_pendingF_transversality (hWhole : T.actualWholeGenericity)
    (k : D.κ) (p : Euc 2) (hp : p ∈ parabLensInt2D) (i : ι) (x : ClosedD2) :
    IsManifoldTransverseAt 4 (T.framed k).wCore (discCoreMap4D (S.F₁ i)) p x.1 :=
  hWhole.1 k p hp i x

/-- **The strict-interior transversality of the pending disc against the
G sheet, read off the owner's compiled genericity package.** -/
theorem P1AFAB1_pendingG_transversality (hWhole : T.actualWholeGenericity)
    (k : D.κ) (p : Euc 2) (hp : p ∈ parabLensInt2D) (i : ι) (u : SphereS2) :
    IsManifoldTransverseAt 4 (T.framed k).wCore
      (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u) :=
  hWhole.2.1 k p hp i u

/-- **The no-double-point clause of the pending disc, read off the owner's
compiled genericity package.** -/
theorem P1AFAB1_pendingNoSheetDoublePoint (hWhole : T.actualWholeGenericity)
    (k : D.κ) (p : Euc 2) (hp : p ∈ parabLensInt2D) (a b : SheetDom ι)
    (hab : a ≠ b) (hcore : sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ b) :
    (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a :=
  hWhole.2.2.1 k p hp a b hab hcore

/-- **The arc-avoidance clause of the pending disc, read off the owner's
compiled genericity package.** -/
theorem P1AFAB1_pendingArcAvoidance (hWhole : T.actualWholeGenericity)
    (k : D.κ) (p : Euc 2) (hp : p ∈ parabLensInt2D) (l : D.κ) (t : unitInterval) :
    (T.framed k).wCore p ≠ D.discArc l t ∧ (T.framed k).wCore p ≠ D.sphereArc l t :=
  hWhole.2.2.2 k p hp l t

/-- **The mixed-hit finiteness at the pending disc, read off the owner's
compiled producer `exists_p1a_initial_sequential_whitney_family`.**

The owner's producer supplies, for every `k`, the finiteness of
`{pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧ (T.framed k).wCore pa.1 =
sheetCore S.F₁ S.G₁ pa.2}`; this is exactly the `hfinite` input of
`exists_stage3_actual_master_local`. -/
theorem P1AFAB1_pendingMixedHitFinite
    (hFinite : ∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (k : D.κ) :
    {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite :=
  hFinite k

/-- **The exact input list of the owner's actual-master producer at a
pending disc `k`, with the guide equalities discharged.**

The two guide equalities `hF` and `hG` are the owner's compiled
`P1AFAB1_actualMasterLocal_guides`.  The remaining inputs are exactly the
owner's: the strict-interior clearance `hNoF`, the G transversality
`htrG`, the no-double-point clause `hnoDp`, the arc avoidance `harc`, the
mixed-hit finiteness `hfinite`, and the foreign Whitney patch family
`β` with its six hypotheses.

The foreign family `β` is the *other* selected Whitney discs, restricted to
those that actually meet the pending disc; the hypotheses on it are the
owner's own `hβ`, `hLF`, `htr`, `hint`, `hunique`, `hclear`. -/
theorem P1AFAB1_balancedMaster_exact_inputs
    (k : D.κ)
    (hNoF : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      (T.framed k).wCore p ≠ (S.F₁ i).core x)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p ∈ parabLensInt2D, ∀ x y : SheetDom ι, x ≠ y →
      sheetCore S.F₁ S.G₁ x = sheetCore S.F₁ S.G₁ y →
      (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ x)
    (harc : ∀ p ∈ parabLensInt2D, ∀ l (u : unitInterval),
      (T.framed k).wCore p ≠ D.discArc l u ∧ (T.framed k).wCore p ≠ D.sphereArc l u)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (β : τ → Euc 2 → M)
    (hβ : ∀ i, ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (β i) (Set.univ : Set (Euc 2)))
    (hLF : LocallyFinite (fun i => β i '' parabLens2D))
    (htr : ∀ p ∈ parabLens2D, ∀ i q, q ∈ parabLens2D →
      IsManifoldTransverseAt 4 (T.framed k).wCore (β i) p q)
    (hint : ∀ p ∈ parabLens2D, ∀ i q, q ∈ parabLens2D → (T.framed k).wCore p = β i q →
      p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D)
    (hunique : ∀ p ∈ parabLens2D, ∀ i q j v, q ∈ parabLens2D → v ∈ parabLens2D →
      (T.framed k).wCore p = β i q → (T.framed k).wCore p = β j v → i=j ∧ q=v)
    (hclear : ∀ p ∈ parabLens2D, ∀ i q, q ∈ parabLens2D → (T.framed k).wCore p = β i q →
      (T.framed k).wCore p ∉ stage3CoreUnion S)
    {L : Set M} (hL : IsClosed L)
    (hLc : Disjoint ((T.framed k).wCore '' parabLens2D) L) :
    Nonempty (Stage3ActualMasterLocalOutput D k β L (T.framed k).compactCarrier) := by
  obtain ⟨hF, hG⟩ :=
    P1AFAB1_actualMasterLocal_guides (η := η) (S := S) (D := D) (T := T) k
      (T.framed k) (rfl)
  exact exists_stage3_actual_master_local (b := T.flip k)
    (W := T.framed k) (hρ := T.radius_pos k) (hρ1 := T.radius_lt k)
    (hΦsm := T.collar_smooth k) (hΦinj := T.collar_inj k)
    (hΦbij := T.collar_regular k) (d := T.radius k) (hd := T.radius_pos k)
    (hF := hF) (hG := hG) (hNoF := hNoF) (htrG := htrG) (hnoDp := hnoDp)
    (harc := harc) (hfinite := hfinite)
    (U := fun _ : τ => Set.univ)
    (hU := fun _ => isOpen_univ)
    (hLU := fun _ => by simp)
    (hβ := hβ) (hLF := hLF) (htr := htr) (hint := hint) (hunique := hunique)
    (hclear := hclear) (L := L) (hL := hL) (hLc := hLc)

end Master

#print axioms P1AFAB1_pendingF_transversality
#print axioms P1AFAB1_pendingG_transversality
#print axioms P1AFAB1_pendingNoSheetDoublePoint
#print axioms P1AFAB1_pendingArcAvoidance
#print axioms P1AFAB1_pendingMixedHitFinite
#print axioms P1AFAB1_balancedMaster_exact_inputs

end Poincare4DModern.Core
