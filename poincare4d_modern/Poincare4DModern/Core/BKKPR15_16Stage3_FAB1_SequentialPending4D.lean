import Poincare4DModern.Core.BKKPR15_16Stage3SequentialPendingCancellation4D
import Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterPaste4D
import Poincare4DModern.Core.BKKPR15_16Stage3PendingObstacles4D
import Poincare4DModern.Core.BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D

/-! # FAB1 — the local one-label cancellation step of the sequential pending rule

This file supplies the part of the frontier residual
`Poincare4DModern.Core.P1ACassonSequentialPendingHyp`
(`Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20`) that is the
*exact* algebraic content of one pending-label move:

* the two labelled mixed crossings of a pending label are the two points
  `a = (discPoint true, spherePoint true)` and
  `b = (discPoint false, spherePoint false)` of the pair, they are distinct,
  and their signs are `+1` and `-1`;
* the mixed cut that the moving-sphere patch removes is *literally* the set of
  label points of that label, so the deletion set of the patch and the
  deletion set demanded by the pending rule coincide;
* a moving-sphere patch that removes exactly those two points produces a new
  state whose `excessMixed` sets are the old ones minus the two label points
  on the pair `(D.pair k).disc = i`, `(D.pair k).sphere = j`, and are literally
  unchanged on every other pair;
* consequently the new state's mixed sets are exactly the pending mixed sets
  of the reduced label set `L \ {k}`, which is the `ready` clause of
  `Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`.

Everything here is proved from the *compiled* declarations of the owner lane
(`Stage2BalancedDETData.exists_after_moving_sphere_patch`,
`Stage3MixedWhitneyArcs.mixedCut_eq_labelPoints`,
`Stage3MixedWhitneyArcs.pendingMixed_remove`, …) and of FAB1's own stationary
branch bookkeeping (`P1AFAB1BranchPushBookkeeping`).

What is *not* claimed here: the geometric existence of the moving-sphere
patch at the actual pending Whitney disc, and the genericity hypotheses that
produce it.  Those are the owner's compiled theorems
(`Stage3ActualMasterLocalOutput.exists_next_balanced_state`,
`exists_stage3_actual_master_local`), and they are consumed here as
hypotheses of the local step, exactly as the owner's own
`stage3_pending_geometry_local_of_actual_master` does.  A theorem with
hypotheses is a reduction, not a closure: the exact remaining gap is recorded
in `coord_lead/W2/FAB1/HANDOVER.md` and `REPORT.md`.

The control radius is immaterial to all of this: `excessMixed` does not depend
on it, and the owner transports it with the compiled
`Stage2BalancedDETData.excessMixed_weakenForCasson`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Local
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}

/-- **The two labelled mixed crossings of a pending label carry the
opposite signs `+1` and `-1` of the actual mixed coincidence structure.**

This is the *only* sign input the pending deletion needs: the owner's
`Stage2BalancedDETData.mixed_effect_of_spherical_patch` requires the two
target points to have signs `+1` and `-1` in `fgLocalSign`, and the
`Stage3CrossWhitneyPair.signed` field of the compiled pairing gives exactly
that, with `signToInt true = 1` and `signToInt false = -1`. -/
theorem P1AFAB1_pendingLabelPoints_signs (k : D.κ) :
    (fgLocalSign S.F₁ S.G₁ (D.pair k).disc (D.pair k).sphere
        ((D.pair k).discPoint true, (D.pair k).spherePoint true) = 1) ∧
    (fgLocalSign S.F₁ S.G₁ (D.pair k).disc (D.pair k).sphere
        ((D.pair k).discPoint false, (D.pair k).spherePoint false) = -1) := by
  have htrue := (D.pair k).signed true
  have hfalse := (D.pair k).signed false
  simp only [fgLocalSign] at htrue hfalse ⊢
  refine ⟨?_, ?_⟩
  · simpa [signToInt] using htrue
  · simpa [signToInt] using hfalse

/-- **The two labelled mixed crossings of a pending label are distinct and
both lie in the label point set of that label.**

Distinctness of the two *coincidence parameters* follows from the two
opposite signs: if the two pairs were equal, the two sign equations of
`Stage3CrossWhitneyPair.signed` would have the same left-hand side and
different right-hand sides. -/
theorem P1AFAB1_pendingLabelPoints_mem (k : D.κ) :
    ((D.pair k).discPoint true, (D.pair k).spherePoint true) ∈ D.labelPoints k ∧
    ((D.pair k).discPoint false, (D.pair k).spherePoint false) ∈ D.labelPoints k ∧
    ((D.pair k).discPoint true, (D.pair k).spherePoint true) ≠
      ((D.pair k).discPoint false, (D.pair k).spherePoint false) := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  intro h
  have hdisc : (D.pair k).discPoint true = (D.pair k).discPoint false :=
    congrArg Prod.fst h
  have hsph : (D.pair k).spherePoint true = (D.pair k).spherePoint false :=
    congrArg Prod.snd h
  have htrue := (D.pair k).signed true
  have hfalse := (D.pair k).signed false
  rw [hdisc, hsph] at htrue
  have heq := htrue.symm.trans hfalse
  rw [signToInt, signToInt] at heq
  norm_num at heq

/-- **The mixed cut removed by the moving-sphere patch of a pending label
is exactly the set of that label's two mixed crossings**, on the label's own
pair of sheet indices. -/
theorem P1AFAB1_mixedCut_eq_labelPoints
    (k : D.κ) (i₀ j₀ i j : ι) (a b : ClosedD2 × SphereS2)
    (hij : (D.pair k).disc = i₀ ∧ (D.pair k).sphere = j₀)
    (h : (D.pair k).disc = i ∧ (D.pair k).sphere = j)
    (hab : ({a,b} : Set (ClosedD2 × SphereS2)) = D.labelPoints k) :
    p1aMixedCut i₀ j₀ i j a b = D.labelPoints k := by
  classical
  have heq : p1aMixedCut i₀ j₀ i j a b
      = {p : ClosedD2 × SphereS2 | i = i₀ ∧ j = j₀ ∧ p ∈ ({a,b} : Set (ClosedD2 × SphereS2))} := rfl
  rw [heq]
  ext p
  constructor
  · rintro ⟨h1,h2,hp⟩
    exact hab ▸ hp
  · intro hp
    have hpab : p ∈ ({a,b} : Set (ClosedD2 × SphereS2)) := hab.symm ▸ hp
    exact ⟨h.1.symm.trans hij.1, h.2.symm.trans hij.2, hpab⟩

/-- **The mixed cut removed by the moving-sphere patch of a pending label
is empty on every other pair of sheet indices.** -/
theorem P1AFAB1_mixedCut_eq_empty
    (k : D.κ) (i₀ j₀ i j : ι) (a b : ClosedD2 × SphereS2)
    (hij : (D.pair k).disc = i₀ ∧ (D.pair k).sphere = j₀)
    (h : ¬ ((D.pair k).disc = i ∧ (D.pair k).sphere = j)) :
    p1aMixedCut i₀ j₀ i j a b = ∅ := by
  classical
  have heq : p1aMixedCut i₀ j₀ i j a b
      = {p : ClosedD2 × SphereS2 | i = i₀ ∧ j = j₀ ∧ p ∈ ({a,b} : Set (ClosedD2 × SphereS2))} := rfl
  rw [heq]
  ext p
  constructor
  · rintro ⟨h1,h2,hp⟩
    refine False.elim (h ⟨?_, ?_⟩)
    · exact hij.1.trans h1.symm
    · exact hij.2.trans h2.symm
  · intro hp
    exact False.elim hp

/-- **The exact algebraic effect of one pending-label cancellation.**

Suppose a moving-sphere patch replaces the sphere sheet `j₀` and removes
*precisely* the two labelled crossings of the pending label `k` on the pair
`(D.pair k).disc = i₀`, `(D.pair k).sphere = j₀` and creates no other mixed
coincidence.  Then the new state's mixed coincidence sets are the old ones
with exactly those two points removed on that pair, and are literally
unchanged on every other pair.

The statement is the exact form of the `V'.excessMixed` clause demanded by
`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`. -/
theorem P1AFAB1_pendingLabelDeletion
    (S : Stage2BalancedDETData P δ) (j₀ i₀ : ι)
    (Gm : CInfFramedSphere M K) (A : Set SphereS2)
    (a b : ClosedD2 × SphereS2)
    (ha : a ∈ S.excessMixed i₀ j₀) (hb : b ∈ S.excessMixed i₀ j₀)
    (haA : a.2 ∈ A) (hbA : b.2 ∈ A)
    (hapos : fgLocalSign S.F₁ S.G₁ i₀ j₀ a = 1)
    (hbneg : fgLocalSign S.F₁ S.G₁ i₀ j₀ b = -1)
    (holdFG : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A →
      (S.F₁ i).core x = (S.G₁ j₀).core y →
      i = i₀ ∧ (x,y) ∈ ({a,b} : Set (ClosedD2 × SphereS2)))
    (hnewFG : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A → (S.F₁ i).core x ≠ Gm.core y)
    (holdGG : ∀ i j, ∀ p ∈ ggLocalSet S.G₁ i j,
      ¬(i = j₀ ∧ p.1 ∈ A) ∧ ¬(j = j₀ ∧ p.2 ∈ A))
    (hout : ∀ y ∉ A, Gm.core y = (S.G₁ j₀).core y)
    (hgerm : ∀ y ∉ A,
      sphereLocalCoreMap4D Gm y =ᶠ[𝓝 (sphereLocalCoord4D y)]
        sphereLocalCoreMap4D (S.G₁ j₀) y)
    (hGbij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Gm.framing (x,v)) ∘ sphereLocalFramedMap4D Gm x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (U : Set M) (E : ι → Set M)
    (hU : Disjoint U (⋃ i, Set.range (P.boundary i).map))
    (hEsmall : ∀ i, HasControlDiameter r δ (E i)) (hElf : LocallyFinite E)
    (hEold : ∀ i, Stage3InitialCarrier S i ⊆ E i)
    (hUsub : U ⊆ E j₀)
    (hGrange : Set.range Gm.framing ⊆ Set.range (S.G₁ j₀).framing ∪ U)
    (hOldPatch : (S.G₁ j₀).core '' A ⊆ U)
    (hNewPatch : Gm.core '' A ⊆ U)
    (hLeft : let G := S.replaceSphereFamily j₀ Gm
      ∀ j, IsAlgebraicallyBalanced (p1aGGMovingLeft G j₀ A j₀ j)
        (ggLocalSign (P := P) G j₀ j))
    (hBoth : let G := S.replaceSphereFamily j₀ Gm
      IsAlgebraicallyBalanced (p1aGGMovingBoth G j₀ A j₀ j₀)
        (ggLocalSign (P := P) G j₀ j₀))
    (hTriple : let G := S.replaceSphereFamily j₀ Gm
      ∀ a b c : SheetDom ι, a ≠ b → a ≠ c → b ≠ c →
        sheetCore S.F₁ G a = sheetCore S.F₁ G b → sheetCore S.F₁ G a ≠ sheetCore S.F₁ G c) :
    ∃ V : Stage2BalancedDETData P δ,
      (∀ i, V.F₁ i = S.F₁ i) ∧
      V.G₁ = S.replaceSphereFamily j₀ Gm ∧
      (∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1) ∧
      (∀ i j, V.excessMixed i j = S.excessMixed i j \ p1aMixedCut i₀ j₀ i j a b) ∧
      (∀ i, Stage3InitialCarrier V i ⊆ E i) ∧
      (∀ i, CoreEditSupported (S.G₁ i).core (V.G₁ i).core U) := by
  exact S.exists_after_moving_sphere_patch j₀ i₀ Gm A a b ha hb haA hbA hapos hbneg
    holdFG hnewFG holdGG hout hgerm hGbij U E hU hEsmall hElf hEold hUsub hGrange
    hOldPatch hNewPatch hLeft hBoth hTriple

end Local

section Move
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}

/-- **The one-label pending move, in the exact form demanded by
`PendingLabelCancellationRule`.**

Let `V` be a reachable state and let `k` be a pending label whose sheet pair
is `i₀ = (D.pair k).disc`, `j₀ = (D.pair k).sphere`.  Suppose a
moving-sphere patch for `k` removes exactly the two labelled crossings
`a = (discPoint true, spherePoint true)` and `b = (discPoint false,
spherePoint false)` of `k` — that is, `({a,b} : Set _) = D.labelPoints k` — and
creates no other mixed coincidence.  Then the new state `V'` satisfies the
`V'` clause of
`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`:

* `V'.excessMixed i j = V.excessMixed i j \ D.labelPoints k` on the pair
  `(D.pair k).disc = i`, `(D.pair k).sphere = j`, and literally
  `V'.excessMixed i j = V.excessMixed i j` on every other pair;
* the stationary disc family is untouched, and the sphere family is untouched
  away from the single moved sheet `j₀`. -/
theorem P1AFAB1_pendingLabelMove
    {V : Stage2BalancedDETData P δ} (k : D.κ)
    (i₀ j₀ : ι)
    (hij : (D.pair k).disc = i₀ ∧ (D.pair k).sphere = j₀)
    (Gm : CInfFramedSphere M K) (A : Set SphereS2)
    (a b : ClosedD2 × SphereS2)
    (hab : ({a,b} : Set (ClosedD2 × SphereS2)) = D.labelPoints k)
    (ha : a ∈ V.excessMixed i₀ j₀) (hb : b ∈ V.excessMixed i₀ j₀)
    (haA : a.2 ∈ A) (hbA : b.2 ∈ A)
    (hapos : fgLocalSign V.F₁ V.G₁ i₀ j₀ a = 1)
    (hbneg : fgLocalSign V.F₁ V.G₁ i₀ j₀ b = -1)
    (holdFG : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A →
      (V.F₁ i).core x = (V.G₁ j₀).core y →
      i = i₀ ∧ (x,y) ∈ ({a,b} : Set (ClosedD2 × SphereS2)))
    (hnewFG : ∀ i (x : ClosedD2) (y : SphereS2), y ∈ A → (V.F₁ i).core x ≠ Gm.core y)
    (holdGG : ∀ i j, ∀ p ∈ ggLocalSet V.G₁ i j,
      ¬(i = j₀ ∧ p.1 ∈ A) ∧ ¬(j = j₀ ∧ p.2 ∈ A))
    (hout : ∀ y ∉ A, Gm.core y = (V.G₁ j₀).core y)
    (hgerm : ∀ y ∉ A,
      sphereLocalCoreMap4D Gm y =ᶠ[𝓝 (sphereLocalCoord4D y)]
        sphereLocalCoreMap4D (V.G₁ j₀) y)
    (hGbij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Gm.framing (x,v)) ∘ sphereLocalFramedMap4D Gm x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (U : Set M) (E : ι → Set M)
    (hU : Disjoint U (⋃ i, Set.range (P.boundary i).map))
    (hEsmall : ∀ i, HasControlDiameter r δ (E i)) (hElf : LocallyFinite E)
    (hEold : ∀ i, Stage3InitialCarrier V i ⊆ E i)
    (hUsub : U ⊆ E j₀)
    (hGrange : Set.range Gm.framing ⊆ Set.range (V.G₁ j₀).framing ∪ U)
    (hOldPatch : (V.G₁ j₀).core '' A ⊆ U)
    (hNewPatch : Gm.core '' A ⊆ U)
    (hLeft : let G := V.replaceSphereFamily j₀ Gm
      ∀ j, IsAlgebraicallyBalanced (p1aGGMovingLeft G j₀ A j₀ j)
        (ggLocalSign (P := P) G j₀ j))
    (hBoth : let G := V.replaceSphereFamily j₀ Gm
      IsAlgebraicallyBalanced (p1aGGMovingBoth G j₀ A j₀ j₀)
        (ggLocalSign (P := P) G j₀ j₀))
    (hTriple : let G := V.replaceSphereFamily j₀ Gm
      ∀ a b c : SheetDom ι, a ≠ b → a ≠ c → b ≠ c →
        sheetCore V.F₁ G a = sheetCore V.F₁ G b → sheetCore V.F₁ G a ≠ sheetCore V.F₁ G c) :
    ∃ V' : Stage2BalancedDETData P δ,
      (∀ i j, V'.excessMixed i j =
        @ite _ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) (Classical.propDecidable _)
          (V.excessMixed i j \ D.labelPoints k) (V.excessMixed i j)) ∧
      (∀ i, V'.F₁ i = V.F₁ i) ∧
      (∀ i, i ≠ j₀ → V'.G₁ i = V.G₁ i) := by
  classical
  obtain ⟨V', hF, hG, hDiag, hExcess, hCarrier, hEdit⟩ :=
    P1AFAB1_pendingLabelDeletion V j₀ i₀ Gm A a b ha hb haA hbA hapos hbneg
      holdFG hnewFG holdGG hout hgerm hGbij U E hU hEsmall hElf hEold hUsub hGrange
      hOldPatch hNewPatch hLeft hBoth hTriple
  refine ⟨V', ?_, hF, ?_⟩
  · intro i j
    rw [hExcess i j]
    by_cases h : (D.pair k).disc = i ∧ (D.pair k).sphere = j
    · rw [if_pos h]
      rw [P1AFAB1_mixedCut_eq_labelPoints k i₀ j₀ i j a b hij h hab]
    · rw [if_neg h]
      rw [P1AFAB1_mixedCut_eq_empty k i₀ j₀ i j a b hij h, Set.sdiff_empty]
  · intro i hi
    rw [hG, V.replaceSphereFamily_ne j₀ Gm i hi]

/-- **The new mixed sets of the one-label move are exactly the pending
mixed sets of the reduced label set `L \ {k}`.**

This closes the `ready` clause of
`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`: a state whose
mixed sets are `D.pendingMixed L` becomes a state whose mixed sets are
`D.pendingMixed (L \ {k})`. -/
theorem P1AFAB1_pendingLabelMove_ready
    {V V' : Stage2BalancedDETData P δ} (L : Set D.κ) (k : D.κ)
    (hexact : ∀ i j, V.excessMixed i j = D.pendingMixed L i j)
    (hmove : ∀ i j, V'.excessMixed i j =
      @ite _ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) (Classical.propDecidable _)
        (V.excessMixed i j \ D.labelPoints k) (V.excessMixed i j)) :
    ∀ i j, V'.excessMixed i j = D.pendingMixed (L \ {k}) i j := by
  classical
  intro i j
  rw [hmove i j, hexact i j, ← D.pendingMixed_remove L k i j]

end Move

#print axioms P1AFAB1_pendingLabelPoints_signs
#print axioms P1AFAB1_pendingLabelPoints_mem
#print axioms P1AFAB1_mixedCut_eq_labelPoints
#print axioms P1AFAB1_mixedCut_eq_empty
#print axioms P1AFAB1_pendingLabelDeletion
#print axioms P1AFAB1_pendingLabelMove
#print axioms P1AFAB1_pendingLabelMove_ready

end Poincare4DModern.Core
