# LEAD-CX-CAPINIT — packet design (2026-11-13)

This is a conditional initializer for the original iteration accepted at `7310d6ade9dc91185b57b49353100a9f46345b01`. Every round removes one **mixed lens–cap pair** and **adds cap double points**. The original `poincare_4d_topological` is INCOMPLETE.

Fix the SAME `T hT w F g S s₀ E i j D C` as `originalAccumulatedCapFingerIterationTarget`. Put `v := (T.children 1 w).1`, use the original incoming chart/manifold instances, `R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)`, `K := closedBall (0:ℂ) R`, `z₀ := originalDiskGluing T w (originalHit T w)`, and `Qt := (ieMarkedChart T v hT (T.children 1 w).2).toPartialEquiv '' unitTorus`. The initial cap is **f = g**. This packet investigates the canonical choice **β₀ = d := lowerTwistActualDisk D.β C.Ψ C.δ C.m**, **O = ∅**, **t₀ = 1/2**. No fixed D/C/g/S is replaced. It supplies no arbitrary relative perturbation of d.

The preceding accounting has thirteen table rows labelled NO SUPPLIER; separating continuity from the mark gives the fourteen input fields used here. The absence of a closed original joint tuple is an additional data-construction boundary, not a consequence of the conditional helpers.

## Provable packets, in compilation order

### P1 — empty cumulative state (S, provable now)

Frozen statement: `initialEmptyTarget` in `InitialEmptyTarget.lean`. Its exact Lean definition is:

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (Fw : (ℂ → X) → Prop) (g d : ℂ → X) (R : ℝ)
  (S : CellBoundary 3 → X) (Qt : Set X),
  Fw g → ContMDiff IPlane JFour ∞ d →
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour d z)) →
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (d z)) →
  capFingerStateRead X Fw g d d R S Qt (emptyInitialState g d)
```

`emptyInitialState g d = {β := d, f := g, O := ∅, Pacc := ∅, Removed := ∅, addedPairs := ∅, addedImages := ∅}`. Substitute the original `X := ieSet T v`, `Fw := OriginalImmersionWitness T hT w F` and the fixed maps above. This supplies the four support fields (4–7) and every algebraic state field. It consumes the retained original witness hFg, elementary Set/Filter identities, `isOpen_empty`, `isCompact_empty`, and `Filter.EventuallyEq.rfl`; no geometric choice is made.

### P2 — regularity and finite self-pairs of the SAME corrected lens (S, provable now)

Frozen statement: `initialLensTarget` / `initialLensRead` in `InitialLensTarget.lean`.

```lean
∀ X [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (ι : Type) (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
  (E : ι ≃ expandedSphereHits S g R) (i j : ι)
  (D : ProtectedOriginalSignedBoundaryData S g R E i j)
  (C : CorrectedOriginalWhitneyData D),
  initialLensRead X (lowerTwistActualDisk D.β C.Ψ C.δ C.m)
```

`initialLensRead X d` is precisely: smooth d, injective differential on complexLens, interior image there, frontier-to-whole-lens singleton fibres, and finite `selfPairs d complexLens`. It consumes `C.twist.smooth`, `.rank`, `.homotopy_interior 1`, `.whole_boundary_clean`, and ONE `nativeWhitneyTwistSelfPairsTarget_holds` at the SAME C parameters. It supplies the three regularity inputs of P1 and the first two historical clauses. It does not prove mixed general position.

### P3 — qualified midpoint exit (S, provable now)

Frozen statement: `initialExitTarget` in `InitialExitTarget.lean`.

```lean
∀ X [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (ι : Type) (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
  (E : ι ≃ expandedSphereHits S g R) (i j : ι)
  (D : ProtectedOriginalSignedBoundaryData S g R E i j),
  (1/2 : ℝ) ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) ∧
  (D.Δ (1/2) ∈ ball (0:ℂ) R →
    ∀ x ∈ closedBall (0:ℂ) R, g x = g (D.Δ (1/2)) → x = D.Δ (1/2))
```

It consumes D.etaSmall/etaPos, D.lowerTime/upperTime, D.upperChart and D.wholeSheetProtection. The midpoint lies in D's upper chart and that chart avoids cap double images. Given the SAME midpoint lies in K, a second K-preimage would put its value in `doublePointImages g K`, a contradiction. This supplies field 14 conditional on field 13; field 13 remains open. It does not infer source membership from membership of the image in g '' K.

## DESIGN-OPEN packets, to be frozen as named Props

### R1 — original sphere/mark joint binding (DESIGN-OPEN)

`initialMarkPacket S s₀ g z₀ := Continuous S ∧ S s₀ = g z₀` supplies fields 1–2. The fixed `E,i,j,D,C` must already be data on THIS S/g/R (field 3). No supplier constructs that entire compatible original tuple. The assembly quantifies over it explicitly, exactly as the accepted iteration does; it is not an existence assertion for this tuple. Corrected-data existence for a fixed D does not close its original prerequisites. `originalMarkedTorusSphereTarget_holds` supplies an existential smooth qT with range Qt, but does not identify qT with the fixed S or supply compatible fixed D/C; it is not substituted for S. This boundary is reported separately and is never hidden as a proved initialization.

The unsupplied joint-data producer, in the original context fixed above, would have to return at least:

```lean
∃ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
  (E : ι ≃ expandedSphereHits S g R) (i j : ι)
  (D : ProtectedOriginalSignedBoundaryData S g R E i j)
  (C : CorrectedOriginalWhitneyData D),
  initialMarkPacket S s₀ g z₀
```

R2 and R3 must hold on that producer's SAME outputs. The present assembly takes those data as fixed parameters and `initialMarkPacket` as their R1 read; it proves no such existential producer. This distinction is part of the residual, not a completed field.

### R2 — corrected-lens mixed/sphere position (DESIGN-OPEN)

`initialMixedPacket X g d R S` supplies fields 8–12, grouped because they require the SAME disk in relative general position against BOTH original sheets. With `M₀ := {a : ℂ×ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ d a.1 = g a.2}`, the exact statement is:

```lean
M₀.Finite ∧
(∀ z ∈ interior complexLens, ∀ x ∈ K, d z = g x →
  x ∈ ball (0:ℂ) R ∧
  (∀ x' ∈ K, g x' = g x → x' = x) ∧
  (∀ z' ∈ complexLens, d z' = d z → z' = z)) ∧
(∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = d z,
  IsCompl (mfderiv IPlane JFour d z).range
    (((tangentTransport h).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g x)).range)) ∧
{z : ℂ | z ∈ interior complexLens ∧ d z ∈ range S}.Finite ∧
Disjoint (d '' interior complexLens) (range S ∩ (g '' K))
```

No exact same-map supplier was identified. A theorem about new twist hits alone does not supply the complete sphere-foot set; a theorem about a different generic cap/lens does not supply this statement. In particular `OriginalJointMixedCapReady` concerns its own cap on the unit source against g on OriginalExpandedDisk; those are not the SAME corrected lens d on complexLens and historical closed ball K. If this fails for the unperturbed d, a future packet must design a relative preparation and preserve the other fields; that work is not started here.

### R3 — SAME midpoint in the open cap source (DESIGN-OPEN)

`initialExitPacket ... D := D.Δ (1/2) ∈ ball (0:ℂ) R` supplies field 13. The original middle-arc construction consumes an entire Δ-in-ball premise, but the retained D interface does not store it. No exact source binding at the SAME D was identified. It cannot be replaced by an unrelated path.

## Dependency pins

| Consumed supplier / definitions | Module | Source commit |
|---|---|---|
| OriginalImmersionWitness; existing original witness existence (reference only) | OriginalImmersionCapPairTarget / OriginalImmersionCapPairMain | `b2ed4aefe5791f3950494c9318a7b2fdca612c50` (Main) |
| CorrectedOriginalWhitneyData, C.twist projections | NativeWhitneyTwistCorrectPrescribedTarget | `a52c6ac314d445e8d8d77aff6d86c4d64d25eab0` |
| GlobalIntegerTwistData projections | NativeWhitneyGlobalIntegerTwistTarget | `45b885ab30d3d782177f6e7fccf8fd92f48a348f` |
| nativeWhitneyTwistSelfPairsTarget_holds | NativeWhitneyTwistSelfPairsCore | `46aec153d9723cdd8ad89f28edcf1c6f45905b19` |
| ProtectedOriginalSignedBoundaryData upper chart/protection | NativeWhitneySignedBoundaryProtectedRoomTarget | `bf425178eac1a25f6c7ac35ab6e8236b960c976a` |
| Conditional protected-room existence (reference only) | NativeWhitneySignedBoundaryProtectedRoomCore | `c30465dff423ffed34bea8743dcce8410e316bc7` |
| Conditional corrected-data existence (reference only) | NativeWhitneyTwistCorrectPrescribedMain | `e249c07d5e515b149a9dfeccbe939a3e6e65080a` |
| originalAccumulatedCapFingerIterationTarget_holds | CapFingerIteration | `7310d6ade9dc91185b57b49353100a9f46345b01` |
| originalAccumulatedCapFingerStepTarget_holds | CapFingerCore | `7310d6ade9dc91185b57b49353100a9f46345b01` |
| Set/Filter/topology identities | inherited Mathlib, no rebuild | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Existential marked torus sphere (reference only; not the fixed S) | OriginalMarkedTorusSphereCore | `fe83d3c50cde38a1e7a0dd9ca5e9bf8dadb368cf` |
| Other cap/source mixed preparation (reference only) | OriginalJointMixedCore | `0c1fffe85619f68786af2c31d25949d045f21483` |
| kernel | Lean 4.35.0 | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |

DAG: P2 → P1; P3 + R3 → qualified exit; P2 + R2 → full immutable history; R1 + history + P1 + qualified exit + accepted step/iteration → InitialStateAssembly. The assembly's three named Prop hypotheses are exactly R1–R3; the original witness and the original joint data remain explicit fixed parameters. No state/history/exit-uniqueness hypothesis is added separately.

Not claimed: an unconditional original initialization, existence of the fixed original joint tuple, an arbitrary perturbed initial lens, a final signed chart ledger, or completion of the original theorem.
