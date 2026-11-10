# Initial-state supplier accounting — NOT an original initialization theorem

The proved step and iteration are conditional. They clear remaining **interior lens–cap mixed pairs**; every finger adds two physical cap double images and four ordered self-pairs. No unconditional original application and no final simultaneous signed-chart ledger are supplied.

This accounting fixes ONE original `T,hT,w,F,g,S,s₀,E,i,j,D,C` and the corresponding `R,K,z₀,Qt,d`. A proposed canonical starting record is

```
sInit = { β := β₀, f := g, O := O,
          Pacc := ∅, Removed := ∅, addedPairs := ∅, addedImages := ∅ }.
```

For field accounting only, the natural unperturbed candidate is `β₀ = d = lowerTwistActualDisk D.β C.Ψ C.δ C.m`, `O = ∅`, and `t₀ = 1/2`. This choice has several existing conditional suppliers below. It has NOT been shown to satisfy the remaining mixed-position/sphere/exit obligations. A future initializer may instead need a relative perturbation `β₀` and nonempty `O`; this packet neither freezes nor starts that decision.

**Reading the status column:** “supplied, conditional on SAME D/C” means a theorem or data projection really supplies that individual clause at that specific corrected disk. It does NOT construct the whole original joint tuple. “NO SUPPLIER” means no source-bound theorem/application supplying that exact clause on the SAME original initialization tuple was identified in the inspected interfaces. It is not a claim that no related generic lemma exists anywhere in the repository. All missing statements are displayed below with the fixed symbols, rather than silently assuming a successful initial state. No initialization lemma was added or compiled in this phase.

## Pinned suppliers and definitions

| ID | Theorem / projection and module | Last source commit |
|---|---|---|
| A | `Poincare4D.ActualOriginalImmersionCapPair.originalImmersionCapPairTarget_holds`, `OriginalImmersionCapPairMain` | `b2ed4aefe5791f3950494c9318a7b2fdca612c50` |
| B | `Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribedTarget_holds` and `nativeWhitneyTwistCorrectPrescribedFromPairTarget_holds`, `NativeWhitneyTwistCorrectPrescribedMain` | `e249c07d5e515b149a9dfeccbe939a3e6e65080a` |
| C | `CorrectedOriginalWhitneyData.twist` (used as `C.twist`), `NativeWhitneyTwistCorrectPrescribedTarget` | `a52c6ac314d445e8d8d77aff6d86c4d64d25eab0` |
| D | `GlobalIntegerTwistData.smooth`, `.rank`, `.homotopy_interior`, `.whole_boundary_clean`, `NativeWhitneyGlobalIntegerTwistTarget` | `45b885ab30d3d782177f6e7fccf8fd92f48a348f` |
| E | `Poincare4D.ActualNativeWhitneyTwistSelfPairs.nativeWhitneyTwistSelfPairsTarget_holds`, `NativeWhitneyTwistSelfPairsCore` | `46aec153d9723cdd8ad89f28edcf1c6f45905b19` |
| F | `Poincare4D.ActualNativeWhitneySignedBoundaryProtectedRoom.nativeWhitneySignedBoundaryProtectedRoomTarget_holds`, `NativeWhitneySignedBoundaryProtectedRoomCore` | `c30465dff423ffed34bea8743dcce8410e316bc7` |
| G | `Poincare4D.ActualNativeWhitneyTwistSphereReadRetained.nativeWhitneyTwistSphereReadRetainedFromPairTarget_holds`, `NativeWhitneyTwistSphereReadRetainedCore` | `39897e56aad71297dd54cc4dcc82eb5d8ea7a9f8` |
| K | `Eq.refl`, `Iff.rfl`, `id`, Lean `Init` | Lean 4.35.0, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| M | Set/Filter/topology identities named below; `Mathlib.Data.Set.Basic`, `Mathlib.Data.Set.Finite.Basic`, `Mathlib.Order.Filter.Basic`, `Mathlib.Topology.Compactness.Compact`, `Mathlib.Order.Disjoint` and their re-exported basic topology lemmas | inherited Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679` (no library rebuild here) |

Exact paths and SHA-256 for A–G are retained in `dev/probe/phase2/initial_supplier_pins.json`. The table records source inspection, not independent recompilation of those suppliers.

## Original tuple and seven baseline lens fields

| Required initial input / exact clause | Supplier and limitation |
|---|---|
| Original `F,g` with `OriginalImmersionWitness T hT w F g` | **A supplies an existential SAME F/g witness.** Retain its chosen maps throughout; it does not produce the entire S/D/C/history tuple. |
| Original continuous `S` and mark `S s₀ = g z₀` | **NO SUPPLIER** of the same original joint binding identified. Required clause: `Continuous S ∧ S s₀ = g z₀`. Smoothness of an independently given S would imply continuity, but does not supply the mark. |
| `E,i,j,D,C` on this SAME S/g/R | **Conditional suppliers F/B/G**, not closed original initialization: B produces C from D; B/G FromPair consumers require orientation, smooth immersed S/g, finite sphere/cap-double data, the matched circle with both thickenings, and signed pair hypotheses. **NO SUPPLIER** closing those joint original prerequisites is supplied in this packet. Required output is actual data of the exact frozen types, with the SAME F/g/S/mark, not independently selected replacements. |
| `IsOpen O` | At candidate `O = ∅`, supplied by `isOpen_empty` (M). For a future perturbed β₀, **NO SUPPLIER** of an accompanying O was identified; exact clause is `IsOpen O`. |
| `IsCompact (closure O)` | At O empty: `closure_empty`, `isCompact_empty` (M). Otherwise **NO SUPPLIER** of the SAME O with `IsCompact (closure O)`. |
| `closure O ⊆ interior complexLens` | At O empty: `closure_empty`, `Set.empty_subset` (M). Otherwise **NO SUPPLIER** of this exact support condition. |
| `EqOn β₀ d (closure O)ᶜ` | At β₀=d: K, `Eq.refl` pointwise. A different prepared β₀ needs a relative support theorem: **NO SUPPLIER** of that SAME β₀/O clause identified here. |
| `ContMDiff IPlane JFour ∞ β₀` | At β₀=d, **C/D supply `C.twist.smooth`**. This is conditional on the given C; no independent new β₀ is chosen. |
| `∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β₀ z)` | At β₀=d, **C/D supply `C.twist.rank`**, using the definition `complexLens = planeCoordinates ⁻¹' lens`. |
| `∀ z ∈ complexLens, JFour.IsInteriorPoint (β₀ z)` | At β₀=d, **C/D supply `C.twist.homotopy_interior 1`** and the definition of the terminal disk. |

The positive d-fields do not establish the still-missing mixed-position clauses below. In particular an unrelated `OriginalJointMixedCapReady` disk/cap on a unit source is not automatically the same lower-twist lens against this historical g on K.

## Every algebraic field of `capFingerStateRead` at the canonical record

These are genuine generic suppliers once the baseline maps and seven properties have been supplied. They require no new successful arc, window, move or state. They do NOT by themselves produce baseline geometry.

| Initial state field | Generic proved supplier / exact reduction |
|---|---|
| Full same-F witness for initial f | f=g, so A's retained witness `hFg`. |
| O open; compact closure; interior support; agreement with d | The four baseline rows above; not additional consequences of iteration. |
| Lens smoothness, rank and interior values | The three baseline rows above. |
| Whole-L collision iff with β₀ | K: `Iff.rfl`, since initial β=β₀. |
| All-source historical lens value iff over `g '' K ∪ range S` | K: `Iff.rfl`, since initial β=β₀. |
| Lens germ over historical cap values | `Filter.EventuallyEq.rfl`, `Mathlib.Order.Filter.Basic` (M), restricted to the indicated source points. |
| Lens germ over historical sphere values | Same `Filter.EventuallyEq.rfl` (M). |
| Lens frontier germ against β₀ | Same `Filter.EventuallyEq.rfl` (M). |
| Pacc compact | `isCompact_empty` (M). |
| Pacc contained in the open cap ball | `Set.empty_subset` (M). |
| f=g off Pacc | K: `Eq.refl` pointwise, with f=g. |
| Removed subset M₀ | `Set.empty_subset` (M). |
| Removed finite | `Set.finite_empty` (M). |
| Exact mixed ledger `M(β,f)=M₀ \ Removed` | K/M: β=β₀, f=g, `Set.sdiff_empty`. |
| Whole-lens obstacle/source equation | M: `Set.image_empty`, `Set.empty_union`, complement of empty = univ, `Set.preimage_univ`, `Set.inter_univ`, `Set.sdiff_empty`. Both sides reduce to complexLens. |
| All-source cap value iff over sphere/Qt | K: `Iff.rfl`, since f=g. |
| addedPairs finite | `Set.finite_empty` (M). |
| addedImages finite | `Set.finite_empty` (M). |
| Exact cumulative self-pair ledger | `Set.union_empty` (M), f=g. |
| Exact cumulative physical double-image ledger | `Set.union_empty` (M), f=g. |
| Added pairs disjoint from historical pairs | `disjoint_bot_left` (`Mathlib.Order.Disjoint`, M), since the empty set is bottom. |
| Added images disjoint from historical double images | `disjoint_bot_left` (`Mathlib.Order.Disjoint`, M), since the empty set is bottom. |
| Added images contained in f '' Pacc | `Set.empty_subset` (M). |
| Exact historical triple ledger | K: `Eq.refl`, f=g. |
| Historical native self-transversality implies initial native self-transversality | K: `id` / `fun h => h`, f=g. No historical self-transversality or triple-freeness assumption is silently added. |

## Immutable history and fixed exit — exact remaining obligations

Here M₀ is **literally** `{a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2}`.

| Field / exact statement required on the SAME original maps | Supplier status |
|---|---|
| `∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β₀ z = β₀ x → z = x` | At β₀=d, C/D's `C.twist.whole_boundary_clean`, with `planeCoordinates.toHomeomorph.preimage_frontier lens`, supplies this conditional clause. For another prepared β₀ it must be retained by that preparation. |
| `(selfPairs β₀ complexLens).Finite` | At β₀=d, **E** supplies it on the SAME C parameters, using `C.original_open_inverse`, `C.exterior_avoid`, `C.twist`; it does not choose a new correction. |
| `M₀.Finite` | **NO SUPPLIER** of the exact original mixed-set finiteness after the selected preparation identified in the examined interfaces. Neither Q1 nor the step creates this historical premise. |
| `∀ z ∈ interior complexLens, ∀ x ∈ K, β₀ z = g x → x ∈ ball 0 R ∧ (∀ x' ∈ K, g x' = g x → x' = x) ∧ (∀ z' ∈ complexLens, β₀ z' = β₀ z → z' = z)` | **NO SUPPLIER** of these exact whole-K/whole-lens singleton fibres at every original mixed hit. Generic transversality on a different cap/disk does not close this same-map clause. |
| `∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = β₀ z, IsCompl (mfderiv IPlane JFour β₀ z).range (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)` | **NO SUPPLIER** of this exact original mixed complementarity bundle identified. The cap finger's new self-double complementarity is a different conclusion. |
| `{z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S}.Finite` | **NO SUPPLIER** of the complete original interior sphere-foot set identified. G retains/analyses newly added twist hits on its actual choice; that is not finiteness of all pre-existing plus new feet for an arbitrary separately supplied C/β₀. |
| `Disjoint (β₀ '' interior complexLens) (range S ∩ (g '' K))` | **NO SUPPLIER** of the exact same-tuple mixed/sphere triple exclusion identified. |
| `t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η)` | Conditional algebraic candidate t₀=1/2: `D.etaSmall : η ≤ 1/8` and `D.etaPos`, with `originalJetLower η = 4η-η/8`, `originalJetUpper η = 1-4η+η/8`. Thus lower ≤31/64<1/2<33/64≤upper. These are existing data bounds/definitions, not a newly compiled exit selector. |
| `D.Δ t₀ ∈ ball (0 : ℂ) R` | **NO SUPPLIER** retaining this exact source-ball clause on the SAME chosen original D/exit identified in this packet. Middle-arc construction consumes a full Δ-in-ball hypothesis, but its chart read alone is not a replacement for a source-coordinate binding theorem. |
| `∀ x ∈ K, g x = g (D.Δ t₀) → x = D.Δ t₀` | **NO SUPPLIER** of this exact named exit-fibre clause on the same original choice identified. Relevant conditional ingredients are the upper chart and whole-sheet protection away from cap double images; they must be composed with the actual exit-in-K proof. Q1 takes this clause as an input. |
| Initial count `M(sInit).ncard = n` | Once historical finiteness and the initial record are supplied, set `n := M₀.ncard`; K supplies `Eq.refl` after the empty-ledger reductions. No new geometric premise. |
| Selected pair when a round is needed | The proved `FiniteIteration.finite_walk` uses `Set.ncard_pos` with explicit finiteness to select a member. No pair is selected at count zero. Its current official receipt is in this scope; it does not select the original D/C/S tuple. |

## Boundary for the next packets

The remaining initializer must bind ONE compatible original tuple and establish the exact missing clauses above, retaining the same F/g/S/D/C and the chosen β₀/O/t₀. The five missing historical mixed/sphere clauses, original sphere/mark binding, and qualified exit binding cannot be replaced by independent existential witnesses on other maps. Baseline d-regularity and lens self-pair finiteness have conditional suppliers and should be reused, not counted as wholly unproved.

No next packet was claimed or started. This document does not assert an unconditional existence theorem for an arbitrary S/D tuple, does not modify the frozen interfaces, and does not turn the conditional clearing theorem into an original application.
