# DS115: actual instant-push component closure

Prove the two exact theorem types in TASK_STATEMENT.lean.txt. That file contains proposition specifications only, not a proved result or an allowed assumption. Implement actual theorems named `component_eq_closure_of_instant_push` and `isCompact_component_iff_closure_component_of_instant_push` in namespace `Poincare4D.InstantPushComponents`, preferably in one mathematical module `InstantPushComponents.lean` plus an all-owned Audit.

Inputs are ONLY: a topological space X; subsets A,B; IsClosed A; B subset A; an actual continuous H : C(unitInterval × A,A); H(0,z)=z; and for EVERY z:A and EVERY strictly positive time s, the ambient value H(s,z) belongs to B. The conclusion is in ambient X:

    connectedComponentIn A x =
      closure (connectedComponentIn B (H (1, (x,hx))))

for every x in A. Then compactness of the actual A component is equivalent to compactness of that actual closure of the B component. Keep the closure: no compactness assertion about the open B component itself is requested. No component equality/equivalence, finite-cover, collar, pi0-injectivity, PC, SC, Morse or geometric certificate is an input. B need not be assumed open; the root application happens to have open B. No local connectedness, Hausdorffness, metrizability or path connectedness is required.

The root separately constructs the ACTUAL regular-tail instant push in `actual_regular_tail_instant_push/ActualRegularTailPush.lean`: A is the closed tail {g >= a}, B the open tail {g > a}; `InstantTailPush.deformation` has exactly type C(I × ClosedTail,ClosedTail), and its zero/positive laws quantify every closed-tail point and every positive time. Do not edit or duplicate that producer. Your theorem is its generic topology consumer. It is not a collar construction, an assumption that a flow crosses physical ends, or a separate assertion about pi0 at physical ends.

## Short proof route

1. For fixed x:A the WHOLE continuous trajectory t↦(H(t,x):X) lies in A, begins at x and ends at H1x. Its preconnected image shows H1x is in the same actual A component as x.
2. Work intrinsically with `connectedComponent (⟨x,hx⟩ : A)` when applying H1:A→X. Its H1 image is preconnected, lies in B and contains H1x. Therefore every H1z with z in that A component lies in the B component of H1x. Use `connectedComponentIn_eq_image hx` to pass between intrinsic subtype and ambient A-component membership; do not invent a new component notion.
3. For z in that A component and s>0, use the ACTUAL time interval `Icc s (1:unitInterval)`. Its trajectory lies in B by positivity at every time t>=s, and contains Hsz and H1z. The image is preconnected, so Hsz belongs to the same B component as H1z, hence the B component of H1x. This argument must include all positive times, not only a sequence or time one.
4. Continuity at 0 and `0∈closure(Ioi (0:unitInterval))` put z in the ambient closure of that B component. `mem_closure_image` and `closure_mono` are the direct APIs. Rewrite H0z=z only after applying continuity.
5. Conversely the B component lies in A because B subset A. It contains H1x, already in x's A component. `IsPreconnected.subset_connectedComponentIn` and `connectedComponentIn_eq` put it in that same A component. That A component is closed, so its closure still lies there. Finish the two inclusions. Derive compactness iff by rewriting the proved equality.

## Exact existing API (official Lean 4.35 environment)

Imports in TASK_STATEMENT.lean.txt are sufficient for the checked API:

- `connectedComponentIn_eq_image (hx : x∈A)` gives `connectedComponentIn A x = Subtype.val '' connectedComponent (⟨x,hx⟩ : A)`.
- `isPreconnected_connectedComponent` and `isPreconnected_connectedComponentIn`.
- `IsPreconnected.image hs f (hf : ContinuousOn f S)`.
- `IsPreconnected.subset_connectedComponentIn hs (hbase : b∈S) (hSA : S⊆A)` gives `S⊆connectedComponentIn A b`.
- `mem_connectedComponent`, `mem_connectedComponentIn`, `connectedComponentIn_subset`.
- `connectedComponentIn_eq (hy : y∈connectedComponentIn A x)` gives equality of the components at x and y.
- `isPreconnected_Icc`, including for the ordered subtype unitInterval.
- `Continuous.continuousOn`, `H.continuous`, `continuous_subtype_val`, `continuous_id.prodMk continuous_const` for trajectory continuity.
- `mem_closure_image (hf : ContinuousAt f x) (hx : x∈closure S)` gives `f x∈closure(f '' S)`.
- `closure_mono`, `closure_minimal`, `IsPreconnected.closure`, `closure_subset_iff_isClosed`.
- `unitInterval.nonneg`, `unitInterval.le_one`, and the subtype-order forms `unitInterval.nonneg'`, `unitInterval.le_one'`.

IMPORTANT: `IsClosed.connectedComponentIn` is NOT exported by these official435 imports; a direct actual lookup reported unknown constant. Do not spend time looking for or rebuilding it. The needed closedness follows from the existing APIs in this short auxiliary derivation (x is in A):

```lean
have hclosed : IsClosed (connectedComponentIn A x) := by
  apply closure_subset_iff_isClosed.mp
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx))
    (closure_minimal (connectedComponentIn_subset A x) hA)
```

For the endpoint, use `closure_Ioi'` with an EXPLICIT nonempty positive interval. Do not use `closure_Ioi`, which requires NoMaxOrder and therefore does not fit the bounded unit interval:

```lean
have hzero : (0 : unitInterval) ∈ closure (Ioi (0 : unitInterval)) := by
  rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from
    ⟨1,by change (0 : ℝ)<1; exact zero_lt_one⟩)]
  exact (show (0 : unitInterval) ≤ 0 from le_rfl)
```

The explicit type on the last line avoids a stuck Preorder metavariable from an unannotated `exact le_rfl`. The closure statement and closed-component auxiliary are only API guide snippets, not an implementation of the requested main theorem. No target proof is supplied by this dispatch packet.

Use the existing official435 environment, adding only your own objects prefix; do not rebuild Mathlib, the root producer, or unchanged dependencies. Keep the packet bounded: start the actual main proof from these APIs; no all-project inventory or component quotient framework. Deliver actual source-bound successful mathematical and all-owned Audit receipts, allowing only propext/Classical.choice/Quot.sound and rejecting owned axioms, unsafe/partial and implementedBy declarations. No claim of a collar, a physical-end pi0 theorem, full closed-tail cleanup or Poincare follows merely from this generic helper.
