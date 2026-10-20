# Actual finite Connelly push assembly on the same mapping cylinder

Task `CX-CONNELLY-FINITE-PUSH-ASSEMBLY`. Four new mathematical modules construct the genuine finite homeomorphism from actual closed local patches. The final result has **no input G, homeomorphism of expanded regions, desired graph law, seam certificate, support certificate, or marker certificate** beyond the original local geometric hypotheses below.

## Exact final input binders

Namespace `Poincare4D.ConnellyFinitePushAssembly`; import `FinitePushHomeomorph`. Under arbitrary topological B and X:

```lean
finitePushHomeomorph
  (e : C(B,X)) (he : IsClosedEmbedding e) {n : ℕ}
  (K : Fin n → Set B) (hK : ∀ i, IsClosed (K i))
  (h : ∀ i, C(K i × I, X))
  (hzero : ∀ i (b : K i), h i (b,0) = e b.val)
  (hh : ∀ i, IsClosedEmbedding (h i))
  (hboundary : ∀ i (q : K i × I), h i q ∈ range e ↔ q.2 = 0)
  (U : Fin n → Set B) (hU : ∀ i, IsOpen (U i))
  (hUK : ∀ i, U i ⊆ K i)
  (hopen : ∀ i, IsOpen
    (h i '' {q : K i × I | q.1.val ∈ U i ∧ (q.2 : ℝ) < 1}))
  (l : Fin n → C(B,ℝ))
  (hl : ∀ i b, l i b ∈ Set.Icc 0 1)
  (hsupport : ∀ i b, b ∉ U i → l i b = 0)
  (hpeak : ∀ b, ∃ i, l i b = 1) :
  X ≃ₜ DifferentialGeometry.Topology.MappingCylinder e
```

The local data are raw fields of the existing closed collar records. No duplicate `ClosedCollarPatch` structure was created. Support subordination from the existing finite bump supplier directly implies hsupport. Peak coverage is supplied by that already proved producer; it is not a terminal-height assumption. No compactness or Hausdorff premise is added beyond the local hypotheses required by the existing single-patch theorem.

Write G for that SAME explicitly constructed homeomorphism. The three proved final laws are:

```
finitePushHomeomorph_graph:
  G (e b) = mappingCylinderProduct e (b,1)

finitePushHomeomorph_fixed_outside:
  (∀ i q, h i q ∈ O) → x ∉ O → G x = mappingCylinderOriginal e x

finitePushHomeomorph_marked_iff:
  (∀ i q, h i q ∈ E ↔ e q.1.val ∈ E) →
  (mappingCylinderRetract e (G x) ∈ E ↔ x ∈ E).
```

O and E are arbitrary subsets of the original X. These are whole-map statements about one G, so several physical markers can be applied to the same G without choosing incompatible witnesses. The support theorem needs only the actual common local-image control and does not require a separately assumed support law for the global result.

## Real finite construction

`FiniteExpandedComposition` uses the actual expanded regions and an explicit dependent `Nat.rec` composition. It proves the graph, marker and support propagation rules, constructs the literal initial X-to-original-region homeomorphism, and uses the existing finite peak termination to prove that the final actual region is the entire SAME MappingCylinder e. The abstract step parameter of this helper is not a parameter of the final theorem.

`ActualFinitePatchSteps` constructs **every** step. Its depth is exactly the real value of the previously proved interval-valued `ConnellyFiniteCoverLowering.finiteBoundedDepth`; `Stage_eq_boundedDepth` records that the actual region uses this same depth. At each actual index `i : Fin n`, `oneStepAt` calls the existing compiled `singlePatchHomeomorph` on the supplied actual h_i. Only an identity-valued equality transport identifies its output with the NEXT actual recursive region. Past n, the original finite cutoff family's zero extension makes the stage unchanged, and `actualStep` is that literal identity transport. No new unrelated depth sequence is introduced.

`ActualFinitePatchSupport` proves the missing common-O fact for the full local H image. On H's positive half its retract is an actual h_i point; on the added negative half it retracts to e(b), which equals h_i(b,0) and is therefore also in O. Consequently an actual region point whose retract lies outside O is outside H's range, and the already proved actual single-patch map fixes it. Finite composition propagates that exact point equality.

`FinitePushHomeomorph` consumes the actual single-patch graph and marker theorems and proves them for these constructed steps. It then composes the actual initial homeomorphism, n actual steps and the proved whole final-region identification. The final graph is the SAME original base b at literal product height one. It does not merely map some unspecified boundary subset to the top.

## Actual physical consumer

The separately proved `exists_actual_closed_physical_collar_patch` supplies the local closed data for any saved coherent Q. DeepSeek's independent finite actual-patch supplier selects a finite family in one actual support band and obtains the SAME-index peaked cutoffs. Those two packets can feed the raw fields above directly. The root then combines this G with the separately owned actual terminal extraction theorem. This packet does not select actual covers, redefine local patch geometry, duplicate finite bump/termination proofs, or repeat the terminal collar extraction.

The mathematical algorithm is Connelly1971, printed180–181. The code uses the original MappingCylinder orientation: Connelly negative signed depth a becomes added-cylinder height `-a`; start a=0 is original X, final a=-1 is the full cylinder, and the tracked original boundary lands at height1.

## Validation and boundaries

Successful mathematical receipts are `FiniteExpandedComposition-002`, `ActualFinitePatchSteps-002`, `ActualFinitePatchSupport-001`, and `FinitePushHomeomorph-002`, all official Lean4.35.0 exit0 with empty logs. The only final all-owned transitive axiom/safety audit, exact source identities and frozen dependency identities are in REPORT.json and READY_FOR_COMMIT.json. Earlier failed/deprecated development receipts are preserved and not counted as final gates.

The final map is genuinely a global X-to-adjoined-cylinder homeomorphism from finite local collar data. This does not by itself claim an already integrated global physical frontier collar, compatible smooth rounding, ambient W isotopy, relative handle exchange, proper product theorem, DET, Casson standardness, or the original Poincaré theorem. Those are separate statements and consumers.

Only this directory was written. No Git, Engine, UI, existing dependency source, other author's directory, or account settings were modified.
