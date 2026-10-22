# Next actual original-disk composition

Proof namespace: `Poincare4D.ActualProtectedDiskReplacement`.
Entry import: `ProtectedMixedRegion` (includes all four proved theorems).
Add this scope's `objects/` to the supplier LEAN_PATH. ALL10/std3/safety PASS;
all current modules and 10 preserved attempts are bound in `VERIFICATION.json`.

1. Obtain G from the already proved original `collarIsolationTarget_holds` for
   SAME W, B, F, N and original normal slices.
2. Call `prepare_original_mixed_region B G ...`. Its V₀ defines
   `Cwork := (planeCoordinates ⁻¹' lens) \ V₀` and
   `allowedU := (planeCoordinates ⁻¹' interior lens) \ closure V₀`.
   Compactness, old-hit movability and all-new-hit containment are outputs.
3. For one actual finite bump family f with f 0 = B.beta, use existing
   `genericMasterStabilityTarget_holds` with B.no_triples. Apply
   `boundary_clean_common_ball` with protected A = preimage frontier lens,
   compact source Sdisk = preimage lens, the same family/zero/η/ε.
   Perform the fixed-sheet Sard choice inside the smaller positive radius.
   Do not independently choose maps satisfying different invariants.
4. Feed that literal beta and its produced rank/interiority/self-transverse/
   no-triples/boundary-clean/replacement properties to
   `protected_disk_of_actual_replacement B V₀ ...`. This yields Bnew on
   SAME W.collar F N, a still thinner final V, and `Bnew.beta = beta`.
   Both original side parameter identities are Bnew.left/Bnew.right.
5. Transfer finite mixed coincidences and tangent complementarity from Cwork
   to the actual interior hit set using step 2, then rewrite by Bnew.beta=beta.
   The **remaining real leaf** is unique disk preimage at every fixed-sheet
   hit (the final clause of `originalInteriorSheetPosition`). It must be
   produced with the same beta, or by a subsequent relative perturbation that
   preserves all already established properties.

Exact new common-ball signature is in `source/BoundaryCleanStability.lean:14`.
Only continuity of the joint family at `(0,z)` for z∈S is needed, plus compact
A⊆S and SAME-family uniform near-diagonal separation. The result η'≤η retains
every previous universal-in-parameter property. The existing generic stability
supplier handles disk no-triples; this scope deliberately does not duplicate it.

The output Bnew is an honest intermediate consumer, not a new generic-disk
producer and not a proof of `originalRelativeMixedPositionTarget`. Its explicit
new-beta hypotheses are the precise upstream obligations. No final Bnew or
successful `FamilyPosition` is assumed.

Short local pointer before Git sealing:
`CD/research/git_codex/actual_protected_disk_replacement_consumer/`;
imports `BoundaryCleanStability` / `ProtectedMixedRegion`; theorem names above.
The parent granted an exclusive exact-manifest index window to seal this scope.
