# Genuine four-dimensional relative embedded periodic-loop supplier

Status: **AUTHOR_COMPILED_ALL64_STD3**. The actual five-dimensional
regular-level general-position engine, the actual product-model adapter,
and the final original-four-dimensional application all compiled with
official Lean 4.35.0. The complete all-owned transitive-axiom/safety audit
passed. Independent assembled semantic acceptance remains separate.

## Exact final result

Namespace `Poincare4D.FourDimensionalEmbeddedLoopSupplier`, theorem
`exists_relative_embedded_periodic_loop I4`.

The ambient input is any actual smooth boundaryless four-dimensional
manifold: `I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H`, a charted `M`,
`[IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]`. The loop input is
a smooth period-one `γ : ℝ → M`. The relative data are periodic open
`U : Set ℝ`, periodic closed `P : Set ℝ`, and `P ⊆ U`; on `U`, the
original loop has nonzero derivative on `1` and is injective modulo
integer translations. An arbitrary open diagonal relation `O ⊆ M × M`
specifies the allowed approximation.

The output is an actual `γ' : ℝ → M` with all of:

```lean
ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ'
Function.Periodic γ' 1
∀ θ ∈ P, γ' θ = γ θ
∀ θ, (γ θ, γ' θ) ∈ O
∀ θ, mfderiv 𝓘(ℝ, ℝ) I4 γ' θ (1 : ℝ) ≠ 0
∀ θ θ', γ' θ = γ' θ' → ∃ k : ℤ, θ' = θ + k
```

Thus the derivative and modulo-ℤ embedding conditions are explicit terminal
conclusions. No desired embedding, regular-level certificate, approximation
operator or extra manifold structure on the raised model is a final input.
The exact elaborated signature is printed in `build/Audit-001.log`.

## Actual four-to-five-dimensional construction

`FourDimensionalProductModel.lean` constructs

```lean
coordinateEquiv : ((Fin 4 → ℝ) × ℝ) ≃L[ℝ] (Fin 5 → ℝ)
productModel I4 :=
  (I4.prod 𝓘(ℝ, ℝ)).transContinuousLinearEquiv coordinateEquiv
```

The equivalence is the genuine composition of `prodComm` with
`Fin.consEquivL`, placing the new real coordinate first. The natural
`ModelProd H ℝ` atlas is retained on `M × ℝ`. The library's product and
continuous-linear-equivalence transport instances prove `IsManifold` for
this actual model. Boundarylessness is proved from the transported model
range and the actual surjectivity of the coordinate equivalence; it is not
assumed as a new certificate.

The new height `f : M × ℝ → ℝ` is the actual second projection.
`contMDiff_snd` proves its smoothness; `snd_not_isCriticalPointAt` proves
its regularity at every point by the old product projection differential
and the actual identity diffeomorphism between the two models. This uses
the typed differential chain rule and preserves the dependent tangent
point. It does not replace the new-model derivative by an untyped ordinary
derivative equality.

The final theorem forms the constant family `h θ s = (γ θ, 0)` and calls
the genuine `IndexOnePartner.exists_embedded_slices` with ambient dimension
`n = 5`, height `f = Prod.snd`, and regular level `c = 0`.
The relative sets are the first-projection preimages of `U,P`; the relation
on the raised space is the preimage of `O` under the two first projections.
All periodicity, closed/open, fixed-set inclusion, immersion and relative
injectivity hypotheses are proved from the supplied original data.

After the actual engine returns `h'`, the proof selects its slice at
`s = 0 ∈ [0,1]` and sets `γ' θ = (h' θ 0).1`. Smoothness and periodicity
descend through the actual first projection. The fixed-set guarantee
`γ'|P = γ|P` and the original `O` relation descend directly.
Every output point has second coordinate zero, so equality of first
coordinates reconstructs equality of the whole raised points; the engine's
modulo-ℤ injectivity therefore descends. For immersion, the same zero-level
reconstruction writes the raised curve as the zero-coordinate lift of its
first projection. The actual manifold differential chain rule then rules
out a zero derivative of the projected curve. This returns to the **same
original four-dimensional `M,I4`**, rather than weakening the target to a
five-dimensional ambient result or a Euclidean-only chart statement.

## Faithful reference-engine extraction and compatibility

The requested original `Partners/GeneralPosition.olean` was absent from
the tested banks. The initial import probe and actual original-source
attempt truthfully failed at the missing `PartnerMove` object; these
receipts are retained. The unchanged full import chain would require 38
missing DG modules plus a missing Mathlib object, chiefly through unrelated
Morse cancellation/strip results. `MISSING_REFERENCE_CLOSURE.json` records
that inventory. The 38-module fallback was **not** started.

With parent authorization, `ReferenceEmbeddedSlices.lean` instead extracts
the actual target's twelve reference declaration proofs, closed under
their local proof dependencies, plus the exact `isEmbeddedSlice` and
`isEmbeddedOn` definitions. It imports the already-compiled
`Morse.Rearrangement.Transversality` and the manifold general-position bank.
The original `n ≥ 5` hypothesis and all original target premises/conclusions
are retained. No target theorem is replaced by a function input.

`REFERENCE_EXTRACTION.json` binds each copied definition/proof to its exact
original path, line segment and SHA-256, and binds the unchanged complete
reference source files. It also records the compiled extracted-source hash.
Only two old `contDiff_apply ℝ ℝ i₀` calls required the current pinned
Mathlib's explicit type-family argument
`contDiff_apply ℝ (fun _ : Fin n => ℝ) i₀`. Their exact local diff is
`REFERENCE_COMPATIBILITY.patch`. These are elaboration repairs; no
mathematical premise, statement or argument is strengthened or replaced.
The original reference files were not modified.

The borrowed DG statements/proofs retain their original namespace and
definitions. Their source proof attribution is the DG reference library;
Codex supplied the bounded extraction, compatibility repair, actual model
adapter and new four-dimensional consumer.

## Actual successful compiler and axiom evidence

Compiler observed directly: Lean 4.35.0, arm64-apple-darwin24.6.0,
commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release.

| Module | Final successful receipt | Owned declarations |
|---|---|---:|
| `ReferenceEmbeddedSlices` | `build/ReferenceEmbeddedSlices-002.json` | 45 |
| `FourDimensionalProductModel` | `build/FourDimensionalProductModel-005.json` | 18 |
| `FourDimensionalEmbeddedLoopSupplier` | `build/FourDimensionalEmbeddedLoopSupplier-002.json` | 1 |
| all-owned audit | `build/Audit-001.json` | **64 total** |

All final mathematical logs are empty; all four receipts have actual exit
code `0` and source stability. The audit discovers every declaration owned
by each of the three modules, including generated/internal declarations,
and checks its transitive axioms. All 64 use only the allowed subset of
`propext`, `Classical.choice`, `Quot.sound`; owned axioms, unsafe/partial and
`implementedBy` declarations are rejected. The final theorem's separate
`#print axioms` also reports only the standard three.

Final mathematical source SHA-256:

- Reference engine: `892a45771634fa7eee54ecd22d7362d08a6715620fad2bfa2b0cb94cc1993bf7`.
- Actual model adapter: `3291fef6f74247945d882b1333697c271d51a4807dfb09bd13b1a0c96cd162e7`.
- Final four-dimensional supplier: `e1989cf2993c06c8175ed47a6fbd4bdf7950b1f27fc0f9f12000a35720652502`.

`COMPILATION_BINDINGS.json` verifies current final source, environment,
log and output-object hashes against these actual successful receipts,
and records first-resolved objects for the direct imports. Existing
dependency objects were reused without recompilation. Historical failed
receipts are retained with their own historical source hashes; the original
import probe is diagnostic evidence, not a deliverable mathematical module.
`READY_FOR_COMMIT.json` binds final deliverables and receipts. This is not
a clean full-library build or a claim that every imported source was
recompiled or independently reviewed.

## Consumer and remaining scope

This is the smooth relative embedded-loop approximation subnode for the
original physical-end arc construction. It preserves the supplied fixed
closed set, so a later producer can protect prescribed smooth endpoint
pieces. It still requires the displayed smooth periodic input loop and
its existing relative immersion/injectivity region. The already-proved
controlled paths are continuous; constructing their relative smooth loop
input, extracting appropriate embedded arcs, proving neat endpoint
behavior, constructing normal tubes/framings and performing the relative
handle exchange remain separate obligations.

No continuous-path-to-neat-tube, disjoint arc family, handle exchange,
π₀ injection, Whitney/DET, cancellation, proper product or original
Poincare completion is asserted. Only the exclusive new task scope was
written; no Git/index, Engine, other writer's source or synced/reference
source was modified.
