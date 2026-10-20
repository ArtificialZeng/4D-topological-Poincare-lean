# Frozen author result: fixed original regular-level arc transversality

**Actual terminal compiled; ALL21 audit passed.** Namespace `Poincare4D.RegularLevelArcTransversality`. This constructs a genuine smooth ambient perturbation of the SAME original curve relative to BOTH original endpoints, transverse to the SAME original height level. No desired field, flow, support, perturbation or transversality certificate is a final premise.

## Precise terminal

`CompactFlowLocalization.exists_supported_regular_level_arc_transversality` (module name; theorem is in the namespace above) accepts:

- a T2 sigma-compact smooth manifold `M` with ORIGINAL boundaryless model `𝓘(ℝ, Euclidean4)`;
- globally smooth `f : M → ℝ`, the original real level `a`, and genuine regularity `∀ x, f x = a → mfderiv f x ≠ 0`;
- SAME globally smooth `γ : ℝ → M`, nonzero velocity and injectivity on closed `[0,1]`;
- open `D` containing that actual closed arc; original endpoint inequalities `f (γ 0) ≠ a`, `f (γ 1) ≠ a`.

It produces `F : Diffeomorph I4 I4 M M ∞` and `K : Set M` such that:

```lean
IsCompact K ∧ K ⊆ D ∧
(∀ x ∉ K, F x = x) ∧ (∀ x ∉ K, F.symm x = x) ∧
F (γ 0) = γ 0 ∧ F (γ 1) = γ 1 ∧
∀ t ∈ Set.Icc (0 : ℝ) 1, f (F (γ t)) = a →
  deriv (fun s => f (F (γ s))) t ≠ 0
```

Thus it changes the actual ambient arc by an actual ambient diffeomorphism, fixes the original endpoints and level function, and proves ordinary scalar derivative transversality, including all closed-interval parameters. It does not replace the original level by a selected regular level in the conclusion. The supplied original curve regularity/injectivity remain transparent inputs; the perturbation argument itself works for arbitrary smooth curves satisfying the remaining hypotheses, hence does not use these two stronger inputs to manufacture a transversality certificate.

No `ConnectedSpace M`, ambient complete metric, globally regular band through critical points, boundaryless cobordism `W`, or simply-connected level is inferred. The model itself is boundaryless Euclidean4. A later original-`R` wrapper must instantiate the real regular-value and endpoint inequalities from its actual data; this candidate does not assert that wrapper as already proved.

## Constructed proof path

`SupportedRegularField.exists_local_normalized_field` uses the true regular-coordinate inverse-function theorem at each actual regular point. Its product-manifold to normed-product conversion is an explicitly constructed identity diffeomorphism with both smooth directions, rather than a carrier cast or a silently changed model.

`exists_supported_normalized_field` takes only a compact actual regular set `K` in a prescribed open `G`. It constructs a finite smooth partition and a global smooth tangent field with compact full support inside `G`, normalized by `df(V) = 1` on an open neighborhood of `K`.

`exists_arc_level_supported_field` internally sets `K = (γ '' Icc 0 1) ∩ f ⁻¹' {a}` and `G = D \ {γ 0, γ 1}`. Compactness, regularity, endpoint exclusion and support containment are proved from the stated original inputs. The global field need not be normalized away from its produced open crossing neighborhood.

`ScalarRegularValues.exists_close_scalar_regular_value` applies the existing one-dimensional Sard/dense-regular-values theorem to the SAME scalar curve `f ∘ γ`, producing a regular value `b` arbitrarily close to `a`. It explicitly derives nonzero ordinary derivative from the actual bijective scalar derivative.

The final theorem internally constructs the complete global flow of the actual compactly supported field by `exists_globalIntegralCurve_of_compactSupport`. Existing global-flow smoothness and inverse-time APIs produce the actual `F` and `F.symm`; no ambient metric or assumed complete flow is required.

`exists_uniform_level_flow_localization` proves the central uniform safety fact using compactness of `[0,1]` and joint continuity. The open set

```text
{ ((s,u),t) | f (Φ (γ t) s) ≠ a OR Φ (γ t) u ∈ O }
```

contains `{(0,0)} × [0,1]`. Its produced uniform neighborhood implies that whenever a small-time endpoint meets the original level, the WHOLE sufficiently small-time trajectory is inside the normalized-field region. No desired protected-trajectory premise is passed into the final producer.

`height_add_time_germ` then proves the genuine scalar identity `f (Φ (γ r) τ) = f (γ r) + τ` on a neighborhood of the actual source parameter. It uses the actual integral-curve scalar chain rule, compactness of the intervening clock interval, and the ordinary mean-value derivative identity. This is a neighborhood identity sufficient for differentiating at the crossing, not merely a pointwise equality. Taking the real time `τ = a - b` relates every new fixed-level crossing to the chosen regular value of the SAME original scalar curve. The real germ transports its nonzero derivative. Compact support avoids both original endpoints, so the flow fixes them and is identity outside the same compact support in both time directions.

## Exact successful evidence

Official Lean 4.35.0 is pinned in `environment.json`; successful receipts bind actual UTC start/finish, stable source before/after, environment, log and resulting object hashes. Existing objects from the frozen whole-tube/root-arc bank were reused; **no dependency was rebuilt, copied, modified or newly stripped** in this scope.

| Module | Successful receipt | Current source SHA256 |
|---|---|---|
| SupportedRegularField | `build/SupportedRegularField-010.json` | `a4f30a7c5532243ce714bdba4b7dbfb5e042db6824f463665d8ffb0c2c268b0a` |
| ScalarRegularValues | `build/ScalarRegularValues-002.json` | `25dcbcc13395f50557a4f7f18ec4a9b5f0627ac86e551a62ae6d2df149b40cba` |
| CompactFlowLocalization | `build/CompactFlowLocalization-004.json` | `dc8fd1270ca979ea2aee4ae4c20896ac38e95c6fa6cb47f2ba47aa44ae05c3b9` |
| Audit | `build/Audit-001.json` | `cf4f4966e2fe6898b1eca21651e7742d48af02922d1500258278119848387e62` |

ALL21 includes every owned declaration found by its module provenance, including private notation macros and generated simplification details: SupportedRegularField 10, ScalarRegularValues 2, CompactFlowLocalization 9. All dependencies are subsets of `{propext, Classical.choice, Quot.sound}`. Owned axioms, unsafe or partial declarations and `implementedBy` are rejected. The full terminal telescope was checked and its axiom list printed as standard-three only. These are seven named mathematical results plus generated/private implementation declarations, not twenty-one separately advertised geometric theorems.

The successful field and flow logs retain harmless unused-variable/style linter warnings. They are not described as empty. Earlier failed elaboration attempts are retained honestly. `successful-receipts.json`, `direct-source-bindings.json` and `source-manifest.json` record the precise current evidence; no full-library hash or broad fresh compilation was run.

## Remaining genuine consumer

The exact next work is finite crossing decomposition of this perturbed SAME embedded arc, selecting its outside-tail segments, and proving neat actual feet compatible with the original regular foot/open-corner models. The final diffeomorphism structurally preserves regular embedding and the support is inside `D`; packaging those obvious transports is not a replacement for the finite splitting/relative-foot geometry. This scope does not assert a relative `(5,4)` handle pair, full tracing, geometric exchange, π₀ injection, physical-end component finiteness, Whitney disk, DET, cancellation or product theorem.

The root prerequisite original-model/end-arc supplier is committed at `4ab2489da6e2699f2f8df858d2f046bde172b716`; its actual `R`-end sigma-compactness suppliers may be used by a later consumer. The prior whole-tube57 scope remained frozen throughout. No Git/index/Engine, other-scope source edits or worker launches occurred. This is author compilation and automated axiom/safety audit, not independent semantic or human-expert acceptance.
