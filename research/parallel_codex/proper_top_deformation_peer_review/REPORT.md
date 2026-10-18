# Independent review: actual top-fixed proper strong deformation

**FINAL PASS — three complete fresh sources, all four public statements.** All three frozen source bodies, the author HANDOFF, freeze and successful verification were read. The relevant old cross-map, core/tail homotopy, capped-map, standard slide and proper-concatenation definitions were checked against the new uses. No mathematical defect, hidden stationarity premise in the actual endpoint, or weakening of whole-cylinder properness was found.

## Frozen source scope

| Source | Public statements | SHA-256 |
|---|---:|---|
| `StationaryCapControl.lean` | 2 | `8bf057b68eeb5d01df263803238035dd5e914bf138a3260323a6231eaa857b79` |
| `CappedTopDeformation.lean` | 1 | `04ef91bcbf5c0462ca9d849a9ce118a2dd46dfd2bb22db53d9c8cbee0442cad3` |
| `ActualTopStrongDeformation.lean` | 1 | `37077a4f2e0157cafcbe36c3f74dcf6a3ea088a23968c664b8d36f7ba73dcd37` |

There are no private declarations or structures introducing hidden fields. The qualified declaration inventory is in `evidence/inventory.json`. No source was changed for this review.

## Actual production of a stationary cap

`exists_actual_stationary_cap_control` at `StationaryCapControl.lean:17` accepts exactly the original Hausdorff charted four-manifold, `h : M ≃ₕ Sphere4`, and `p : M`. It does not accept a proper equivalence, cap, stationary homotopy, smoothing or product as a new hypothesis.

The proof calls the previously independently reviewed `exists_actual_core_equivUnder h p`, then the actual proper cross maps and `controlled_puncture_homotopy`. Thus the relative core equivalence and global homotopy are constructed prerequisites, not existential promises supplied by the new theorem's caller. Reproducing the old producer body with a stronger conclusion is appropriate: its weaker old existential result alone would not retain the stationarity information needed here.

The chosen cap is `U = F ⁻¹' ModelBall`, where `ModelBall = ball capCenter 1` and the norm of `capCenter` is three. At lines 36–41, a core point cannot lie in U: its F-image has norm at most one, whereas every point of ModelBall has norm greater than one. The original homotopy fixes every tail point, and every point outside the core is in that actual tail. Lines 58–60 therefore derive `H (s,x) = x` for every x in U and every time s. This is genuine pointwise stationarity, stronger than merely preserving U setwise. Separate arguments prove exact cap preimages for F, G, and H at all times.

## Normalization keeps precisely the same H-function

`exists_actual_stationary_unitcap_control` at line 85 sets

```text
F' = capShift ∘ F,
G' = G ∘ capShift⁻¹,
G' ∘ F' = G ∘ F.
```

The equality is proved pointwise by the homeomorphism's inverse formula. `H' = H.cast he.symm rfl` at line 105 only changes the endpoint indexing of the homotopy. It does not conjugate, reparametrize or replace its function on `I × P`. Consequently the original properness, exact cap-preimage identity and pointwise fixed-cap formulas apply to this same H'. The use of the old `hHU` and `hfix` in the returned tuple is consistent with the actual `cast` definition, rather than an unsupported inference from equality of endpoint maps.

The actual closed cap is also constructed. The map `b(v) = G'(v)` on the closed unit four-disk is injective because `F'(G'v) = v` on the entire closed disk. Compactness and Hausdorffness give its closed embedding. Both directions of `b '' diskInterior 4 = U` are proved. The open partial homeomorphism has exactly source U and target the unit open ball. Nonemptiness of U in the final theorem follows from the actual image of `diskCenter 4`; it is not an extra parameter.

## The model slide and both transferred pieces fix the entire top

The generic theorem `capped_top_strong_deformation` at `CappedTopDeformation.lean:16` has honest cap-data hypotheses, including pointwise stationarity. The actual producer just reviewed discharges all of them in the final consumer.

The proof retains the concrete standard `capEndHomotopy 1`, rather than choosing an arbitrary witness from a mere proper-homotopy-equivalence statement. Its product-coordinate time is

```text
slideTime 1 (s,t) = (1-s)t + s.
```

At t = 1 this is exactly one for every s. The unchanged radial coordinate and the two inverse formulas for `standardCapEquiv` prove `hSfix` for every point of the full model top. The relevant top face is the complete image of `top (UnitCap Euclidean4)`; no claim is made about adding the deleted rim to that face.

The actual lifted homotopy HW preserves the cylinder height and fixes the top point `(x,1)` because H fixes x in U. The whiskered model slide Q fixes every actual top point because the cap restriction homeomorphism is given by the actual F/G inverse formulas. Both assertions are pointwise, with full top parameters. Endpoint casts retain those functions.

The concatenation is

```text
R₀ = HW.symm.trans Q'.
```

Its orientation is correct: identity → GW∘FW → top∘r. The two branches in `hRfix` cover every time, including the joining time, and retain the same top value. Packaging this particular R₀ as `HomotopyRel ... (range (top U))` supplies the full relative condition, not just end-map agreement or fixed core points.

## Retraction, properness and the same actual W

The retraction is explicitly

```text
r = (capRestrictionEquiv F G).symm ∘ capTopInverse ∘ FW.
```

`r.comp (top U) = id U` follows from `capTopInverse_top` and the cap homeomorphism's actual inverse. It is exact equality of continuous maps, not merely a homotopy.

Every properness claim is for the stated whole map. In particular:

- `proper_capFamily` uses the full proper input `H : I × X → X` and exact cap-preimage identities to control the missing top face. It does not infer joint properness from proper time slices.
- The model slide has whole-cylinder properness because its spatial coordinate is unchanged and both time factors are compact.
- Whiskering uses proper FW and GW; time reversal uses the interval homeomorphism; concatenation bounds a compact preimage by the two compact projected preimages of its complete input homotopies. These are the previously reviewed actual proper-map lemmas, checked at their new uses.
- The exact retraction and the proper standard inverse give proper r. Properness of top is obtained from its continuous left inverse and proper identity using the established Hausdorff proper-map criterion.

The final `exists_actual_top_strong_deformation` at `ActualTopStrongDeformation.lean:16` obtains one tuple `U,F,G,H,...` and passes those same values both to `capped_bottom_transfer` and to `capped_top_strong_deformation`. Hence the bottom proper equivalence and top proper strong deformation are on the **same literal `CappedCylinder U`**, with the same constructed nonempty cap and closed chart-ball embedding. The proof does not select two existential cobordisms and silently identify them. It also does not assert definitional equality with a cap selected separately by some earlier existential theorem.

## Independent fresh gate and dependency boundary

Execution session **75194** finished with exit **0**. `verify.py` compiles the three complete files in dependency order into a new empty `evidence/objects/`, followed by all four public axiom queries. All three whole-source logs are empty, with zero warnings. All four queries use exactly `Classical.choice`, `Quot.sound`, and `propext`.

All author paths for the three new objects are excluded; there is no author-new-module fallback. The selected old research prerequisites are this reviewer's **17 previously accepted independent objects**, drawn from the five recorded core/proper-equivalence/capped-cobordism review directories. Each selected source agrees with its independent freeze and each object has its recorded successful independent build command. Their current source/object hashes also agree exactly with those used in the author's successful gate. The selected paths and evidence are explicit in `freeze-input.json` and `cache-reuse.json`.

The recursive import resolution includes Lean's automatic Init closure: **6073 actual source headers / 6070 reused old objects**. These dependencies were read-only caches, not 6070 fresh rebuilds. **12208 source/object/configuration/toolchain/control hashes** match before and after. There are no unresolved imports, missing objects, forbidden proof tokens or new-source fallbacks. The frozen target sources were checked against both the author freeze and the supplied exact SHA values.

Machine evidence is `evidence/verification.json`; the axiom inventory, logs, actual environment and before/after hashes are preserved alongside it. Only this assigned review directory was written. No author source, author evidence/freeze, old cache, canonical/reference source or package configuration was modified. No additional agent was started.

## Accepted scope and remaining gap

This batch proves an actual **proper top strong deformation retraction** of the constructed W, fixing the whole top at every time, together with the existing bottom proper homotopy equivalence on that same W. No extra cap-stationarity or desired deformation hypothesis remains in the original-h,p endpoint.

It does not construct a bottom-fixed strong deformation retraction, compatible smoothing, proper Morse frontiers, handle exchanges/cancellation or a product homeomorphism. It does not prove full proper h-cobordism recognition, Casson standardness, DET or the original Poincare theorem. The HANDOFF limits match the code.
