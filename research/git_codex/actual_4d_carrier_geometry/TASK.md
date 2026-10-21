# Actual local four-dimensional carrier (bounded target)

Original request: construct genuine local four-dimensional carrier geometry retaining the old free real level and consuming the original childD/stdPattern section bridge. Do not assume a carrier conjugacy or shrinking theorem. Claude exclusively owns actual_4d_fiber_compactification/CP3; no fibre, quotient or neighbourhood-contraction work is performed here.

Exact new domain: `Levels = Set.Icc (-2 : ℝ) 2`, `CarrierParameters = Levels × Parameters`, where the original `Parameters = Real.Angle × closedBall (0 : ℂ) 2`. Put `ρ(y) = (6-y)/8 ∈ [1/2,1]`.

For EVERY original finite signed parent `sign : Fin n → Bool`, original port `k : Fin n`, and child kink count `m`, choose `G sign` from the already proved, unconditional `ActualFiniteFramedAssembly.actualWholeHandleFramed sign` (d3689ad25df8ecb85cb74b9d818c76d4b48a41e5). No G or its laws are theorem inputs. Define the ACTUAL original child collar

```
childCollar m (y,a) =
  ((cofaceParam m a).1, ρ(y) • (cofaceParam m a).2)
carrier sign k m (y,a) = G sign (ArbitraryTree.cap sign k m (childCollar m (y,a))).
```

Targets to prove in official435:

1. `IsClosedEmbedding (carrier sign k m)` on the entire closed domain, retaining the real coordinate by its actual original child normal norm. Thus no projection is called an embedding.
2. Literal original-map range inclusion `range carrier ⊆ G sign '' range (cap sign k m)`, and four-dimensional disjointness for DISTINCT original ports (even with different child kink counts), using the original cap disjointness.
3. At `y=-2`, `ρ=1` and the carrier equals `cofaceParam n (stdPattern sign k a)`. At every other y its image is off `boundarySet n`; prove the exact boundary membership iff and resulting boundary intersection/range identity. The old input level y=0 corresponds to ρ=3/4, genuinely INTERIOR, not to the parent boundary. The full parent outer marking is avoided by the whole carrier.
4. A literal original `childD (lvlC b)` chart on the SAME full Levels×Parameters, with input `correctedInput (sign k) a`, retains `lvlMap (lvlC b) y + (1/16)*shiftB(...)`. Prove its closed embedding and, on its projection only, identify its parameter formula with the existing 632330add section bridge. An internally defined comparison of the two actual image carriers may use these proved embeddings; no arbitrary comparison input is permitted.

Normal/collar restrictions: child normal never vanishes (ρ≥1/2); the whole transverse disk stays closed and includes its rim. The one-sided collar boundary is y=-2; no identification of an interior old zero-level slice with a boundary slice is allowed. Distinct old Bool levels can parameterize the same actual single-port carrier separately; this does NOT transport their simultaneous disjointness or construct a doubled actual tree.

True consumer: an actual per-node full-level carrier supplier can now use this explicit original cap collar, its exact standard trace and whole-port separation. To consume old `DesignTree.shrinksInside_rel_stage`, it still must prove SAME original tree parent-placement compatibility, old lvlMap/strand-shift laws under the full carrier comparisons, a single open root chart containing the whole old solid torus, root-plane/framing compatibility and all-depth actual stage identities. Those are OUTPUT obligations, not assumptions hidden in this package. No all-depth conjugacy, shrinking, ambient limit, completed design/CH/DET is claimed.

Scope is exclusively this new directory. Original/Claude/DeepSeek sources remain read-only; no Git mutation. Reuse fixed existing objects; no old dependency rebuild or broad scan/hash audit.
