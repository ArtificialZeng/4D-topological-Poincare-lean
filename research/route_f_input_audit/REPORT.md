# Route F: proper-homotopy input audit

Read-only mathematical/source audit. **No new Lean definition, theorem or
compiled proof was produced in this audit.** Source SHA-256 values and exact
read ranges are recorded in `source-hashes.json`.

## What is available

Mathlib's `Topology/Homotopy/Basic.lean:76` defines ordinary
`ContinuousMap.Homotopy`, with `refl`, `symm`, `trans`, and horizontal `comp`
at lines 198, 210, 229 and 283. `Topology/Homotopy/Equiv.lean:43` defines
ordinary `HomotopyEquiv`. Neither its homotopy directory nor the checked
reference sources provided a bundled proper homotopy/PHE definition.

The useful native ingredients already exist in
`Mathlib/Topology/Maps/Proper/Basic.lean`:

* `IsProperMap.comp` (125), `prodMap` (162);
* `isProperMap_of_comp_of_t2` (153);
* `IsProperMap.isCompact_preimage` (210);
* proper projection past a compact factor (322, 327).

`Topology/Maps/Proper/CompactlyGenerated.lean:29,38` identifies the native
properness notion with compact-preimage or cocompact behavior for Hausdorff
compactly coherent targets. These hypotheses cover the intended manifolds.
The reference `Topology/Ends/ProperMaps.lean` proves end lower bounds from
proper maps; it does not construct proper homotopies or a proper h-cobordism.

**Important definition choice:** properness must apply to the joint map
`I × X → Y`. `HomotopyWith ... (fun f ↦ IsProperMap f)` only asserts properness
of each time slice, and does not suffice. The continuous real example
`H(t,x)=x-t*x²` has proper slices (linear for `t=0`, quadratic for `t>0`), but
its joint zero preimage contains `(1/n,n)` and is not compact. This example
is a mathematical check, not a new Lean proof.

## What Freedman actually supplies and still requires

The local original PDF, printed p.366 (PDF p.10), and text lines 404–419 were
checked. Corollary 1.2 concerns the special target `R⁴`. It first invokes
smoothing theory, then explicitly sets

`W = (VΣ × [0,1)) ∪ (B⁴ × {1})`,

where `B⁴` is the interior of a smooth ball in `VΣ`. The paper says this is a
proper h-cobordism by hand and applies its proper h-cobordism theorem. Thus
one should **not add a general surgery-realization theorem as an unavoidable
extra step for this specific R⁴ construction**. One must nevertheless prove
the actual smooth manifold/boundary structure of `W`, its two proper
deformation retractions, and its simple connectivity at infinity. PHE is not
itself a Lean witness of any of these structures. The smoothing/classifying
map input remains a separate substantive theorem.

The §10 statement is text lines 3271–3275 (printed p.435): a simply connected
**smooth proper five-dimensional h-cobordism**, simply connected at infinity,
with an existing product on any side boundary, is a topological product.
Its proof at lines 3447–3460 (printed p.440) begins with joint proper
deformation retractions and uses them to choose uniform tail control, followed
by successive modifications/handle exchanges. This is not a theorem starting
with an arbitrary PHE between its ends. The paper has an internal 10.3/10.4
numbering inconsistency in these cross-references, so the full statement and
printed page are the reliable identifiers.

For arbitrary manifold pairs, this special construction is not a replacement
for a general normal-bordism/surgery-realization argument; this audit establishes
no general implication `PHE → proper h-cobordism`.

The checked reference `Topology/Cobordism/HCobordism.lean:14–22,67–76` instead
requires `6 ≤ n` and a **compact Morse strip**. Its output is an ambient smooth
diffeomorphism carrying sublevel sets and levels. It is neither the five-
dimensional proper theorem nor a ready consumer of the above `W`. File names
or numbers of Morse/handle declarations do not establish the missing reuse.

## One precise, nonvacuous next target

Using `open unitInterval`, topological spaces `X,Y,Z`, and `[T2Space Y]`, the
minimal proposed theorem is:

```lean
theorem ContinuousMap.Homotopy.isProperMap_comp
    (H : f₀.Homotopy f₁) (K : g₀.Homotopy g₁)
    (hH : IsProperMap (H : I × X → Y))
    (hK : IsProperMap (K : I × Y → Z)) :
    IsProperMap (K.comp H : I × X → Z)
```

Let `J(t,x)=(t,H(t,x))`. Native
`isProperMap_of_comp_of_t2` applied to `snd ∘ J = H` gives `J` proper; then
`hK.comp` proves the proposed result. This directly supports proper-homotopy
composition and future PHE algebra without assuming a desired cobordism or
ambient homeomorphism. It is genuinely nonempty: take identity maps on `ℝ`
and their constant homotopies; the joint map is the proper projection
`I × ℝ → ℝ`, by `isProperMap_snd_of_compactSpace`.

The statement and witness are **proposed/checked mathematically, not Lean-
compiled here**. No PHE module was started. No conclusion about route
completion percentages follows from this audit.
