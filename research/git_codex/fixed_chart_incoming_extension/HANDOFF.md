# Fixed-chart whole incoming-face extension — author handoff

**AUTHOR_VERIFIED_PENDING_PEER_AND_PROVISIONAL_SAMPLE_CHAIN.** One new complete source,
91 lines, official Lean 4.35.0 fresh1 / all1 / public1, exit0 and empty diagnostics.
The sole compiled declaration passes native standard-three-axiom and strict own
axiom/unsafe/partial/implemented-by exclusion. No Git/Claude/model operation or old
source/cache/canonical modification was performed.

## Exact actual consumer

`LashofFixedChartIncoming.exists_fixed_chart_incoming_extension` takes the same
fixed chart `g,V,τ,R,L,hfactor` as the proved fixed-factorization consumer, arbitrary
`k`, `J : Finset (Fin k)`, and `a:C(Cube k×I,V)`. It uses **exactly**

```
S_J := LashofCubicalIncoming.lowerFaces J
     = {u : Cube k × I | u.2 = 0 ∨ ∃ j ∈ J, u.1 j = 0}.
```

Its prescribed `f` is a genuine `RegularFamily S_J D E4` on the entire incoming union,
with literal equality to the original `g(a(u),·)` on one original common `A⊃attaching`.
The current source `D` contains the entire original core and lies in expanded.
It constructs one physical open `N`, with `core⊆N⊆D`, and a genuine regular family
`F` over the whole parameter cell, satisfying

```
∀ (u : S_J) (x : N), F(u.val,x) = f(u,x),
AgreeNear attaching F (original g along a).
```

The actual source casts into `D/collar` are retained in the Lean statement; `TARGET.md`
contains the full input/output type, and the compiled source is authoritative. All
of `V,τ,R,L` remain the given chart. There is no extra incoming compatibility certificate,
desired extension, normalization, center, global injectivity, or output-regularity input.

## Constructed proof and parameter cancellation

1. Obtain the actual homeomorphism `e` from the proved lower-face pair producer, with
   `e '' range(front k) = S_J`. No such homeomorphism is supplied as a hypothesis.
2. Construct the actual continuous subtype map `b(p)=⟨e(front p),membership⟩` into `S_J`.
   Set `fm=f.reparam b` and `ae=a∘e`. The old `reparam` is the genuine total-regularity
   base-change theorem, not merely the continuous-map operation `along`.
3. The original whole `S_J×A` matching equation directly proves the whole front
   matching equation for `fm/ae`. Call the **unchanged** fixed-chart extension theorem.
   It works for this actual `ae(0,0)=a(e(0,0))`; nothing requires `e` to fix the zero
   vertex or `a(e(0,0))` to equal a chart center. Its internal normalization at the
   actual vertex is precisely why this call is valid.
4. Set `F=H.reparam e⁻¹`. For every `u:S_J`, the actual image equation supplies
   `p` with `e(front p)=u.val`. This proves `e⁻¹(u.val)=(p,0)` and `b(p)=u`.
   The whole front equality of `H` therefore gives equality with the **original f**
   on every point of the entire incoming union, including all facet intersections.
5. Keep the same physical common germ witness returned by the fixed-chart theorem.
   Its parameter equality at `e⁻¹u` simplifies by `e(e⁻¹u)=u`. Thus the output germ is
   with the same original `g.along a`, not with the conjugated parameter family.

The result includes `J=∅` and `k=0` through the actual earlier pair theorem. Nonempty
inputs for every `k/J` are supplied by identity regular families, `D=expanded`,
`A=L=collar`, a one-point parameter/chart, `τ` the actual open inclusion, and `R=id`.
This observation uses the existing definitions; no new unverified Lean witness is claimed.

## Verification and exact dependency identities

- Source: `FixedChartIncomingExtension.lean`.
- Source SHA256: `06d1ff7e43a69f172c51df8f9a87a06aa40a4134e4598781f8056f98b22cb7f8`.
- Source freeze: `SOURCE_FREEZE.json`; formal receipt: `evidence/verification.json`.
- Formal environment: `evidence/environment.json`; fresh own object: `evidence/objects`.
- `verify.py` starts from an empty own prefix, excludes every prefix containing an old
  target object, and asserts the actual target loader path is exactly its fresh output.
- **6860** actual loaded modules: precisely **6859** old modules plus the new source.
  All 6859 old main object paths and hashes match before/after; **40** scoped input
  controls, peer artifact freezes, source/tool/config hashes remain fixed.
- Whole new source builds with exit0 and ZERO diagnostics. All1 owned declaration
  (public1; no omitted private/generated declaration) passes native `collectAxioms`
  and strict safety checks. Allowed axioms only: `propext`, `Classical.choice`, `Quot.sound`.
- The actual lower-face pair objects come from
  `cubical_incoming_faces_peer/evidence/objects`, whose nonauthor review has all50 PASS.
  The actual fixed-chart/model objects come from
  `model_window_self_compression_peer/evidence/objects`, whose nonauthor review has
  all29 PASS. Each exact selected object/hash is recorded in the final verification.
  Both peer freezes and all four original prerequisite source hashes were checked.
  These are Codex internal nonauthor reviews, not Claude reciprocal review.
- Only the one flat Contract identity is loaded. No canonical duplicate or provisional
  alternate Contract is substituted.
- Old proof closure and its companion cache families are **not** claimed newly rebuilt
  or exhaustively audited. The legacy normalized sample/CX001, original sample,
  TwoStage/Seam and selected time-pasting acceptance chain remain explicitly provisional.
  Standard-axiom checks are not a replacement for their project semantic acceptance.
- The first verifier preflight used an incorrect peer-directory base and failed before
  any imports/compilation. It is retained under `development/initial-configuration-failure`.
  The corrected runner performed the successful empty-prefix gate; no math source changed.

## Scope boundary and next consumer

This closes exactly the local **whole incoming-lower-facet** extension inside a fixed
factorization chart, using the two previously proved producers. It does not construct
an actual finite parameter grid, prove that a real cell's earlier overlap equals `S_J`,
produce the already-glued incoming `RegularFamily` from a collection of pieces, or prove
finite global regular-family descent. It does not assert full CX-101, B, S2 or Poincare.
The new result and all formal evidence are frozen here for nonauthor review.
