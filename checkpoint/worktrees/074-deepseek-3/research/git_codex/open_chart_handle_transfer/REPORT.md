# Actual partial-chart handle transfer — AUTHOR FINAL PASS

Two complete sources (237 lines) actually transport the four physical
arbitrary-neighborhood handle lifts into an original ambient space using an
actual open partial homeomorphism. They then produce the actual original-
ambient protected spatial/horn adjoining. Official emptyfresh2/all23 passes.
This is an author result pending its own nonauthor review, not full B or S2.

## Exact interfaces

```lean
LashofOpenChartTransfer.of_openPartialHomeomorph
  (c : OpenPartialHomeomorph E M)
  (hlift : NeighborhoodLiftOn E Q K X)
  (hKS : K ⊆ c.source) (hXS : X ⊆ c.source) :
  NeighborhoodLiftOn M Q (c '' K) (c '' X)
```

Only topology on E/M/Q is needed here; no global chart or normed structure
on M. `NeighborhoodLiftOn` accepts the original front on *any* open V
containing c''K, not a front on the whole model. Its generic lift premise is
explicit and honestly conditional. The concrete terminals
`LashofOpenChartHandles.index_zero/one/two/three c hKS` discharge that premise
with actual physical producers. They need only model core contained in the
actual chart source; attaching containment follows from the true subset-of-
core formula. Index0 requires only target topology, positive indices T2.

With compact model K and `[RegularSpace M]`,
`LashofOpenChartTransfer.protected_adjoining` and
`protected_horn_adjoining` give the literal existing specifications
`ProtectedAdjoiningOn (c''K) (c''X)` and
`ProtectedHornAdjoiningOn (c''K) (c''X)` on the original ambient M.
The concrete `LashofOpenChartHandles.horn_index_zero/one/two/three c hKS`
supply both compactness and lift without any desired local family, filler,
compression or overlap hypothesis. They keep the positive-index T2 target.

The final whole-horn specification universally takes original ambient
opens U/T, original closed D with D⊆U, c''X⊆D,
(c''K)∩D⊆c''X, c''K⊆T, original full-ambient horn front f and original old
simplex family g on U, with their explicitly assumed whole-old-U equality.
It ACTUALLY returns N/W/F with:

- c''K⊆N and closure N⊆T;
- entire D⊆W and W≤old U;
- the entire original horn equation on every point of N union W;
- exactly the same original g on all W, hence a single common `AgreeNear D`;
- outside original T, exact old-U membership for W and N union W, and
  exactly the old g value there for every original simplex parameter.

In particular old D may extend outside chart.target and outside T. Nothing
requires D to be compact or requires U/T to lie within the chart. Only the
local new core and attaching data use chart images. The whole original f
lives on M and is pulled back only on the actual chart domain; there is no
hidden front on the whole physical model.

## Actual proof

`preimageOpen c V = c.source ∩ c ⁻¹' V`; native continuity-on-source gives a
real open. `pullOpen` uses the actual open embedding from this source-restricted
chart to the target open. Product with the identity parameter map preserves
regularity of the TOTAL map, not just slices.

Pull the front and old family back on their two actual opens. Pull their
single common attaching witness back with the same source intersection.
The actual model NeighborhoodLiftOn supplies a local F on N. `imageOpen c N`
is open because N lies in c.source. This image lies in c.target and original
V, so c.symm restricted there is a genuine open embedding. Its inverse
identities are used only with proved source/target membership. All original
front values follow by cancellation. The same construction on the output
common witness A produces c''A containing c''X and comparing the same original
g for ALL parameters. No extension outside either actual chart domain is
invented.

The generic protected consumer now applies true compactness of the chart
image of K, actual original-space regular separation, and independently
checked open union regular-family pasting and whole-horn pair transport.
This retains domain and value assertions in M itself. Private compactness
proofs for zero/one cores are short direct disk/coordinate proofs; positive
indices retain the literal physical model formulas, never a sup/Euclidean
norm identification.

The formal reader also actually compiles the index2 neighborhood terminal
for `OpenPartialHomeomorph.ofSet (ball 0 2) isOpen_ball`. The model core has
norm≤1, so it lies in this genuine proper-ball chart source. This nonempty
calibration cannot supply a source=univ proof and does not need one. The new
terminal contracts have no such premise.

## Actual official verification and preserved failures

Official Lean4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
Final session35821 completed normally at10:03:55Z. Initially empty formal
`evidence/objects`, complete original new sources compiled with --root equal
to this source scope, each -o pointing into that empty prefix. Both entire
source logs are empty. Native setExporting-false ownership census audits
all private/generated/public declarations, not a hand-selected endpoint list.

| Complete source | SHA256 | Owned |
|---|---|---:|
| OpenChartLiftTransport.lean | 1d3867a948aa3d4f533926baabdddbbd5df3ae58077baa51f65e50a5c70af861 | 11 |
| ChartProtectedHornAdjoining.lean | 4d0f47e2cbb64cc5fcf8ce61addedcf6c5b10f5c953b253bbe53eb008268d2f3 | 12 |

All23 declarations:15 ordinary public,2 private,8 internal including private.
No own axiom, unsafe, partial or implemented_by declaration; each transitive
axiom set is contained in propext/Classical.choice/Quot.sound. All actual
new objects load only from the final own prefix; author/development target
fallback is absent. Actual loader6927=2 new+6925 exact old source/main pairs;
all13,883 controlled hashes fixed before/after.

Every old selected source/main SHA matches the exact frozen prior bank, with
new prerequisite targets supplied by the distinct chart-adjoining peer.
Its full25-artifact FINAL efcc4dbf48f5a7bba1161ccb979a5bf3b752b50d1fa2e29012576a5b5b3f4d9e
is bound and checked. That peer loads spatial gluing/Union from its separate
proper_joint_review peer. The author previously wrote Union, not the chart-
adjoining three-target package; the actual accepted independent prerequisite
objects and their roles are retained. No old source closure, full compiler-
family artifact tree or old declaration census is rebuilt or newly accepted.
Historical flat/sample/factorization and opposite-engineer limits remain.

Development transport-01 passed. adjoining-01 failed only at the zero-index
compactness *argument type*: it passed compact model core rather than its
compact image. adjoining-02 uses the native compact-image lemma and passes.
Formal attempt01 freshly compiled both final sources successfully, but its
extra audit-only ball example used unqualified isOpen_ball and failed reader
name resolution. Its full evidence, original verifier text, runs, objects and
logs are preserved under development/formal-attempt01. Only the reader was
qualified as Metric.isOpen_ball; SOURCE_FREEZE and both mathematical bodies
remained unchanged. Final emptyfresh2 reran all whole sources, entire census
and the concrete example. These failures are not relabelled as successful
formal gates.

## Remaining scope

This closes actual partial-chart/local-source transport and an original-M
protected one-step consumer. It does not itself construct charts, the norm
bridge, a derived-cell sequence, a global/infinite handle assembly, absolute
fronts/formal realization, top-index omission, full B, S2 or Poincare. Root's
separate norm bridge can feed these terminals with actual image equations.
No canonical edit, Git mutation, Claude invocation or reciprocal acceptance
is claimed. This package still requires its distinct nonauthor review.

Formal verification SHA256:
5d77ae0f736d83dab6f7cc11d21a92bf05f0285e3a886261d287f71cef6732f0.
