# DS-183 actual proof handoff — native isolated restriction

Mathematical author: DeepSeek (existing provider/account; branch
`agent/deepseek-4`).  Exact module `NativeIsolatedRestriction`, namespace
`Poincare4D.NativeRelativeCriticalSwap.IsolatedRestrictionTargets`.  No imported
mathematical source was edited.  The snapshotted specification
`source/DS183IsolatedRestrictionTarget.lean` is byte-preserved
(sha256 `91292a5c6f0b7b84d956613d69600babf19f9366e3d2ded86621c769dd694dd8`).

## Exact result

`nativeIsolatedRestrictionTarget_proof` has exactly the unchanged target type:

```lean
theorem nativeIsolatedRestrictionTarget_proof :
    nativeIsolatedRestrictionTarget (P := P) (U := U) (g := g) (a := a)
      (b := b) (crit := crit)
```

The proof consumes only the target's own quantitative moved-pair hypotheses:
the actual old strip `D`, the actual old all-real-time flow `F`, the honest
critical characterization on the old window, the two chart height equalities
`g p = v₀+4G` and `g q = v₀+8G`, the two index/height hypotheses, and the three
explicit numerical radius inequalities.  It constructs actual new data

```lean
D' : GradientLikeStrip fiveModel g (v₀+2*G) (v₀+10*G) {p,q}
F' : RelativeGradientFlow D'
```

with the literal critical set `{p,q}`, the same old field (`D'.V = D.V`) and the
same old complete flow (`F'.flow = F.flow`), using the already compiled
`NextIsolationTargets.exists_native_restrict` constructor.  It transfers the
same native two-arm witness with
`RestrictedGoodPair.nativeGoodPairAt_of_same_flow`, and proves the actual
regular end levels, the exact critical iff at the two cut heights, the new
radius smallness, and the actual middle-level model-ball avoidance.

No desired `isolatedD`, no Boundaryless assumption, no basin comparison, no
cancellation/product input, and no new mathematical premise is used.  The
midpoint exclusion is the honest small-ball height bound
`r₀²/2 < ε`; no extra `4r₀²` bound was added to the target.

## Guided repairs actually applied

The previous first proof was preserved and only the following concrete
elaboration sites were repaired:

1. `hrmn` first inequality: the positivity `(D.chart r ...).hr₀` was supplied
   before `linarith`.
2. `hinStrip`: rewriting is done at `hlev` only; the target is changed to the
   chart-value membership `g ((D.chart r ...).χ z) ∈ Ioo a' b'`, then the two
   branches are closed from `hlev` and `R² ≤ G`.
3. `hother` / `hmid`: the model-bound lemma is called with the explicit
   `ρ := r₀`, with `r₀ ≤ R` derived from `hr₀` and `hr₀R`, so `hz.le` matches
   the same `ρ`; in `hmid` the radius belongs to `hsubr`.
4. The good-pair witness is preserved as `hgood0` before the `obtain`, and that
   exact witness is passed to the same-flow transfer theorem.
5. `honlytwo`: after the `rfl`/`subst` branches, the critical-point fields are
   recovered with `((hcrit _).mp hp).2` and `((hcrit _).mp hq).2` rather than
   referring to the substituted identifiers.

The remaining `linarith` calls in `hother`/`hmid` use the explicit interval
projections (`hxI.1`, `hxI.2`, `hy.1`, `hy.2`) together with the local height
and epsilon facts; no new bound is assumed.

## Verification

All actual sources were compiled with the packet's official Lean 4.35.0 helper
and the packet's `LEAN_PATH`:

- `build/DS183IsolatedRestrictionTarget-001.json` — exit 0, unchanged target
  snapshot, sha256 `91292a5c…694dd8`.
- `build/NativeIsolatedRestriction-004.json` — exit 0, main source sha256
  `cd7205b55337beeaa8654dc2f7ed9a6b06b5402328b21bc85086be7f9866b09a`,
  olean produced.  The log contains no error/sorry/admit; only the harmless
  unused-`T2Space` section-variable lint and an `intro`-merge suggestion.
- `build/Audit-001.json` — exit 0, audit source sha256
  `f50f37ce1327ab462da55b43e151720866dcce17b2cfd36d07e031cf035fed9f`.

`source/Audit.lean` performs one all-owned scan over both owned modules
`DS183IsolatedRestrictionTarget` and `NativeIsolatedRestriction`:

```
MODULE DS183IsolatedRestrictionTarget 13
MODULE NativeIsolatedRestriction 4
COUNT 17
STD3 #[propext, Classical.choice, Quot.sound]
```

Every owned declaration is inside the owned namespace or private; there is no
owned axiom, unsafe, partial, or `implementedBy` declaration, and every
collected dependency set is contained in
`{propext, Classical.choice, Quot.sound}`.  The audit also contains concise
`#check`s of the exact target constant and the exact-target theorem, and:

```
#print axioms ...nativeIsolatedRestrictionTarget_proof
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

The failed earlier receipts (`NativeIsolatedRestriction-001` through `-003`)
and their logs are retained; they are not the current source hashes.

## Scope / unresolved

This closes only the actual final restriction to a native two-critical strip
with the same field and flow.  It is **not** index-zero cancellation, not
Whitney disk/DET or product assembly, and not the original Freedman
topological Poincaré theorem, which remains incomplete.  The quantitative moved
pair and the surrounding assembled context remain owned by the existing
Codex/root sources; this task makes no claim on them beyond the target's honest
hypotheses.
