# DS-184 actual proof handoff — native cancellation buffers

Mathematical author: DeepSeek (existing provider/account; branch
`agent/deepseek-4`).  Exact module `NativeCancellationBuffers`, namespace
`Poincare4D.NativeRelativeCriticalSwap.CancellationBufferTargets`.  No imported
mathematical source was edited.  The snapshotted specification
`source/DS184CancellationBufferTarget.lean` is byte-preserved
(sha256 `156b2896138251cb339ea4775a7d68de3d8fd3251489027d244368b48291d158`).

## Exact result

`nativeCancellationBufferTarget_proof` has exactly the unchanged target type:

```lean
theorem nativeCancellationBufferTarget_proof :
    nativeCancellationBufferTarget (P := P) (U := U) (g := g) (a := a) (b := b)
```

The producer `nativeCancellationBuffers` consumes only the target's own data:
the actual native two-critical strip `D`, the actual complete relative flow
`F`, smoothness of the literal `g`, the two membership proofs, `0 < ε`, the
two explicit chart-radius inequalities, and `g p + 2 * ε < g q`.  It builds the
reusable record `NativeCancellationBuffers` with the exact reference formulas
`ε₁ = (rp²/2 + ε)/2`, `ε₂ = (rq²/2 + ε)/2`, `c₁ = g p + ε₁`,
`c₂ = g q - ε₂`, `η = min(ε₁ - rp²/2, ε₂ - rq²/2)/2`, the three-thirds
`ρa, ρb, ua, ub`, and `m = 2/rp + 2/rq + 1`.

The record contains, and the proof actually constructs:

- all numeric scale inequalities (`eps_left`, `eps_right`, `c_lt`, `eta_*`,
  `level_*`, `strip_*`, `rho_bounds`, `u_bounds`, `m_bounds`), including the
  theta bounds;
- the closed model-ball avoidance on the whole level tube
  `[c₁ - η, c₂ + η]`, via the native chart height bound
  `chart_level_of_model_bound` (`|g(χ z) - g r| ≤ ρ²/2` from the actual Morse
  normal form), with the two strip branches handled by `Finset.mem_insert`;
- the containment of the entire tube in the actual regular flow domain
  `F.regularFlowDomain c₂`, using `F.f_flow_mem_uIcc` in all four `uIcc`
  orientations;
- a common strictly positive `η₀` keeping both whole closed chart models
  `χ {morseNorm ≤ R}` inside `(a + η₀, b - η₀)`.  This is produced from the
  actual compact images `Kp`, `Kq`, their actual strict-strip containment, and
  one common `cthickening` margin; no source compactness or global properness is
  assumed.

No desired buffer, regular-domain certificate, cancellation input, `hgood`,
Boundaryless assumption, or new mathematical premise is used.

## Guided repairs actually applied

The whole source was preserved; only the concrete elaboration sites below were
repaired.

1. `chart_level_of_model_bound` now binds `{p q : CappedCylinder (U:Set P)}`
   explicitly before its `D` binder, so the `{p,q}` finset in `D` and the
   `r ∈ {p,q}` binder no longer rely on `autoImplicit`.
2. Every structure application now passes the existing scale explicitly as
   `NativeCancellationBuffers (ε := ε) D F hf hp hq ...` (producer header and
   the `change` in the proof body).  No new ε hypothesis was added.
3. `hstrip_left` / `hstrip_right` now use the direct order chain through the
   already-proved `hlevel_left` / `hlevel_right` and the `nlinarith` squares
   `sq_nonneg rp`, `sq_nonneg rq`, instead of a `change` followed by an
   unfold-dependent `linarith`.
4. In `hflow`, `hxI` is first changed from set-builder membership to
   `g x ∈ Icc (c₁ - η) (c₂ + η)`; the original failed `rw [mem_Icc]` is then
   applied after that change, so the pair projections are exposed to the
   four-way `uIcc` arithmetic.  (The change alone was not enough for
   `linarith`; this was the only residual error after the six guided fixes.)
5. `hKp'` / `hKq'` parenthesize the whole applied subset proof:
   `image_mono ((D.chart p hp).le_subset_ball (D.chart p hp).hRR')`.
6. `m_bounds` is passed as one conjunction argument
   `⟨hm1, hm2, hmpos⟩`, restoring the constructor arity; all following fields
   remained in place.

The failed receipts `NativeCancellationBuffers-001` (initial),
`-002` (ten explicit errors at the step limit) and `-003` (four residual
`uIcc` `linarith` goals) are retained.  They are not the current source hashes.

## Verification

All actual sources were compiled with the packet's official Lean 4.35.0 helper
and the packet's `LEAN_PATH`:

- `build/DS184CancellationBufferTarget-001.json` — exit 0, unchanged target
  snapshot, sha256 `156b2896…291d158`.
- `build/NativeCancellationBuffers-004.json` — exit 0, main source sha256
  `ef552247b7a550b13da00ff1993369c6c51f29cad71efd79b8657bc5ba2ad855`,
  olean sha256 `22f1add7…204b33`.
- `build/Audit-001.json` — exit 0, audit source sha256
  `b082236c1dec74d4f0770087838c59d7de12aae0077c80eb0294b9e414583a9a`.

`source/Audit.lean` performs one all-owned scan over both owned modules
`DS184CancellationBufferTarget` and `NativeCancellationBuffers`:

```
MODULE DS184CancellationBufferTarget 6
MODULE NativeCancellationBuffers 34
COUNT 40
STD3 #[propext, Classical.choice, Quot.sound]
```

Every owned declaration is inside the owned namespace or private; there is no
owned axiom, unsafe, partial, or `implementedBy` declaration, and every
collected dependency set is contained in
`{propext, Classical.choice, Quot.sound}`.  The audit also checks the exact
target constant and the exact-target theorem, and:

```
#print axioms ...nativeCancellationBufferTarget_proof
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

The current main and audit logs contain no error and no source `sorry`.  The
only remaining diagnostics are harmless lints: an unused `[T2Space P]` section
variable in the private chart bound, and unused-variable warnings for `hε`
(producer hypothesis, used only through the formula) and the conclusion
wrappers' `hf`, `hε`, `hchart`, `hlt`.  These were recorded rather than edited
for cosmetics.

## Scope / unresolved

This closes only the native quantitative cancellation-buffer geometry: the
explicit reference scales, whole-tube closed-model-ball avoidance, actual
`F.regularFlowDomain c₂` containment on the whole tube, and a shared positive
end margin for both closed model balls.  It is **not** an index-zero
cancellation operation, not a cancellation field, not Whitney disk/DET,
2/3-cancellation or product assembly, and not the original Freedman
topological Poincaré theorem, which remains incomplete.  The original full
target is not proved here beyond the snapshotted `nativeCancellationBufferTarget`.
