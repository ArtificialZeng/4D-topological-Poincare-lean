# DS092 — one common parallel belt sphere for a finite ORIGINAL family

External DeepSeek bounded Lean task. Scope:
`research/git_deepseek/DS-092-finite-parallel-transversality/` only.
Namespace: `Poincare4D.NormalTubeParallelTransversality`.

## Result

Given the actual old tube `T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂4⟯ O`
in the actual charted `X`, and a finite family of genuine original smooth maps
`f i : CellBoundary 3 → X`, there is ONE actual normal ball point `a` with
`‖a.val‖ < ε` which is simultaneously a regular normal value for EVERY `f i`,
and the single parallel slice `u ↦ normalSlice O T a u` is genuinely transverse
to every `f i` at every actual meeting. The literal parameter meeting set and
the literal common POINT intersection are finite for every `i`.

Terminals (both compiled, no `sorry`, no new axioms):

- `exists_small_common_regular_normal_value`
  `{ε} (hε : 0<ε) → ∃ a : NormalBall r, ‖a.val‖<ε ∧
   ∀ i (v : normalDomain O (f i) (hf i)),
     normalReading O T (f i) (hf i) v = a.val →
     Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T (f i) (hf i)) v)`
- `exists_small_common_finite_transverse_parallel_slice`
  with additionally `Cf : ∀ i, ContinuousNormalFrame (f i)`, the same `a`
  satisfies, for every `i`,
  `(∀ u v (h : normalSlice O T a u = f i v), MeetTransverseAt (normalSlice O T a) (f i) u v h)`,
  `{q : CellBoundary 3×CellBoundary 3 | normalSlice O T a q.1 = f i q.2}.Finite`,
  and `(range (normalSlice O T a) ∩ range (f i)).Finite`.

The witness is not assembled from separate per-map existence theorems: the same
`a` is selected outside the finite union of the per-map critical-value sets.
The indexing type is an arbitrary `Fintype`, so the empty family is included.

## Proof

`δ = r/2`. For each `i`, `N i = normalReading O T (f i) (hf i)` is smooth from
the open original preimage domain, and `normalReadingCore O T (f i) (hf i) δ` is
genuinely compact in the OPEN source preimage, by the supplied actual tube
geometry. The supplied Sard theorem makes
`bad i = N i '' {v ∈ core i | ¬ Surjective (mfderiv N i v)}` null. Since `iota`
is finite, `volume (⋃ i, bad i) = 0` (`measure_iUnion_null_iff`). The positive
ball of radius `min ε δ` therefore contains a point `a` outside the union.
If a meeting has `N i v = a` and `mfderiv N i v` were not surjective, then
`‖N i v‖ = ‖a‖ < δ` puts `v` in the core and `a` in `bad i`, contradiction.

For the second theorem the supplied
`parallel_slice_transverse_of_regular_value` converts regularity at each actual
meeting into true `MeetTransverseAt`; the supplied
`finite_transverse_parameter_meetings` and `finite_transverse_sphere_intersection`
consume the slice's internally constructed `parallelSliceFrame` and each
`Cf i`. No regular-value, transversality, rank, finite-set, or desired-slice
premise is an input.

## Verified build and all-owned audit

- Lean: official 4.35.0 binary pinned in `environment.json` (host-supplied).
- Command (actual): `python3 build.py FiniteNormalReadingRegularValues
  FiniteTransverseParallelSlices Audit`
- CWD: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-092-finite-parallel-transversality`
- Window: `2026-10-20T01:12:15Z` .. `2026-10-20T01:12:32Z`, exit `0`.
- Terminal log: `logs/DS-092-terminal.txt`,
  sha256 `d450dfd6470985dae6d94283d2cbb048090302a42f9041cdf6205d1619aa2de9`.
- Math module logs are empty (zero warnings); the audit log is nonempty only
  with the audit/`#check`/`#print axioms` output.
- Owned declarations audited: 3 (the two terminals plus one internal
  `_simp_1_1` detail). Every owned declaration uses only
  `propext`, `Classical.choice`, `Quot.sound`; none is unsafe, partial,
  `implementedBy`, or an unproved axiom.

Source SHA256:

| source | sha256 |
|---|---|
| `FiniteNormalReadingRegularValues.lean` | `6761b7ee6c838322ec3144ec90581d3e6f92ca004b69974bf291cda9ec2d181f` |
| `FiniteTransverseParallelSlices.lean` | `05922a0d8d31f8a4887ba7652a9609c0da0af78cdd15b36eae8068f8338968ef` |
| `Audit.lean` | `7d58b81be7b2ac74902a8214cc6b86ad483aad06cc4b403e5d66615abf440207` |

## Frozen dependencies (not rebuilt)

Pinned supplied geometry: Codex proof `9f59128356590a590069fdde5be546b8472739ff`
(handoff `d77cd373`), independent actual gate
`b7a6327c5c016d24bb2205bdaec9bfbfe088d635`. External DS091 linear block
`b64a1f459ca4852c3581aefb8b2e3ccf4f109b49` (`NormalProjectionComplement`) and
DS089 `7fb2b826ff79831b53944af93b6492a691d6ab56`
(`PairedDerivativeEquiv`) are reused through the supplied objects; prior finite
meeting dependency `69c6db22f6f603a90f2a98a233f0980ba4a39bb4`. No supplied
dependency was rebuilt.

## Boundary and next consumer

This is precisely the conditional finite-family geometric theorem: one common
small normal value and one common parallel slice, not a global common level or
family producer. It does not claim an ambient isotopy, framing extension, sign
or orientation data, Whitney disk/move, DET/cancellation, proper product, or
Poincaré result. `X` is not assumed boundaryless.

Next step: Codex's ambient normal-plane flow/isotopy consumer can use this
single `a` and the single slice `normalSlice O T a` for the whole finite
original attaching family, rather than choosing a different `a i` per sphere.

No Git mutation, model/account/API change, GUI operation, or outside-scope
write was performed. The task completed without blocking; all receipts and
logs are retained.
