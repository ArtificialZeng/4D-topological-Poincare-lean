# CLAUDE handoff — CL-NATIVE-FINITE-TWIST (root dispatch `f9f3a63b1056bd5dd6a4856034a70cde1441cea9`)

**FROZEN module:** `research/git_claude/native_finite_twist/NativeFiniteTwist.lean` at
`1b455aa16871cd99d8f765ed6741677cd55a41fe`.
- sha256 `c808ffeab147f8aca26d9f8ff29993015c5929d301e29bee5d7d6ebb0846084e`.
- ACK `e67476799`.
- Receipt: `build/RECEIPT-NFT.md`.
- Gate: `build/gate-NFT.txt`, COUNT 5, std3 only; it THROWS on unsafe, partial, implementedBy or owned axioms.

**Build.** Official Lean 4.35.0 in the same native environment. `compile-nft.sh` uses `LEAN_PATH` = this scope's
`objects` : `native_equal_index/objects` (from `b37b1d9cb`) : the exact native `environment.json` `LEAN_PATH`. All
frozen sources equal their blobs at `ff37ddebe` / `b37b1d9cb`.

**To consume.** `import NativeFiniteTwist`, namespace `Poincare4D.NativeRelativeCriticalSwap.FiniteTwist`.

## Terminal statements (actual `W = CappedCylinder (U:Set P)`, original `g`, `a`, `b`, `crit`, `D`, `F`)

### `exists_sard_z_finite_index_one` (CP0)

- **Inputs.** `F p ε c η hp Q`, with `hQ : ∀ q ∈ Q, q ∈ crit`, `hkQ : ∀ q (hq : q ∈ crit), q ∈ Q →
  (D.chart q hq).k = 1`, `hkp : 1 ≤ (D.chart p hp).k` and `hρ : 0 < ρ`.
- **Output.** `∃ z, ‖z‖ < ρ ∧ ∀ q (hq : q ∈ crit), q ∈ Q → z ∉ F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp`.
- **Proof.** The two-value inclusion, `Set.finite_iUnion` and finite avoidance. `Q = ∅` is allowed (gate
  instance). There is no avoidance or Sard premise.

### `disjoint_spheres_twisted_le` (the faithful weakened local statement)

- **Statement.** The frozen `disjoint_spheres_twisted`, except that `hcq : c ≤ g q - ε` (non-strict), with an
  extra `hcb : c ≤ b`, and `hlev` only on `Icc (g p + η) c`.
- **Proof.** The same direct proof, via `rightSphere_twisted_subset` and the old `F.landing` / `F.sardMap`.
- **Check.** The gate proves that it implies the frozen statement.

### `exists_native_twist_stage` (CP1)

- **Inputs.**
  - Native: `hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g`, the original `F`, `htan : NativeFlow.TangentToEnds U
    (toNativeField D.V)`, and `hint` (chart balls consist of interior points).
  - Reference: `hp`, `hkp : (D.chart p hp).k = 1`, `Q`, `hQ`, `hkQ`, `hε : 0 < ε`,
    `hεR : ∀ q hq, 2 * ε ≤ (D.chart q hq).R ^ 2`, `hr₀p : 4 * (D.chart p hp).r₀ ^ 2 < 32 * ε`,
    `hrmp : 65 * ε < D.rm p hp ^ 2`, `hc : g p + 32 * ε < c`, `hcb : c ≤ b`, `hcQ : ∀ q ∈ Q, c ≤ g q - ε`.
  - Corridor: `hlev : ∀ y, g y ∈ Icc (g p + 32 * ε) c → ∀ p' hp', y ∉ D.smallBall p' hp'`, ONLY through `c`.
- **Output.** `∃ (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E)` with:
  - `NativeFlow.TangentToEnds U (toNativeField E.V)`;
  - `E.chart = D.chart`;
  - `E.rm p hp ^ 2 = 32 * ε`, and `∀ q hq, q ≠ p → E.rm q hq = D.rm q hq`;
  - `∀ x, g p + 32 * ε ≤ g x → E.V x = D.V x`;
  - `∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → E.V x = D.V x`;
  - `∀ q hq, q ∈ Q → FE.leftSphere q hq ε c = F.leftSphere q hq ε c`;
  - `∀ q hq, q ∈ Q → Disjoint (FE.rightSphere p hp ε c) (FE.leftSphere q hq ε c)`.
- **One twist.** A single CP0 vector `z` is used, so ONE twist serves all of `Q`.

### `exists_native_twist_stage_ends` (CP2)

- **Statement.** The CP1 output, plus
  `∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t, FE.flow t x = F.flow t x`.
- **Proof.** The pointwise support law at end points (via `hint` and `EqualIndex.end_not_mem_chartBall`) feeds
  `EqualIndex.flow_eq_on_ends_of_V_eq`. Tangency is not used for it (control 3).

## Interface defect, handled as the packet asked

Codex's frozen `NativeTwistedSphereDisjoint.disjoint_spheres_twisted` keeps its stronger signature: the corridor up
to `g q - ε`, and strict `c < g q - ε`.
- Control 1 shows it does not accept the reference inputs.
- No final signature here carries the stronger corridor.
- No assumption is made about intermediate critical levels between `c` and `g q - ε`.

## Controls (expected failures)

1. The frozen lemma on the reference inputs: a mismatch at `hcq`.
2. A one-pair witness does not avoid all of `Q`.
3. Tangency is not the end equality.

## Boundaries and not claimed

- Not started: the finite-stage induction.
- Not touched, and not duplicated: DeepSeek DS173 (`arm_avoids_of_tube`), and Codex's common ε, compact slab corners
  and cap family.
- Not claimed: all-pairs, positive-time arm avoidance, cancellation, a proper product, Poincaré.
- No push, and no account, model or permission change.
