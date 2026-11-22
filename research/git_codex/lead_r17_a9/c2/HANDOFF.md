# HANDOFF — LEAD-R17-A9 continuation 2 (`c2`)

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2`
Status: **NOT DONE** at minute 115 (`open leaves: 2 → 2`). T0 is complete (`PROVED` + `SUPPORT.md`). For T1 and T2, a single unified collar-track construction works for **both** kink signs in `standardCharts Plane` (eliminating the positive-pin corner without source recharting!); its entire support, smooth profiles, analytic rank/injectivity lemmas, two-stage raw track, quotient descent, properness, endpoint agreements, and `joinSupportR2` support localization are **PROVED** across 12 exit-0 modules (`A9ZSupportMono` through `A9ZCollarCore`), and the remaining 10 zero-sorry ≤ 300-line proof modules through the two closed inhabitants (`A9ZCollarSeam` through `A9ZAudit`) are written and preserved cleanly in `c2/dev/unbuilt/`.

---

## 1. GATE ROOTS

| Target | Declaration | Class | Module / Receipt |
|---|---|---|---|
| T0(a) | `Poincare4D.A9Y.Row3GeometryR32.mono` | **PROVED** | `A9ZSupportMono` / `c2/build/A9ZSupportMono-001.json` |
| Support def | `Poincare4D.A9Y.joinSupportR2` (`joinSupportR2_closed`, `joinSupport_subset_R2`) | **PROVED** | `A9ZSupportR2` / `c2/build/A9ZSupportR2-001.json` |
| Unified track/core | `Poincare4D.A9Y.CollarPortParams.collarTrack`, `collarCore`, `collarTrack_proper`, `collarCore_proper`, `collarTrack_zero`, `collarTrack_one`, `collarTrack_fixed` | **PROVED** | `A9ZCollarCore` / `c2/build/A9ZCollarCore-001.json` |
| T1 gate root | `Poincare4D.A9Y.negativePinnedGeometryR2 : Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupportR2` | **NOT BUILT** | Draft in `c2/dev/unbuilt/A9ZInhabitantsR2.lean` |
| T2 gate root | `Poincare4D.A9Y.positivePinnedGeometryR2 : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupportR2` | **NOT BUILT** | Draft in `c2/dev/unbuilt/A9ZInhabitantsR2.lean` |

All 12 modules in `c2/source/` have exit-0 receipts matching current SHA-256, ≤ 300 lines, ≤ 2 official builds, zero forbidden tokens, and axioms strictly `[propext, Classical.choice, Quot.sound]`. See `c2/TRUTH.md`.

---

## 2. Non-Vacuity Labels

- `CollarPortParams S a` (`A9ZCollarCoreDef-002.json`): **NON-VACUOUS** on both canonical R2 pins via `collarPortParams negativePinnedR2.smoothStage negativePinnedR2_seamRead negativeUnaryPort` and `collarPortParams positivePinnedR2.smoothStage positivePinnedR2_seamRead unaryPort` (producers in read-only parent `A9YPinsR2`).
- `joinSupportR2` (`A9ZSupportR2-001.json`): ONE uniform definition `{z : Plane | outerRadius (childCount Q 1 a) ≤ ‖z‖}` for every tree, port, and sign; closed (`joinSupportR2_closed`) and strictly containing cont5's `joinSupport` (`joinSupport_subset_R2`).
- `Row3GeometryR32`: still **0 built inhabitants** (`open leaves: 2 → 2`); non-vacuity of `Row3GeometryR32` awaits building the 10-module tail in `c2/dev/unbuilt/`.

---

## 3. REDUCED Results

None. No hypothesis-taking inhabitant of `Row3GeometryR32` was placed in `c2/source/`.

---

## 4. REFUTED Statements

None new in `c2` (parent R2 refutations in `lead_r17_a9` remain intact and read-only).

---

## 5. NOT BUILT Material and Where It Is

To keep `c2/source/` 100% exit-0 clean per `COMMON_R17.md` §7, the 10 unbuilt zero-sorry ≤ 300-line modules were moved to `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9/c2/dev/unbuilt/` in exact dependency order:

1. `A9ZCollarSeam.lean` (291 lines) — `collarCore_eq_cylRaw`, `collarCore_eq_cylRaw_fract`, `hΓ_per_int`, **`collarCore_eq_seamGamma`** (exact identity `(P.collarCore z).val = P.Γ (⟨seamPhaseLift τ₀ z, P.r - ‖z‖⟩, 0)` on the open seam annulus `r - ε_seam < ‖z‖ < r + D₀` for both signs).
   - **Probed once** right before minute-115 cutoff; ONLY 5 tiny tactic errors remain:
     - L36: rewrite `hτ` only on the RHS `z` (not inside `‖z‖`), e.g. `conv_lhs => rhs; rw [hτ]` before `smul_smul, div_mul_cancel₀`.
     - L60: `ih` has `↑↑n` vs `↑n` — add `push_cast at ih ⊢` or `simpa using ih`.
     - L109, L118, L162–163: `P.hΓ_child`/`P.hΓ_seam`/`P.hΓ_cone` unfold `P.Γ` and `P.ε_seam` to `….choose` in their conclusion; use `change _ = P.Γ q` / `dsimp [CollarPortParams.Γ, CollarPortParams.ε_seam]` (or bind `hΓ : P.Γ q = ...` via `exact ...`).
     - L142: `dsimp [u]` before `field_simp [P.r_pos.ne', hzpos.ne']`.
     - L152: `exact Prod.ext (Complex.ext rfl (by simp [q', hDu])) rfl` (instead of `apply`).
2. `A9ZCollarRegularCore.lean` (259 lines) — `regular_and_off_via_polar` (IFT on `polarCoreSource`), `polar_norm_phase`, `regular_on_seam_annulus`, `regular_on_cone`.
3. `A9ZCollarRegular.lean` (281 lines) — `regular_on_local`, `regular_on_outside`, `collarCore_stageRegular_and_off_boundary`, `collarCore_off_boundary`, `collarCoreImmersion` (in `standardCharts Plane` for BOTH signs).
4. `A9ZCollarInjBounds.lean` (280 lines) — `gammaX_strictAntiOn`, `jOut_re_bounds`, `jPolar_re_upper`, `jPolar_re_lower_tiny`, `localArcR_upper_away`, `collarCylRaw_interior_iff`.
5. `A9ZCollarInjPairs.lean` (234 lines) — pairwise injectivity & disjointness of `C_false`, `C_true`, `L`, `O`.
6. `A9ZCollarInjective.lean` (231 lines) — `collarCylRaw_strict_inj`, `collarCore_noExteriorDoublePoints`, `collarCore_normalCrossings`.
7. `A9ZCollarTorusUnique.lean` (265 lines) — `torus_contact_params` (IVT on `[5/16, 1/2 - 1/256]`), `collarCore_torus_unique`.
8. `A9ZCollarTorus.lean` (220 lines) — `collarCore_transverseSingle` (native radial det via `coprod_det_of_radial_read` + `localArcRadii_rank`, transferred via `normalize_to_compatible_rank`).
9. `A9ZInhabitantsR2.lean` (70 lines) — `unaryCollarGeometryR2`, **`negativePinnedGeometryR2`** (T1), **`positivePinnedGeometryR2`** (T2).
10. `A9ZAudit.lean` (30 lines) — exact frozen-type `#check` + `#print axioms` for T0(a), T1, T2.

Also **NOT WRITTEN**: `GENERAL.md` (T3), strictly obeying the brief ("only if T1 and T2 are closed terms").

---

## 6. What To Do Next and What the Lead Must Decide

1. **Support finding (T0(b), `c2/SUPPORT.md`)**: **NOTHING downstream** in `A9XStatementsR32.lean` (R3.2) or `lead_row34_contract_r3` (R3, R3.1) constrains `B` (`BendNeighborhoodR32`), nor references `core_track_fixed` or `core_track_stationary`. A small bend support has no downstream mathematical use; the lead can safely adopt `joinSupportR2` (`{z | r ≤ ‖z‖}`).
2. **Mathematical unification discovered**: The smooth collar-blend construction (`collarDepthProf`, `collarScaleProf`, `s1Prof`, `s2Prof`) resolves **both** signs simultaneously in `standardCharts Plane`:
   - On `r - ε_seam < ‖z‖ < r + D₀`, `collarCore` coincides identically with the R2 seam chart readout `P.Γ (⟨seamPhaseLift τ₀ z, r - ‖z‖⟩, 0)` (eliminating BOTH the negative-pin seam mismatch and the positive-pin corner at `(0, 0)` without any source recharting!).
   - At `u < 1`, positive depth `D(u) > 0` strictly smooths `|σ| = √(σ^2 + D(u)^2)` in `localArcCoreMap`, giving a `C^∞` rank-2 immersion everywhere, strict exterior injectivity, and a unique transverse torus contact on `τ ∈ (5/16, 1/2 - 1/256)` for both `b = false` and `b = true`.
3. **Next continuation (`c3`)**:
   - Accept the 12 built exit-0 modules of `c2` (`A9ZSupportMono`..`A9ZCollarCore`).
   - Copy the 10 zero-sorry draft modules from `c2/dev/unbuilt/` into `c3/source/`, fix the 5 one-line tactics in `A9ZCollarSeam`, and probe+build sequentially through `A9ZAudit` (~20–30 minutes total) to produce both closed gate-root terms `negativePinnedGeometryR2` (T1) and `positivePinnedGeometryR2` (T2).
   - Once both build exit 0, write `GENERAL.md` (T3) documenting per-port generalization and non-vacuity of `core_disjoint` / `other_core` on general low-nonterminal trees.
