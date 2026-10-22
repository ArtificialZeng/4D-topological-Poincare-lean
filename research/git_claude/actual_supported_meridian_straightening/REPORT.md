# CL-ACTUAL-SUPPORTED-MERIDIAN-STRAIGHTENING — report (N4c)

- **Lane.** Claude proof engineer, contract `21a2392f3` (`coord/lead/tasks/CL-ACTUAL-SUPPORTED-MERIDIAN-STRAIGHTENING/TASK.md` + `SPEC.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_supported_meridian_straightening/`. Every earlier scope was only imported; the N3/N4a/N4b frozen bytes are re-checked unchanged.
- **Result.** Both frozen raw targets are **PROVED**, std3 only:
  - `supportedStraighteningTarget_holds` (generic);
  - `supportedStraighteningRawTarget_holds` (original-data consumer).

  The targets were frozen at `a45302ce3` (`StraighteningTarget.lean`, sha256 `bba6afa4…`). The proof commit is `c6ba72716`; **GateStr-001 passes: ALL128, std3, zero warnings.**

## Supplier availability: compiled in scope, not assumed

`CompactLocalIsotopy` and `IsotopyExtension` were compiled NOWHERE on the project path. The DG bank that the base path resolves (`native_relative_critical_swap/dependency_objects`) lacked them and 5 of their dependencies; none of the other 1570 modules were missing.

Following codex-4's pattern, the scope holds:
- `dependency_sources/`: the 7 DG sources, copied byte-identically from `stable435/differential-geometry` (hashes in `environment/dg-view.json`);
- `environment/build_dep.py`: compiles them with the official compiler, with a receipt for each (`build/DifferentialGeometry__…-001.*`, all exit 0);
- `dg-objects/` (gitignored): a namespace view that symlinks every entry of the base bank (so every other DG module is the SAME file) and adds the 7 new objects.

The new path is own objects, then `dg-objects`, then the exact N4b path. The N4 modules load unchanged under it.

## Construction (`Straightening.lean`)

1. **Centered chart.** `ξ` is the DG boundaryless chart of S² (`extChartAt 𝓘(ℝ,E2) ∞ y₀`), translated by `translatePD` so that `ξ y₀ = 0`. `X` is never treated as boundaryless; only the sphere chart is.
2. **Native belt-coordinate patch.** `patch` is `(O-inclusion)⁻¹`, then `T⁻¹`, then (normal-ball inclusion × `ξ`), restricted to `Os`. It uses DG `subtypeVal`/`prod`/`restrict` and Mathlib `trans`. The two charted structures on `E2 × E2` are bridged by the smooth identity maps. Exact laws:
   - `patch_apply`: `c x = (n, ξ y)`;
   - `patch_symm_apply`: `c⁻¹ (n, w) = T(n, ξ⁻¹ w)`;
   - `mem_patch_source`, `patch_source_sub` (`⊆ O ∩ Os`) and `patch_target` (`‖n‖ < r`, `w ∈ ξ.target`).
3. **Local shear.** `shear` is `(t, n, z) ↦ (t, n, z − t • q n)` with inverse `(t, n, z) ↦ (t, n, z + t • q n)`, on `ℝ × (D × E2)`.
   - `D` is the true open disk where `q = ξ ∘ h` is C∞: `R.target ∩ h⁻¹(ξ.source) ∩ ball 0 r`.
   - `q 0 = 0`; `q` is never claimed globally smooth.
   - `h` is the N4b graph `meridianGraph`, with smoothness from the generic N4b witness.
4. **Track and radii (proved).**
   - `ε` comes from openness of `c.target ∋ (0, 0)`, `δ` from `D ∋ 0`, and `δq` from continuity of `q` at `0`.
   - `a = min(δ/2, ε/2, δq/2, κ/2, r/2)` and `b = ε/4`.
   - The whole track `(n, (1−t) q n + z)`, for `‖n‖ ≤ a`, `‖z‖ ≤ b`, `t ∈ [0, 1]`, lies in `c.target`.
   - Hence `a < κ`, `a < r`, `closedBall 0 a ⊆ R.target`, and `h(closedBall 0 a) ⊆ ξ.source`.
5. **Euclidean isotopy.** DG `exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map` with `L = fst`, `A = {0} × E2` and `K = {(n, q n + z)}` (compact). It gives `Φ`, the tracking `Φ t (n, q n + z) = (n, (1−t) q n + z)`, `A` fixed, `L` preserved, and a compact support `S ⊆ c.target`.
6. **Native isotopy.** DG `exists_isotopy_extension_of_isCompact` with the native `c` gives `Ψ : ℝ → (X ≃ₘ X)`:
   - jointly C∞, with jointly C∞ inverse, and `Ψ 0 = id`;
   - compact support `Q = c⁻¹(S) ⊆ O ∩ Os`, with `Ψ` and `Ψ⁻¹` the identity off `Q` at all times;
   - the conjugation laws.

## Proved laws (generic)

- **N4b retained.** `R` and all its laws, including `m(0) = m₀`, `h(0) = y₀`, and smooth `m` and `h`.
- **The centered chart and output radii** of step 4.
- **The isotopy** of step 6.
- **The whole belt zero slice is fixed**, forward and inverse. `A` is fixed and `c` is injective on its source; outside `Q` the identity applies.
- **`O` and its literal first normal coordinate are preserved**, forward and inverse. `L` is preserved; the complement is fixed.
- **Exact straightening.** For `‖n‖ ≤ a`, `‖z‖ ≤ b`, `t ∈ [0, 1]`, with both chart memberships proved:
  - `Ψ t (T(n, ξ⁻¹(ξ h(n) + z))) = T(n, ξ⁻¹((1−t) ξ h(n) + z))`;
  - the inverse law.
- **The SAME `σ(m(n))`.** `Ψ 1 (σ(m(n))) = T(n, y₀)` and its inverse. This also holds for every ORIGINAL `v ∈ R.source` with `‖ν v‖ ≤ a`, through `R⁻¹(ν v) = v`.

## Raw consumer (`supportedStraighteningRawTarget_holds`)

It consumes the SAME original N3 witnesses (`twoCriticalMarkedCompositionTarget_holds`: `C₂, C₃, H₂, R₃, B₃, L, Θ₃`). It then calls the generic N4a producer `cutLevelTubeTarget_holds` directly, rather than the convenience raw N4a theorem, so the SAME `Ts` keeps its interior and end laws. It proves:
- **The tube.** `Ts` has its literal `B₃` flow law; `σ(m) = H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, 0))⟩)` (the N3 readout, re-derived); `Os` avoids both physical ends.
- **At EVERY actual transverse meeting** (explicit LOCAL N5 premise):
  - the generic N4c with `κ = κ₂ = √(3b₂/4)`, so `a < κ₂` and `a < handleRadius D₂` hold separately;
  - every point of `X` on either physical end is fixed (`Q ⊆ Os`);
  - the whole original belt zero slice is fixed;
  - the N3-form straightening `Ψ 1 (Ts(0, m(n))) = T₂(n, y₀)`, together with `(Ts(0, m(n))).val = H₂(L⁻¹⟨…⟩)`.

GateStr's expanded consumer: the SAME N3 point `H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m(n), 0))⟩)` is moved by `Ψ 1` onto `T₂(n, y₀)`, by an isotopy from the identity that fixes both ends.

## Receipts

| receipt | result |
|---|---|
| 7 × `DifferentialGeometry__…-001` | exit 0, DG suppliers (sources pinned) |
| `StraighteningTarget-001` | exit 0 (freeze) |
| `Straightening-001` | exit 0, zero warnings |
| **`GateStr-001`** | **exit 0, ALL128** (66 private or generated), std3, zero warnings |

GateStr-001 per-module counts:

| module | declarations |
|---|---|
| StraighteningTarget | 15 |
| Straightening | 34 |
| MeridianTarget | 17 |
| Meridian | 5 |
| CutTubeTarget | 12 |
| CutTube | 45 |

Axiom collection is transitive, so the compiled DG suppliers are covered. Their `#print axioms` output is also std3.

**Probe failures, all before the official builds; logs in `build/probes/`.**
- Target: one missing parenthesis.
- Patch: charted-space instance mismatches between the product and the self structure on `E2 × E2`, and between `ℝ × E` structures (both fixed with smooth identity maps), plus a subtype target membership.
- Main proof:
  - literal `⟨0, h0⟩.val` versus `0`;
  - binder types;
  - `Prod.fst` simplification and `▸` direction;
  - a missing `Diffeomorph.symm_apply_eq`, replaced by the helper `diffeo_symm_eq_of`;
  - a dependent rewrite inside the graph term;
  - an explicit `L` argument.

No official build failed. `SUPPLIER_PINS.json` pins the DG sources and objects, the consumed objects, and the codex, codex-desk and integration heads.

## Exact remaining DAG (NOT claimed)

**Next refinement, pre-authorized, not done: the attaching-tube germ formula.** On an output product of small original `n₃, n`, write `A(n₃, n) = Ts(n₃, m(n))`, `N = (T₂⁻¹ A).1` and `Y = ξ((T₂⁻¹ A).2)`. The law is `c(Ψ t A(n₃, n)) = (N, Y − t q(N))`, from `hconj2` plus a shrink so that `A` lies in the tracking neighbourhood. `N = n` and `Y = q(n)` are known only at `n₃ = 0`. Identifying `N` with `n` or `Y` with `n₃` for nonzero `n₃` is the open normal-framing/germ comparison.

| node | status |
|---|---|
| **N4d** | Missing: whole fixed-radius matching. Selected-handle shrinking and reparametrization, normal/framing comparison, whole `Θ₂`/`Θ₃` markings, protection of other original cells, and collar reinsertion. The local straightening does not supply it. |
| **N5** | Global input, not proved: geometric singleton transverse incidence (Whitney/DET). Only its local part is a premise here. |
| **N6** | Not claimed: marked 2/3 cancellation relative to all other cells and both ends, then the whole-`W` product and the original theorem. |

**Scope of what is fixed.**
- Fixing the whole belt ZERO section is not fixing the whole free face: nonzero normal parameters move inside `Q`.
- End protection is proved on the level `X`, not as a supported diffeomorphism of all of `W`.
- A smooth isotopy from the identity is orientation evidence. No normal-framing identity is asserted.

## Discipline

- No push.
- No foreign file edited. DG sources were copied, not modified.
- No model or session started.
- The N3/N4a/N4b freezes are unchanged.
