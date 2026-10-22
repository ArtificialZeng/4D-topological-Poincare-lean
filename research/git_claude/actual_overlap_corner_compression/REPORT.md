# CL-ACTUAL-OVERLAP-CORNER-COMPRESSION — report

- **Lane.** Claude W11 proof engineer, contract `0f5b785d3` (`coord/lead/tasks/CL-ACTUAL-OVERLAP-CORNER-COMPRESSION/TASK.md`). The frozen spec is codex-desk `13e259d4e` (`research/git_codex/actual_joint_collar_next_spec`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_overlap_corner_compression/`.
  - Every earlier scope was only imported.
  - All 10 earlier freeze files (N1–N4d.4c) re-check OK.
- **Result.** Both frozen spec targets are **PROVED**, std3 only:
  - `Poincare4D.ActualJointCollarNextSpec.cornerCompressionTarget`, by `cornerCompressionTarget_holds`;
  - `Poincare4D.ActualJointCollarNextSpec.cornerCompressionRawTarget`, by `cornerCompressionRawTarget_holds`.

  So is the own frozen same-W corollary `cornerCollarRawTarget`, by `cornerCollarRawTarget_holds`.
- **Commits and gate.**
  - `0f31ae017`: freeze.
  - `2b3d68e67`: proof.
  - **GateCorner-001 passes: ALL212, std3, zero warnings.**

## Source / object / receipt binding

- **The spec target is copied byte for byte.** `source/JointCornerTarget.lean` has sha256 `398151b9d0a6d0b2…`. This equals the spec file and the spec's `TARGET_FREEZE.json` `source_sha256`, and `SUPPLIER_PINS.json` checks all three.
  - It is compiled here as an owned object (`JointCornerTarget-001`, exit 0, zero warnings).
  - It is never edited.
- **The own corollary target** is `source/CornerCollarTarget.lean` (sha256 `34dcf6dd…`, `CornerCollarTarget-001`, exit 0, zero warnings).
  - It is the frozen raw definition word for word, with ONE change: inside the SAME `lam, eps, d, D, S` existential, the frozen raw corner marks are parenthesized and ONE conjunct is added after them.
  - That conjunct is the collar from the SAME `B₃`, the SAME-`W` ambient `Hc` for THIS `D`, and the literal `W` mark equations.
  - The diff against the frozen text is exactly that.
- **Environment.** Own objects, then the EXACT N4d.4c `LEAN_PATH` (766 entries). This equals the spec environment minus the spec's own objects.
  - There is no new supplier object, no bank rebuild, and no whole-closure hash sweep.
  - `SUPPLIER_PINS.json` pins only the directly consumed own objects (each matching its latest receipt) and the one directly used DG supplier (`IsotopyExtension`, whose resolved object matches its receipt).

## The real new geometry

The contract's point is that two independent old-coordinate radial prescriptions are INCOMPATIBLE at the crossing:
- a belt contraction moves `(N, 0)`;
- an attaching contraction fixing its own core pointwise must fix `(N, 0)`.

Here ONE family does BOTH axes at once: the actual compatible compression `(N, Y) ↦ (l N, l Y)` in the SAME N4d.3 belt chart `c`. There:
- the belt core is `{N = 0}`, by the exact chart description `c⁻¹(N, Y) = T₂(N, ξ⁻¹ Y)`;
- inside the N4d.3 room `V`, the straightened attaching core is `{Y = 0}`, by the room law.

**The model.**
- `b` is a finite-dimensional C∞ bump on the ACTUAL normed space `E2 × E2`, with its product sup norm (no inner product).
- `b • id` is C∞ with compact support, hence `C`-Lipschitz (`ContDiff.lipschitzWith_of_hasCompactSupport`).
- With `a = 1/(2(1 + C))`, the map `−a • (b • id)` is `1/2`-Lipschitz. The N4d.3 lemma `exists_correction_family` (DG `exists_diffeomorphs_of_small_lipschitz_displacement`) then gives `D₀ t w = (1 − a σ(t) b(w)) • w`, with joint C∞ map and inverse.
- No derivative-zero cutoff of `−a • id` is used.
- `D₀ t w` is a POSITIVE scalar `≤ 1` times `w` at every point and time. It is `l(t) • w` on `B̄(r/2)`, with `l(t) = 1 − (1 − λ) σ(t)` and `λ = 1 − a`, and the identity off `B̄(r)`, with `r = min(r₁, a₁)/2`.

**The native family.** DG `exists_isotopy_extension_of_isCompact` is applied once, through `c` restricted to `V`. It gives one native `D` of the SAME level:
- jointly C∞, with jointly C∞ inverse, and `D 0 = id`;
- supported in the compact `S = c⁻¹(B̄(r)) ⊆ V`, and the identity off `S` at every real time;
- **the actual meeting `Ts(0, m₀) = c⁻¹ 0` fixed;**
- **BOTH complete cores preserved as SETS, at every time, forward and inverse.** For the inverse, a point `x` with `D⁻¹ x = c⁻¹ v ∈ S` has `x = c⁻¹(μ v)`, `μ > 0`, so `v` lies on the same axis. The remote part of the attaching core is excluded by the N4d.3 room law, not by a singleton hypothesis. Neither core is claimed pointwise fixed; their points move.
- **one formula on both axes and their overlap:** `D t (c⁻¹ w) = c⁻¹(l(t) w)` on `‖w‖ ≤ ε`, with its literal inverse and all chart and room memberships.

**Full original parameters.** For every `t` and every original `‖n‖, ‖z‖ ≤ d`, write `N = Γ(n, z).1`, `B₀ = normalBlock Γ 0`, and `n' = (H⁻¹(l N, l z)).1`. Then:

`D t (J₁ Ψ₁ Ts(z, m(n))) = T₂(l N, ξ⁻¹(B₀(l z))) = J₁ Ψ₁ Ts(l z, m(n'))`,

with both literal inverses and every source and target membership.
- `d` comes from continuity of `(n, z) ↦ (Γ(n, z).1, B₀ z)` at `0`.
- The proof uses the N4d.3 endpoint law at `(n, z)` and at `(n', l z)`, the exact `H` inverse laws (`(H⁻¹ w).2 = w.2`, `(Γ(H⁻¹ w)).1 = w.1`), and the linearity `B₀(l z) = l B₀ z`.
- No framing or determinant sign is used; `B₀` may have either sign.
- **The sphere parameter genuinely changes, from `n` to `n'`.** `n'` is NOT replaced by `l n`.

**Raw.** On the SAME N3/N4a witnesses, the SAME `Ts`, and ONE call of the generic corner producer (hence ONE N4d.1/N4d.3 package), the frozen raw conjunct becomes, for every small original nonzero normal parameter:

`D t (J₁ Ψ₁ [H₂(L⁻¹⟨Θ₃⁻¹(m(n), z)⟩)]) = [H₂(cellCopy(Θ₂⁻¹(l N, ξ⁻¹(B₀(l z)))))]`

with its inverse, and genuine lower-set, level and closed-radius proofs. Every retained N4d.1/N4d.3 conjunct is re-derived exactly as in N4d.3.

**SAME-`W` corollary.** The N4d.4c theorems are reused; no collar or flow proof is duplicated.
- **Collar.** `flowCollar` of the SAME `B₃` on `g⁻¹(s − ε₃, c₃ − δ₃)`, strictly inside the band.
- **Extension.** `collarIsotopyExtensionTarget_holds` with `K = S` and `Ψ = D` gives ONE ambient `Hc` of the original `W`:
  - all `collarExtensionLaws`;
  - the original `g` preserved globally;
  - both physical ends fixed (`S ⊆ V ⊆ Os`, and `Os` avoids the ends);
  - `Hc t = D t` on the middle level at EVERY time.
- **Literal `W` equations**, each with its inverse:
  - the corrected original incoming point goes to the contracted original outgoing cell point;
  - the original outgoing face `H₂(cellCopy(Θ₂⁻¹(N, ξ⁻¹(B₀ z))))` itself is contracted;
  - `Hc t [J₁Ψ₁ Θ₃(m(n), z)] = J₁Ψ₁ Θ₃(m(n'), l z)`.

`cornerCompressionRawTarget_holds` is the literal projection of the corollary, so both are on ONE set of witnesses.

## Receipts

| receipt | result |
|---|---|
| `JointCornerTarget-001` | exit 0, zero warnings (byte-identical spec copy) |
| `CornerCollarTarget-001` | exit 0, zero warnings (own corollary target) |
| `Corner-001` | exit 0, zero warnings |
| **`GateCorner-001`** | **exit 0, ALL212** (123 private or generated), std3, zero warnings |

GateCorner-001 audit counts:

| module | declarations |
|---|---|
| JointCornerTarget | 15 |
| CornerCollarTarget | 12 |
| Corner | 6 |
| CollarTarget | 17 |
| Collar | 38 |
| CorrectionTarget | 16 |
| Correction | 12 |
| GermTarget | 22 |
| Germ | 25 |
| StraighteningTarget | 15 |
| Straightening | 34 |

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for:
- the three theorems;
- `exists_scaling_family`;
- the DG isotopy extension;
- the DG small-Lipschitz supplier.

The final gate example is the expanded original-data consumer, with the whole level as the room. At EVERY transverse meeting it gives:
- `0 < λ < 1` and `0 < d`;
- the meeting fixed and both cores preserved setwise;
- an `Hc` from the identity, preserving `g` and fixing both ends;
- the literal `W` equation from every small original `Θ₃` point to the contracted original `Θ₂` point.

`cornerCollarRawTarget_holds` carries `set_option maxHeartbeats 6000000 in`. The probe peaked at 5.1 GB RSS in 118 s.

## Probe provenance

All three failed runs are preserved as ORIGINAL executions in `build/probes/`, and none was reconstructed. No failed run was lost.
- `001`: the first generic proof, 8 errors:
  - `hcs` was lost by clearing a dependent witness with `-`, with a cascading calc mismatch and unsolved goal;
  - 4 rewrite failures from the `c.right_inv` coercion form; a PD-form `pd_apply_symm_apply` was added;
  - a `germLaws` pattern miscounted by one.
- `002`: the first raw/corollary proof, 2 deterministic heartbeat timeouts. The budget is cumulative over one declaration.
- `003`: 3 errors:
  - `set_option … in` placed after a docstring;
  - 2 more `-` clears of a dependent proof, which dropped `hJ1`.

The passing scratch probes are not evidence; the official receipts are.

## Not claimed (honest boundary)

- **Old whole-tube radii.** `λ, ε, d` are OUTPUTS, with `d < ρ`. The equations hold on the PRODUCED small product `‖n‖, ‖z‖ ≤ d`. Nothing is claimed for the old closed `κ₂/κ₃` parameters, and the small output is not extended to them.
- **No disjointness of the two tube supports, no supplied `D`, no `H₂ ∘ H₁` wrapper.** `D` is ONE family from ONE model. The two independent N4d.4a old-coordinate radial formulas are NOT asserted to hold simultaneously; this compression contracts BOTH coordinates and changes sphere parameters.
- **Other cells.** Protection is ONLY the conditional `Disjoint Z S → D` fixes `Z` (and, in `W`, sets disjoint from the collar support are fixed). Points outside the collar support are fixed, but that does NOT imply every full image of another original cell under `H₂` or `L` avoids it. No other-cell separation is assumed or proved.
- **Not addressed here:** N5 (the global singleton stays a visible premise), framing, the whole annular comparison, cancellation, N6 and the original theorem.

| node | status |
|---|---|
| single tube radius transport (N4d.4a) | proved; separate constructions only |
| SAME-`W` collar extension (N4d.4c) | proved |
| **ONE compatible overlap-corner compression (this)** | **proved**: generic, raw, and the SAME-`W` corollary |
| whole old-radius annular comparison | MISSING. It must attach this local product compression to the entire selected tube/handle annuli with all original attaching and free-face data. Local contraction plus ordinary composition does not give it. |
| other original cells | MISSING. Support avoidance for the actual protected carrier, or an explicitly relative comparison tracking their full maps. |
| N5 global singleton | MISSING. Whitney/DET geometric producer; local transversality gives no global singleton. |
| N6 | MISSING. Marked 2/3 cancellation, the proper `W` product, iteration and end control, the original theorem. |

## Discipline

- No push.
- No foreign file edited; the spec file is copied, not modified.
- No model or session started.
- Earlier frozen bytes are unchanged.
- The commits were made after an empty-index check.
