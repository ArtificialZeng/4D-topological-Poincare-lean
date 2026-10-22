# CL-ACTUAL-MARKED-ANNULAR-COMPARISON — report

- **Lane.** Claude W11 proof engineer, contract `bcc9fd9f9` (`coord/lead/tasks/CL-ACTUAL-MARKED-ANNULAR-COMPARISON/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_marked_annular_comparison/`.
  - Every earlier scope was only imported.
  - All 11 earlier freeze files (N1 through the corner) re-check OK.
- **Result.** Both frozen targets are **PROVED**, std3 only:
  - `annularComparisonTarget_holds` (generic);
  - `annularComparisonRawTarget_holds` (original data, with the SAME-`W` corollary).
- **Commits and gate.**
  - `1708a7bb1`: freeze. `AnnularTarget.lean`, sha256 `02c6c5cf…`, was frozen before any proof.
  - `909ab1e7f`: proof.
  - **GateAnnular-001 passes: ALL254, std3, zero warnings.**

## The consumer and the obligation discharged

The consumer is the original marked 2/3 cancellation of the SAME capped `W`: N4, the meridian reparametrization feeding M3/N6 (see `actual_two_critical_marked_composition/REPORT.md`). It needs the transformed ORIGINAL attaching tube to meet the ORIGINAL belt tube in a product square, matched pointwise to the original marks.

Before this task, every comparison lived on PRODUCED small radii:
- N4d.3 `overlapLaws` at `e₂, e₃`;
- the corner product at `d`.

The whole old-radius comparison was explicitly MISSING.

**Discharged here, under the explicit N5 premise.** The WHOLE closed-parameter comparison of the two ORIGINAL marked tubes:
- the full attaching tube `Ts` with the old closed radius `κ₃` (the `Θ₃` incoming face, every `m ∈ S²`, every `‖z‖ ≤ κ₃`);
- the full belt tube `T₂` with the old closed radius `κ₂ = √(3b/4)` (the `Θ₂` free face, every `‖N‖ ≤ κ₂`, every `y ∈ S²`).

The result is ONE ambient isotopy `Hc` of the SAME `W`. It starts at the identity, preserves `g` and fixes both physical ends. For EVERY closed original incoming point `Θ₃⁻¹(m, z)` and EVERY closed original outgoing cell point `Θ₂⁻¹(N, y)`:

`Hc 1 [H₂(L⁻¹⟨Θ₃⁻¹(m, z)⟩)] = [H₂(cellCopy(Θ₂⁻¹(N, y)))]  ⟺  y = ξ⁻¹(B₀((e₃/κ₃) z)) ∧ m = m((H⁻¹((e₂/κ₂) N, (e₃/κ₃) z)).1)`

So the moved whole old attaching tube meets the whole old belt tube EXACTLY in the product square `{T₂(N, ξ⁻¹(B₀ w)) : ‖N‖ ≤ κ₂, ‖w‖ ≤ e₃}`:
- each point of the square comes from exactly one original attaching parameter;
- the sphere parameter is the TRANSPORTED `H⁻¹`, never a rescaling of `n`;
- the attaching sphere (`z = 0`) meets the whole belt tube in EXACTLY the meridian disk `{T₂(N, y₀)}`.

These are full pointwise markings, not setwise core statements.

## The construction (`Annular.lean`)

**Generic.** ONE call of the generic N4d.3 producer gives the SAME N4d.1/N4d.3 package. Under N5 it gives `e₂ < κ₂`, `e₃ < κ₃` and the exact overlap equivalence:

`T₂(N', y) = J₁Ψ₁Ts(z', m)  ⟺  y = ξ⁻¹(B₀ z') ∧ m = m(H⁻¹(N', z').1)`, for `‖N'‖ ≤ e₂`, `‖z'‖ ≤ e₃`.

N4d.4a `nativeRadiusTransportTarget_holds` is called ONCE for the belt tube (`κ₂ → e₂`, isotopy `B₂`) and ONCE for the attaching tube (`κ₃ → e₃`, isotopy `B₃`). The ONE comparison isotopy is

`A t = (B₂ t)⁻¹ ∘ J t ∘ Ψ t ∘ B₃ t`,

with literal inverse, `A 0 = id`, joint C∞ map and inverse, and the compact support `S = K₂ ∪ Q ∪ P ∪ K₃`. The comparison follows in three steps:
1. Apply the bijection `B₂ 1`: `A 1 (Ts(z, m)) = T₂(N, y)` holds iff `J₁Ψ₁(B₃ 1 (Ts(z, m))) = B₂ 1 (T₂(N, y))`.
2. The two whole-closed-tube endpoint laws, `B₃ 1 (Ts(z, m)) = Ts((e₃/κ₃) z, m)` for `‖z‖ ≤ κ₃` and `B₂ 1 (T₂(N, y)) = T₂((e₂/κ₂) N, y)` for `‖N‖ ≤ κ₂`, rewrite this as `J₁Ψ₁Ts((e₃/κ₃) z, m) = T₂((e₂/κ₂) N, y)`.
3. That is exactly the overlap equivalence at the small parameters.

**Raw.** The SAME N3/N4a witnesses and ONE call of the generic producer.
- Every retained N4d.1/N4d.3 conjunct is re-derived as in N4d.3.
- `A` fixes both ends. `K₂` lies in the belt tube, which avoids the ends; `Q`, `P ⊆ V` and `K₃` lie in `Os`, which avoids the ends.
- The level comparison is read on the original faces: `H₂(L⁻¹⟨Θ₃⁻¹(m, z)⟩) = Ts(z, m)` and `H₂(cellCopy(Θ₂⁻¹(N, y))) = T₂(N, y)`, using `κ₃ < r₃` and `κ₂ < r₂`.
- N4d.4c `collarIsotopyExtensionTarget_holds` with `K = S`, through the SAME-`B₃` `flowCollar`, gives `Hc`. It satisfies `Hc t = A t` on the level, preserves `g` globally, fixes both ends, and gives the literal `W` equivalence above.

## Design note (honest deviation from the suggested route)

The contract suggested combining the corner compression `D` with the radial isotopies through a compatible transition on their overlap. **This proof does NOT use `D` and claims NO compatible transition.**
- The two radial transports enter `A` only through their OWN endpoint laws, each on its OWN tube's parameters: `B₃` forward on `Ts`, and `B₂` only through its inverse, applied after `J₁Ψ₁`.
- The comparison is an exact incidence equivalence, so the known disagreement of the two old-coordinate radial formulas at the corner never arises.
- `D` remains the tool for a SINGLE compatible normal formula on the small corner product. The whole incidence comparison needs no such formula.

**Observation, not a formal obstruction.** The N3 report sketched N4 with an isotopy "fixed off a neighbourhood of `T₂`". This proof does not achieve that.
- N5 constrains only the two ZERO SECTIONS.
- Nothing in the original data prevents the old `κ₃`-tube from meeting the belt sphere away from the meeting: its normal disks over points far from `m₀` are not controlled by N5.
- So the attaching tube is first shrunk toward its core. `S` therefore contains the whole attaching radial region `K₃ = Ts(B̄(Rr₃) × S²)`.
- No impossibility theorem is claimed for the "fixed off `T₂`" version.

## Receipts

| receipt | result |
|---|---|
| `AnnularTarget-001` | exit 0, zero warnings (freeze `02c6c5cf…`) |
| `Annular-001` | exit 0, zero warnings |
| **`GateAnnular-001`** | **exit 0, ALL254** (128 private or generated), std3, zero warnings |

GateAnnular-001 audit counts:

| module | declarations |
|---|---|
| AnnularTarget | 14 |
| Annular | 2 |
| RadiusTarget | 16 |
| Radius | 43 |
| CollarTarget | 17 |
| Collar | 38 |
| CorrectionTarget | 16 |
| Correction | 12 |
| GermTarget | 22 |
| Germ | 25 |
| StraighteningTarget | 15 |
| Straightening | 34 |

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for:
- both theorems;
- the three reused producers: N4d.4a native radial transport, N4d.3 correction, N4d.4c collar extension.

The final gate example is the expanded original-data consumer, with the whole level as the room. At EVERY transverse meeting, it takes N5 as a stated premise and gives:
- `0 < e₂` and `0 < e₃`;
- `Hc` from the identity, preserving `g` and fixing both ends;
- the literal `W` equivalence on EVERY closed original `Θ₃` point against EVERY closed original `Θ₂` point.

**Bindings.** `SUPPLIER_PINS.json` records:
- the environment (own objects, then the EXACT N4d.4c path, 766 entries) and its sha256;
- the freeze;
- the three own receipts, whose source and object hashes match the files;
- the 10 directly consumed own objects, each matching its latest successful receipt;
- the four worktree heads.

No new supplier object, no bank rebuild, no DG supplier called directly.

**Failed runs.** None. Every scratch probe of this scope (target, generic, raw, gate) and every official build exited 0, so there is no failure log to preserve. `cornerCollarRawTarget`-style heartbeat pressure did not recur: 75 s and 4.8 GB peak RSS.

## Exactly what is covered, and what remains

| region / mark | status |
|---|---|
| the whole closed `Θ₃` incoming face against the whole closed `Θ₂` free face, at level `s` and in `W` | **covered**: exact incidence equivalence after ONE `Hc`, with the transported `H⁻¹` parameter, under N5 |
| the attaching sphere against the whole belt tube | **covered**: exactly the meridian disk |
| `g`, both physical ends | **covered**: preserved, fixed |
| N5 (global zero-section singleton) | **explicit PREMISE**, not discharged; Whitney/DET producer owned elsewhere |
| other original cells | **conditional only**: sets disjoint from `S` (level) or from the collar support (`W`) are fixed. `S` includes both tube radial regions, the straightening and the correction supports. No support avoidance for remote cells is proved. |
| reference-model framing | **open**: the square reparametrization `(N, z) ↦ (ξ⁻¹(B₀((e₃/κ₃) z)), m(H⁻¹(…).1))` is explicit and nonlinear; `B₀` may have either sign. Its identification with the reference 2–3 pair model is not done. |
| N6 / M3 | **open**: marked cancellation, the proper `W` product, iteration and end control, the original theorem |

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier frozen bytes are unchanged.
- The commits were made after an empty-index check.
- Full Poincaré, DET and cancellation remain unproved.
