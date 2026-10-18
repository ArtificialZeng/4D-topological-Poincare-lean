# Half-disk self-filling — author result

FINAL author PASS under official Lean 4.35.0. Source: `HalfDiskSelfFilling.lean`, SHA256 `3deea3477a0b1e9e12d8a69cb27b4d8281f45a34d472913383d115b0f40a502a`. One public theorem:

```lean
Poincare4D.WhitneyFillingPosition.exists_halfDisk_self_filling
```

Inputs are a globally continuous `δ : ℂ → ℂ × ℂ`, a globally smooth `σ`, only value agreement of `δ` and `σ` on `halfBoundary`, injectivity of `Dσ` there, injectivity of `σ` on that boundary, and a positive error tolerance. No external surface family, initial interior immersion, initial self-transversality, finite exceptional set, or initial open boundary-germ agreement is assumed.

The theorem constructs one globally smooth `d` with:

- injective derivative at every point of the **entire closed half-disk**;
- for every distinct pair in that closed half-disk with equal `d` values, a **bijective actual derivative** of `difference d d`;
- arbitrary C0 closeness to `δ` on the closed half-disk;
- an actual open `J` containing the complete boundary with `EqOn d σ J`;
- an actually finite `E ⊆ closedHalfDisk`, outside which each point has a unique preimage on the entire closed half-disk.

The proof first calls `BoundaryGermInstallation.exists_immersed_filling_with_boundary_germ` with half the error budget. Original boundary injectivity excludes every distinct completely protected coincident pair. It then actually calls `CompactWhitneySelfPosition.exists_relative_finite_self_position`, preserving the original open boundary germ outside its constructed compact interior support. The final equality neighborhood is the first neighborhood minus that actual compact support. The finite exception set and explicit self-transversality are outputs of the actual compact-source construction.

The whole source compiled with zero diagnostic bytes and no warnings; the sole public axiom query uses only `propext`, `Classical.choice`, and `Quot.sound`. Eleven explicit source/object/config/checker/query hashes are unchanged. The gate used the independent `self-filling-environment.json` and newly cleared `self-filling-evidence/objects`; no shared source, environment or object file was overwritten. Previously checked prerequisite caches were reused. This is an author result, not an independent review or a recursive import-closure rebuild.

Scope limits: immersion and fiber control concern the stated closed half-disk, not arbitrary points outside it. The C0 bound is on that compact source. No regular homotopy from the merely continuous initial map, external intersection position, clearing, arbitrary Whitney boundary realization, or global framing conclusion is asserted.

Evidence: `self-filling-evidence/verification.json`. Freeze: `HalfDiskSelfFilling-source-freeze.json`. Reproduction: `python3 research/whitney_filling_position/verify_halfDisk_self_filling.py` from the project root.
