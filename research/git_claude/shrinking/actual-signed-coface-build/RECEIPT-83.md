# Compile and axiom receipt 83 — E2.9a–b: isotopy rel the corner disk; the page twists and the profile isotopy `τ ≃ τ_a`

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation. Builds on receipts 64 (`TorIso`), 65–66 (`torSurf`,
  the corner disk), 68 (`τ` is the Hopf twist) and 80 (`Iso`).
- Sources:
  - `research/git_claude/shrinking/ActualBoundaryPsiRelIso.lean`, 228 lines, sha256
    `13a73a8e5fb17cbb2cd60c8bda582891aeb575488fbd18f7c708ae33e1618de8`;
  - `research/git_claude/shrinking/ActualBoundaryPsiTwistIso.lean`, 268 lines, sha256
    `e4fc0137af041c3920bbbf98e9afd40c8fb8ac4f0e735e10947f459682eecc8a`.
- Official Lean 4.35.0 via `compile-small2.sh`: both exit 0 with empty logs (`compile-psi-e2y-RelIso.txt`,
  `compile-psi-e2y-TwistIso.txt`).
- Owned audit (`AuditTwistIso.lean.txt`, both modules): `AUDIT-TWISTISO owned declarations=97 nonstandard=0`
  (`audit-psi-e2y.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2y.lean.txt`, `control-psi-e2y.txt`; exit 1). All three fail semantically:
  1. The profile isotopy is claimed to start at the identity. The goal left is `pageTau s p = p`.
  2. The concentrated twist is claimed to vanish on the inner port circle. The goal left is `2π ε · 1 = 0`.
  3. An annulus twist is claimed to be trivial on annulus points. The goal left is
     `annulusPage (annTw f a) = annulusPage a`.

## Proved

**Isotopy rel the corner disk (`ActualBoundaryPsiRelIso`).**
- `IsoRel f g` is an isotopy of the torus from `f` to `g` that fixes the closed corner disk at every time.
  - It is reflexive for maps fixing the disk, and symmetric (time reversal).
  - It is transitive, by concatenation with `Continuous.if_le`.
  - It is compatible with composition (`IsoRel.comp`) and with inverses (`IsoRel.inv`).
- `extS φ`: a homeomorphism of `torSurf` fixing the corner circle extends by the identity over the corner disk. The
  proof pastes the two closed pieces, which cover the torus.

**The page twists (`ActualBoundaryPsiTwistIso`).**
- `twistBy f` is the annulus twist `(σ, c) ↦ (σ, e^{i f σ} c)` on the Hopf annulus and the identity elsewhere.
  - The page is the union of two closed pieces: the compact annulus image and the outside part.
  - These pieces meet only on the port circles (`annulus_in_outside_end`).
  - So `twistBy f` is jointly continuous along a continuous family of profiles trivial at `±gap`
    (`continuous_twistBy_family`).
  - `twistHomeo` is the twist as a homeomorphism; its inverse is `twistBy (-f)`.
  - It fixes the outside part (`twistBy_outPart`), in particular the outer page circle.
- `pageTau_eq_twistBy`: `τ = twistBy hopfTwist`.
- **`twIso`**: the profile isotopy `t ↦ twistBy ((1 - t) hopfTwist + t aTw)`.
  - `twIso_zero`: it is `τ` at `t = 0`.
  - `twIso_one`: it is the concentrated twist `τ_a = twistBy aTw` at `t = 1`. Its profile `aTw` makes one `ε`-turn
    across `[σ₁, σ₂] ⊂ (ρ, gap/2)`.
  - `twIso_outPart`: it fixes the outside part at every time.

## Not claimed

None of the following is proved here:
- the conjugate of `τ_a` by the full chart `A`;
- the lifts of the page isotopies to `IsoRel`;
- the torus chain and `kW`;
- E2, the window and ψ.
