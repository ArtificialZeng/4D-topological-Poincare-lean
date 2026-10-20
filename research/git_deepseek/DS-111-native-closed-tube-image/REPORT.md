# DS111 — native closed attaching tube image

## Exact result

Context (minimal):

```lean
{P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
{U : Opens P} {g : CappedCylinder (U : Set P) → ℝ} {c : ℝ}
(Dq : MorseChart 5 2 two_le_five c fiveModel g)
```

Main theorem, with the literal generic `closedTubeSet` applied to the ORIGINAL
`attachingCircleTubeOpen` and ORIGINAL `attachingCircleTubeHomeomorph`:

```lean
theorem closedTubeSet_eq_closedAttachingTubeImage {s : ℝ}
    (hsr : s < handleRadius Dq) :
    closedTubeSet hsr (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) =
      closedAttachingTubeImage Dq s
```

No `0 ≤ s` and no desired equality are assumed or required; the identity holds
for every `s` (both sides are empty for `s < 0`).  `[T2Space P]` is not needed
for this theorem and is omitted from its signature.

At `s = ρ/2`:

```lean
theorem closedTubeExterior_eq_incomingTubeComplement
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) :
    (closedTubeExterior (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
      Set (AttachingLevel Dq)) =
      incomingTubeComplement Dq (ρ := ρ)
```

The radius bound is obtained by `linarith`; the endpoint and cutoff are
unchanged.  Also provided:

```lean
def exteriorIncomingHomeomorph (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) :
    (closedTubeExterior ... : Set (AttachingLevel Dq)) ≃ₜ
      incomingTubeComplement Dq (ρ := ρ) :=
  Homeomorph.setCongr (closedTubeExterior_eq_incomingTubeComplement Dq hρ hρr)

theorem exteriorIncomingHomeomorph_apply ... (x : ...) :
    (exteriorIncomingHomeomorph Dq hρ hρr x).val = x.val := rfl
```

`[T2Space P]` is used only where `closedTubeExterior` needs the generic closed
image closedness.

## Build and audit

- Lean: official `lean-4.35.0-darwin_aarch64` (path recorded in `environment.json`).
- `LEAN_PATH`: own `objects/`, then
  `codex/.../actual_closed_tube_complement_coordinates/objects`, then the
  inherited `actual_attaching_circle_pi1/native_environment.json` path.
- Environment SHA-256: `e24daeb321af294d71fa7e2312fa6404034a64d6fab1f5f43837f9916e2bcba8`.
- Primary build: `build/NativeClosedTubeImage-004.json` / `.log`, EXIT 0,
  source hash stable before/after, empty success log.
- Owned-declaration audit: `build/Audit-001.json` / `.log`, EXIT 0,
  12 owned declarations (including generated ones), no unsafe/partial/
  implemented-by declarations, standard dependency set
  `#[propext, Classical.choice, Quot.sound]`.

## Source hashes

- `NativeClosedTubeImage.lean`:
  `398378e0fd89aca0114aeb9926f1a95a0d17eefbd79f9e87963df3d8cbfd44fe`
- `Audit.lean`:
  `b5f6cb131da9d0a49d4768a465aad8562cb7ccd3a6d8c64d2b80cc98f0efc8c2`

## Limits

This module supplies only the exact image/exterior interface.  It does not
claim global simple connectivity, does not prove `SC(W) ⇒ SC(level)`, does not
perform the upper assembly, and does not duplicate root generic geometry or the
root group computation.  The root independently owns the annular `π₁` input,
Van Kampen, and the canonical59 transport to the outgoing literal complement.
