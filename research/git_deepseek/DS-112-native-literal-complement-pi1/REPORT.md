# DS112 — native literal incoming complement pi1/SC and bundled consumer

## Exact result

Context (minimal):

```lean
{P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
{U : Opens P} {g : CappedCylinder (U : Set P) → ℝ} {c : ℝ}
(Dq : MorseChart 5 2 two_le_five c fiveModel g)
{ρ : ℝ}
```

Proved, against the ORIGINAL `AttachingLevel Dq` and the literal
`incomingTubeComplement Dq (ρ := ρ)`:

```lean
theorem incomingTubeComplement_pathConnected
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [PathConnectedSpace (AttachingLevel Dq)] :
    PathConnectedSpace (incomingTubeComplement Dq (ρ := ρ))

theorem incomingTubeComplement_simplyConnected
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [SimplyConnectedSpace (AttachingLevel Dq)] :
    SimplyConnectedSpace (incomingTubeComplement Dq (ρ := ρ))

theorem incomingTubeComplement_inclusion_bijective
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [PathConnectedSpace (AttachingLevel Dq)]
    (x : incomingTubeComplement Dq (ρ := ρ)) :
    Bijective (FundamentalGroup.map
      (subsetToAmbient (incomingTubeComplement Dq (ρ := ρ))) x)

theorem incomingLiteralOpen_simplyConnected
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [SimplyConnectedSpace (AttachingLevel Dq)] :
    SimplyConnectedSpace (incomingLiteralOpen hρ hρr)
```

The last theorem closes the bundled `Opens` carrier to exactly
`incomingTubeComplement Dq (ρ := ρ)` by definitional reduction (`change`), then
applies the already proved instance.  No hypothesis is weakened and no SC
complement is assumed.

## Build and audit

- Primary build: `build/NativeLiteralComplementPi1-002.json` / `.log`, EXIT 0,
  source SHA-256 stable before/after, empty success log.
- Preserved first failed receipt: `build/NativeLiteralComplementPi1-001.json` /
  `.log` (EXIT 1: unknown `subsetToAmbient`; bundled-carrier `simpa`).
- All-owned audit: `build/Audit-001.json` / `.log`, EXIT 0. 4 owned
  declarations, no private/generated extras, no unsafe/partial/implementedBy,
  dependency set exactly `#[propext, Classical.choice, Quot.sound]`.
- Lean: official `lean-4.35.0-darwin_aarch64`; environment SHA-256
  `03520450af4a3da33465ceb054ce70102682d96524c3111d546f4d3142f879f5`.

## Source hashes

- `NativeLiteralComplementPi1.lean`:
  `be5119c5e4e9b364ece0c90551fbf6721113d3e714e267fab1db03bd1b52644c`
- `Audit.lean`:
  `a015af5d7c29dd4afad6fe23111260ac6ac9e32d3e4d52a4a863350cb08a713e`

## Limits

This module supplies the incoming literal complement path/SC and the bundled
`incomingLiteralOpen` SC consumer from the genuine original incoming-level SC.
It does not prove the original global incoming-level SC, does not prove the
full Poincare theorem, and does not perform the upper-level assembly.  Its
actual next consumer is Codex upper-level41 at host
`a38f1236db2fe560540ec8bae55d73653f337970`.
