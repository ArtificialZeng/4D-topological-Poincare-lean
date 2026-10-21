# CHECKPOINT — CL-NATIVE-CANCEL-ZETA-LOWER-BOUND, CP1/CP2 (PARTIAL; the exact target is NOT yet proved)

Packet `8b3127d79`; ACK `f983b5b3d`. The author is Claude, as the same single desktop writer.

## Source

`source/NativeCancelZetaLowerBound.lean`, sha256 `7c4cab8f4d9e5b83114a5b6a5ac2b34ca74bb34721ab3cf8f1f434da478d757b`.
- Build `build/NativeCancelZetaLowerBound-001` is exit 0, with an empty log, on its first build.
- The olean is `dc16f0bae6bb1316fc0d64a60b8b1644a9094fa64ab821a95d4d607edf9de5d8`. It is not committed.

## Target

`build/NativeCancelZetaLowerBoundTarget-002` is my rebuild. It reproduces root's `-001` object
`b26bc564c3f9589cea3d1fae77f800194097be142776ef408a285b7dea5a6664` and log `967af453…` byte-for-byte. The source is
`2aeff05c…`, which `cmp`-matches the packet.

## Proved here, with no new premise

- **`annulus_level_mem`.** On the canonical closed p-annulus `ρA ≤ ‖y‖ ≤ ρB`, the height `g(χ_p y)` lies in
  `Icc (c₁ − η/2) (c₂ + η/2)` of the SAME middle record.
- **`carrier_annulus_zeta_lower_bound`.** This is reference `exists_mζ` with the closed flow tube being the actual
  `k.middle.carrier`. It gives
  `∃ m > 0, ∀ y, ρA ≤ ‖y‖ ≤ ρB → τ²/4 ≤ axialDefect e₁ y → χ_p y ∈ carrier → m ≤ ‖ζ(χ_p y)‖`.
  - **CP1.** The carrier annulus is compact: closed annulus, continuous defect, `χ_p` continuous on its chart domain,
    and the existing `isClosed_carrier`.
  - **CP2.** `ζ ≠ 0` on it, by `pb_pi_of_zeta_zero` and `pb_axis_of_pi` (frozen `3d06fd3f0`), `C.cone.e₁_eq` and
    `axialDefect_smul_self`. The minimum is positive, and the empty case is handled.

## Remaining, exactly CP3

The target's points satisfy oriented-tube membership and `‖ζ‖ ≤ δ'`, but they are not given carrier membership. The
conversion needs DS191's `NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube`, and only its `←`
direction, together with `annulus_level_mem`. It is NOT reproved here. The import will be added after root supplies
DS191's completed path.
