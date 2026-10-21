# Compile and axiom receipt 98 — CP2.5: the target cover of the parent boundary sphere

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 (`CP2-GLUING-DESIGN.md`, target cover). Builds on receipts 51–53 (E1 target
  levels, `levelPants`, `slabDomain`), CP1 (`target`, `parentOuter`) and the read-only Codex checkpoint
  `CX-CLAUDE-TARGET-WINDOW-PRODUCT` (`targetWindowActual`, `targetInterior_gauge`, `untwistDisk`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiTargetCover.lean`, 272 lines, sha256
  `e3a7124969ff14677fe36e973e92692011c9c2fb1b375eee655afeef898ceef8`.
- New build script `compile-small3.sh`: `compile-small2.sh` plus the frozen Codex target-window objects as a
  read-only LEAN_PATH entry. Object sha256 prefixes: `ActualTargetWindowEndpoints.olean` `ab8aad7dd1934522`,
  `ActualTargetWindowRealization.olean` `3ab29bc5cd13bd42`. No Codex file was changed.
- Official Lean 4.35.0 via `compile-small3.sh`: exit 0, empty log (`compile-psi-e3n-TargetCover.txt`).
- Owned audit (`AuditTargetCover.lean.txt`): `AUDIT-TARGETCOVER owned declarations=38 nonstandard=0`
  (`audit-psi-e3n.txt`). `#print axioms` for `target_cover`, `exists_target_arcI`, `exists_target_arcIII`,
  `isCompact_slabDomain` and `slabRealize_injective`: `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e3n.lean.txt`, `control-psi-e3n.txt`; exit 1). All three fail semantically:
  1. The arc I coface is claimed to fill the doubled hole disk of radius `1/16`. `1/16 ≤ 1/32` reduces to `False`.
  2. Every normal value is claimed to be at a flat slab level. The bound `θ ≤ 2π - 1/4` is not derivable from
     `θ < 2π + 1/4`.
  3. The level angle is claimed injective on the full turn `[0, 2π]`. The inclusion into `levelRange` fails at both
     ends.

## Proved

- `exists_target_arcI`, `exists_target_arcIII`: every base point of the closed disk of radius `1/32` about
  `holeI θ` (resp. `holeIII θ`) on a flat level `θ ∈ levelRange` is the base of the corrected coface at longitude
  `π - vL θ` (resp. `vR θ`), for either gauge normal bit. The proof inverts the exact E1 formulas
  `target_base_arcI/III`. It uses `frameInv`, the `baseConj` involution, the gauge normal and Codex's
  `untwistDisk`. The radius bound is `4·wtr·2 = 1/32`.
- `exists_level_angle`: every normal-circle value is at a level angle in `[1/4, 2π + 1/4)`.
- **`target_cover`**: every `y : BoundarySphere 1` satisfies one of the following:
  - `‖y.1‖ = 8` (the parent outer solid torus);
  - `y = target s true s a` (the corrected coface, gauge `rL = true`, `rN = s`);
  - `y = (q, nr e^{iθ})` with `θ ∈ levelRange` and `q ∈ levelPants θ` (a flat slab level);
  - `y ∈ targetWindowActual s`.

  The window case uses `targetInterior_gauge`. The hole disks of a flat level use `exists_target_arcI/III`.
- `isClosed_slabDomain`, `isCompact_slabDomain` (with a `CompactSpace` instance): the hole centres `holeI` and
  `holeIII` are continuous in `θ`.
- `slabRealize`: the slab domain realized in `BoundarySphere 1`. It is continuous (`continuous_slabRealize`) and
  injective (`slabRealize_injective`, since `levelRange` is shorter than `2π`). `slab_case` puts the slab case of
  the cover in this form.

## Not claimed

None of the following is proved here:
- the gluing map `χ`, the seams, injectivity across pieces, ψ;
- Codex's window product `Φ` (`FullProductExists`, still OPEN);
- CP3.
