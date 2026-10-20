# Compile and axiom receipt 59 — E1.4′: the exact image of the planar pants map

- Same task. Builds on receipts 53–58. Root request: acknowledgement `c5b2646c7`
  (`coord/handoffs/ROOT-CLAUDE-PSI-RECEIPTS57-58-20261020.md`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiPantsSurj.lean`, 241 lines, sha256
  `8501c0c77bd5d0d42b4b988ad681ef92ce160e2ab4726e3e2a5601eb37653d71`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e1m.txt`).
- Owned audit (`AuditPantsSurj.lean.txt`): `AUDIT-PANTSSURJ owned declarations=18 nonstandard=0`
  (`audit-psi-e1m.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e1m.lean.txt`, `control-psi-e1m.txt`; exit 1). Both fail semantically, at linear
  arithmetic:
  1. The kept-page hypothesis weakened to the half strip `ρ/2 ≤ |x|`: the open `ρ`-tube is no longer excluded.
  2. A hole of radius `1/16`: the open straightened disk of radius `3/256` does not force it out.

## Proved

- **`Straight.surjOn_keptPage (S : Straight s) : Set.SurjOn S.toFun refPants (keptPage s)`**, the exact statement
  root asked for. The preimage of a kept page point `p` is explicit: `q = (8/3) · rep⁻¹ (S.G (rep (Φ p)))`.
- The ingredients:
  - **`capPt_ne_keptLower`**: an interior cap point of the capped compression is never a kept point. The attaching
    relation only touches the cap circles, which is read off by a `Quot.lift`.
  - **`norm_Φ_keptLower_le`**: a kept point ON the Seifert page has `‖Φ‖ ≤ 3`. Beyond radius 3 the library model is
    the outer annulus with parameter `< 1`, which is off the page by the library `outerAnnulus_mem_surfaceSet_iff`.
  - **`page_not_mem_openTube`** and **`keptOfPage`**: a kept page point avoids the open `ρ`-tube, since the page
    points of that tube are exactly the strip points `|x| < ρ` (`tube_mem_surfaceSet_iff_two`).
  - **`exists_interior_of_lt`** and **`Straight.not_lt_tgtR`**: a point of an open straightened round disk comes from
    an interior cap point. So `q` avoids both open holes.
  - **`Straight.norm_G_le`**: the straightening preserves `closedBall 0 3`. So `‖q‖ ≤ 8`.
- Consequences:
  - **`Straight.image_refPants`**: `S.toFun '' refPants = keptPage s`.
  - **`Straight.bijOn`**.
  - **`Straight.pantsHomeo : refPants ≃ₜ keptPage s`**, with `pantsHomeo_apply` (compact to T2).
- The same `Straight`, hence the same `Λ`, markings and gauge bit `chosenRN s S.LA` as `Straight.pantsMap`
  (receipt 57). Nothing is assumed as an input.

## Not claimed

- The exact image of the whole big slab (this gives its page factor). E2, the gluing, ψ.
