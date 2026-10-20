# Compile and axiom receipt 57 — E1.3c complete: a planar pants map exists

- Same task. Assembles receipts 53–56.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiPantsBuild.lean`, 1031 lines, sha256
  `c14626e634489ae8107ec811ffcf3f2f5299c35a9d0ab90bde7a7abf2f039388`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e1k.txt`).
- Owned audit (`AuditPantsBuild.lean.txt`): `AUDIT-PANTSBUILD owned declarations=134 nonstandard=0`. The headline
  `exists_pantsMap` depends on axioms `[propext, Classical.choice, Quot.sound]` (`audit-psi-e1k.txt`).
- Controls (`ControlPsi-e1k.lean.txt`, `control-psi-e1k.txt`; exit 1). Both fail semantically:
  1. The hole term claimed of radius 1/64. It leaves `False`.
  2. Hole I claimed with the OPPOSITE gauge bit. It leaves `w = conj w` with `Im w ≠ 0`.

## Proved

**`exists_pantsMap (s) : ∃ rN, Nonempty (PantsMap s rN)`.** With receipt 53, the big slab map `slabPoint Λ` is now
UNCONDITIONAL: it is continuous and injective on the slab domain, with the exact coface seams `smallSourceCoface` and
the exact parent seam `smallSourceOuter`.

Construction:
1. **Cap embeddings.** `ιE b`: the library compression model `Φ`, read in the Schoenflies plane. The ranges are
   disjoint, lie in `ball 0 3`, and avoid the doubled targets `closedBall(±3/8, 6/256)`.
2. **Straightening.** `exists_capStraighten` (receipt 54) gives one compactly supported `G`. It sends each cap
   onto `closedBall(±3/8, 3/256)`, with boundary `c + r•L x`.
3. **Opposite reflections.** `capReflections_ne` (receipt 55, `reflections_ne`) is applied to the arch-top
   ribbon chart `κB(s,h) = γ(1/2 + s, ρ + h)` on its connected injectivity strip.
   - The hole-A chart is `κB ∘ reflAt(-2ρ)`.
   - The traces come from `Φ_capPt_lowerCap`, and the sides from `exists_cap_near_edge` and
     `exists_not_mem_beyond_edge` (receipt 56).
4. **Gauge.** `chosenRN` makes `C ∘ conj^{rN}` equal to `LA`. Then `LB` is forced, matching the extra `conj` in
   `refHoleIII` (`LA_rep`, `LB_rep`, `tgt_holeI`, `tgt_holeIII`).
5. **Λ.** For `q` in the reference pants, `Λ q` reads `Φ⁻¹(G⁻¹((3/8)·q))` back as a kept page point, through the
   closed embedding `keptLower` of the kept surface into the compression.
   - `pPt_mem_range`: the point is never an interior cap point.
   - `kept_mem_surfaceSet`: the open outer annulus lies at radius `> 3`, so the point is on the Seifert page.
   - The fields `continuousOn`, `injOn`, `mem_kept`, `outer`, `holeI` and `holeIII` are all proved.

## Not claimed

- **rN = s.** The bit is CHOSEN; it is not identified. The final theorem keeps the gauge bits existential.
- E1.4 (the slab image and its membership in `radiusBoundary`), E2 (the window), the gluing, ψ, CP3.
- No Casson/DET/HC/Poincaré claim.
