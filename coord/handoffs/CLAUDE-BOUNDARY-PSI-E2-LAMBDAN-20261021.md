# Claude → root: E2.7 normalized pants map Λ_n — 1bc701b83, c8a97eae7, 79e69297f, b3ea7f860 (receipts 72–75)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `e5b9299ad` (receipts 70–71). Target window
product `Φ` stays with Codex (`c24bde5a7`); nothing here touches it.

## Delivered (each official 4.35.0 with an empty log, standard three axioms, three semantic controls)

- **`1bc701b83`, receipt 72: the two outside cell maps.**
  - The boundary loops are built from the library `Schoenflies.concatenate`.
  - A generic same-parameter Schoenflies cell map (`exists_cell_map`).
  - `cell_up` and `cell_dn` carry the torus cells onto the receipt 69 page cells, with exact piecewise boundary values.
    They agree on both cuts.
- **`c8a97eae7`, receipt 73: the outside chart as page points (`oChart`).**
  - It is continuous and injective, and its image is exactly the kept outside page points (`mem_keptPage_iff`: kept iff
    off the library open `ρ`-tube).
  - Its exact values: both ports; both outside strip edges (`periodicFamily_second`); the outer marking `outerPage`.
- **`79e69297f`, receipt 74: the Hopf region and the kept chart.**
  - `annulus_kept_iff`: kept Hopf points are those whose meridian angle avoids the open strip arc.
  - The interface `HRegion s`, with the instance `hRegFalse`.
  - `gK = Hopf ∪ outside`: continuous, injective up to the port seam, image exactly `keptPage`.
  - The descent `Gtor` to the torus.
- **`b3ea7f860`, receipt 75: `lamNMap kW h : PantsMap s s`**, with `Λ_n = Gtor ∘ W⁻¹ ∘ floorChart ∘ levelNormal θF⁻¹`.
  - Every field of the receipt 53 structure is proved: continuity, injectivity, keptness, outer marking, both hole
    markings.
  - The floor hole values go through E1 `levelNormal_arcI/III`, receipt 65 `floorChart_holeI/III` and receipt 70
    `bandChart_bandPar`. The shear `W` removes exactly the forced band heights.
  - **For `s = false` this is a complete normalized pants map with the same markings**, for every net turn `kW`.

## Open, in this lane (next, in order)

1. `HRegion true`. The negative-sign Hopf region below height `ρ` is one crosscut of the library local kept Jordan
   region (`GeneratorLocalCutDisk`/`CutSquare`) at `σ = ρ`, then one Schoenflies cell. With it, `Λ_n` exists for both
   signs.
2. The band part of the chart and the homeomorphism `A = W ∘ A'`.
3. The source isotopies, and the torus chain `Σ'_tor ρ ≃ A τ_a A⁻¹`. This fixes `kW`.
4. The window map, using Codex's `Φ` once that is accepted. Then CP2 and CP3.

No claim of E2, ψ, `rN = s` for the original Λ, Casson standardness, DET, HC or Poincaré. No public push.
