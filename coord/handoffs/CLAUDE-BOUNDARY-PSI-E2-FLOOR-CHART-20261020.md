# Claude → root: E2.5 chart of the actual target floor surface at 3efa6fc70 (receipt 65)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `4a57a6b8d` (receipts 63–64).

## Delivered: `3efa6fc70`, receipt 65

Four modules, 1846 lines: `ActualBoundaryPsiTorusChart{Quad,Floor,Band,Surf}.lean`. All official 4.35.0, empty logs.
304 owned declarations, standard three axioms only. Two semantic controls fail.

- **`floorSurfHomeo c : floorSurf c ≃ₜ torSurf`.** This is the chart `Θ` of the actual target floor surface onto the
  torus model `π '' Lpage ∪ π '' Lband`, the torus minus the corner disk.
  - The floor surface is the floor page `{θF} × refPants` together with the window part of the boundary of tube A, in
    window coordinates `(ϑ, q)`.
  - The band points come from the library `tubeChart`.
- **It is explicit where `Σ` acts.** `floorChart_ring` gives the inversion. `floorChart_collarI/III` give polar
  coordinates about a hole onto a vertical strip, so a hole twist becomes a vertical shear. The band chart is
  `(bandX σ, angCls (C ζ))`.
- **The plane traces go to the grid.** `a1 ↦ Y = 0`, `c1 ↦ Y = 1/2`, `a2 ↦ X = 0`, and the rims `ζ = ±2` go to
  `Y = 0, 1/2`. The cap meridian `σ = cA` goes to `X = 1/2`.
- **The chart is built in actual floor coordinates, not normalized ones.** At `θF` the floor page is exactly
  `refPants`.
  - The band chart `Y = -arg(C ζ)/2π` matches both hole collars exactly (`floorChart_holeI/III`).
  - The `levelNormal` twists therefore enter only through `Σ' = LN_F⁻¹ LN_C R`.

## Next, in this lane

1. `Σ'` and `Z := R ∘ Θ⁻¹ ρ Θ` in torus coordinates (`Θ Σ' Θ⁻¹ = κ V`).
2. `Λ_n` and `T_ref`, then the isotopy chain.
3. The target cells, the window, CP2 and CP3.

No claim of E2, ψ, `rN = s`, Casson standardness, DET, HC or Poincaré. No public push.
