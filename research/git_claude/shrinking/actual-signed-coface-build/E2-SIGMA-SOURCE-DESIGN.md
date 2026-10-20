# E2: `Σ'` in torus coordinates, and the source page chart `A` (design and hand computation; NOT a Lean proof)

Same task, CL-ACTUAL-BOUNDARY-PSI. This refines `E2-TORUS-ROUTE.md` after receipt 65 (the chart `Θ` of the actual
floor surface, `floorSurfHomeo`). Every claim below is derived from the cited Lean definitions by hand. Each will be
re-proved in Lean before it is used.

## The window condition, written without normalized coordinates

- `f`, `g : Page → …` are the floor and ceiling correspondences, defined by `ψ⁻¹(x) = windowCol (f x) 0` and
  `ψ⁻¹(y) = windowCol (g y) 1`.
- Choose the target product structure with `Φ(x, 0) = Θ⁻¹ x` and `Φ(x, 1) = R Θ⁻¹ ρ x`.
  - `R (w, θ) = (i w, -θ)`.
  - `ρ = qrot c` is the quarter rotation of the torus.
- The window map is `windowCol (p, t) ↦ Φ (A_t p, t)`.
- `A := Θ ∘ f⁻¹` and `B := ρ⁻¹ ∘ Θ ∘ R⁻¹ ∘ g⁻¹` are two homeomorphisms `Page → torSurf`.
- **Condition:** an isotopy `A_t` from `A` to `B`, rel the outer boundary. Equivalently `B A⁻¹ ≃ id`.
- On the pants parts, `B = ρ⁻¹ ∘ Σ'_tor⁻¹ ∘ A ∘ S'`, where:
  - `Σ' := LN_F⁻¹ ∘ LN_C ∘ R` and `Σ'_tor := Θ Σ' Θ⁻¹`;
  - `S' := pageStr θF ∘ (pageStr θC)⁻¹ ∘ τ`.

## `Σ'` (target side, actual floor coordinates)

**Page part.** At `θF`: `kapS = 1`, `AI = connArg = 0`, `holeMod = 1`, `shearAmp = 0`. At `θC = 1/4`: `kapS = 0`,
`AI = connArg = π/2`, `shearAmp = 0`. Hence:

| region | `Σ'` |
|---|---|
| `|q| ≤ 2`, off the collars | identity: `innerRot θC ∘ R = id`, since `R` rotates by `εS π/2` and `innerRotBy` by `-εS φ rotCut` |
| collar I | rotation about `1` by `Δ_I · twCut(|q-1|)` |
| collar III | rotation about `-1` by `Δ_III · twCut(|q+1|)` |
| ring `2 ≤ |q| ≤ 8` | `q ↦ e^{iψ(|q|)} q`, `ψ(r) = εS (π/2)(1 - rotCut r)` |

Here `Δ_I = ω_I(θC) - ω_I(θF) = εS(π - 1/4)` and `Δ_III = ω_III(θC) - ω_III(θF) = εS(π - 1/4)`.

In the explicit charts of receipt 65:
- The collars become vertical shears: `Y ↦ Y - Δ_I twCut/2π` on `[3/16, 1/4]` and `Y ↦ Y + Δ_III twCut/2π` on
  `[-1/4, -3/16]`.
- The ring becomes the corner spiral `w ↦ e^{-iψ} w`.

**`R` on the floor band.**
- In tube-chart terms, `R (tubeChart (σ, ζ)) = tubeChart (cA + cB - σ, ζ)`. This is checked on arc I, on the hook
  (`φB(cA + cB - σ) = φA σ`) and on arc III.
- In coface parameters, `R(target(u, z)) = target(3/8 - u, z'')` with `g(z'') = e^{i(3/4 - 4u)} g(z)`.

**Band part.** The forced floor and ceiling band maps are the small tube points `(loopOf z, ρ e^{iu})`.
- On the strip core, `pageStr θ` is the affine map `[-ρ, ρ] → [eL θ, eR θ]`. So `pageStr θF ∘ (pageStr θC)⁻¹` maps
  the ceiling band range onto the floor band range.
- Hence `Σ'` maps the floor band to itself. Writing `u_F = arccos(aff(ρ cos(3/8 - u))/ρ)`:
  - `X ↦ X'` is a homeomorphism of `[1/4, 3/4]` fixing both ends;
  - `Y ↦ Y + εS (u + u_F - 3/8)/π`.
- At `X = 1/4` the shift agrees with collar I up to the integer `2εS`. At `X = 3/4` it agrees exactly with collar III.

**Net vertical turns.** `Σ'_tor = κ ∘ V ∘ (band reparametrization)`. `κ` is the corner spiral, and `V` is a vertical
shear with net `k_V = -2εS` turns. This is the `k = 2` that the braid relation requires:
`T_b^{-2} (T_a T_b T_a) = T_b^{-1} T_a T_b`, a single Dehn twist.

## The source page chart `A` (defines `Λ_n`)

- **Hopf annulus `H`.** It is `annulusPhysical (σ, a) = (r₁(σ) a, r₂(σ) twist(e^{iφ₀} a⁻¹))`.
  - The time-2π action is `τ(σ, a) = (σ, exp(2πε w(σ)) a)`.
  - `τ = id` off `H`: the outside action and the local action with `w ∈ {0, 1}` are trivial at `2π`.
- **Strip `S`.** It is `pageChart (z, x)`. In the local arc, `pageChart (z, x) = H(σ(z), e^{ix})`, so `S ∩ H = {|u| < 2ρ}`
  in the coordinates `(σ, u)` of `H`.
- **`A` on the floor band part of `S` is forced:**
  `A(pageChart(ℓ, x)) = (bandX(2π - arccos(x/ρ)), Y₀(ℓ) + εS arccos(x/ρ)/π)`, with `Y₀(ℓ) = angCls(C g(loopOf⁻¹ ℓ))`.
- **`A` on `H`:** `(σ, u) ↦ (X̃(u), Ỹ(σ) + h(X̃(u)))`, extending the forced band values. Then:
  - `A(H) = W(A_a)`, where `W = vShear h` and `A_a` is a horizontal annulus;
  - `A τ A⁻¹ = W T W⁻¹`, where `T` is a horizontal twist on `A_a`.
- **The rest.** `page \ (H ∪ S)` is the outside surface minus the ribbon band, a planar annulus in base coordinates.
  `A` is defined there by Jordan-annulus filling. The boundary values are the forced corner circle and `A` on
  `∂(H ∪ S)`.
- **`Λ_n := pageStr_F⁻¹ ∘ A⁻¹ ∘ Θ ∘ LN_F⁻¹`.** It is a `PantsMap` with the receipt 57 markings.
- **The chain.** `Z_tor = Σ'_tor ρ = κ V ρ`. Then `κρ ≃ T_a T_b T_a` (receipts 62–63), and
  `V T_a T_b T_a ≃ T_b^{-1} T_a T_b = W' T_a W'^{-1} ≃ A τ A⁻¹`.
  - The `pageStr` factor of `S'` is isotopic to the identity through `pageStr θ`.
  - The net turn count of `W` must equal that of `W'`. This is the remaining sign check, done numerically in
    `E2-MONODROMY.md` and to be proved in Lean.

## Not claimed

Any Lean statement beyond receipt 65 and `ActualBoundaryPsiTorusMaps.lean`.
