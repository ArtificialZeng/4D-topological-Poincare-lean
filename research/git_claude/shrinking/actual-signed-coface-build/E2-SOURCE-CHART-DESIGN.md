# E2: the source page chart `A`, its twist annulus and the cell structure (design; NOT a Lean proof)

Same task, CL-ACTUAL-BOUNDARY-PSI. This refines `E2-SIGMA-SOURCE-DESIGN.md` after receipts 67–68. Status markers:
**[L]** proved in Lean (receipt given), **[plan]** to do.

## Window bookkeeping (from the definitions)

- `ψ⁻¹(x) = windowCol (f x, 0)` on the target floor surface and `ψ⁻¹(y) = windowCol (g y, 1)` on the ceiling.
- `A := Θ ∘ f⁻¹`, `B := ρ⁻¹ ∘ Θ ∘ R⁻¹ ∘ g⁻¹`, with the window map `windowCol (p, t) ↦ Φ (A_t p, t)`. Here
  `Φ(·, 0) = Θ⁻¹` and `Φ(·, 1) = R Θ⁻¹ ρ`.
- Exactly, `g⁻¹ = J ∘ f⁻¹ ∘ S` with `S := pageStr θF ∘ (pageStr θC)⁻¹ ∘ τ`, and `J` the floor-to-ceiling map.
  - On the page part, `J` is `(θF, q) ↦ (θC, LN_C⁻¹ LN_F q)`.
  - On the band, `J` is `coface(u_F, z) ↦ coface(u_C, z)` with `ρ cos u_C = aff (ρ cos u_F)`. **`τ` cancels on the band**:
    the column top over a band point is identified through `τ` on both sides.
- Hence `D := B A⁻¹ = ρ⁻¹ Σ'_tor⁻¹ (A S A⁻¹)`, with `Σ' = J⁻¹ R` explicit everywhere.
  - The page part is `sigmaPage` [L, receipt 67].
  - The band part is `R` on the tube band (`tubeChart_sym` [L, 67]) followed by the affine `u`-reparametrization.
- **Only `A` on the final twist annulus has to be explicit.** The other factors become isotopies through source
  isotopies conjugated by the fixed homeomorphism `A`:
  - `P := pageStr θF (pageStr θC)⁻¹ ≃ id` [plan];
  - `τ ≃ τ_a`, by profile interpolation [plan].

## Source facts

- **τ** [L, receipt 68]: the time-`2π` flow is the Hopf twist `(σ, c) ↦ (σ, e^{2πi ε weight σ} c)` on the library
  annulus, and the identity elsewhere.
- **The strip in Hopf coordinates** [L, `ActualBoundaryPsiStripH`].
  - On the local arc, `pageChart (t/2, x) = annulusPage (sigA t, e^{i(π/2 + x/2)})`. This holds always for `s = false`.
    For `s = true` it holds while `x/2 ≤ sigA t`: region (a).
  - `sigA t = gap(1 - 2t)` for `s = false`, and `gap - t(π + 2 gap)` for `s = true`.
  - For `s = true` the strip then runs along the core: `σ = x/2` (region b), then out radially (region c).
- **The forced band** [L, receipt 67 `windowCol_*_coface`; formula plan]. With `c = xor s true` and gauge
  `rL = true`, `A (pageChart (loopOf z, ρ cos u)) = bandChart c (2π - u, e^{-2iu} gaugeNormal rN z)` for
  `u ∈ [vR θF, π - vL θF] = [2π - sIII, 2π - sI]`. Hence `X = bandX (2π - u)` and `Y ≡ ν_C (u/π - ν_N ℓ)`.
  - The gauge bit is fixed to **`rN := s`** (E2-MONODROMY chirality). Every construction below works for either `rN`;
    the isotopy chain needs `rN = s`.

## The chart `A`

1. **Twist annulus.** `H_a := {σ ∈ [a - ε, a + ε]}` with `ρ/2 < a - ε < a + ε < gap`. It lies in region (a), so it
   crosses the band in one square for both signs.
2. **Explicit part, for `σ ∈ [a - ε, gap]` (all of `H` when `s = false`).**
   `A (σ, angle) = (k(angle), Y₀(σ) + g(k(angle)))`.
   - `k` is a degree-one circle homeomorphism, equal to the forced `X` on the band angles.
   - `Y₀` is affine.
   - `g` is the forced shear on `[1/4, 3/4]`, extended linearly with net turn `k_W`.
   - So `A(H_a) = W(horizontal annulus)` with `W = vShear g`, and `A τ_a A⁻¹ = W K T K⁻¹ W⁻¹`, where `K` reparametrizes
     the horizontal direction (`≃ id` by lift interpolation).
3. **`s = true`, below `a - ε`.** `R_< = H_{≤ a-ε} \ band°` is the Z-shaped union of three rectangles `T ∪ M ∪ B` in
   `(angle, σ)`. Each is mapped by a cone/radial map, or one Schoenflies cell, onto a target rectangle below `A(H_a)`.
4. **The outside region.** In kept coordinates it is `O = closedBall 0 3 \ interior filledBand`; library:
   `range_keptPlane`, `filledBand_eq_closedRegion` (`= closure (inside contour)`).
   - **Two Jordan cells via the general DG crosscut theorem** (`PlanarJordan.crosscut_regions`,
     `closed_crosscut_regions`; non-polygonal arcs allowed).
   - **Step 1.** `C = circle of radius 3`, with crosscut `P₁ = κ_L ∪ A_up ∪ κ_R`.
     - `κ_L = [-3, -5/4]` and `κ_R = [5/4, 3]` on the real axis.
     - `A_up` is the upper contour: port arcs plus the outer ribbon edge.
     - Cells: `inside (S⁺ ∪ P₁) = O_up°` and `inside (S⁻ ∪ P₁) =: inside L₂`.
   - **Step 2.** `C = L₂`, with crosscut `A_down`, the lower contour. Cells: `inside (κ_R ∪ S⁻ ∪ κ_L ∪ A_down) = O_down°`
     and `inside contour`.
   - The hypothesis `A_down \ ends ⊆ inside L₂` follows from `L_up ⊆ {Im ≥ 0}`. The ray below `(1, -1/4)` exits.
   - **Result:**
     - `O = closure (inside L_up) ∪ closure (inside L_down)`;
     - the two closures meet exactly in `κ_L ∪ κ_R`.
   - Each cell maps by the library Jordan–Schoenflies extension (`jordan_schoenflies_of_homeomorph`) onto its explicit
     target cell. No annulus orientation argument is needed.
5. **Target.** `torSurf` is the band `π '' Lband` ∪ `A(H_{≥ a-ε})` (sheared annulus) ∪ `A(R_<)` ∪ `A(O)`. The last is
   a sheared rectangle minus the corner disk, cut by the images of `κ_L`, `κ_R`. All are explicit regions in the lift.
6. **`Λ_n := A_K⁻¹ ∘ floorChart ∘ LN_F⁻¹`** on `refPants`, where `A_K := A ∘ pageStr θF`.
   - It is a `PantsMap s rN` with the SAME markings.
   - The hole values hold because the forced band edge equals the hole circle chart: receipt 65 `floorChart_holeI/III`
     and E1 `levelNormal_arcI/III`.

## Isotopy chain (target side, explicit)

- `Σ'_tor ρ = κ V (band reparam) ρ`. `V` is a vertical shear with net `-2 εS` turns (design note).
- `κ ρ ≃ (T_a T_b T_a)^{±1}` (`braidIso`, receipts 62–63), `V ≃ T_b^{∓2}` (`vShearIso`, receipt 66).
- Braid relation, then `T_b^{∓1} T_a^{±1} T_b^{±1} ≃ W T W⁻¹` by profile interpolation. This fixes `k_W = ∓1` and the
  twist direction (checked numerically in E2-MONODROMY).

## Not claimed

Any Lean statement beyond receipts ≤ 68 and the modules marked [L].
