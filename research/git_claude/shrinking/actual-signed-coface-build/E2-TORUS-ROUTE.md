# E2 mapping-class equation: the torus-coordinate route (design; NOT a Lean proof)

Same task, CL-ACTUAL-BOUNDARY-PSI. This note fixes how the E2 window will be built after receipts 60 (source window
columns) and 61 (disk moves are isotopies).

## What has to be proved

- The window extension exists iff the target window monodromy `Z` and the source monodromy `T_ref` are isotopic rel
  the outer circle `∂F` of the model surface `F = refPants ∪ band`.
  - `Z` maps the floor face-trace graph `Γ₀` to the ceiling graph `Γ₁`. Both graphs consist of `a1`, `a2`, `c1`, `c2`.
  - `T_ref` maps the floor to the ceiling through one flow turn: `μ_C⁻¹ τ μ_F`.
- `E2-MONODROMY.md` showed numerically that `Z` is one Dehn twist with no boundary twist. A Lean proof must exhibit an
  explicit isotopy.

## Why local moves are the wrong tool

Write `Σ := LN_C ∘ R ∘ LN_F⁻¹`.
- `R` is the window symmetry `(w, θ) ↦ (i w, -θ)`. It is written in `baseConj` coordinates. It sends tube A to tube B and
  hole I to hole I.
- `Σ` is explicit and satisfies `Σ(Γ₀ with the labels a1↔a2, c1↔c2 swapped) = Γ₁` exactly. It acts as follows:
  - it is the identity on `|q| < 2`, away from the hole collars;
  - it is a rotation by `±(ω_c - ω_f) twCut` in each hole collar;
  - it is a vertical shear in the band;
  - it is a quarter turn spiral on `2 ≤ |q| ≤ 4`, and a rigid quarter turn beyond.

So `Z = Σ ∘ Q`, where `Q` swaps the labels of the floor cross. `Q` is the quarter rotation of the punctured torus.
- The identity `Z ≃ T_ref` is therefore the braid-type relation `Δ ≃ T_a T_b T_a` together with two band twists.
- It is not a disjoint-bigon fact. Hence the earlier pinwheel obstruction: no single Schoenflies step works.

## Route

1. **Torus model `F_tor`.** This is `ℝ²/ℤ²` minus a round corner disk. Its maps are explicit:
   - horizontal and vertical twist maps with linear-near-the-corner profiles;
   - the rotation `ρ` by a quarter turn about the corner;
   - corner collar spirals.

   **Blow-up lemma.** Write `T_a^{(t)} (x,y) = (x + (1-t) y + t f(y), y)`, and similarly `T_b^{(t)}`. Near the corner
   the product of the three maps is linear, equal to `M_t`. Here `M_0 = ρ` and `M_1 = 1`, and `σ_min(M_t) > 0.8`.
   - Blow the product up radially on a collar. The angle map depends only on the direction, so it is injective.
   - Then compose with the collar correction `proj(M_{t+s(1-t)})⁻¹`.
   - This gives an explicit isotopy rel `∂` from `ρ ∘ C₀` to `T_a T_b T_a`.
   - Two collar spirals with the same boundary angle are isotopic by interpolating their angle lifts. A convex
     combination of increasing degree-one lifts is again one.
   - Applied twice, the lemma gives the braid relation.
2. **Chart `Θ : F → F_tor`.** It sends `Γ₀` exactly onto the grid `{y=0, x=0, y=1/2, x=1/2}`, with `a1 ↔ y=0`,
   `a2 ↔ x=0`, `c1 ↔ y=1/2`, `c2 ↔ x=1/2`. It is built from explicit pieces and four Schoenflies pieces:
   - the outer ring `2 ≤ |q| ≤ 8`: polar coordinates, `(r, α) ↦ ρ(r) e^{-iα}` about the corner;
   - the hole collars: polar coordinates about `±1`, onto vertical strips, so a `holeTwist` becomes a vertical shear;
   - the band: affine, with both rims horizontal (checked analytically for both signs);
   - the middle: four quadrant pieces filled by the library Jordan–Schoenflies homeomorphism. `Σ` is the identity
     there, so nothing explicit is needed.
3. **`Z := Σ ∘ Θ⁻¹ ρ Θ`.** It is rel `∂F`, and `Z(Γ₀) = Γ₁` with the labels preserved. In torus coordinates
   `Θ Z Θ⁻¹ = κ V ρ`, where `κ` is the corner spiral and `V` is the vertical shear with net `k` turns. For the relation
   to close, `k = 2`.
4. **Normalized pants map `Λ_n`.** Take the twist annulus to be `Θ⁻¹(W(A_a))`.
   - The band part of the annulus is forced: it is the library Hopf rectangle.
   - `W` is a vertical shear of net one turn. It is supported away from the corner column.
   - `Λ_n` is built with the same markings as receipt 57: the annulus product structure, then Jordan-annulus filling.
   - Then `T_ref = S ∘ Θ⁻¹ W T_a W⁻¹ Θ`. Here `S ≃ id` through the `pageStr`/tube-shadow family `μ_θ`.
5. **The relation `Z ≃ T_ref` by explicit isotopies.**
   - `κVρ ≃ V ρ C₀` (collar lift interpolation);
   - `V ρ C₀ ≃ V T_aT_bT_a` (blow-up lemma);
   - `V T_aT_bT_a ≃ T_b⁻² T_bT_aT_b` (braid relation);
   - `T_b⁻² T_bT_aT_b = T_b⁻¹ T_a T_b` (exact);
   - `T_b⁻¹ T_a T_b ≃ W T_a W⁻¹` (profile interpolation).
6. **Target window product structure.** `Φ : F × I ≅ W_t` with top identification `Z`.
   - It comes from the four quadrant cells: groove filling in `tubeChart` coordinates, then the convex body as a ball.
   - The eight half-faces are filled by planar Schoenflies, and each cell by the library cone Alexander trick
     `ClosedBall.alexander_trick`.
   - The window map is `windowCol (m,t) ↦ Φ(K_t m, t)`, where `K` is the isotopy `id ≃ Z⁻¹ T_ref` from step 5.
7. CP2 and CP3 as before.

## Order

1 (the self-contained core) → 2, 3 → 4 → 5 → 6 → CP2 → CP3. Each step is committed with a receipt.

Step 6 depends only on the target geometry and on the statement of `Z`. It can run in parallel if root assigns it.

## Not claimed

Any Lean statement beyond receipts ≤ 61.
