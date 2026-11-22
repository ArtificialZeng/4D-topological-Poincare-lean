# LANE STATUS — LEAD-R16-AGY-B4B (`geometricDualNegligibleTarget`)

## 1. Exact frozen definitions (`R4DStatements.lean`, l. 98–150)

- **Target (`R4DStatements.lean`, l. 141):**
  ```lean
  def geometricDualNegligibleTarget : Prop :=
    ∀ Q : LevelTree, LowNonterminal Q 2 → ∀ (E : Row3Geometry Q) (M : MovedCores E), M.Negligible
  ```
- **`MovedCores E` (`R4DStatements.lean`, l. 98–116):** carries for each second-stage port `a : PortIndex Q 1`:
  - `core a : C(Plane, Complement Q)`, proper (`core_proper`), smoothly immersed (`immersion a : ImmersedSurface (coreAmbient E) (core a)` with `regular : source.regular = univ`), with finitely many transverse double points and no triple points (`crossings : NormalCrossings (immersion a)`), pairwise disjoint (`disjoint`).
  - Compactly supported track (`support`, `support_compact`, `track : C(unitInterval × Plane, Complement Q)`) homotoping `E.core a` to `core a` fixed outside `support a`.
  - Geometric dual (`dual a : C(CylinderSphere, Complement Q)`), smoothly immersed (`dual_immersion`, `dual_regular`), meeting `core a` transversely at a single point (`geometric : TransverseSingle (dual_immersion a) (immersion a)`) and disjoint from `core b` for `b ≠ a` (`dual_other`).
  - Ambient of immersions: `coreAmbient E := complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 E.charts`, whose ambient manifold is **`Handle Q`** (`RootHandle Q = D²(outerRadius) × D²(normalRadius)`), NOT `interior (Stage Q 2)`.
- **`MovedCores.Negligible` (`R4DStatements.lean`, l. 121–129):**
  - `M.spine := lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 ∪ ⋃ a, Subtype.val '' range (M.core a) ⊆ Stage Q 2`.
  - `M.Negligible := PathConnectedSpace ↥M.spineᶜ ∧ ∀ x : ↥M.spineᶜ, Function.Bijective (FundamentalGroup.map (complInclusion M.spine_sub) x)`, where `complInclusion M.spine_sub : C(↥M.spineᶜ, Complement Q)` is the literal inclusion `T₃ − (C₁₋₂ ∪ ⋃ M.core a) ↪ T₃ − C₁₋₂`.

## 2. Verdict on the frozen statement AS WRITTEN: **FALSE (missing `off_boundary` field)**

**Missing field / offending omission:** Unlike `RelativeCoreMove.off_boundary` in `R34Row4.lean` (l. 100), `MovedCores` does **not** require `range (M.core a)` to avoid `physicalBoundary Q 2` (equivalently, to lie in `interior (stageSet Q 2)` inside `Handle Q`).

### Counterargument (boundary-dome obstruction)

1. Because `LowNonterminal Q 2` ensures every depth-2 vertex `v : Vertex Q 2` has `0 < Q.kinkCount 2 v`, there exists a depth-3 vertex `w : Vertex Q 3`. Inside `Handle Q`, the deleted depth-3 cap `region Q 3 w` lies inside `interior (Handle Q)` and meets `stageSet Q 2` along the attaching solid torus `node_trace Q 2 w ⊆ physicalBoundary Q 2`, which is disjoint from `lowerSpine Q 1` (`block_not_mem_two_levels`).
2. Because `coreAmbient E` takes charts on `Handle Q` (e.g. `r2_rootCharts Q` has `regular = interior (Handle Q)`), `physicalBoundary Q 2 ∩ interior (Handle Q)` consists of regular ambient chart points around which `Stage Q 2` is locally a closed half-space `H = {(u, z, w) ∈ ℂ × ℝ × ℝ : w ≥ 0}` inside `ℝ⁴`.
3. Starting from any valid `M₀ : MovedCores E` (whose cores lie in `interior (stageSet Q 2)`), push a thin smooth embedded finger from a small disk `D ⊂ Plane` of `M₀.core a` (avoiding all double points, other cores, and all dual spheres) to a boundary half-ball `U ≅ {(u, z, w) : ‖u‖ ≤ 2, |z| ≤ 1, 0 ≤ w ≤ 1} ⊂ Complement Q`, and deform the finger tip to the smooth graph `{(u, 0, f(u))}` in `H` where:
   - `f(u) = exp(-1/(1 - ‖u‖²)) > 0` for `‖u‖ < 1` (a smooth embedded dome in `interior (Stage Q 2)`),
   - `f(u) = 0` for `1 ≤ ‖u‖ ≤ 2` (tangent to `physicalBoundary Q 2` along an annulus, separating the interior dome `{‖u‖ < 1}` from the rest of `M.core a` inside `interior (Stage Q 2)`),
   - `f(u) > 0` for `‖u‖ > 2` (returning smoothly into `interior (Stage Q 2)`).
4. The modified family `M` satisfies **every** field of `MovedCores E` (`core_proper`, compact `support`, `track` in `Complement Q`, `immersion` and `regular` in `coreAmbient E`, unchanged `NormalCrossings`, `disjoint`, and unchanged `dual`/`geometric`/`dual_other`).
5. Yet `M.Negligible` **fails** (injectivity fails):
   - A small meridian loop `γ(t) = (0, (1/10) sin(2πt), e⁻¹ + (1/10) cos(2πt))` around the interior dome `{‖u‖ < 1}` lies inside the contractible half-ball `U ⊂ Complement Q`, so `FundamentalGroup.map (complInclusion M.spine_sub)` sends `[γ]` to `1`.
   - On `U \ M.spine`, define `Θ(u, z, w) = (w + χ(‖u‖) - f_in(u)) + i z`, where `f_in(u) = f(u)` for `‖u‖ < 1` and `0` otherwise, and `χ` ramps continuously from `0` on `‖u‖ ≤ 1` to `1` on `‖u‖ ≥ 3/2`. Then `Θ ≠ 0` on `U \ M.spine`, and `Θ ∈ ℂ \ (-∞, 0]` outside `{‖u‖ < 3/2, |z| < 1/2, 0 ≤ w < 1/2}`. Blending linearly to `1` in the star-shaped domain `ℂ \ (-∞, 0]` yields a global continuous map `Φ : ↥M.spineᶜ → ℂ \ {0}` with `Φ ∘ γ` having winding number `1`, so `[γ] ≠ 1` in `π₁(↥M.spineᶜ)`.

Note: an unconditional compiled negation `¬ geometricDualNegligibleTarget` requires exhibiting an actual inhabitant of `Row3Geometry Q` and `MovedCores E`, both of which are currently open leaves (`torusTransverseOnceTarget` and `lemma31MovesTarget`). We will therefore compile the exact half-space dome obstruction theorem (`boundaryDome_not_injective` / `not_negligible_of_boundaryDome`) alongside the repaired statement and its unconditional proof.

## 3. Smallest repair and plan for T2–T3

- **Repaired predicate (`B4AStatements.lean`):**
  ```lean
  def MovedCoresOffBoundary {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) : Prop :=
    ∀ a z, (M.core a z).val ∉ physicalBoundary Q 2
  ```
  This is the exact analogue of `RelativeCoreMove.off_boundary` (`R34Row4.lean` l. 100), and we prove from `InfiniteCorrectedBlockCover` that `x ∉ physicalBoundary Q 2 → x.val ∉ levelSet Q 3` (hence `x.val ∈ interior (stageSet Q 2)` in `Handle Q`).
- **Frozen repaired targets (`B4AStatements.lean`):**
  - `geometricDualNegligibleTargetR2`: `∀ Q, LowNonterminal Q 2 → ∀ E M, MovedCoresOffBoundary M → M.Negligible`.
  - `lemma31MovesTargetR2`: same as `lemma31MovesTarget` with conclusion `∃ M : MovedCores E, MovedCoresOffBoundary M`.
- **Re-proved consumer step:** `lemma31_of_partsR2 : lemma31MovesTargetR2 → geometricDualNegligibleTargetR2 → lemma31Target` (preserving the exact frozen `lemma31Target` and `theorem41Strong_of`).
- **Proof route for `geometricDualNegligibleTargetR2_holds`:**
  1. `B4AComplement.lean`: `not_mem_levelSet_three_of_not_mem_physicalBoundary`, `stageSet_of_not_mem_levelSet_three`, and `complement_pathConnected : LowNonterminal Q 2 → PathConnectedSpace (Complement Q)`.
  2. `B4ALocalCharts.lean`: Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`) + properness (`IsProperMap.isClosedMap`) + `NormalCrossings` producing open product charts `B₁ ×ˢ B₂ ↪ Complement Q` around every simple point (`Z₁ = ∅, Z₂ = {0}`), every double point (`Z₁ = {0}, Z₂ = {0}`), and the geometric dual intersection point (`Φ(0, v) = M.dual a (σ v)`).
  3. `B4AMeridian.lean`: Meridian nullity at `b₀` via `R34CylinderSphere.cylinderSphereHomeomorph` + `GeometricDualMeridian.normalMeridian_free_nullhomotopic`, propagated to every simple point via clopenness on the path-connected punctured plane `Plane \ S_a`.
  4. `B4AProof.lean`: `LoopDead` on every simple and double product chart via `ProductLoopDead` (`loopDead_of_productChart`, `PathRigid.prod`, `nullhomotopic_punctured`), `PathConnectedSpace` and surjectivity via `PathPushoff.path_pushoff_of_flat`, injectivity via `GridPushoff.gridPushoffTarget_holds`, yielding unconditional `geometricDualNegligibleTargetR2_holds`.
  5. `B4AObstruction.lean`: Compiled boundary-dome obstruction theorem (`not_negligible_of_boundaryDome`) demonstrating why `MovedCoresOffBoundary` is essential.
  6. `B4AAudit.lean`: Throwing audit checking exact types and closure axioms (`propext`, `Classical.choice`, `Quot.sound`).
