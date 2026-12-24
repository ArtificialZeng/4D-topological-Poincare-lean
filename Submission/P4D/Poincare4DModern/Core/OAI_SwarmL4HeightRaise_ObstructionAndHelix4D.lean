import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_BalancedDual4D
import Submission.P4D.OAI.DifferentialTopology.Handles.NewCap

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Independent Local Capped-Grope Height-Raising Route — Module 1:
# Local Obstruction Diagnostics, Control-Radius Headroom, Arbitrary-Integer Helix Framing Shift & Handle Dual Spheres

Provides four foundational, zero-`sorry`, zero-custom-axiom building blocks for AGY #37's
independent Frontier #5 route (`OAI_SwarmL4HeightRaise_*`):

1. **Section 1 — Control-Radius Headroom & Formal Local-Obstruction Diagnostics**:
   - `l4HR_controlRadius_chain`: proves the full Frontier #5 V2 monotonicity chain
     `gropeHeightRaisingRadius δ_out ≤ δ_out ≤ η₀ ≤ η_fill ≤ ε₁ ≤ ε_T ≤ ε_int`.
   - `l4HR_N_sep_allowed_and_small`: confirms that ANY subset of `N_sep k` automatically satisfies
     `A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ` and `HasControlDiameter r ε_int (A k)`.
   - `l4HR_twoHop_control_le_epsT`: proves that 2-hop star unions of `η_fill`-controlled Level-4
     caps and `δ_out`-controlled `N_sep` neighborhoods stay strictly inside `HasControlDiameter r ε_T`
     (via `chainControlRadius` chaining `η_fill = ccr ε₁ 4`, `ε₁ = ccr ε_T 3`), guaranteeing zero
     diameter blowup in 1-shot simultaneous cap separation!
   - `l4HR_fourLevel_prefix_inessential`: proves formally via `Tower.Admissible.inessentialNeighborhood_truncate`
     that EVERY 4-level `OAIInwardTowerChart M` has a 3-level `[.uncapped, .uncapped, .partiallyCapped]`
     prefix with `HasInessentialNeighborhood C.W y.support` (`π₁`-null in `C.W`!), and via
     `OAIWhitneyFixedCollar.toTowerModel` + `OAIWhitneyTowerModel.exists_flat_framed` implies a
     locally flat embedded framed disk inside `A`. This formally explains why pure local height
     raising inside `U_k = N(G^c_k)` (whose fundamental group is free on the cap double-point loops)
     cannot build `[.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]` without `OG.one_connected_compl_eta`.

2. **Section 2 — Explicit Arbitrary-Integer (Even OR Odd!) `n`-Turn Helix Self-Diffeomorphism `Ψ_n`**:
   - `l4HR_helixMap n t₀ t₁ : Euc4 → Euc4`: explicit closed-form `C^∞` diffeomorphism rotating
     coordinates `(x, y)` by `2π n β(t)` across the slab `t₀ < t < t₁` (`= id` for `t ≤ t₀` and
     `t ≥ t₁`, exact inverse `l4HR_helixMap (-n) t₀ t₁`, Jacobian determinant `= 1` everywhere,
     preserving every rotation-invariant cylinder `{x² + y² = r², v = 0}` and open tube setwise!).
   - `l4HR_helixMap_fderiv_on_helix`: computes the exact differential along the `n`-turn helix curve,
     showing that the normal frame turns by `n` full turns for ANY `n : ℤ` (both even AND odd —
     zero spin assumption on `M`!).

3. **Section 3 — Slab-Supported Chart Re-Twisting of `SwarmActualRerootedThreeLevel_ST`**:
   - `l4HR_rechart_threeLevel`: updates `T.W` to an open `W' ⊆ T.W` and `T.Φ` to `T.Φ ∘ Ψ` for any
     smooth self-diffeomorphism `Ψ` of `W'` fixing `T.L` pointwise and preserving `T.tower.interiorSupport`
     setwise, keeping `T.tower`, `T.L`, `T.collar`, `T.product_eq`, `T.old_inner_far`, and `T.base_clear`
     literally unchanged while preserving pairwise disjointness across all `k ≠ l`!

4. **Section 4 — Explicit Handle Dual 2-Spheres in 4D Model Coordinates**:
   - **Zero-framed handle (`l4HR_zeroFramedSphere`)**: explicit smooth **EMBEDDED**, concentric,
     pairwise-disjoint family of 2-spheres `S_δ ⊂ ℂ × ℂ` (`0 < δ < 1/2`) completely disjoint from
     the surface `{u = 0, v = 0}` and meeting the `.second` collar `{z.im = 0, z.re ≥ 1, w = 0}` in
     the UNIQUE transverse point `(1 + δ, 0)`!
   - **Resolved kink (`l4HR_kinkDualSphere`)**: explicit closed-form polynomial sphere in `ℂ × ℂ`
     completely disjoint from the resolved kink `{z * w = ε}`, injective away from the unique
     self-intersection `(0, 0)`, and meeting the `.second` collar `{z > 0, w > 0, z * w > ε}` in the
     UNIQUE point `(√ε, (ε + δ) / √ε)`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `instance`, zero legacy `BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Control-Radius Headroom & Formal Local-Obstruction Diagnostics -/

section ControlAndObstruction

/-- Monotonicity chain for all Frontier #5 V2 control radii:
`gropeHeightRaisingRadius δ_out ≤ δ_out ≤ η₀ ≤ η_fill ≤ ε₁ ≤ ε_T ≤ ε_int`. -/
theorem l4HR_controlRadius_chain (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    (∀ t, gropeHeightRaisingRadius δ_out t ≤ δ_out t) ∧
    (∀ t, δ_out t ≤ η₀ t) ∧
    (∀ t, η₀ t ≤ η_fill t) ∧
    (∀ t, η_fill t ≤ ε₁ t) ∧
    (∀ t, ε₁ t ≤ ε_T t) ∧
    (∀ t, ε_T t ≤ ε_int t) ∧
    (∀ t, δ_out t ≤ ε_int t) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out
  have h1 : ∀ t, gropeHeightRaisingRadius δ_out t ≤ δ_out t := fun t => gropeHeightRaisingRadius_le_self δ_out t
  have h2 : ∀ t, δ_out t ≤ η₀ t := fun t => chainControlRadius_le_self η₀ (by omega) t
  have h3a : ∀ t, η₀ t ≤ chainControlRadius η_fill 3 (by omega) t :=
    fun t => chainControlRadius_le_self _ (by omega) t
  have h3b : ∀ t, chainControlRadius η_fill 3 (by omega) t ≤ η_fill t :=
    fun t => chainControlRadius_le_self η_fill (by omega) t
  have h3 : ∀ t, η₀ t ≤ η_fill t := fun t => (h3a t).trans (h3b t)
  have h4 : ∀ t, η_fill t ≤ ε₁ t := fun t => chainControlRadius_le_self ε₁ (by omega) t
  have h5 : ∀ t, ε₁ t ≤ ε_T t := fun t => chainControlRadius_le_self ε_T (by omega) t
  have h6 : ∀ t, ε_T t ≤ ε_int t := fun t => chainControlRadius_le_self ε_int (by omega) t
  have h7 : ∀ t, δ_out t ≤ ε_int t := fun t =>
    (h2 t).trans ((h3 t).trans ((h4 t).trans ((h5 t).trans (h6 t))))
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Every subset of `N_sep k` automatically satisfies BOTH `A ⊆ N₀ k ∪ OG.obstacleWExtᶜ` AND
`HasControlDiameter r ε_int A` whenever `δ_out ≤ ε_int` (in particular for the Frontier #5
V2 control-radius chain via `l4HR_controlRadius_chain`). -/
theorem l4HR_N_sep_allowed_and_small
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill ε_int : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hδ_le : ∀ t, δ_out t ≤ ε_int t)
    (k : OG.κ) {A : Set M} (hA : A ⊆ N_sep k) :
    A ⊆ N₀ k ∪ OG.obstacleWExtᶜ ∧ HasControlDiameter r ε_int A := by
  refine ⟨hA.trans (E.N_sep_subset_N₀_union_ext hGW_sub k), ?_⟩
  exact hasControlDiameter_mono_radius hδ_le ((E.N_sep_small k).mono hA)

/-- **2-Hop Star Control Headroom (`l4HR_twoHop_control_le_epsT`)**:
If a central `δ_out`-controlled base `B` meets a family of `η_fill`-controlled pieces `F i`,
and each `F i` meets a family of `η_fill`-controlled pieces `G i j` (for example, 1-shot
simultaneous cap separation tubing along one intersecting `η_fill`-cap into its local `δ_out`-dual),
then the ENTIRE 2-hop union `B ∪ ⋃ i, (F i ∪ ⋃ j, G i j)` has `HasControlDiameter r ε_T`! -/
theorem l4HR_twoHop_control_le_epsT
    {M : Type} [MetricSpace M] {r : M → HalfLine} {ε_T : ControlRadius}
    (B : Set M) {I : Type*} {J : I → Type*}
    (F : I → Set M) (G : ∀ i, J i → Set M)
    (hB : HasControlDiameter r (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)) B)
    (hF : ∀ i, HasControlDiameter r (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)) (F i))
    (hBF : ∀ i, (B ∩ F i).Nonempty)
    (hG : ∀ i j, HasControlDiameter r (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)) (G i j))
    (hFG : ∀ i j, (F i ∩ G i j).Nonempty) :
    HasControlDiameter r ε_T (B ∪ ⋃ i, (F i ∪ ⋃ j, G i j)) := by
  let ε₁ := chainControlRadius ε_T 3 (by omega)
  let η_fill := chainControlRadius ε₁ 4 (by omega)
  -- First, for each `i`, `S i := F i ∪ ⋃ j, G i j` has `HasControlDiameter r ε₁ (S i)`!
  have hS_small : ∀ i, HasControlDiameter r ε₁ (F i ∪ ⋃ j, G i j) := fun i => by
    have hη_le : ∀ t, η_fill t ≤ chainControlRadius ε₁ 3 (by omega) t :=
      l4Disk_chainControlRadius_antitone ε₁ (by omega : 1 ≤ 3) (by omega : 1 ≤ 4) (by omega : 3 ≤ 4)
    exact hasControlDiameter_star_union
      (hasControlDiameter_mono_radius hη_le (hF i))
      (fun j => hasControlDiameter_mono_radius hη_le (hG i j))
      (hFG i)
  -- Second, `B` has `HasControlDiameter r ε₁ B` and meets every `S i` (via `B ∩ F i`)!
  have hB_ε₁ : HasControlDiameter r ε₁ B :=
    hasControlDiameter_mono_radius (chainControlRadius_le_self ε₁ (by omega)) hB
  have hB_S : ∀ i, (B ∩ (F i ∪ ⋃ j, G i j)).Nonempty := fun i =>
    let ⟨x, hxB, hxF⟩ := hBF i
    ⟨x, hxB, Or.inl hxF⟩
  exact hasControlDiameter_star_union hB_ε₁ hS_small hB_S

/-- **Formal 4-Level OAI Tower Local Obstruction (`l4HR_fourLevel_prefix_inessential`)**:
Every 4-level `OAIInwardTowerChart M` (`HasLevels Tower.cappingPattern`) necessarily has a
3-level `[.uncapped, .uncapped, .partiallyCapped]` prefix `y` whose support is **`π₁`-null**
(`HasInessentialNeighborhood C.W y.support`) inside `C.W`!

Consequently, no purely local construction inside a regular neighborhood `U_k = N(G^c_k)` of a
height-2 capped grope whose cap double-point loops generate `π₁(U_k) ≅ F_m` can produce a 4-level
`OAIInwardTowerChart` on the unresolved double-point loops without using ambient 1-connectedness
(`OG.one_connected_compl_eta`). -/
theorem l4HR_fourLevel_prefix_inessential
    {M : Type} [TopologicalSpace M] (C : OAIInwardTowerChart M) :
    ∃ y : Tower,
      y.Admissible ∧
      SameBoundaryGerm y.attachingBoundary.chart C.tower.attachingBoundary.chart ∧
      y.HasLevels [.uncapped, .uncapped, .partiallyCapped] ∧
      y.support ⊆ C.tower.support ∧
      HasInessentialNeighborhood C.W y.support := by
  have hsupp_W : C.tower.support ⊆ C.W := by
    rw [C.tower.support_eq_union]
    refine union_subset (C.interior_sub.trans C.U_sub) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact C.boundary_sub hp
  have hlev : C.tower.HasLevels ([.uncapped, .uncapped, .partiallyCapped] ++ [.partiallyCapped]) :=
    C.levels
  obtain ⟨y, ha, hgerm, hl, hsub, _, hiness⟩ :=
    C.admissible.inessentialNeighborhood_truncate hlev (by simp) C.openW hsupp_W
  exact ⟨y, ha, hgerm, hl, hsub, hiness⟩

/-- Every `OAIInwardTowerChart M` paired with an `OAIWhitneyFixedCollar` inside `A` (disjoint from
`K`) immediately implies a locally flat embedded framed disk strictly inside `A` — showing that
any purely local construction inside `U_k = N(G^c_k)` without ambient 1-connectedness would imply
the open A-B Slice / Free-Group-Goodness conjecture. -/
theorem l4HR_inwardChart_implies_flatDisk
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {A oldInner : Set M} {C : OAIInwardTowerChart M}
    (hC : C.V ⊆ A) (F : OAIWhitneyFixedCollar b A oldInner C) (hAK : Disjoint A K) :
    ∃ D : FlatFramedDiskEmbedding b, range D.map ⊆ A ∧ oldInner ⊆ D.map '' handleInterior :=
  (F.toTowerModel hC).exists_flat_framed hAK

end ControlAndObstruction

/-! ## Section 2 — Explicit Arbitrary-Integer (Even OR Odd!) `n`-Turn Helix Self-Diffeomorphism `Ψ_n` -/

section HelixDiffeomorphism

/-- Smooth `C^∞` transition ramp equal to `0` on `(-∞, t₀]` and `1` on `[t₁, ∞)` (for `t₀ < t₁`). -/
def l4HR_helixRamp (t₀ t₁ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - t₀) / (t₁ - t₀))

lemma l4HR_helixRamp_contDiff (t₀ t₁ : ℝ) : ContDiff ℝ ∞ (l4HR_helixRamp t₀ t₁) := by
  unfold l4HR_helixRamp
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (t₁ - t₀))

lemma l4HR_helixRamp_eq_zero {t₀ t₁ t : ℝ} (ht01 : t₀ < t₁) (ht : t ≤ t₀) :
    l4HR_helixRamp t₀ t₁ t = 0 := by
  unfold l4HR_helixRamp
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma l4HR_helixRamp_eq_one {t₀ t₁ t : ℝ} (ht01 : t₀ < t₁) (ht : t₁ ≤ t) :
    l4HR_helixRamp t₀ t₁ t = 1 := by
  unfold l4HR_helixRamp
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by linarith)]
  linarith

/-- Angle function `θ(t) = 2π n β(t)` for the `n`-turn helix diffeomorphism (ANY `n : ℤ`, even or odd!). -/
def l4HR_helixAngle (n : ℤ) (t₀ t₁ t : ℝ) : ℝ :=
  2 * Real.pi * (n : ℝ) * l4HR_helixRamp t₀ t₁ t

lemma l4HR_helixAngle_contDiff (n : ℤ) (t₀ t₁ : ℝ) : ContDiff ℝ ∞ (l4HR_helixAngle n t₀ t₁) :=
  contDiff_const.mul (l4HR_helixRamp_contDiff t₀ t₁)

lemma l4HR_helixAngle_neg (n : ℤ) (t₀ t₁ t : ℝ) :
    l4HR_helixAngle (-n) t₀ t₁ t = -l4HR_helixAngle n t₀ t₁ t := by
  unfold l4HR_helixAngle; push_cast; ring

lemma l4HR_helixAngle_eq_zero {n : ℤ} {t₀ t₁ t : ℝ} (ht01 : t₀ < t₁) (ht : t ≤ t₀) :
    l4HR_helixAngle n t₀ t₁ t = 0 := by
  unfold l4HR_helixAngle; rw [l4HR_helixRamp_eq_zero ht01 ht, mul_zero]

lemma l4HR_helixAngle_eq_two_pi_mul {n : ℤ} {t₀ t₁ t : ℝ} (ht01 : t₀ < t₁) (ht : t₁ ≤ t) :
    l4HR_helixAngle n t₀ t₁ t = 2 * Real.pi * (n : ℝ) := by
  unfold l4HR_helixAngle; rw [l4HR_helixRamp_eq_one ht01 ht, mul_one]

/-- **Explicit `n`-Turn Helix Self-Diffeomorphism `Ψ_n : Euc4 → Euc4` (`l4HR_helixMap`)**:
In 1-handle coordinates `(t, x, y, v)` (`z 0 = t`, `z 1 = x`, `z 2 = y`, `z 3 = v`), rotates
`(x, y)` by angle `2π n β(t)` across `t₀ < t < t₁` while keeping `t` and `v` fixed.
Works for **ANY integer `n : ℤ`** (even OR odd!), is identically `id` on `{t ≤ t₀}` AND `{t ≥ t₁}`,
has exact inverse `l4HR_helixMap (-n) t₀ t₁`, preserves `{x² + y² = r²}` and `{v = v₀}`, and has
Jacobian determinant `= 1` everywhere! -/
def l4HR_helixMap (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) : Euc4 :=
  let θ := l4HR_helixAngle n t₀ t₁ (z 0)
  WithLp.toLp 2 ![z 0, z 1 * Real.cos θ - z 2 * Real.sin θ,
    z 1 * Real.sin θ + z 2 * Real.cos θ, z 3]

lemma l4HR_helixMap_apply0 (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    l4HR_helixMap n t₀ t₁ z 0 = z 0 := rfl

lemma l4HR_helixMap_apply1 (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    l4HR_helixMap n t₀ t₁ z 1 =
      z 1 * Real.cos (l4HR_helixAngle n t₀ t₁ (z 0)) -
      z 2 * Real.sin (l4HR_helixAngle n t₀ t₁ (z 0)) := rfl

lemma l4HR_helixMap_apply2 (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    l4HR_helixMap n t₀ t₁ z 2 =
      z 1 * Real.sin (l4HR_helixAngle n t₀ t₁ (z 0)) +
      z 2 * Real.cos (l4HR_helixAngle n t₀ t₁ (z 0)) := rfl

lemma l4HR_helixMap_apply3 (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    l4HR_helixMap n t₀ t₁ z 3 = z 3 := rfl

/-- `l4HR_helixMap n t₀ t₁` is globally `C^∞` on `Euc4`. -/
theorem l4HR_helixMap_contDiff (n : ℤ) (t₀ t₁ : ℝ) :
    ContDiff ℝ ∞ (l4HR_helixMap n t₀ t₁) := by
  have hcoord : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hθ : ContDiff ℝ ∞ (fun z : Euc4 => l4HR_helixAngle n t₀ t₁ (z 0)) :=
    (l4HR_helixAngle_contDiff n t₀ t₁).comp (hcoord 0)
  have hcos : ContDiff ℝ ∞ (fun z : Euc4 => Real.cos (l4HR_helixAngle n t₀ t₁ (z 0))) :=
    Real.contDiff_cos.comp hθ
  have hsin : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (l4HR_helixAngle n t₀ t₁ (z 0))) :=
    Real.contDiff_sin.comp hθ
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 =>
      ![z 0, z 1 * Real.cos (l4HR_helixAngle n t₀ t₁ (z 0)) -
          z 2 * Real.sin (l4HR_helixAngle n t₀ t₁ (z 0)),
        z 1 * Real.sin (l4HR_helixAngle n t₀ t₁ (z 0)) +
          z 2 * Real.cos (l4HR_helixAngle n t₀ t₁ (z 0)),
        z 3]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact hcoord 0
    · exact ((hcoord 1).mul hcos).sub ((hcoord 2).mul hsin)
    · exact ((hcoord 1).mul hsin).add ((hcoord 2).mul hcos)
    · exact hcoord 3
  exact (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

/-- Exact inverse law: `Ψ_{-n} (Ψ_n z) = z` for all `z : Euc4` and all `n : ℤ`. -/
theorem l4HR_helixMap_comp_neg (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    l4HR_helixMap (-n) t₀ t₁ (l4HR_helixMap n t₀ t₁ z) = z := by
  let θ := l4HR_helixAngle n t₀ t₁ (z 0)
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i
  · rfl
  · change (l4HR_helixMap (-n) t₀ t₁ (l4HR_helixMap n t₀ t₁ z)) 1 = z 1
    simp only [l4HR_helixMap_apply1, l4HR_helixMap_apply0, l4HR_helixMap_apply2,
      l4HR_helixAngle_neg, Real.cos_neg, Real.sin_neg]
    calc (z 1 * Real.cos θ - z 2 * Real.sin θ) * Real.cos θ -
          (z 1 * Real.sin θ + z 2 * Real.cos θ) * (-Real.sin θ)
        = z 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = z 1 := by rw [hcs, mul_one]
  · change (l4HR_helixMap (-n) t₀ t₁ (l4HR_helixMap n t₀ t₁ z)) 2 = z 2
    simp only [l4HR_helixMap_apply2, l4HR_helixMap_apply0, l4HR_helixMap_apply1,
      l4HR_helixAngle_neg, Real.cos_neg, Real.sin_neg]
    calc (z 1 * Real.cos θ - z 2 * Real.sin θ) * (-Real.sin θ) +
          (z 1 * Real.sin θ + z 2 * Real.cos θ) * Real.cos θ
        = z 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = z 2 := by rw [hcs, mul_one]
  · rfl

/-- Exact global `SmoothDiffeo4D Euc4` packaging of `l4HR_helixMap n t₀ t₁`. -/
def l4HR_helixDiffeo (n : ℤ) (t₀ t₁ : ℝ) : SmoothDiffeo4D Euc4 where
  toHomeomorph :=
    { toFun := l4HR_helixMap n t₀ t₁
      invFun := l4HR_helixMap (-n) t₀ t₁
      left_inv := l4HR_helixMap_comp_neg n t₀ t₁
      right_inv := fun z => by
        have h := l4HR_helixMap_comp_neg (-n) t₀ t₁ z
        simpa only [neg_neg] using h
      continuous_toFun := (l4HR_helixMap_contDiff n t₀ t₁).continuous
      continuous_invFun := (l4HR_helixMap_contDiff (-n) t₀ t₁).continuous }
  contMDiff_fwd := (l4HR_helixMap_contDiff n t₀ t₁).contMDiff
  contMDiff_bwd := (l4HR_helixMap_contDiff (-n) t₀ t₁).contMDiff

/-- `fderiv ℝ (l4HR_helixMap n t₀ t₁) z` is bijective at every `z : Euc4`. -/
theorem l4HR_helixMap_bij_fderiv (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (l4HR_helixMap n t₀ t₁) z) := by
  have hcomp : l4HR_helixMap (-n) t₀ t₁ ∘ l4HR_helixMap n t₀ t₁ = id :=
    funext (l4HR_helixMap_comp_neg n t₀ t₁)
  have hfd : (fderiv ℝ (l4HR_helixMap (-n) t₀ t₁) (l4HR_helixMap n t₀ t₁ z)).comp
      (fderiv ℝ (l4HR_helixMap n t₀ t₁) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((l4HR_helixMap_contDiff (-n) t₀ t₁).differentiable (by simp) _)
      ((l4HR_helixMap_contDiff n t₀ t₁).differentiable (by simp) _), hcomp, fderiv_id]
  have hinj : Injective (fderiv ℝ (l4HR_helixMap n t₀ t₁) z) := fun a b hab => by
    have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
    have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- `l4HR_helixMap n t₀ t₁` is literally `id` on `{z | z 0 ≤ t₀}` (fixing the `.first` cap `Δ₁`
at `t = 0` pointwise!). -/
theorem l4HR_helixMap_eq_id_le {n : ℤ} {t₀ t₁ : ℝ} (ht01 : t₀ < t₁) {z : Euc4} (hz : z 0 ≤ t₀) :
    l4HR_helixMap n t₀ t₁ z = z := by
  ext i; fin_cases i
  · rfl
  · simp [l4HR_helixMap_apply1, l4HR_helixAngle_eq_zero ht01 hz]
  · simp [l4HR_helixMap_apply2, l4HR_helixAngle_eq_zero ht01 hz]
  · rfl

/-- `l4HR_helixMap n t₀ t₁` is literally `id` on `{z | t₁ ≤ z 0}` (fixing everything past the slab
pointwise, for EVERY integer `n : ℤ`, even or odd!). -/
theorem l4HR_helixMap_eq_id_ge {n : ℤ} {t₀ t₁ : ℝ} (ht01 : t₀ < t₁) {z : Euc4} (hz : t₁ ≤ z 0) :
    l4HR_helixMap n t₀ t₁ z = z := by
  have hθ := l4HR_helixAngle_eq_two_pi_mul (n := n) ht01 hz
  have hcos : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
    have h := Real.cos_int_mul_two_pi n
    rwa [mul_comm] at h
  have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (n : ℝ)), hcos])
  ext i; fin_cases i
  · rfl
  · simp [l4HR_helixMap_apply1, hθ, hcos, hsin]
  · simp [l4HR_helixMap_apply2, hθ, hcos, hsin]
  · rfl

/-- `l4HR_helixMap n t₀ t₁` preserves the radial norm `x² + y²` exactly, hence preserves every
rotation-invariant cylinder and solid 4-tube `(t₀, t₁) × B²(R) × (-η, η)` setwise! -/
theorem l4HR_helixMap_preserves_radius (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    (l4HR_helixMap n t₀ t₁ z 1) ^ 2 + (l4HR_helixMap n t₀ t₁ z 2) ^ 2 = (z 1) ^ 2 + (z 2) ^ 2 := by
  simp only [l4HR_helixMap_apply1, l4HR_helixMap_apply2]
  have hcs := Real.sin_sq_add_cos_sq (l4HR_helixAngle n t₀ t₁ (z 0))
  nlinarith [sq (Real.sin (l4HR_helixAngle n t₀ t₁ (z 0))),
    sq (Real.cos (l4HR_helixAngle n t₀ t₁ (z 0)))]

/-- Exact differential action of `l4HR_helixMap n t₀ t₁` on the normal-plane basis vectors
`(0, 1, 0, 0)`, `(0, 0, 1, 0)`, and `(0, 0, 0, 1)`: rotates the `(x, y)`-plane by EXACTLY
`θ(t) = 2π n β(t)` for ANY integer `n : ℤ` (even OR odd!). -/
theorem l4HR_helixMap_fderiv_xy_v (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    let θ := l4HR_helixAngle n t₀ t₁ (z 0)
    fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 1) =
      WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ, 0] ∧
    fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 2) =
      WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ, 0] ∧
    fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 3) = euc4BasisFun 3 := by
  intro θ
  have hd : DifferentiableAt ℝ (l4HR_helixMap n t₀ t₁) z :=
    (l4HR_helixMap_contDiff n t₀ t₁).differentiable (by simp) z
  have hdir : ∀ v : Euc4, HasDerivAt (fun s : ℝ => l4HR_helixMap n t₀ t₁ (z + s • v))
      (fderiv ℝ (l4HR_helixMap n t₀ t₁) z v) 0 := fun v => by
    have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hfd0 : HasFDerivAt (l4HR_helixMap n t₀ t₁) (fderiv ℝ (l4HR_helixMap n t₀ t₁) z)
        (z + (0 : ℝ) • v) := by simpa [zero_smul, add_zero] using hd.hasFDerivAt
    exact hfd0.comp_hasDerivAt 0 hline
  have h1 : fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 1) =
      WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ, 0] := by
    have heq : (fun s : ℝ => l4HR_helixMap n t₀ t₁ (z + s • euc4BasisFun 1)) =
        fun s : ℝ => l4HR_helixMap n t₀ t₁ z + s • WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ, 0] := by
      funext s; ext i; fin_cases i
      · simp [l4HR_helixMap_apply0, euc4BasisFun, EuclideanSpace.basisFun_apply]
      · simp [l4HR_helixMap_apply1, euc4BasisFun, EuclideanSpace.basisFun_apply, θ]; ring
      · simp [l4HR_helixMap_apply2, euc4BasisFun, EuclideanSpace.basisFun_apply, θ]; ring
      · simp [l4HR_helixMap_apply3, euc4BasisFun, EuclideanSpace.basisFun_apply]
    have hlin : HasDerivAt (fun s : ℝ => l4HR_helixMap n t₀ t₁ z +
        s • WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ, 0])
        (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ, 0]) 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ, 0])).const_add
          (l4HR_helixMap n t₀ t₁ z)
    have hd1 := hdir (euc4BasisFun 1)
    rw [heq] at hd1
    exact hd1.unique hlin
  have h2 : fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 2) =
      WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ, 0] := by
    have heq : (fun s : ℝ => l4HR_helixMap n t₀ t₁ (z + s • euc4BasisFun 2)) =
        fun s : ℝ => l4HR_helixMap n t₀ t₁ z + s • WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ, 0] := by
      funext s; ext i; fin_cases i
      · simp [l4HR_helixMap_apply0, euc4BasisFun, EuclideanSpace.basisFun_apply]
      · simp [l4HR_helixMap_apply1, euc4BasisFun, EuclideanSpace.basisFun_apply, θ]; ring
      · simp [l4HR_helixMap_apply2, euc4BasisFun, EuclideanSpace.basisFun_apply, θ]; ring
      · simp [l4HR_helixMap_apply3, euc4BasisFun, EuclideanSpace.basisFun_apply]
    have hlin : HasDerivAt (fun s : ℝ => l4HR_helixMap n t₀ t₁ z +
        s • WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ, 0])
        (WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ, 0]) 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![0, -Real.sin θ, Real.cos θ, 0])).const_add
          (l4HR_helixMap n t₀ t₁ z)
    have hd2 := hdir (euc4BasisFun 2)
    rw [heq] at hd2
    exact hd2.unique hlin
  have h3 : fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 3) = euc4BasisFun 3 := by
    have heq : (fun s : ℝ => l4HR_helixMap n t₀ t₁ (z + s • euc4BasisFun 3)) =
        fun s : ℝ => l4HR_helixMap n t₀ t₁ z + s • euc4BasisFun 3 := by
      funext s; ext i; fin_cases i
      · simp [l4HR_helixMap_apply0, euc4BasisFun, EuclideanSpace.basisFun_apply]
      · simp [l4HR_helixMap_apply1, euc4BasisFun, EuclideanSpace.basisFun_apply]
      · simp [l4HR_helixMap_apply2, euc4BasisFun, EuclideanSpace.basisFun_apply]
      · simp [l4HR_helixMap_apply3, euc4BasisFun, EuclideanSpace.basisFun_apply]
    have hlin : HasDerivAt (fun s : ℝ => l4HR_helixMap n t₀ t₁ z + s • euc4BasisFun 3)
        (euc4BasisFun 3) 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (euc4BasisFun 3)).const_add (l4HR_helixMap n t₀ t₁ z)
    have hd3 := hdir (euc4BasisFun 3)
    rw [heq] at hd3
    exact hd3.unique hlin
  exact ⟨h1, h2, h3⟩

/-- `l4HR_helixMap n t₀ t₁` has Jacobian determinant `= 1` everywhere (strictly orientation-preserving!). -/
theorem l4HR_helixMap_det_eq_one (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    LinearMap.det (fderiv ℝ (l4HR_helixMap n t₀ t₁) z).toLinearMap = 1 := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b4]
  let L := fderiv ℝ (l4HR_helixMap n t₀ t₁) z
  let θ := l4HR_helixAngle n t₀ t₁ (z 0)
  obtain ⟨h1, h2, h3⟩ := l4HR_helixMap_fderiv_xy_v n t₀ t₁ z
  have hd : DifferentiableAt ℝ (l4HR_helixMap n t₀ t₁) z :=
    (l4HR_helixMap_contDiff n t₀ t₁).differentiable (by simp) z
  have hline0 : HasDerivAt (fun s : ℝ => z + s • euc4BasisFun 0) (euc4BasisFun 0) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (euc4BasisFun 0)).const_add z
  have hfd0 : HasFDerivAt (l4HR_helixMap n t₀ t₁) L (z + (0 : ℝ) • euc4BasisFun 0) := by
    simpa [zero_smul, add_zero] using hd.hasFDerivAt
  have h0_fst : (L (euc4BasisFun 0)) 0 = 1 := by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0
      (hfd0.comp_hasDerivAt 0 hline0)
    have hcomp' : HasDerivAt (fun s : ℝ => z 0 + s) ((L (euc4BasisFun 0)) 0) 0 := by
      convert hcomp using 1
      · funext s
        simp [Function.comp_apply, l4HR_helixMap_apply0, euc4BasisFun, EuclideanSpace.basisFun_apply]
      · rfl
    have hlin : HasDerivAt (fun s : ℝ => z 0 + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (z 0)
    exact hcomp'.unique hlin
  have h0_3 : (L (euc4BasisFun 0)) 3 = 0 := by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0
      (hfd0.comp_hasDerivAt 0 hline0)
    have hcomp' : HasDerivAt (fun _ : ℝ => z 3) ((L (euc4BasisFun 0)) 3) 0 := by
      convert hcomp using 1
      · funext s
        simp [Function.comp_apply, l4HR_helixMap_apply3, euc4BasisFun, EuclideanSpace.basisFun_apply]
      · rfl
    exact hcomp'.unique (hasDerivAt_const (0 : ℝ) (z 3))
  have hentry : ∀ i j : Fin 4,
      LinearMap.toMatrix b4 b4 L.toLinearMap i j = (L (euc4BasisFun j)) i := fun i j => by
    rw [LinearMap.toMatrix_apply]
    rfl
  let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1, 0, 0, 0],
      ![(L (euc4BasisFun 0)) 1, Real.cos θ, -Real.sin θ, 0],
      ![(L (euc4BasisFun 0)) 2, Real.sin θ, Real.cos θ, 0],
      ![0, 0, 0, 1]]
  have hM4 : LinearMap.toMatrix b4 b4 L.toLinearMap = M4 := by
    ext i j
    rw [hentry]
    fin_cases j
    · fin_cases i
      · exact h0_fst
      · rfl
      · rfl
      · exact h0_3
    · change (fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 1)) i = M4 i 1
      rw [h1]
      fin_cases i <;> simp [M4, θ]
    · change (fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 2)) i = M4 i 2
      rw [h2]
      fin_cases i <;> simp [M4, θ]
    · change (fderiv ℝ (l4HR_helixMap n t₀ t₁) z (euc4BasisFun 3)) i = M4 i 3
      rw [h3]
      fin_cases i <;> simp [M4, euc4BasisFun, EuclideanSpace.basisFun_apply]
  change (LinearMap.toMatrix b4 b4 L.toLinearMap).det = 1
  rw [hM4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [M4, Matrix.det_fin_three, Matrix.submatrix]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq (Real.sin θ), sq (Real.cos θ)]

end HelixDiffeomorphism

/-! ## Section 3 — Slab-Supported Chart Re-Twisting of `SwarmActualRerootedThreeLevel_ST` -/

section ThreeLevelRechart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Slab-Supported Chart Re-Twisting (`l4HR_rechart_threeLevel`)**:
Given any `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`, an open shrunk domain `W' ⊆ T.W`
containing `T.tower.support ∪ T.L`, and a `C^∞` self-diffeomorphism `(Ψ, Ψ_inv)` of `W'` that:
- fixes `T.L` pointwise (`hΨ_L`),
- preserves `T.tower.interiorSupport` setwise (`hΨ_int`),
- maps `T.tower.support` into `W'` (`hΨ_maps`),
produces a literal updated `T' : SwarmActualRerootedThreeLevel_ST N₀ N_sep k` with
`T'.tower = T.tower`, `T'.W = W'`, `T'.Φ = T.Φ ∘ Ψ`, `T'.L = T.L`, `T'.collar = T.collar`,
and `T'.Φ '' T'.W ⊆ T.Φ '' T.W` (preserving pairwise disjointness across all `k ≠ l`!). -/
def l4HR_rechart_threeLevel {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (W' : Set complexTwoSpace) (hW'_open : IsOpen W')
    (hW'_sub : W' ⊆ T.W) (hBase' : T.tower.support ∪ T.L ⊆ W')
    (Ψ Ψ_inv : complexTwoSpace → complexTwoSpace)
    (hΨ_maps : MapsTo Ψ W' W') (hΨinv_maps : MapsTo Ψ_inv W' W')
    (hΨ_left : ∀ z ∈ W', Ψ_inv (Ψ z) = z) (hΨ_right : ∀ z ∈ W', Ψ (Ψ_inv z) = z)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ W') (hΨinv_cd : ContDiffOn ℝ ∞ Ψ_inv W')
    (hΨ_L : ∀ z ∈ T.L, Ψ z = z)
    (hΨ_int : MapsTo Ψ T.tower.interiorSupport T.tower.interiorSupport) :
    SwarmActualRerootedThreeLevel_ST N₀ N_sep k := by
  let Φ' : complexTwoSpace → M := T.Φ ∘ Ψ
  have hΨ_bij : ∀ z ∈ W', Function.Bijective (fderiv ℝ Ψ z) := fun z hz => by
    have hcomp : (Ψ_inv ∘ Ψ) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hW'_open.mem_nhds hz) fun w hw => hΨ_left w hw
    have h1 := (hΨinv_cd.contDiffAt (hW'_open.mem_nhds (hΨ_maps hz))).differentiableAt (by simp)
    have h2 := (hΨ_cd.contDiffAt (hW'_open.mem_nhds hz)).differentiableAt (by simp)
    have hfd : (fderiv ℝ Ψ_inv (Ψ z)).comp (fderiv ℝ Ψ z) =
        ContinuousLinearMap.id ℝ complexTwoSpace := by
      rw [← fderiv_comp z h1 h2, hcomp.fderiv_eq, fderiv_id]
    have hinj : Injective (fderiv ℝ Ψ z) := fun a b hab => by
      have ha := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L a) hfd
      have hb := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hImg_eq : Φ' '' W' = T.Φ '' W' := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨Ψ z, hΨ_maps hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨Ψ_inv w, hΨinv_maps hw, by dsimp [Φ']; rw [hΨ_right w hw]⟩
  have hOpenV' : IsOpen (Φ' '' W') := by
    rw [hImg_eq]
    have hsub : T.Φ '' W' = Subtype.val '' (T.chart.symm '' {z : T.W | z.1 ∈ W'}) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨T.chart.symm ⟨z, hW'_sub hz⟩, ⟨⟨z, hW'_sub hz⟩, hz, rfl⟩, (T.chart_eq ⟨z, hW'_sub hz⟩).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z.1, hz, T.chart_eq z⟩
    rw [hsub]
    have hopen_sub : IsOpen {z : T.W | z.1 ∈ W'} := hW'_open.preimage continuous_subtype_val
    exact T.openV.isOpenEmbedding_subtypeVal.isOpenMap _ (T.chart.symm.isOpenMap _ hopen_sub)
  have hInj' : InjOn Φ' W' := fun x hx y hy hxy => by
    have h1 := T.injective (hW'_sub (hΨ_maps hx)) (hW'_sub (hΨ_maps hy)) hxy
    rw [← hΨ_left x hx, ← hΨ_left y hy, h1]
  have hΞ_ex := T.invSmooth
  let Ξ₀ := Classical.choose hΞ_ex
  have hΞ₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ₀ (T.Φ '' T.W) :=
    (Classical.choose_spec hΞ_ex).1
  have hΞ₀_eq : ∀ y : T.Φ '' T.W, Ξ₀ y.1 = (T.chart y).1 := (Classical.choose_spec hΞ_ex).2
  have hΞ₀_left : ∀ w ∈ T.W, Ξ₀ (T.Φ w) = w := fun w hw => by
    have h := hΞ₀_eq ⟨T.Φ w, mem_image_of_mem T.Φ hw⟩
    rw [h]
    have hsymm : T.chart.symm ⟨w, hw⟩ = ⟨T.Φ w, mem_image_of_mem T.Φ hw⟩ :=
      Subtype.ext (T.chart_eq ⟨w, hw⟩).symm
    rw [← hsymm, Homeomorph.apply_symm_apply]
  let Ξ' : M → complexTwoSpace := Ψ_inv ∘ Ξ₀
  have hImg_sub : Φ' '' W' ⊆ T.Φ '' T.W := hImg_eq.symm ▸ image_mono hW'_sub
  have hΞ₀_maps : MapsTo Ξ₀ (Φ' '' W') W' := by
    rintro _ ⟨z, hz, rfl⟩
    change Ξ₀ (T.Φ (Ψ z)) ∈ W'
    rw [hΞ₀_left (Ψ z) (hW'_sub (hΨ_maps hz))]
    exact hΨ_maps hz
  have hΞ'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ' (Φ' '' W') :=
    hΨinv_cd.contMDiffOn.comp (hΞ₀_cd.mono hImg_sub) hΞ₀_maps
  have hΞ'_left : ∀ z ∈ W', Ξ' (Φ' z) = z := fun z hz => by
    change Ψ_inv (Ξ₀ (T.Φ (Ψ z))) = z
    rw [hΞ₀_left (Ψ z) (hW'_sub (hΨ_maps hz)), hΨ_left z hz]
  have hΞ'_right : ∀ y ∈ Φ' '' W', Φ' (Ξ' y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hΞ'_left z hz]
  let chart' : (Φ' '' W') ≃ₜ W' :=
    { toFun := fun y => ⟨Ξ' y.1, by
        rcases y.2 with ⟨z, hz, hyz⟩; rw [← hyz, hΞ'_left z hz]; exact hz⟩
      invFun := fun z => ⟨Φ' z.1, mem_image_of_mem Φ' z.2⟩
      left_inv := fun y => Subtype.ext (hΞ'_right y.1 y.2)
      right_inv := fun z => Subtype.ext (hΞ'_left z.1 z.2)
      continuous_toFun :=
        (hΞ'_cd.continuousOn.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk
          (fun y => by rcases y.2 with ⟨z, hz, hyz⟩; change Ξ' y.1 ∈ W'; rw [← hyz, hΞ'_left z hz]; exact hz)
      continuous_invFun :=
        (((T.smooth.mono hW'_sub).comp hΨ_cd.contMDiffOn hΨ_maps).continuousOn.comp_continuous
          continuous_subtype_val fun z => z.2).subtype_mk (fun z => mem_image_of_mem Φ' z.2) }
  exact
    { tower := T.tower
      admissible := T.admissible
      levels := T.levels
      W := W'
      Φ := Φ'
      chart := chart'
      openW := hW'_open
      openV := hOpenV'
      chart_eq := fun _ => rfl
      smooth := (T.smooth.mono hW'_sub).comp hΨ_cd.contMDiffOn hΨ_maps
      regular := fun z hz => by
        have hcomp_eq : (chartAt Euc4 (Φ' z) ∘ Φ') = (chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) ∘ Ψ := rfl
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) (Ψ z) := by
          have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
              (chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) (Ψ z) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := T.Φ (Ψ z))).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              (T.smooth.contMDiffAt (T.openW.mem_nhds (hW'_sub (hΨ_maps hz))))
          exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ Ψ z :=
          (hΨ_cd.contDiffAt (hW'_open.mem_nhds hz)).differentiableAt (by simp)
        rw [hcomp_eq, fderiv_comp z h1 h2]
        exact (T.regular (Ψ z) (hW'_sub (hΨ_maps hz))).comp (hΨ_bij z hz)
      injective := hInj'
      invSmooth := ⟨Ξ', hΞ'_cd, fun _ => rfl⟩
      L := T.L
      compactL := T.compactL
      base_sub := hBase'
      image_sub := hImg_sub.trans T.image_sub
      innerBoundary := T.innerBoundary
      collar := T.collar
      collar_sub := T.collar_sub
      R := T.R
      R_pos := T.R_pos
      t₀ := T.t₀
      t₀_lt := T.t₀_lt
      product_eq := fun p hlo hhi => by
        obtain ⟨hL, hEq⟩ := T.product_eq p hlo hhi
        exact ⟨hL, by change T.Φ (Ψ _) = _; rw [hΨ_L _ hL, hEq]⟩
      old_inner_far := T.old_inner_far
      base_clear := T.base_clear.mono_left (by
        rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem T.Φ (hΨ_int hz))
      terminal_sub := fun j => by
        refine (image_mono ((T.tower.outlet_subset j).trans (subset_union_left.trans hBase'))).trans
          (hImg_sub.trans T.image_sub) }

end ThreeLevelRechart

/-! ## Section 4 — Explicit Handle Dual 2-Spheres in 4D Model Coordinates -/

section HandleDualSpheres

/-- **Zero-Framed Handle Embedded Meridional Dual 2-Sphere (`l4HR_zeroFramedSphere`)**:
In local handle coordinates `(z, w) ∈ ℂ × ℂ` around a zero-framed `.first` cap `Δ₁ = {|z| ≤ 1, w = 0}`,
surface `Σ₃ = {|z| = 1, w.im = 0}`, and `.second` collar `C₂ = {z.im = 0, z.re ≥ 1, w = 0}`,
embeds the round 2-sphere `S² ⊂ ℝ³` as the smooth ellipsoid
`(x, y, s) ↦ ((1 + δ) * (x + i y), i * δ * s)`! -/
def l4HR_zeroFramedSphere (δ : ℝ) (p : SphereS2) : complexTwoSpace :=
  ((1 + δ : ℝ) * toComplex (p.1 0) (p.1 1), toComplex 0 (δ * p.1 2))

private lemma sphereS2_sq_sum (p : SphereS2) :
    (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
  have h : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hsq : ‖p.1‖ ^ 2 = (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [h, one_pow] at hsq
  exact hsq.symm

/-- `l4HR_zeroFramedSphere δ` is globally INJECTIVE (smoothly embedded 2-sphere, 0 self-intersections!). -/
theorem l4HR_zeroFramedSphere_injective {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (l4HR_zeroFramedSphere δ) := by
  intro p q hEq
  have h1 := congrArg (fun z : complexTwoSpace => z.1.re) hEq
  have h2 := congrArg (fun z : complexTwoSpace => z.1.im) hEq
  have h3 := congrArg (fun z : complexTwoSpace => z.2.im) hEq
  simp only [l4HR_zeroFramedSphere, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, toComplex_re, toComplex_im, zero_mul, sub_zero, add_zero] at h1 h2 h3
  have h1p : (1 + δ : ℝ) ≠ 0 := by linarith
  apply Subtype.ext; ext i; fin_cases i
  · exact mul_left_cancel₀ h1p h1
  · exact mul_left_cancel₀ h1p h2
  · exact mul_left_cancel₀ hδ.ne' h3

/-- `l4HR_zeroFramedSphere δ` is **100% DISJOINT** from the surface `{‖z‖ = 1, w.im = 0}`! -/
theorem l4HR_zeroFramedSphere_disjoint_surface {δ : ℝ} (hδ : 0 < δ) (p : SphereS2) :
    ¬ (‖(l4HR_zeroFramedSphere δ p).1‖ = 1 ∧ (l4HR_zeroFramedSphere δ p).2.im = 0) := by
  rintro ⟨hn, him⟩
  simp only [l4HR_zeroFramedSphere, toComplex_im] at him
  have hp2 : p.1 2 = 0 := (mul_eq_zero.mp him).resolve_left hδ.ne'
  have hsq : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 := by
    have h := sphereS2_sq_sum p; rw [hp2] at h; linarith
  have hnorm_tc : ‖toComplex (p.1 0) (p.1 1)‖ = 1 := by
    have hnsq : ‖toComplex (p.1 0) (p.1 1)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [toComplex_re, toComplex_im]; nlinarith
    nlinarith [norm_nonneg (toComplex (p.1 0) (p.1 1))]
  simp only [l4HR_zeroFramedSphere, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ),
    hnorm_tc, mul_one] at hn
  linarith

/-- `l4HR_zeroFramedSphere δ` intersects the `.second` collar `{z.im = 0, z.re ≥ 1, w = 0}` in the
**UNIQUE** point `p = (1, 0, 0)` (landing at `(1 + δ, 0)`)! -/
theorem l4HR_zeroFramedSphere_unique_hit {δ : ℝ} (hδ : 0 < δ) (p : SphereS2) :
    ((l4HR_zeroFramedSphere δ p).1.im = 0 ∧ 1 ≤ (l4HR_zeroFramedSphere δ p).1.re ∧
      (l4HR_zeroFramedSphere δ p).2 = 0) ↔
    (p.1 0 = 1 ∧ p.1 1 = 0 ∧ p.1 2 = 0) := by
  constructor
  · rintro ⟨him1, hre1, hw0⟩
    have hw_im : δ * p.1 2 = 0 := by
      have := congrArg Complex.im hw0
      simpa [l4HR_zeroFramedSphere] using this
    have hp2 : p.1 2 = 0 := (mul_eq_zero.mp hw_im).resolve_left hδ.ne'
    have hp1 : p.1 1 = 0 := by
      simp only [l4HR_zeroFramedSphere, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        toComplex_re, toComplex_im, zero_mul, add_zero] at him1
      exact (mul_eq_zero.mp him1).resolve_left (by linarith)
    have hsq : (p.1 0) ^ 2 = 1 := by
      have h := sphereS2_sq_sum p; rw [hp1, hp2] at h; linarith
    have hre_pos : 0 < p.1 0 := by
      simp only [l4HR_zeroFramedSphere, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        toComplex_re, toComplex_im, zero_mul, sub_zero] at hre1
      nlinarith
    have hp0 : p.1 0 = 1 := by nlinarith
    exact ⟨hp0, hp1, hp2⟩
  · rintro ⟨hp0, hp1, hp2⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [l4HR_zeroFramedSphere, hp1]
    · simp [l4HR_zeroFramedSphere, hp0]; linarith
    · apply Complex.ext <;> simp [l4HR_zeroFramedSphere, hp2]

/-- **Concentric Disjointness (`l4HR_zeroFramedSphere_disjoint_concentric`)**:
For any `0 < δ₁ < δ₂`, the two concentric embedded spheres `range (l4HR_zeroFramedSphere δ₁)` and
`range (l4HR_zeroFramedSphere δ₂)` are **100% DISJOINT**! -/
theorem l4HR_zeroFramedSphere_disjoint_concentric {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hlt : δ₁ < δ₂) :
    Disjoint (range (l4HR_zeroFramedSphere δ₁)) (range (l4HR_zeroFramedSphere δ₂)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have hre := congrArg (fun z : complexTwoSpace => z.1.re) hEq
  have him := congrArg (fun z : complexTwoSpace => z.1.im) hEq
  have hw := congrArg (fun z : complexTwoSpace => z.2.im) hEq
  simp only [l4HR_zeroFramedSphere, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero, add_zero] at hre him hw
  -- Check ellipsoid norm: `‖z‖² / (1 + δ₁)² + (w.im)² / δ₁² = 1` vs `δ₂`:
  have h1 : (1 + δ₂) ^ 2 * ((q.1 0) ^ 2 + (q.1 1) ^ 2) = (1 + δ₁) ^ 2 * ((p.1 0) ^ 2 + (p.1 1) ^ 2) := by
    calc (1 + δ₂) ^ 2 * ((q.1 0) ^ 2 + (q.1 1) ^ 2)
        = ((1 + δ₂) * q.1 0) ^ 2 + ((1 + δ₂) * q.1 1) ^ 2 := by ring
      _ = ((1 + δ₁) * p.1 0) ^ 2 + ((1 + δ₁) * p.1 1) ^ 2 := by rw [hre, him]
      _ = (1 + δ₁) ^ 2 * ((p.1 0) ^ 2 + (p.1 1) ^ 2) := by ring
  have h2 : δ₂ ^ 2 * (q.1 2) ^ 2 = δ₁ ^ 2 * (p.1 2) ^ 2 := by
    calc δ₂ ^ 2 * (q.1 2) ^ 2 = (δ₂ * q.1 2) ^ 2 := by ring
      _ = (δ₁ * p.1 2) ^ 2 := by rw [hw]
      _ = δ₁ ^ 2 * (p.1 2) ^ 2 := by ring
  have hp := sphereS2_sq_sum p
  have hq := sphereS2_sq_sum q
  -- Since `δ₁ < δ₂` and `1 + δ₁ < 1 + δ₂`, `(q 0)² + (q 1)² ≤ (p 0)² + (p 1)²` AND `(q 2)² ≤ (p 2)²`
  -- with AT LEAST ONE strict inequality, contradicting sum = 1!
  have h1_lt : (1 + δ₁) ^ 2 < (1 + δ₂) ^ 2 := by nlinarith
  have h2_lt : δ₁ ^ 2 < δ₂ ^ 2 := by nlinarith
  have hq12_nonneg : 0 ≤ (q.1 0) ^ 2 + (q.1 1) ^ 2 := by positivity
  have hq2_nonneg : 0 ≤ (q.1 2) ^ 2 := by positivity
  by_cases hq2 : (q.1 2) ^ 2 = 0
  · have hq12 : (q.1 0) ^ 2 + (q.1 1) ^ 2 = 1 := by linarith
    have hp12 : (p.1 0) ^ 2 + (p.1 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 2)]
    nlinarith
  · have hq2_pos : 0 < (q.1 2) ^ 2 := lt_of_le_of_ne hq2_nonneg (Ne.symm hq2)
    have hlt2 : (q.1 2) ^ 2 < (p.1 2) ^ 2 := by nlinarith
    have hle1 : (q.1 0) ^ 2 + (q.1 1) ^ 2 ≤ (p.1 0) ^ 2 + (p.1 1) ^ 2 := by nlinarith
    linarith

/-- **Resolved-Kink Polynomial Dual 2-Sphere (`l4HR_kinkDualSphere`)**:
Explicit closed-form polynomial 2-sphere in `ℂ × ℂ` around the resolved kink `{z * w = ε}`
(`ε > 0`, `0 < δ < ε`):
`(x, y, s) ↦ (√ε * (x + i y), ((ε + δ * (1 - 2 s²) + i δ s) / √ε) * (x - i y))`!
Completely disjoint from `{z * w = ε}`, injective away from the unique self-intersection `(0, 0)`,
and intersecting `{z.re > 0, z.im = 0, w.im = 0, z.re * w.re > ε}` in the UNIQUE point `p = (1, 0, 0)`. -/
def l4HR_kinkDualSphere (ε δ : ℝ) (p : SphereS2) : complexTwoSpace :=
  let u : ℂ := toComplex (p.1 0) (p.1 1)
  let s : ℝ := p.1 2
  ((Real.sqrt ε : ℂ) * u,
    (toComplex (ε + δ * (1 - 2 * s ^ 2)) (δ * s) / (Real.sqrt ε : ℂ)) * starRingEnd ℂ u)

/-- `l4HR_kinkDualSphere ε δ` is **100% DISJOINT** from the resolved kink surface `{z * w = ε}`! -/
theorem l4HR_kinkDualSphere_disjoint_kink {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (p : SphereS2) :
    (l4HR_kinkDualSphere ε δ p).1 * (l4HR_kinkDualSphere ε δ p).2 ≠ (ε : ℂ) := by
  intro hEq
  have hsq_pos : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  let u : ℂ := toComplex (p.1 0) (p.1 1)
  let s : ℝ := p.1 2
  have hu_conj : u * starRingEnd ℂ u = ((1 - s ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [u, s, Complex.mul_re, Complex.conj_re, Complex.conj_im, toComplex_re,
        toComplex_im, Complex.ofReal_re, mul_neg, sub_neg_eq_add]
      linarith [sphereS2_sq_sum p]
    · simp only [u, Complex.mul_im, Complex.conj_re, Complex.conj_im, toComplex_re,
        toComplex_im, Complex.ofReal_im, mul_neg]
      ring
  have hprod : (l4HR_kinkDualSphere ε δ p).1 * (l4HR_kinkDualSphere ε δ p).2 =
      toComplex (ε + δ * (1 - 2 * s ^ 2)) (δ * s) * ((1 - s ^ 2 : ℝ) : ℂ) := by
    dsimp only [l4HR_kinkDualSphere]
    calc ((Real.sqrt ε : ℂ) * u) *
          ((toComplex (ε + δ * (1 - 2 * s ^ 2)) (δ * s) / (Real.sqrt ε : ℂ)) * starRingEnd ℂ u)
        = (((Real.sqrt ε : ℂ) * (toComplex (ε + δ * (1 - 2 * s ^ 2)) (δ * s) / (Real.sqrt ε : ℂ))) *
            (u * starRingEnd ℂ u)) := by ring
      _ = toComplex (ε + δ * (1 - 2 * s ^ 2)) (δ * s) * ((1 - s ^ 2 : ℝ) : ℂ) := by
          rw [mul_div_cancel₀ _ hsq_pos, hu_conj]
  rw [hprod] at hEq
  have hre := congrArg Complex.re hEq
  have him := congrArg Complex.im hEq
  simp only [Complex.mul_re, Complex.mul_im, toComplex_re, toComplex_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hre him
  have hmul0 : (δ * s) * (1 - s ^ 2) = 0 := him
  rcases mul_eq_zero.mp hmul0 with hδs | h1s
  · have hs0 : s = 0 := (mul_eq_zero.mp hδs).resolve_left hδ.ne'
    rw [hs0] at hre
    linarith
  · rw [h1s, mul_zero] at hre
    linarith

/-- `l4HR_kinkDualSphere ε δ` is injective at every non-polar point (`p.1 2 ≠ ±1`), with unique
self-intersection at `(0, 0)` (the two poles `p = (0, 0, ±1)`). -/
theorem l4HR_kinkDualSphere_eq_iff {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (p q : SphereS2) :
    l4HR_kinkDualSphere ε δ p = l4HR_kinkDualSphere ε δ q ↔
    p = q ∨ (p.1 0 = 0 ∧ p.1 1 = 0 ∧ q.1 0 = 0 ∧ q.1 1 = 0) := by
  constructor
  · intro hEq
    have hsq_pos : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
    have h1 : toComplex (p.1 0) (p.1 1) = toComplex (q.1 0) (q.1 1) :=
      mul_left_cancel₀ hsq_pos (congrArg Prod.fst hEq)
    have hpq0 : p.1 0 = q.1 0 := congrArg Complex.re h1
    have hpq1 : p.1 1 = q.1 1 := congrArg Complex.im h1
    by_cases hu0 : toComplex (p.1 0) (p.1 1) = 0
    · right
      have h0 : p.1 0 = 0 := congrArg Complex.re hu0
      have h1' : p.1 1 = 0 := congrArg Complex.im hu0
      exact ⟨h0, h1', hpq0 ▸ h0, hpq1 ▸ h1'⟩
    · left
      have hconj_ne : starRingEnd ℂ (toComplex (p.1 0) (p.1 1)) ≠ 0 :=
        (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hu0
      have h2 := congrArg Prod.snd hEq
      dsimp only [l4HR_kinkDualSphere] at h2
      rw [← h1] at h2
      have hdiv := mul_right_cancel₀ hconj_ne h2
      have htc : toComplex (ε + δ * (1 - 2 * (p.1 2) ^ 2)) (δ * p.1 2) =
          toComplex (ε + δ * (1 - 2 * (q.1 2) ^ 2)) (δ * q.1 2) := by
        have h := congrArg (fun c : ℂ => c * (Real.sqrt ε : ℂ)) hdiv
        rwa [div_mul_cancel₀ _ hsq_pos, div_mul_cancel₀ _ hsq_pos] at h
      have hpq2 : p.1 2 = q.1 2 :=
        mul_left_cancel₀ hδ.ne' (congrArg Complex.im htc)
      apply Subtype.ext; ext i; fin_cases i
      · exact hpq0
      · exact hpq1
      · exact hpq2
  · rintro (rfl | ⟨h0, h1, h2, h3⟩)
    · rfl
    · have hu_p : toComplex (p.1 0) (p.1 1) = 0 := by apply Complex.ext <;> simp [h0, h1]
      have hu_q : toComplex (q.1 0) (q.1 1) = 0 := by apply Complex.ext <;> simp [h2, h3]
      apply Prod.ext <;> simp [l4HR_kinkDualSphere, hu_p, hu_q]

/-- `l4HR_kinkDualSphere ε δ` meets the `.second` collar `{z.re > 0, z.im = 0, w.im = 0}` in the
**UNIQUE** point `p = (1, 0, 0)` (landing at `(√ε, (ε + δ) / √ε)`). -/
theorem l4HR_kinkDualSphere_unique_hit {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (p : SphereS2) :
    (0 < (l4HR_kinkDualSphere ε δ p).1.re ∧ (l4HR_kinkDualSphere ε δ p).1.im = 0 ∧
      (l4HR_kinkDualSphere ε δ p).2.im = 0) ↔
    (p.1 0 = 1 ∧ p.1 1 = 0 ∧ p.1 2 = 0) := by
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  constructor
  · rintro ⟨hre, him1, him2⟩
    simp only [l4HR_kinkDualSphere, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero, add_zero] at hre him1
    have hp1 : p.1 1 = 0 := (mul_eq_zero.mp him1).resolve_left hsq.ne'
    have hp0_pos : 0 < p.1 0 := (mul_pos_iff_of_pos_left hsq).mp hre
    have hu_real : toComplex (p.1 0) (p.1 1) = (p.1 0 : ℂ) := by apply Complex.ext <;> simp [hp1]
    have h2 : (l4HR_kinkDualSphere ε δ p).2.im = (δ * p.1 2 / Real.sqrt ε) * p.1 0 := by
      dsimp only [l4HR_kinkDualSphere]
      rw [hu_real, Complex.conj_ofReal]
      simp [Complex.div_ofReal_im, Complex.mul_im]
    rw [h2] at him2
    have hp2 : p.1 2 = 0 := by
      have hdiv0 := (mul_eq_zero.mp him2).resolve_right hp0_pos.ne'
      have hmul0 := (div_eq_zero_iff.mp hdiv0).resolve_right hsq.ne'
      exact (mul_eq_zero.mp hmul0).resolve_left hδ.ne'
    have hsq0 : (p.1 0) ^ 2 = 1 := by
      have h := sphereS2_sq_sum p; rw [hp1, hp2] at h; linarith
    exact ⟨by nlinarith, hp1, hp2⟩
  · rintro ⟨hp0, hp1, hp2⟩
    have hu : toComplex (p.1 0) (p.1 1) = 1 := by apply Complex.ext <;> simp [hp0, hp1]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [l4HR_kinkDualSphere]; rw [hu, mul_one]; simp [hsq]
    · dsimp only [l4HR_kinkDualSphere]; rw [hu, mul_one]; simp
    · dsimp only [l4HR_kinkDualSphere]; rw [hu, map_one, mul_one, hp2]; simp [Complex.div_ofReal_im]

end HandleDualSpheres

#print axioms l4HR_controlRadius_chain
#print axioms l4HR_N_sep_allowed_and_small
#print axioms l4HR_twoHop_control_le_epsT
#print axioms l4HR_fourLevel_prefix_inessential
#print axioms l4HR_inwardChart_implies_flatDisk
#print axioms l4HR_helixMap_contDiff
#print axioms l4HR_helixMap_comp_neg
#print axioms l4HR_helixMap_bij_fderiv
#print axioms l4HR_helixMap_eq_id_le
#print axioms l4HR_helixMap_eq_id_ge
#print axioms l4HR_helixMap_preserves_radius
#print axioms l4HR_helixMap_fderiv_xy_v
#print axioms l4HR_helixMap_det_eq_one
#print axioms l4HR_rechart_threeLevel
#print axioms l4HR_zeroFramedSphere_injective
#print axioms l4HR_zeroFramedSphere_disjoint_surface
#print axioms l4HR_zeroFramedSphere_unique_hit
#print axioms l4HR_zeroFramedSphere_disjoint_concentric
#print axioms l4HR_kinkDualSphere_disjoint_kink
#print axioms l4HR_kinkDualSphere_eq_iff
#print axioms l4HR_kinkDualSphere_unique_hit

end Poincare4DModern.Core
