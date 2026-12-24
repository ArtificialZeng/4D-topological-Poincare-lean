import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4DualElim_SeamAndObstructions4D
import Submission.P4D.OAI.DifferentialTopology.Handles.TorusCharts

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Dual Elimination — Module 2: 4D Thimble-Torus Crossing Resolution Model (`OAI_SwarmL4DualElim_ThimbleTorusModel4D`)

Formalizes the exact 4-dimensional Euclidean & OAI-torus geometry of the **Thimble-Torus Crossing
Resolution** in literal `twoTorus × ℂ` (`TorusFactor.outletCoordinates`) coordinates — eliminating
cross-disk intersections `D_j ∩ D_{j'}` (`j' < j`) by attaching pairwise-disjoint embedded
genus-1 `.partiallyCapped` punctured tori `T_a` whose `.first` curves are capped by parallel
pushoffs `Ann_a ∪ Δ_{τ_a}` of the Stage-3 embedded `.first` thimble cap `Δ` (zero dual spheres,
zero dual ping-pong, zero cascade!).

1. **Section 1 — Strictly Nested Multi-Crossing Parameters (`l4ThimbleScale`, `l4ThimblePhi`,
   `l4ThimbleSigma`, `l4ThimbleRho`, `l4ThimbleDelta`, `l4ThimbleTau`)**:
   Explicit closed-form powers of `1/16` giving strictly nested scales
   `0 < σ_a < ρ_a < δ_a < τ_a < σ_b` (`a < b`) and disjoint angular bands
   `[φ_a - η_φ, φ_a] ⊂ (0, 1/8]`, safely outside OAI's torus puncture `[7/16, 9/16]²`.
2. **Section 2 — Exact 4D Thimble-Torus & Connecting Annuli (`l4ThimbleTorus`, `l4ThimbleAnn1`,
   `l4ThimbleAnn2`, `l4ThimbleCarrier`)**:
   - `l4ThimbleCarrier_subset_puncturedTorus_box`: every point lies inside
     `puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u`.
   - `l4ThimbleCarrier_disjoint_stage3`, `l4ThimbleCarrier_disjoint_secondDisk`,
     `l4ThimbleCarrier_disjoint_firstCap`: 100% disjoint from Stage-3 surface `Σ₃`, `.second`
     Level-4 disk collar `D₂`, and `.first` thimble cap collar `Δ`.
   - `l4ThimbleCarrier_pairwise_disjoint`: 100% pairwise disjoint across ALL `a ≠ b : Fin N`.
   - `l4ThimbleAnn2_matches_firstCap_outlet` & `l4ThimbleTorus_meridian_matches_secondDisk`:
     literal pointwise boundary matching with `TorusFactor.first.outletCoordinates` and
     `TorusFactor.second.outletCoordinates`.
3. **Section 3 — Free `.second` Meridian `HasNullFrameLoop` & Shifted `.first` Thimble Disks**:
   - `l4ThimbleFreeMeridianChart_hasNullFrameLoop`: proves exact `HasNullFrameLoop` on the
     uncapped `.second` meridian `c_{1, a} = μ_{Σ₃}`.
   - `l4ThimbleShiftedFirstCap_pairwise_disjoint`: proves any embedded framed `.first` cap chart
     produces `N` pairwise-disjoint embedded parallel pushoff disks avoiding `w = 0`.
4. **Section 4 — Disjoint Embedded Straight-Line Guide Arcs in `ClosedD2`**:
   - `l4Thimble_disjoint_guideArcs_in_disk`: rotates `ClosedD2` to avoid finitely many slope
     directions so all points of a finite crossing set `F ⊂ OpenD2` have distinct rotated
     `x`-coordinates, yielding pairwise-disjoint `C^∞` embedded straight-line guide arcs from
     every `p ∈ S ⊆ F` straight to distinct boundary points on `BoundaryS1` avoiding `F \ S`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Strictly Nested Multi-Crossing Thimble Parameters -/

section NestedParameters

/-- Base normal scale for crossing `a : Fin N` inside normal radius `ε_u > 0`:
`s(a) = (min ε_u (1/4)) * (1/16)^(N - a.1)`. -/
def l4ThimbleScale (ε_u : ℝ) (N : ℕ) (a : Fin N) : ℝ :=
  min ε_u (1 / 4) * (1 / 16 : ℝ) ^ (N - a.1)

/-- Angular slice coordinate (in turns `∈ (0, 1/8]`) for crossing `a : Fin N`. -/
def l4ThimblePhi (N : ℕ) (a : Fin N) : ℝ :=
  ((a.1 : ℝ) + 1) / (8 * ((N : ℝ) + 1))

/-- Private `φ`-band half-width `η_φ = 1 / (32 * (N + 1))` (strictly `< 1/4` of adjacent `φ`-gap). -/
def l4ThimbleEta (N : ℕ) : ℝ :=
  1 / (32 * ((N : ℝ) + 1))

/-- Tube radius `σ_a = s(a)` around the Stage-3 handle meridian tube `A_a`. -/
def l4ThimbleSigma (ε_u : ℝ) (N : ℕ) (a : Fin N) : ℝ := l4ThimbleScale ε_u N a

/-- Meridian cylinder radius `ρ_a = 2 * s(a)` around `D₂`. -/
def l4ThimbleRho (ε_u : ℝ) (N : ℕ) (a : Fin N) : ℝ := 2 * l4ThimbleScale ε_u N a

/-- Push height `δ_a = 4 * s(a)` in `u ∈ [-δ_a, +δ_a]`. -/
def l4ThimbleDelta (ε_u : ℝ) (N : ℕ) (a : Fin N) : ℝ := 4 * l4ThimbleScale ε_u N a

/-- Parallel thimble shift height `τ_a = 8 * s(a)` in `+v`. -/
def l4ThimbleTau (ε_u : ℝ) (N : ℕ) (a : Fin N) : ℝ := 8 * l4ThimbleScale ε_u N a

lemma l4ThimbleScale_pos {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    0 < l4ThimbleScale ε_u N a := by
  unfold l4ThimbleScale
  have hm : 0 < min ε_u (1 / 4 : ℝ) := lt_min hε (by norm_num)
  positivity

lemma l4ThimbleScale_le_div16 {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    l4ThimbleScale ε_u N a ≤ min ε_u (1 / 4) / 16 := by
  unfold l4ThimbleScale
  have hm : 0 < min ε_u (1 / 4 : ℝ) := lt_min hε (by norm_num)
  have hge : 1 ≤ N - a.1 := by omega
  have hpow : (1 / 16 : ℝ) ^ (N - a.1) ≤ (1 / 16 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
  rw [pow_one] at hpow
  nlinarith

lemma l4ThimbleScale_strict_step {ε_u : ℝ} (hε : 0 < ε_u) {N : ℕ} {a b : Fin N} (hab : a < b) :
    16 * l4ThimbleScale ε_u N a ≤ l4ThimbleScale ε_u N b := by
  unfold l4ThimbleScale
  have hm : 0 < min ε_u (1 / 4 : ℝ) := lt_min hε (by norm_num)
  have hsub : N - b.1 + 1 ≤ N - a.1 := by
    have : a.1 < b.1 := hab
    omega
  have hpow : (1 / 16 : ℝ) ^ (N - a.1) ≤ (1 / 16 : ℝ) ^ (N - b.1 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hsub
  rw [pow_succ] at hpow
  nlinarith

lemma l4ThimbleTau_lt_sigma_of_lt {ε_u : ℝ} (hε : 0 < ε_u) {N : ℕ} {a b : Fin N} (hab : a < b) :
    l4ThimbleTau ε_u N a < l4ThimbleSigma ε_u N b := by
  have hs := l4ThimbleScale_pos hε N a
  have hstep := l4ThimbleScale_strict_step hε hab
  unfold l4ThimbleTau l4ThimbleSigma
  linarith

lemma l4ThimbleTau_lt_min {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    l4ThimbleTau ε_u N a < min ε_u (1 / 4) := by
  have hm : 0 < min ε_u (1 / 4 : ℝ) := lt_min hε (by norm_num)
  have hle := l4ThimbleScale_le_div16 hε N a
  unfold l4ThimbleTau
  linarith

lemma l4ThimbleDelta_sq_add_tau_sq_lt {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    (l4ThimbleDelta ε_u N a) ^ 2 + (l4ThimbleTau ε_u N a) ^ 2 < ε_u ^ 2 := by
  have hm : 0 < min ε_u (1 / 4 : ℝ) := lt_min hε (by norm_num)
  have hm_le : min ε_u (1 / 4) ≤ ε_u := min_le_left _ _
  have hs0 : 0 < l4ThimbleScale ε_u N a := l4ThimbleScale_pos hε N a
  have hs_le : l4ThimbleScale ε_u N a ≤ ε_u / 16 :=
    (l4ThimbleScale_le_div16 hε N a).trans (div_le_div_of_nonneg_right hm_le (by norm_num))
  unfold l4ThimbleDelta l4ThimbleTau
  nlinarith

lemma l4ThimbleRho_le_div32 {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    l4ThimbleRho ε_u N a ≤ 1 / 32 := by
  have hs_le : l4ThimbleScale ε_u N a ≤ (1 / 4 : ℝ) / 16 :=
    (l4ThimbleScale_le_div16 hε N a).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  unfold l4ThimbleRho
  linarith

lemma l4ThimbleEta_pos (N : ℕ) : 0 < l4ThimbleEta N := by
  unfold l4ThimbleEta; positivity

lemma l4ThimblePhi_sub_eta_pos (N : ℕ) (a : Fin N) :
    0 < l4ThimblePhi N a - l4ThimbleEta N := by
  unfold l4ThimblePhi l4ThimbleEta
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ha : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg _
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma l4ThimblePhi_le_eighth (N : ℕ) (a : Fin N) :
    l4ThimblePhi N a ≤ 1 / 8 := by
  unfold l4ThimblePhi
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have ha : (a.1 : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    have : a.1 + 1 ≤ N + 1 := Nat.succ_le_succ a.2.le
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma l4ThimblePhi_lt_sub_eta_of_lt {N : ℕ} {a b : Fin N} (hab : a < b) :
    l4ThimblePhi N a < l4ThimblePhi N b - l4ThimbleEta N := by
  unfold l4ThimblePhi l4ThimbleEta
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hba : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by
    have : a.1 + 1 ≤ b.1 := hab
    exact_mod_cast this
  have hgap : ((a.1 : ℝ) + 1) / (8 * ((N : ℝ) + 1)) + 1 / (32 * ((N : ℝ) + 1)) <
      ((b.1 : ℝ) + 1) / (8 * ((N : ℝ) + 1)) := by
    have h1 : ((a.1 : ℝ) + 1) / (8 * ((N : ℝ) + 1)) + 1 / (32 * ((N : ℝ) + 1)) =
        (4 * ((a.1 : ℝ) + 1) + 1) / (32 * ((N : ℝ) + 1)) := by
      field_simp [hN.ne']; ring
    have h2 : ((b.1 : ℝ) + 1) / (8 * ((N : ℝ) + 1)) =
        (4 * ((b.1 : ℝ) + 1)) / (32 * ((N : ℝ) + 1)) := by
      field_simp [hN.ne']; ring
    rw [h1, h2]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

/-- Any torus point `(circleParam θ, circleParam φ)` with `0 ≤ φ ≤ 1/4` lies inside OAI's
`puncturedTorus` (since `diskInTorus '' ball 0 1` lies strictly in `im ∈ [7/16, 9/16]`). -/
lemma l4Thimble_mem_puncturedTorus_of_phi_le_quarter {θ φ : ℝ} (hφ0 : 0 ≤ φ) (hφq : φ ≤ 1 / 4) :
    (circleParam θ, circleParam φ) ∈ puncturedTorus := by
  intro hmem
  rcases hmem with ⟨z, hz, heq⟩
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp hz).le.trans (by norm_num)
  have hbd := (punctureDisk_coordinate_bounds hz2).2
  have hcp : circleParam (punctureDisk.parametrize z).im = circleParam φ := congrArg Prod.snd heq
  have hclose : |(punctureDisk.parametrize z).im - φ| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hbd.1, hbd.2]
  have hEq : (punctureDisk.parametrize z).im = φ := (circleParam_eq_of_close hclose).mp hcp
  linarith [hbd.1]

end NestedParameters

/-! ## Section 2 — Exact 4D Thimble-Torus & Connecting Annuli in `twoTorus × ℂ` -/

section ThimbleTorusGeometry

/-- Model Stage-3 surface locus in `twoTorus × ℂ`: `{p ∈ puncturedTorus ∧ w = 0}`. -/
def l4ModelStage3Surf : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | q.1 ∈ puncturedTorus ∧ q.2 = 0}

/-- Model Stage-3 `.first` embedded thimble cap collar in `twoTorus × ℂ`:
`{p.2 = 1 ∧ 0 ≤ w.re ∧ w.im = 0}` (matching `TorusFactor.first.outletCoordinates (z, 0)`). -/
def l4ModelFirstCap : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | q.1.2 = 1 ∧ 0 ≤ q.2.re ∧ q.2.im = 0}

/-- Model Stage-3 `.second` Level-4 disk collar in `twoTorus × ℂ`:
`{p.1 = 1 ∧ w.re ≤ 0 ∧ w.im = 0}` (matching `TorusFactor.second.outletCoordinates (z, 0)`). -/
def l4ModelSecondDisk : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | q.1.1 = 1 ∧ q.2.re ≤ 0 ∧ q.2.im = 0}

/-- Part 1a of `T_a`: normal-circle meridian tube `A_a` around `Σ₃` at `φ = φ_a`:
`u² + v² = σ_a²`, `θ ∈ [√(ρ_a² - v²), 1 - √(ρ_a² - v²)]`. -/
def l4ThimbleTubeA (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | ∃ (θ u v : ℝ),
    q = ((circleParam θ, circleParam (l4ThimblePhi N a)), toComplex u v) ∧
    u ^ 2 + v ^ 2 = (l4ThimbleSigma ε_u N a) ^ 2 ∧
    Real.sqrt ((l4ThimbleRho ε_u N a) ^ 2 - v ^ 2) ≤ θ ∧
    θ ≤ 1 - Real.sqrt ((l4ThimbleRho ε_u N a) ^ 2 - v ^ 2)}

/-- Part 1b of `T_a`: push cylinder `C_a` from `u = -δ_a` to `u = +δ_a` at `φ = φ_a`:
`θ² + v² = ρ_a²`, `u ∈ [-δ_a, +δ_a]`, `σ_a² ≤ u² + v²`. -/
def l4ThimbleCylC (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | ∃ (θ u v : ℝ),
    q = ((circleParam θ, circleParam (l4ThimblePhi N a)), toComplex u v) ∧
    θ ^ 2 + v ^ 2 = (l4ThimbleRho ε_u N a) ^ 2 ∧
    -(l4ThimbleDelta ε_u N a) ≤ u ∧ u ≤ l4ThimbleDelta ε_u N a ∧
    (l4ThimbleSigma ε_u N a) ^ 2 ≤ u ^ 2 + v ^ 2}

/-- Part 1c of `T_a`: bottom cap disk `B_a` at `φ = φ_a, u = +δ_a`, `θ² + v² ≤ ρ_a²`. -/
def l4ThimbleBotB (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | ∃ (θ v : ℝ),
    q = ((circleParam θ, circleParam (l4ThimblePhi N a)), toComplex (l4ThimbleDelta ε_u N a) v) ∧
    θ ^ 2 + v ^ 2 ≤ (l4ThimbleRho ε_u N a) ^ 2}

/-- Full genus-1 punctured torus `T_a = A_a ∪ C_a ∪ B_a` at `φ = φ_a`. -/
def l4ThimbleTorus (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  l4ThimbleTubeA ε_u N a ∪ l4ThimbleCylC ε_u N a ∪ l4ThimbleBotB ε_u N a

/-- Private `φ`-lift annulus `Ann1_a` in `φ ∈ [φ_a - η_φ, φ_a]`, `u ∈ [σ_a, δ_a]`, `v ∈ [0, τ_a]`. -/
def l4ThimbleAnn1 (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | ∃ (θ φ u v : ℝ),
    q = ((circleParam θ, circleParam φ), toComplex u v) ∧
    l4ThimblePhi N a - l4ThimbleEta N ≤ φ ∧ φ ≤ l4ThimblePhi N a ∧
    l4ThimbleSigma ε_u N a ≤ u ∧ u ≤ l4ThimbleDelta ε_u N a ∧
    0 ≤ v ∧ v ≤ l4ThimbleTau ε_u N a}

/-- Horizontal slab annulus `Ann2_a` sliding `φ ∈ [0, φ_a - η_φ]` at constant `(u = σ_a, v = τ_a)`. -/
def l4ThimbleAnn2 (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  {q : twoTorus × ℂ | ∃ (θ φ : ℝ),
    q = ((circleParam θ, circleParam φ),
      toComplex (l4ThimbleSigma ε_u N a) (l4ThimbleTau ε_u N a)) ∧
    0 ≤ φ ∧ φ ≤ l4ThimblePhi N a - l4ThimbleEta N}

/-- Complete thimble-torus + connecting-annulus carrier inside `twoTorus × ℂ` for crossing `a : Fin N`. -/
def l4ThimbleCarrier (ε_u : ℝ) (N : ℕ) (a : Fin N) : Set (twoTorus × ℂ) :=
  l4ThimbleTorus ε_u N a ∪ l4ThimbleAnn1 ε_u N a ∪ l4ThimbleAnn2 ε_u N a

/-- Helper: every point of `l4ThimbleTorus ε_u N a` has `q.1.2 = circleParam φ_a`, `|q.2.re| ≤ δ_a`,
`|q.2.im| ≤ ρ_a`, and `0 < q.2.re² + q.2.im²`. -/
lemma l4ThimbleTorus_bounds {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {q : twoTorus × ℂ} (hq : q ∈ l4ThimbleTorus ε_u N a) :
    q.1.2 = circleParam (l4ThimblePhi N a) ∧
    |q.2.re| ≤ l4ThimbleDelta ε_u N a ∧
    |q.2.im| ≤ l4ThimbleRho ε_u N a ∧
    0 < q.2.re ^ 2 + q.2.im ^ 2 := by
  have hs := l4ThimbleScale_pos hε N a
  have hσ : l4ThimbleSigma ε_u N a = l4ThimbleScale ε_u N a := rfl
  have hρ : l4ThimbleRho ε_u N a = 2 * l4ThimbleScale ε_u N a := rfl
  have hδ : l4ThimbleDelta ε_u N a = 4 * l4ThimbleScale ε_u N a := rfl
  rcases hq with (hA | hC) | hB
  · rcases hA with ⟨θ, u, v, rfl, huv, _, _⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [toComplex_re]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · simp only [toComplex_im]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · simp only [toComplex_re, toComplex_im]; rw [huv, hσ]; positivity
  · rcases hC with ⟨θ, u, v, rfl, hθv, hu1, hu2, huv⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [toComplex_re]; exact abs_le.mpr ⟨hu1, hu2⟩
    · simp only [toComplex_im]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · simp only [toComplex_re, toComplex_im]; exact lt_of_lt_of_le (by rw [hσ]; positivity) huv
  · rcases hB with ⟨θ, v, rfl, hθv⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [toComplex_re]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [toComplex_im]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · simp only [toComplex_re, toComplex_im]; rw [hδ]; positivity

/-- **Box Containment (`l4ThimbleCarrier_subset_puncturedTorus_box`)**:
Every point `(p, w)` of `l4ThimbleCarrier ε_u N a` lies strictly inside
`puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u`! -/
theorem l4ThimbleCarrier_subset_puncturedTorus_box
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    l4ThimbleCarrier ε_u N a ⊆ puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u := by
  have hs := l4ThimbleScale_pos hε N a
  have hsq := l4ThimbleDelta_sq_add_tau_sq_lt hε N a
  have hφ0 : 0 < l4ThimblePhi N a - l4ThimbleEta N := l4ThimblePhi_sub_eta_pos N a
  have hφ8 : l4ThimblePhi N a ≤ 1 / 8 := l4ThimblePhi_le_eighth N a
  have hη : 0 < l4ThimbleEta N := l4ThimbleEta_pos N
  have hnorm_lt : ∀ u v : ℝ, |u| ≤ l4ThimbleDelta ε_u N a → |v| ≤ l4ThimbleTau ε_u N a →
      toComplex u v ∈ Metric.ball (0 : ℂ) ε_u := by
    intro u v hu hv
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖toComplex u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hu2 : u ^ 2 ≤ (l4ThimbleDelta ε_u N a) ^ 2 := by
      nlinarith [abs_le.mp hu]
    have hv2 : v ^ 2 ≤ (l4ThimbleTau ε_u N a) ^ 2 := by
      nlinarith [abs_le.mp hv]
    have hlt2 : ‖toComplex u v‖ ^ 2 < ε_u ^ 2 := by linarith
    nlinarith [norm_nonneg (toComplex u v)]
  intro q hq
  rcases hq with (hT | hA1) | hA2
  · have htb := l4ThimbleTorus_bounds hε N a hT
    have hρ_le_τ : l4ThimbleRho ε_u N a ≤ l4ThimbleTau ε_u N a := by
      unfold l4ThimbleRho l4ThimbleTau; linarith
    have hp : q.1 ∈ puncturedTorus := by
      rcases hT with (⟨θ, _, _, rfl, _⟩ | ⟨θ, _, _, rfl, _⟩) | ⟨θ, _, rfl, _⟩ <;>
        exact l4Thimble_mem_puncturedTorus_of_phi_le_quarter (by linarith) (by linarith)
    refine ⟨hp, ?_⟩
    have hq2 : q.2 = toComplex q.2.re q.2.im := (toComplex_pair q.2).symm
    rw [hq2]
    exact hnorm_lt q.2.re q.2.im htb.2.1 (htb.2.2.1.trans hρ_le_τ)
  · rcases hA1 with ⟨θ, φ, u, v, rfl, hφlo, hφhi, hu1, hu2, hv1, hv2⟩
    refine ⟨l4Thimble_mem_puncturedTorus_of_phi_le_quarter (by linarith) (by linarith), ?_⟩
    exact hnorm_lt u v (abs_le.mpr ⟨by unfold l4ThimbleSigma l4ThimbleDelta at *; linarith, hu2⟩)
      (abs_le.mpr ⟨by unfold l4ThimbleTau; linarith, hv2⟩)
  · rcases hA2 with ⟨θ, φ, rfl, hφlo, hφhi⟩
    refine ⟨l4Thimble_mem_puncturedTorus_of_phi_le_quarter hφlo (by linarith), ?_⟩
    exact hnorm_lt _ _
      (abs_le.mpr ⟨by unfold l4ThimbleSigma l4ThimbleDelta; linarith,
        by unfold l4ThimbleSigma l4ThimbleDelta; linarith⟩)
      (abs_le.mpr ⟨by unfold l4ThimbleTau; linarith, le_rfl⟩)

/-- **Stage-3 Surface Clearance (`l4ThimbleCarrier_disjoint_stage3`)**:
`l4ThimbleCarrier ε_u N a` is 100% disjoint from `l4ModelStage3Surf` (`w = 0`). -/
theorem l4ThimbleCarrier_disjoint_stage3
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    Disjoint (l4ThimbleCarrier ε_u N a) l4ModelStage3Surf := by
  have hs := l4ThimbleScale_pos hε N a
  rw [Set.disjoint_left]
  rintro q hq ⟨_, hw0⟩
  rcases hq with (hT | hA1) | hA2
  · have hpos := (l4ThimbleTorus_bounds hε N a hT).2.2.2
    rw [hw0] at hpos; simp at hpos
  · rcases hA1 with ⟨_, _, u, _, rfl, _, _, hu1, _, _, _⟩
    have hre := congrArg Complex.re hw0
    simp only [toComplex_re, Complex.zero_re] at hre
    unfold l4ThimbleSigma at hu1; linarith
  · rcases hA2 with ⟨_, _, rfl, _, _⟩
    have hre := congrArg Complex.re hw0
    simp only [toComplex_re, Complex.zero_re] at hre
    unfold l4ThimbleSigma at hre; linarith

/-- **`.second` Level-4 Disk Collar Clearance (`l4ThimbleCarrier_disjoint_secondDisk`)**:
`l4ThimbleCarrier ε_u N a` is 100% disjoint from `l4ModelSecondDisk` (`p.1 = 1 ∧ u ≤ 0 ∧ v = 0`). -/
theorem l4ThimbleCarrier_disjoint_secondDisk
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    Disjoint (l4ThimbleCarrier ε_u N a) l4ModelSecondDisk := by
  have hs := l4ThimbleScale_pos hε N a
  have hρ_le := l4ThimbleRho_le_div32 hε N a
  rw [Set.disjoint_left]
  rintro q hq ⟨hp1, hule, hv0⟩
  rcases hq with (((hA | hC) | hB) | hA1) | hA2
  · rcases hA with ⟨θ, u, v, rfl, huv, hθ1, hθ2⟩
    simp only [toComplex_re, toComplex_im] at hp1 hule hv0
    subst hv0
    have hrad : Real.sqrt ((l4ThimbleRho ε_u N a) ^ 2 - 0 ^ 2) = l4ThimbleRho ε_u N a := by
      rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (by unfold l4ThimbleRho; linarith)]
    rw [hrad] at hθ1 hθ2
    have hθ_pos : 0 < θ := lt_of_lt_of_le (by unfold l4ThimbleRho; linarith) hθ1
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt hθ2 (by unfold l4ThimbleRho; linarith)
    exact circleParam_ne_one_of_interior ⟨hθ_pos, hθ_lt1⟩ hp1
  · rcases hC with ⟨θ, u, v, rfl, hθv, _, _, _⟩
    simp only [toComplex_re, toComplex_im] at hp1 hule hv0
    subst hv0
    have hθ_sq : θ ^ 2 = (l4ThimbleRho ε_u N a) ^ 2 := by linarith
    have hθ_abs : |θ| = l4ThimbleRho ε_u N a := by
      have h1 : √(θ ^ 2) = √((l4ThimbleRho ε_u N a) ^ 2) := congrArg Real.sqrt hθ_sq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by unfold l4ThimbleRho; linarith)] at h1
      exact h1
    have hclose : |θ - 0| < 1 := by rw [sub_zero, hθ_abs]; linarith
    have hθ0 : θ = 0 := (circleParam_eq_of_close hclose).mp (hp1.trans circleParam_zero.symm)
    rw [hθ0, abs_zero] at hθ_abs
    unfold l4ThimbleRho at hθ_abs; linarith
  · rcases hB with ⟨_, _, rfl, _⟩
    simp only [toComplex_re] at hule
    unfold l4ThimbleDelta at hule; linarith
  · rcases hA1 with ⟨_, _, u, _, rfl, _, _, hu1, _, _, _⟩
    simp only [toComplex_re] at hule
    unfold l4ThimbleSigma at hu1; linarith
  · rcases hA2 with ⟨_, _, rfl, _, _⟩
    simp only [toComplex_re] at hule
    unfold l4ThimbleSigma at hule; linarith

/-- **`.first` Thimble Cap Collar Clearance (`l4ThimbleCarrier_disjoint_firstCap`)**:
`l4ThimbleCarrier ε_u N a` is 100% disjoint from `l4ModelFirstCap` (`p.2 = 1 ∧ 0 ≤ u ∧ v = 0`). -/
theorem l4ThimbleCarrier_disjoint_firstCap
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    Disjoint (l4ThimbleCarrier ε_u N a) l4ModelFirstCap := by
  have hs := l4ThimbleScale_pos hε N a
  have hφ0 : 0 < l4ThimblePhi N a - l4ThimbleEta N := l4ThimblePhi_sub_eta_pos N a
  have hφ8 : l4ThimblePhi N a ≤ 1 / 8 := l4ThimblePhi_le_eighth N a
  have hη : 0 < l4ThimbleEta N := l4ThimbleEta_pos N
  rw [Set.disjoint_left]
  rintro q hq ⟨hp2, _, hv0⟩
  rcases hq with (hT | hA1) | hA2
  · have hq2 := (l4ThimbleTorus_bounds hε N a hT).1
    rw [hq2] at hp2
    exact circleParam_ne_one_of_interior ⟨by linarith, by linarith⟩ hp2
  · rcases hA1 with ⟨_, φ, _, _, rfl, hφlo, hφhi, _, _, _, _⟩
    exact circleParam_ne_one_of_interior ⟨by linarith, by linarith⟩ hp2
  · rcases hA2 with ⟨_, _, rfl, _, _⟩
    simp only [toComplex_im] at hv0
    unfold l4ThimbleTau at hv0; linarith

/-- **Exact Pairwise Disjointness Across All Crossings (`l4ThimbleCarrier_pairwise_disjoint`)**:
For ANY `ε_u > 0` and ANY `N : ℕ`, the `N` thimble-torus + connecting-annulus carriers
`l4ThimbleCarrier ε_u N a` (`a : Fin N`) are **100% PAIRWISE DISJOINT**! -/
theorem l4ThimbleCarrier_pairwise_disjoint
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) :
    Pairwise (fun a b : Fin N =>
      Disjoint (l4ThimbleCarrier ε_u N a) (l4ThimbleCarrier ε_u N b)) := by
  have hlt : ∀ {a b : Fin N}, a < b →
      Disjoint (l4ThimbleCarrier ε_u N a) (l4ThimbleCarrier ε_u N b) := by
    intro a b hab
    have hτ_lt_σ : l4ThimbleTau ε_u N a < l4ThimbleSigma ε_u N b :=
      l4ThimbleTau_lt_sigma_of_lt hε hab
    have hφ_gap : l4ThimblePhi N a < l4ThimblePhi N b - l4ThimbleEta N :=
      l4ThimblePhi_lt_sub_eta_of_lt hab
    have hφa0 : 0 < l4ThimblePhi N a - l4ThimbleEta N := l4ThimblePhi_sub_eta_pos N a
    have hφb8 : l4ThimblePhi N b ≤ 1 / 8 := l4ThimblePhi_le_eighth N b
    have hη : 0 < l4ThimbleEta N := l4ThimbleEta_pos N
    have hsa := l4ThimbleScale_pos hε N a
    have hsb := l4ThimbleScale_pos hε N b
    -- Helper: `circleParam φ₁ = circleParam φ₂` with both in `[0, 1/8]` forces `φ₁ = φ₂`:
    have hcp_eq : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 / 8 → 0 ≤ y → y ≤ 1 / 8 →
        circleParam x = circleParam y → x = y := fun hx0 hx8 hy0 hy8 h =>
      (circleParam_eq_of_close (abs_lt.mpr ⟨by linarith, by linarith⟩)).mp h
    -- Helper: every point of `l4ThimbleCarrier ε_u N a` has `q.1.2 = circleParam φ` with `φ ∈ [0, φ_a]`
    -- AND `|q.2.im| ≤ τ_a`:
    have ha_bounds : ∀ q ∈ l4ThimbleCarrier ε_u N a,
        (∃ φ : ℝ, q.1.2 = circleParam φ ∧ 0 ≤ φ ∧ φ ≤ l4ThimblePhi N a) ∧
        |q.2.im| ≤ l4ThimbleTau ε_u N a := by
      intro q hq
      rcases hq with (hT | hA1) | hA2
      · have htb := l4ThimbleTorus_bounds hε N a hT
        exact ⟨⟨l4ThimblePhi N a, htb.1, by linarith, le_rfl⟩,
          htb.2.2.1.trans (by unfold l4ThimbleRho l4ThimbleTau; linarith)⟩
      · rcases hA1 with ⟨_, φ, _, v, rfl, hφlo, hφhi, _, _, hv1, hv2⟩
        exact ⟨⟨φ, rfl, by linarith, hφhi⟩, by simp only [toComplex_im]; exact abs_le.mpr ⟨by unfold l4ThimbleTau; linarith, hv2⟩⟩
      · rcases hA2 with ⟨_, φ, rfl, hφlo, hφhi⟩
        exact ⟨⟨φ, rfl, hφlo, by linarith⟩, by simp only [toComplex_im]; exact abs_le.mpr ⟨by unfold l4ThimbleTau; linarith, le_rfl⟩⟩
    rw [Set.disjoint_left]
    intro q hqa hqb
    obtain ⟨⟨φ₁, hφ1_eq, hφ1_lo, hφ1_hi⟩, hv1_le⟩ := ha_bounds q hqa
    rcases hqb with (hTb | hA1b) | hA2b
    · -- `q ∈ l4ThimbleTorus b`: `q.1.2 = circleParam φ_b`, contradicting `φ₁ ≤ φ_a < φ_b`!
      have hφ2_eq := (l4ThimbleTorus_bounds hε N b hTb).1
      have hEq := hcp_eq hφ1_lo (by linarith) (by linarith) hφb8 (hφ1_eq.symm.trans hφ2_eq)
      linarith
    · -- `q ∈ l4ThimbleAnn1 b`: `q.1.2 = circleParam φ₂` with `φ₂ ≥ φ_b - η_φ > φ_a ≥ φ₁`!
      rcases hA1b with ⟨_, φ₂, _, _, rfl, hφ2_lo, hφ2_hi, _, _, _, _⟩
      have hEq := hcp_eq hφ1_lo (by linarith) (by linarith) (by linarith) hφ1_eq.symm
      linarith
    · -- `q ∈ l4ThimbleAnn2 b`: `q.2.im = τ_b > σ_b > τ_a ≥ |q.2.im|`!
      rcases hA2b with ⟨_, _, rfl, _, _⟩
      simp only [toComplex_im] at hv1_le
      have h1 := (abs_le.mp hv1_le).2
      unfold l4ThimbleTau l4ThimbleSigma at *
      linarith
  intro a b hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- **Exact `.first` Cap Boundary Matching (`l4ThimbleAnn2_matches_firstCap_outlet`)**:
In literal OAI `TorusFactor.first.outletCoordinates`, the parallel shifted boundary circle
`θ ↦ ((1 - σ_a) • θ.val, toComplex 0 τ_a)` lands **pointwise identically** on the `φ = 0` seam
of `l4ThimbleAnn2 ε_u N a`! -/
theorem l4ThimbleAnn2_matches_firstCap_outlet
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) (θ : unitCircle) :
    TorusFactor.first.outletCoordinates
        ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)) =
      ((θ, 1), toComplex (l4ThimbleSigma ε_u N a) (l4ThimbleTau ε_u N a)) ∧
    TorusFactor.first.outletCoordinates
        ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)) ∈
      l4ThimbleAnn2 ε_u N a := by
  have hs := l4ThimbleScale_pos hε N a
  have hσ_lt1 : l4ThimbleSigma ε_u N a < 1 := by
    have h1 := l4ThimbleScale_le_div16 hε N a
    have h2 : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
    unfold l4ThimbleSigma; linarith
  have h1m_pos : 0 < 1 - l4ThimbleSigma ε_u N a := by linarith
  have hnorm : ‖(1 - l4ThimbleSigma ε_u N a) • θ.val‖ = 1 - l4ThimbleSigma ε_u N a := by
    rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
  have hrad : radialDirection ((1 - l4ThimbleSigma ε_u N a) • θ.val) = θ := by
    rw [radialDirection_smul h1m_pos, radialDirection_at]
  have hEq : TorusFactor.first.outletCoordinates
      ((1 - l4ThimbleSigma ε_u N a) • θ.val, toComplex 0 (l4ThimbleTau ε_u N a)) =
      ((θ, 1), toComplex (l4ThimbleSigma ε_u N a) (l4ThimbleTau ε_u N a)) := by
    simp only [TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance,
      id_eq, toComplex_re, toComplex_im, circleParam_zero, hrad, hnorm, sub_sub_cancel]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  obtain ⟨t, ht⟩ := circleParam_surj θ
  refine ⟨t, 0, ?_, le_rfl, (l4ThimblePhi_sub_eta_pos N a).le⟩
  rw [ht, circleParam_zero]

/-- **Exact `.second` Meridian Boundary Matching (`l4ThimbleTorus_meridian_matches_secondDisk`)**:
In literal OAI `TorusFactor.second.outletCoordinates`, the meridian circle of radius `ρ_a` around
the `.second` Level-4 disk collar point `z = (1 - δ_a) • circleParam φ_a` (i.e. `u = -δ_a, θ² + v² = ρ_a²`)
lands **pointwise identically** on the outer attaching rim of `l4ThimbleCylC ε_u N a ⊆ l4ThimbleTorus ε_u N a`! -/
theorem l4ThimbleTorus_meridian_matches_secondDisk
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) (s : ℝ) :
    let θ := l4ThimbleRho ε_u N a * Real.cos s
    let v := l4ThimbleRho ε_u N a * Real.sin s
    let z : ℂ := (1 - l4ThimbleDelta ε_u N a) • (circleParam (l4ThimblePhi N a)).val
    TorusFactor.second.outletCoordinates (z, toComplex θ v) =
      ((circleParam θ, circleParam (l4ThimblePhi N a)), toComplex (-(l4ThimbleDelta ε_u N a)) v) ∧
    TorusFactor.second.outletCoordinates (z, toComplex θ v) ∈ l4ThimbleTorus ε_u N a := by
  intro θ v z
  have hs := l4ThimbleScale_pos hε N a
  have hδ_lt1 : l4ThimbleDelta ε_u N a < 1 := by
    have h1 := l4ThimbleScale_le_div16 hε N a
    have h2 : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
    unfold l4ThimbleDelta; linarith
  have h1m_pos : 0 < 1 - l4ThimbleDelta ε_u N a := by linarith
  have hnorm : ‖z‖ = 1 - l4ThimbleDelta ε_u N a := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
  have hrad : radialDirection z = circleParam (l4ThimblePhi N a) := by
    dsimp only [z]
    rw [radialDirection_smul h1m_pos, radialDirection_at]
  have hEq : TorusFactor.second.outletCoordinates (z, toComplex θ v) =
      ((circleParam θ, circleParam (l4ThimblePhi N a)), toComplex (-(l4ThimbleDelta ε_u N a)) v) := by
    simp only [TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance,
      Prod.swap, toComplex_re, toComplex_im, hrad, hnorm, sub_sub_cancel]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  left; right
  refine ⟨θ, -(l4ThimbleDelta ε_u N a), v, rfl, ?_, le_rfl, by unfold l4ThimbleDelta; linarith, ?_⟩
  · dsimp only [θ, v]
    calc (l4ThimbleRho ε_u N a * Real.cos s) ^ 2 + (l4ThimbleRho ε_u N a * Real.sin s) ^ 2
        = (l4ThimbleRho ε_u N a) ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
      _ = (l4ThimbleRho ε_u N a) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · unfold l4ThimbleSigma l4ThimbleDelta
    nlinarith [sq_nonneg v]

end ThimbleTorusGeometry

/-! ## Section 3 — Free `.second` Meridian `HasNullFrameLoop` & Shifted `.first` Thimble Disks -/

section FreeMeridianAndShiftedCaps

/-- Flat affine chart around the uncapped `.second` meridian `c_{1, a} = μ_{Σ₃}` in angular-normal
`complexTwoSpace = ℂ × ℂ` coordinates:
`(z, w) ↦ (toComplex (θ₀ + w.re) (φ₀ + w.im), σ • z)`!
Its zero-slice `w = 0, ‖z‖ = 1` is literally the meridian circle `((θ₀, φ₀), σ • z)` of `Σ₃`, and
its differential is constant linear invertible — giving literal `HasNullFrameLoop`! -/
def l4ThimbleFreeMeridianChart (θ₀ φ₀ σ : ℝ) : ambientSelfMap :=
  fun p => (toComplex (θ₀ + p.2.re) (φ₀ + p.2.im), σ • p.1)

def l4ThimbleFreeMeridianChartInv (θ₀ φ₀ σ : ℝ) : ambientSelfMap :=
  fun q => (σ⁻¹ • q.2, toComplex (q.1.re - θ₀) (q.1.im - φ₀))

lemma l4ThimbleFreeMeridianChart_left (θ₀ φ₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (p : complexTwoSpace) :
    l4ThimbleFreeMeridianChartInv θ₀ φ₀ σ (l4ThimbleFreeMeridianChart θ₀ φ₀ σ p) = p := by
  apply Prod.ext
  · dsimp only [l4ThimbleFreeMeridianChartInv, l4ThimbleFreeMeridianChart]
    rw [smul_smul, inv_mul_cancel₀ hσ, one_smul]
  · apply Complex.ext <;> simp [l4ThimbleFreeMeridianChartInv, l4ThimbleFreeMeridianChart]

lemma l4ThimbleFreeMeridianChart_right (θ₀ φ₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (q : complexTwoSpace) :
    l4ThimbleFreeMeridianChart θ₀ φ₀ σ (l4ThimbleFreeMeridianChartInv θ₀ φ₀ σ q) = q := by
  apply Prod.ext
  · apply Complex.ext <;> simp [l4ThimbleFreeMeridianChartInv, l4ThimbleFreeMeridianChart]
  · dsimp only [l4ThimbleFreeMeridianChartInv, l4ThimbleFreeMeridianChart]
    rw [smul_smul, mul_inv_cancel₀ hσ, one_smul]

lemma contDiff_l4ThimbleFreeMeridianChart (θ₀ φ₀ σ : ℝ) :
    ContDiff ℝ ∞ (l4ThimbleFreeMeridianChart θ₀ φ₀ σ) := by
  have h1 : ContDiff ℝ ∞ (fun p : complexTwoSpace => toComplex (θ₀ + p.2.re) (φ₀ + p.2.im)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_snd)).prodMk
        (contDiff_const.add (Complex.imCLM.contDiff.comp contDiff_snd)))
  exact h1.prodMk (contDiff_fst.const_smul σ)

lemma contDiff_l4ThimbleFreeMeridianChartInv (θ₀ φ₀ σ : ℝ) :
    ContDiff ℝ ∞ (l4ThimbleFreeMeridianChartInv θ₀ φ₀ σ) := by
  have h2 : ContDiff ℝ ∞ (fun q : complexTwoSpace => toComplex (q.1.re - θ₀) (q.1.im - φ₀)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (((Complex.reCLM.contDiff.comp contDiff_fst).sub contDiff_const).prodMk
        ((Complex.imCLM.contDiff.comp contDiff_fst).sub contDiff_const))
  exact (contDiff_snd.const_smul σ⁻¹).prodMk h2

lemma isDiffeomorphism_l4ThimbleFreeMeridianChart (θ₀ φ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsDiffeomorphism (l4ThimbleFreeMeridianChart θ₀ φ₀ σ) := by
  refine ⟨fun x => ?_,
    Function.LeftInverse.injective (l4ThimbleFreeMeridianChart_left θ₀ φ₀ hσ.ne'),
    Function.RightInverse.surjective (l4ThimbleFreeMeridianChart_right θ₀ φ₀ hσ.ne')⟩
  exact InverseGerms.localDiffeoAt (g := l4ThimbleFreeMeridianChartInv θ₀ φ₀ σ)
    ⟨⟨SmoothAt.of_contDiff (contDiff_l4ThimbleFreeMeridianChart θ₀ φ₀ σ),
      SmoothAt.of_contDiff (contDiff_l4ThimbleFreeMeridianChartInv θ₀ φ₀ σ),
      Filter.Eventually.of_forall (l4ThimbleFreeMeridianChart_left θ₀ φ₀ hσ.ne')⟩,
     Filter.Eventually.of_forall (l4ThimbleFreeMeridianChart_right θ₀ φ₀ hσ.ne')⟩

/-- **Literal `HasNullFrameLoop` on the Free `.second` Meridian (`l4ThimbleFreeMeridianChart_hasNullFrameLoop`)**:
Every uncapped `.second` meridian `c_{1, a} = μ_{Σ₃}` of the Thimble-Torus model has exact
`HasNullFrameLoop` (`0 ∈ π₁(SO(4))`), proved directly via `FramedDisk.nullFrameLoop`! -/
theorem l4ThimbleFreeMeridianChart_hasNullFrameLoop (θ₀ φ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasNullFrameLoop (l4ThimbleFreeMeridianChart θ₀ φ₀ σ) := by
  have hD : FramedDisk (l4ThimbleFreeMeridianChart θ₀ φ₀ σ) Set.univ :=
    ⟨fun x _ => (isDiffeomorphism_l4ThimbleFreeMeridianChart θ₀ φ₀ hσ).localDiffeoAt x,
      fun _ _ => trivial⟩
  exact hD.nullFrameLoop

/-- **Pairwise-Disjoint Shifted `.first` Embedded Thimble Disks (`l4ThimbleShiftedFirstCap_pairwise_disjoint`)**:
For ANY embedded framed `.first` thimble cap chart `Ψ : complexTwoSpace → M` injective on
`closedUnitDisk ×ˢ Metric.ball (0 : ℂ) ε_u`, the `N` parallel shifted disks
`Δ_a := Ψ '' {p | ‖p.1‖ ≤ 1 - σ_a ∧ p.2 = toComplex 0 τ_a}` (`a : Fin N`) are:
1. 100% disjoint from the original `.first` thimble cap `Ψ '' zeroSlice closedUnitDisk`,
2. 100% pairwise disjoint across ALL `a ≠ b : Fin N`, AND
3. individually embedded (`InjOn (fun z => Ψ (z, toComplex 0 τ_a)) (closedBall 0 (1 - σ_a))`)! -/
theorem l4ThimbleShiftedFirstCap_pairwise_disjoint
    {M : Type*} {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ)
    (Ψ : complexTwoSpace → M)
    (hΨ_inj : Set.InjOn Ψ (closedUnitDisk ×ˢ Metric.ball (0 : ℂ) ε_u)) :
    let Δ (a : Fin N) : Set M :=
      (fun z : ℂ => Ψ (z, toComplex 0 (l4ThimbleTau ε_u N a))) ''
        Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a)
    (∀ a : Fin N, Disjoint (Δ a) (Ψ '' zeroSlice closedUnitDisk)) ∧
    Pairwise (fun a b : Fin N => Disjoint (Δ a) (Δ b)) ∧
    (∀ a : Fin N, Set.InjOn (fun z : ℂ => Ψ (z, toComplex 0 (l4ThimbleTau ε_u N a)))
      (Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a))) := by
  intro Δ
  have hτ_ball : ∀ a : Fin N, toComplex 0 (l4ThimbleTau ε_u N a) ∈ Metric.ball (0 : ℂ) ε_u := by
    intro a
    rw [Metric.mem_ball, dist_zero_right]
    have hlt := l4ThimbleTau_lt_min hε N a
    have hpos : 0 < l4ThimbleTau ε_u N a := by
      unfold l4ThimbleTau; linarith [l4ThimbleScale_pos hε N a]
    have hn : ‖toComplex 0 (l4ThimbleTau ε_u N a)‖ = l4ThimbleTau ε_u N a := by
      have hsq : ‖toComplex 0 (l4ThimbleTau ε_u N a)‖ ^ 2 = (l4ThimbleTau ε_u N a) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      nlinarith [norm_nonneg (toComplex 0 (l4ThimbleTau ε_u N a))]
    rw [hn]
    exact hlt.trans_le (min_le_left _ _)
  have hdisk_sub : ∀ a : Fin N, Metric.closedBall (0 : ℂ) (1 - l4ThimbleSigma ε_u N a) ⊆ closedUnitDisk := by
    intro a z hz
    rw [mem_closedUnitDisk_iff]
    have hσ : 0 < l4ThimbleSigma ε_u N a := l4ThimbleScale_pos hε N a
    have hz' : ‖z‖ ≤ 1 - l4ThimbleSigma ε_u N a := by simpa [Metric.mem_closedBall] using hz
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨⟨z₂, w₂⟩, ⟨hz₂, hw₂⟩, heq⟩
    have hEq := hΨ_inj ⟨hdisk_sub a hz₁, hτ_ball a⟩
      ⟨hz₂, by rw [show w₂ = 0 from hw₂]; exact Metric.mem_ball_self hε⟩ heq.symm
    have him := congrArg (fun p : complexTwoSpace => p.2.im) hEq
    simp only [toComplex_im, show w₂ = 0 from hw₂, Complex.zero_im] at him
    unfold l4ThimbleTau at him
    linarith [l4ThimbleScale_pos hε N a]
  · intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hEq := hΨ_inj ⟨hdisk_sub a hz₁, hτ_ball a⟩ ⟨hdisk_sub b hz₂, hτ_ball b⟩ heq.symm
    have him := congrArg (fun p : complexTwoSpace => p.2.im) hEq
    simp only [toComplex_im] at him
    rcases lt_or_gt_of_ne hab with h | h
    · have h1 := l4ThimbleTau_lt_sigma_of_lt hε h
      have hsb := l4ThimbleScale_pos hε N b
      unfold l4ThimbleTau l4ThimbleSigma at *; linarith
    · have h1 := l4ThimbleTau_lt_sigma_of_lt hε h
      have hsa := l4ThimbleScale_pos hε N a
      unfold l4ThimbleTau l4ThimbleSigma at *; linarith
  · intro a z₁ hz₁ z₂ hz₂ heq
    have hEq := hΨ_inj ⟨hdisk_sub a hz₁, hτ_ball a⟩ ⟨hdisk_sub a hz₂, hτ_ball a⟩ heq
    exact congrArg Prod.fst hEq

end FreeMeridianAndShiftedCaps

/-! ## Section 4 — Disjoint Embedded Straight-Line Guide Arcs in `ClosedD2` -/

section DisjointGuideArcs

/-- Planar rotation of `Euc2` by angle `α`. -/
def l4RotEuc2 (α : ℝ) (u : Euc2) : Euc2 :=
  mkEuc2 (Real.cos α * u 0 - Real.sin α * u 1) (Real.sin α * u 0 + Real.cos α * u 1)

lemma l4RotEuc2_norm (α : ℝ) (u : Euc2) : ‖l4RotEuc2 α u‖ = ‖u‖ := by
  have hsq : ‖l4RotEuc2 α u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [l4RotEuc2, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    calc (Real.cos α * u 0 - Real.sin α * u 1) ^ 2 + (Real.sin α * u 0 + Real.cos α * u 1) ^ 2
        = (Real.cos α ^ 2 + Real.sin α ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = u 0 ^ 2 + u 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  nlinarith [norm_nonneg (l4RotEuc2 α u), norm_nonneg u]

lemma l4RotEuc2_inv_left (α : ℝ) (u : Euc2) : l4RotEuc2 (-α) (l4RotEuc2 α u) = u := by
  apply PiLp.ext; intro i; fin_cases i
  · simp only [l4RotEuc2, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_neg, Real.sin_neg]
    calc Real.cos α * (Real.cos α * u 0 - Real.sin α * u 1) -
            -Real.sin α * (Real.sin α * u 0 + Real.cos α * u 1)
        = (Real.cos α ^ 2 + Real.sin α ^ 2) * u 0 := by ring
      _ = u 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  · simp only [l4RotEuc2, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_neg, Real.sin_neg]
    calc -Real.sin α * (Real.cos α * u 0 - Real.sin α * u 1) +
            Real.cos α * (Real.sin α * u 0 + Real.cos α * u 1)
        = (Real.cos α ^ 2 + Real.sin α ^ 2) * u 1 := by ring
      _ = u 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]

lemma l4RotEuc2_inj (α : ℝ) : Function.Injective (l4RotEuc2 α) :=
  Function.LeftInverse.injective (l4RotEuc2_inv_left α)

lemma contDiff_l4RotEuc2 (α : ℝ) : ContDiff ℝ ∞ (l4RotEuc2 α) := by
  have h0 : ContDiff ℝ ∞ (fun u : Euc2 => u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : Euc2 => u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hpair : ContDiff ℝ ∞ (fun u : Euc2 =>
      ![Real.cos α * u 0 - Real.sin α * u 1, Real.sin α * u 0 + Real.cos α * u 1]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiff_const.mul h0).sub (contDiff_const.mul h1)
    · exact (contDiff_const.mul h0).add (contDiff_const.mul h1)
  exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp hpair

/-- **Generic Rotation Separating First Coordinates of a Finite Point Set**:
For ANY finite set `F ⊂ Euc2`, there exists `α ∈ ℝ` such that `u ↦ (l4RotEuc2 α u) 0` is
strictly injective on `F`! -/
lemma l4Thimble_exists_separating_rotation {F : Set Euc2} (hF : F.Finite) :
    ∃ α : ℝ, Set.InjOn (fun u : Euc2 => (l4RotEuc2 α u) 0) F := by
  -- For each distinct pair `(p, q) ∈ F × F`, `(l4RotEuc2 α p) 0 = (l4RotEuc2 α q) 0` iff
  -- `cos α * (p 0 - q 0) = sin α * (p 1 - q 1)`; on `(0, π/2)`, `tan α = (p 0 - q 0)/(p 1 - q 1)`
  -- has at most ONE solution per pair!
  let bad : Set ℝ := ⋃ (p ∈ F) (q ∈ F),
    if p = q then ∅
    else if p 1 = q 1 then ∅
    else {Real.arctan ((p 0 - q 0) / (p 1 - q 1))}
  have hbad_fin : bad.Finite := by
    refine hF.biUnion fun p _ => hF.biUnion fun q _ => ?_
    split_ifs <;> simp
  have hinf : (Set.Ioo (0 : ℝ) (Real.pi / 2)).Infinite :=
    Set.Ioo_infinite (by linarith [Real.pi_pos])
  obtain ⟨α, hα_Ioo, hα_nbad⟩ := (hinf.sdiff hbad_fin).nonempty
  refine ⟨α, fun p hp q hq heq => ?_⟩
  by_contra hne
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_Ioo.1, Real.pi_pos], hα_Ioo.2⟩
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_Ioo.1 (by linarith [hα_Ioo.2, Real.pi_pos])
  have heq' : Real.cos α * (p 0 - q 0) = Real.sin α * (p 1 - q 1) := by
    simp only [l4RotEuc2, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero] at heq
    linarith
  by_cases h1 : p 1 = q 1
  · rw [h1, sub_self, mul_zero] at heq'
    have h0 : p 0 = q 0 := sub_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left hcos_pos.ne')
    exact hne (by apply PiLp.ext; intro i; fin_cases i <;> assumption)
  · have hsub1 : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have htan : Real.tan α = (p 0 - q 0) / (p 1 - q 1) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_pos.ne' hsub1]
      linarith
    have hα_eq : α = Real.arctan ((p 0 - q 0) / (p 1 - q 1)) := by
      rw [← htan, Real.arctan_tan (by linarith [hα_Ioo.1, Real.pi_pos]) hα_Ioo.2]
    apply hα_nbad
    refine mem_iUnion₂.mpr ⟨p, hp, mem_iUnion₂.mpr ⟨q, hq, ?_⟩⟩
    simp only [hne, h1, ↓reduceIte]
    exact hα_eq

/-- **Disjoint Embedded Straight-Line Guide Arcs in `ClosedD2` (`l4Thimble_disjoint_guideArcs_in_disk`)**:
Given ANY finite set `F ⊂ OpenD2` of crossing/double points inside the open unit 2-disk and ANY
subset `S ⊆ F`, produces a family of `C^∞` embedded straight-line guide arcs `β : S → ℝ → Euc2`
such that:
1. `β p 0 = p.1` and `‖β p 1‖ = 1` (`β p 1 ∈ BoundaryS1`),
2. `∀ t ∈ [0, 1), ‖β p t‖ < 1` (stays strictly inside `OpenD2` until `t = 1`),
3. `Injective (β p)` and `ContDiff ℝ ∞ (β p)` with nonvanishing velocity,
4. **Pairwise disjointness**: `p₁ ≠ p₂ → Disjoint (β p₁ '' [0, 1]) (β p₂ '' [0, 1])`, AND
5. **Avoidance of all other points of `F`**: `∀ q ∈ F, q ≠ p.1 → q ∉ β p '' [0, 1]`! -/
theorem l4Thimble_disjoint_guideArcs_in_disk
    {F S : Set Euc2} (hF_fin : F.Finite) (hF_open : F ⊆ OpenD2) (hSF : S ⊆ F) :
    ∃ β : S → ℝ → Euc2,
      (∀ p : S, ContDiff ℝ ∞ (β p)) ∧
      (∀ p : S, Function.Injective (β p)) ∧
      (∀ p : S, β p 0 = p.1) ∧
      (∀ p : S, ‖β p 1‖ = 1) ∧
      (∀ (p : S) (t : ℝ), 0 ≤ t → t < 1 → ‖β p t‖ < 1) ∧
      Pairwise (fun p₁ p₂ : S => Disjoint (β p₁ '' Set.Icc 0 1) (β p₂ '' Set.Icc 0 1)) ∧
      (∀ (p : S) (q : Euc2), q ∈ F → q ≠ p.1 → q ∉ β p '' Set.Icc 0 1) := by
  obtain ⟨α, hα_inj⟩ := l4Thimble_exists_separating_rotation hF_fin
  -- For each `p ∈ S`, let `r_p := l4RotEuc2 α p.1`. Since `‖r_p‖ < 1`, `(r_p 0)² + (r_p 1)² < 1`,
  -- so `r_p 1 < √(1 - (r_p 0)²)`. Shoot straight up in rotated coordinates and rotate back by `-α`!
  let yTop (u : Euc2) : ℝ := Real.sqrt (1 - (l4RotEuc2 α u 0) ^ 2)
  let β : S → ℝ → Euc2 := fun p t =>
    l4RotEuc2 (-α) (mkEuc2 (l4RotEuc2 α p.1 0)
      ((1 - t) * l4RotEuc2 α p.1 1 + t * yTop p.1))
  have hlt1 : ∀ u ∈ F, (l4RotEuc2 α u 0) ^ 2 + (l4RotEuc2 α u 1) ^ 2 < 1 := by
    intro u hu
    have hn : ‖l4RotEuc2 α u‖ < 1 := by
      rw [l4RotEuc2_norm]; exact mem_ball_zero_iff.mp (hF_open hu)
    have hsq : ‖l4RotEuc2 α u‖ ^ 2 = (l4RotEuc2 α u 0) ^ 2 + (l4RotEuc2 α u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (l4RotEuc2 α u)]
  have hy_lt : ∀ u ∈ F, l4RotEuc2 α u 1 < yTop u := by
    intro u hu
    have h1 := hlt1 u hu
    have hsq : (l4RotEuc2 α u 1) ^ 2 < 1 - (l4RotEuc2 α u 0) ^ 2 := by linarith
    have hnn : 0 ≤ 1 - (l4RotEuc2 α u 0) ^ 2 := by nlinarith [sq_nonneg (l4RotEuc2 α u 1)]
    have hysq : (yTop u) ^ 2 = 1 - (l4RotEuc2 α u 0) ^ 2 := Real.sq_sqrt hnn
    have hyn : 0 ≤ yTop u := Real.sqrt_nonneg _
    nlinarith
  have hrot_fst : ∀ (p : S) (t : ℝ), l4RotEuc2 α (β p t) 0 = l4RotEuc2 α p.1 0 := by
    intro p t
    dsimp only [β]
    have hcancel : l4RotEuc2 α (l4RotEuc2 (-α) (mkEuc2 (l4RotEuc2 α p.1 0)
        ((1 - t) * l4RotEuc2 α p.1 1 + t * yTop p.1))) =
        mkEuc2 (l4RotEuc2 α p.1 0) ((1 - t) * l4RotEuc2 α p.1 1 + t * yTop p.1) := by
      simpa [neg_neg] using l4RotEuc2_inv_left (-α)
        (mkEuc2 (l4RotEuc2 α p.1 0) ((1 - t) * l4RotEuc2 α p.1 1 + t * yTop p.1))
    rw [hcancel]; simp [mkEuc2]
  refine ⟨β, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have hlin : ContDiff ℝ ∞ (fun t : ℝ =>
        mkEuc2 (l4RotEuc2 α p.1 0) ((1 - t) * l4RotEuc2 α p.1 1 + t * yTop p.1)) := by
      refine ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp
        (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiff_const
      · exact ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
    exact (contDiff_l4RotEuc2 (-α)).comp hlin
  · intro p t₁ t₂ heq
    have h1 := l4RotEuc2_inj (-α) heq
    have h2 := congrArg (fun u : Euc2 => u 1) h1
    simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
    have hgap : 0 < yTop p.1 - l4RotEuc2 α p.1 1 := sub_pos.mpr (hy_lt p.1 (hSF p.2))
    nlinarith
  · intro p
    dsimp only [β]
    have hpt : mkEuc2 (l4RotEuc2 α p.1 0)
        ((1 - (0 : ℝ)) * l4RotEuc2 α p.1 1 + (0 : ℝ) * yTop p.1) = l4RotEuc2 α p.1 := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
    rw [hpt, l4RotEuc2_inv_left]
  · intro p
    dsimp only [β]
    rw [l4RotEuc2_norm]
    have h1 := hlt1 p.1 (hSF p.2)
    have hnn : 0 ≤ 1 - (l4RotEuc2 α p.1 0) ^ 2 := by nlinarith [sq_nonneg (l4RotEuc2 α p.1 1)]
    have hsq : ‖mkEuc2 (l4RotEuc2 α p.1 0) ((1 - (1 : ℝ)) * l4RotEuc2 α p.1 1 + (1 : ℝ) * yTop p.1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, sub_self, zero_mul, one_mul, zero_add]
      rw [Real.sq_sqrt hnn]; ring
    nlinarith [norm_nonneg (mkEuc2 (l4RotEuc2 α p.1 0) ((1 - (1 : ℝ)) * l4RotEuc2 α p.1 1 + (1 : ℝ) * yTop p.1))]
  · intro p t ht0 ht1
    dsimp only [β]
    rw [l4RotEuc2_norm]
    have h1 := hlt1 p.1 (hSF p.2)
    have hnn : 0 ≤ 1 - (l4RotEuc2 α p.1 0) ^ 2 := by nlinarith [sq_nonneg (l4RotEuc2 α p.1 1)]
    have hysq : (yTop p.1) ^ 2 = 1 - (l4RotEuc2 α p.1 0) ^ 2 := Real.sq_sqrt hnn
    have hylt := hy_lt p.1 (hSF p.2)
    have hyneg : -(yTop p.1) < l4RotEuc2 α p.1 1 := by nlinarith [Real.sqrt_nonneg (1 - (l4RotEuc2 α p.1 0) ^ 2)]
    set y : ℝ := (1 - t) * l4RotEuc2 α p.1 1 + t * yTop p.1
    have hy_upper : y < yTop p.1 := by nlinarith
    have hy_lower : -(yTop p.1) < y := by nlinarith
    have hsq_lt : (l4RotEuc2 α p.1 0) ^ 2 + y ^ 2 < 1 := by nlinarith
    have hn_sq : ‖mkEuc2 (l4RotEuc2 α p.1 0) y‖ ^ 2 = (l4RotEuc2 α p.1 0) ^ 2 + y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (mkEuc2 (l4RotEuc2 α p.1 0) y)]
  · intro p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
    have hfst : l4RotEuc2 α p₁.1 0 = l4RotEuc2 α p₂.1 0 := by
      rw [← hrot_fst p₁ t₁, ← hrot_fst p₂ t₂, heq]
    exact hne (Subtype.ext (hα_inj (hSF p₁.2) (hSF p₂.2) hfst))
  · intro p q hqF hqp ⟨t, _, heq⟩
    have hfst : l4RotEuc2 α p.1 0 = l4RotEuc2 α q 0 := by
      rw [← hrot_fst p t, heq]
    exact hqp (hα_inj (hSF p.2) hqF hfst).symm

end DisjointGuideArcs

#print axioms l4ThimbleCarrier_subset_puncturedTorus_box
#print axioms l4ThimbleCarrier_disjoint_stage3
#print axioms l4ThimbleCarrier_disjoint_secondDisk
#print axioms l4ThimbleCarrier_disjoint_firstCap
#print axioms l4ThimbleCarrier_pairwise_disjoint
#print axioms l4ThimbleAnn2_matches_firstCap_outlet
#print axioms l4ThimbleTorus_meridian_matches_secondDisk
#print axioms l4ThimbleFreeMeridianChart_hasNullFrameLoop
#print axioms l4ThimbleShiftedFirstCap_pairwise_disjoint
#print axioms l4Thimble_disjoint_guideArcs_in_disk

end Poincare4DModern.Core
