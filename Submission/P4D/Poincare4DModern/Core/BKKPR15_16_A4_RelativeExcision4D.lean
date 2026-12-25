import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4RelativeCollarExcision4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Explicit Model Strong Deformation Retraction & `P1ARelativeCollarExcision` Builder

In `BKKPR15_16Stage4PiecePrepared4D`, P1A replaced the contradictory `C.center`/`C.ray`
certificate with `P1ARelativeCollarExcision`. Here we prove that `P1ARelativeCollarExcision`
is realized by an explicit two-step strong deformation retraction of the closed outer Whitney
collar `B ≅ S¹ × [-1, 1]³` minus the two intersecting sheets `Sheet₀ ∪ Sheet₁` onto
`∂B \ (Sheet₀ ∪ Sheet₁)`:

1. Split `S¹ × [-1, 1]³` along the two 3-cubes `H₊ = {(0, 1)} × [-1, 1]³` and
   `H₋ = {(0, -1)} × [-1, 1]³` into two 4-cubes `R` (`c ≥ 0`) and `L` (`c ≤ 0`), each
   containing one intersection point `(±1, 0, 0, 0, 0)` of `Sheet₀` and `Sheet₁`.
   Because `Sheet₀` and `Sheet₁` are positive cones from `(s, v) = (0, 0)` in each 4-cube,
   radial scaling `(s, v) ↦ (s, v) / max(|s|, ‖v‖_∞)` retracts `B \ A` continuously onto
   `(∂B ∪ H₊ ∪ H₋) \ A` while fixing `∂B ∪ H₊ ∪ H₋` pointwise.
2. On `H₊` (resp. `H₋`), `A` is just the single coordinate axis `{v₀ = 0, v₁ = 0}`
   (resp. `{v₂ = 0, v₁ = 0}`). Radial projection from `(-1, 0)` in the `(r, z)` rectangle
   retracts `H₊ \ A` and `H₋ \ A` continuously onto `∂H₊ \ A` and `∂H₋ \ A` while fixing
   the boundary pointwise.
3. Composing with a radial collar push on `{1 ≤ ‖v‖_∞ ≤ 1 + 2ε}` (preserving the radially
   invariant exterior sheets) yields `P1ARelativeCollarExcision` for any locally finite,
   pairwise disjoint, controlled family of model collar charts.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop

section ModelCubeRetraction

/-- The `ℓ^∞` box norm on `Euc 3`. -/
def a4CubeNorm (v : Euc 3) : ℝ :=
  max (max |v 0| |v 1|) |v 2|

lemma a4CubeNorm_nonneg (v : Euc 3) : 0 ≤ a4CubeNorm v :=
  le_trans (abs_nonneg (v 2)) (le_max_right _ _)

lemma a4CubeNorm_continuous : Continuous a4CubeNorm := by
  unfold a4CubeNorm
  have h0 : Continuous (fun v : Euc 3 => |v 0|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have h1 : Continuous (fun v : Euc 3 => |v 1|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have h2 : Continuous (fun v : Euc 3 => |v 2|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  exact (h0.max h1).max h2

lemma a4CubeNorm_smul {c : ℝ} (hc : 0 ≤ c) (v : Euc 3) :
    a4CubeNorm (c • v) = c * a4CubeNorm v := by
  unfold a4CubeNorm
  have hcoord : ∀ i : Fin 3, |(c • v) i| = c * |v i| := fun i => by
    change |c * v i| = c * |v i|
    rw [abs_mul, abs_of_nonneg hc]
  rw [hcoord 0, hcoord 1, hcoord 2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

lemma a4CubeNorm_eq_zero_iff (v : Euc 3) : a4CubeNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h0 : |v 0| = 0 :=
      le_antisymm ((le_max_left _ _).trans ((le_max_left _ _).trans h.le)) (abs_nonneg _)
    have h1 : |v 1| = 0 :=
      le_antisymm ((le_max_right _ _).trans ((le_max_left _ _).trans h.le)) (abs_nonneg _)
    have h2 : |v 2| = 0 :=
      le_antisymm ((le_max_right _ _).trans h.le) (abs_nonneg _)
    ext i
    fin_cases i
    · exact abs_eq_zero.mp h0
    · exact abs_eq_zero.mp h1
    · exact abs_eq_zero.mp h2
  · rintro rfl
    simp [a4CubeNorm]

lemma a4CubeNorm_le_iff {v : Euc 3} {R : ℝ} :
    a4CubeNorm v ≤ R ↔ |v 0| ≤ R ∧ |v 1| ≤ R ∧ |v 2| ≤ R := by
  unfold a4CubeNorm
  simp [and_assoc]

/-- Closed solid torus `S¹ × [-R, R]³` in `BoundaryS1 × Euc 3`. -/
def a4CubeBox (R : ℝ) : Set (BoundaryS1 × Euc 3) :=
  {p | a4CubeNorm p.2 ≤ R}

/-- Open solid torus `S¹ × (-R, R)³` in `BoundaryS1 × Euc 3`. -/
def a4CubeOpen (R : ℝ) : Set (BoundaryS1 × Euc 3) :=
  {p | a4CubeNorm p.2 < R}

/-- Boundary `S¹ × ∂([-1, 1]³)` of the unit solid torus `a4CubeBox 1`. -/
def a4CubeBoundary : Set (BoundaryS1 × Euc 3) :=
  {p | a4CubeNorm p.2 = 1}

lemma isCompact_a4CubeBox (R : ℝ) : IsCompact (a4CubeBox R) := by
  have hS1 : CompactSpace BoundaryS1 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let B3 : Set (Euc 3) := {v | a4CubeNorm v ≤ R}
  have hB3_closed : IsClosed B3 := isClosed_le a4CubeNorm_continuous continuous_const
  have hB3_sub : B3 ⊆ Metric.closedBall (0 : Euc 3) (2 * max R 0) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    have hR : 0 ≤ R := (a4CubeNorm_nonneg v).trans hv
    have h0 : |v 0| ≤ R := (a4CubeNorm_le_iff.mp hv).1
    have h1 : |v 1| ≤ R := (a4CubeNorm_le_iff.mp hv).2.1
    have h2 : |v 2| ≤ R := (a4CubeNorm_le_iff.mp hv).2.2
    have hsq : ‖v‖ ^ 2 ≤ (2 * max R 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hmax : max R 0 = R := max_eq_left hR
      rw [hmax]
      have h0s : (v 0) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 0)]
      have h1s : (v 1) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
      have h2s : (v 2) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 2)]
      nlinarith [sq_nonneg R]
    nlinarith [norm_nonneg v, le_max_right R (0 : ℝ)]
  have hB3_cpt : IsCompact B3 := (isCompact_closedBall _ _).of_isClosed_subset hB3_closed hB3_sub
  have hEq : a4CubeBox R = (Set.univ : Set BoundaryS1) ×ˢ B3 := by
    ext p; simp [a4CubeBox, B3]
  rw [hEq]
  exact isCompact_univ.prod hB3_cpt

lemma isOpen_a4CubeOpen (R : ℝ) : IsOpen (a4CubeOpen R) :=
  isOpen_lt (a4CubeNorm_continuous.comp continuous_snd) continuous_const

/-- First model sheet in `S¹ × ℝ³`: passes through `H₊` (`s = 1`), meets `Sheet₁` at
`(±1, 0, 0, 0, 0)`, avoids `H₋` (`s = -1`), is a positive cone inside `a4CubeBox 1`,
and is radially invariant in `v` outside `a4CubeBox 1`. -/
def a4ModelSheet0 : Set (BoundaryS1 × Euc 3) :=
  {p | p.2 0 = 0 ∧ p.2 1 = max 1 (a4CubeNorm p.2) * max 0 (-4 * p.1.1 1)}

/-- Second model sheet in `S¹ × ℝ³`: passes through `H₋` (`s = -1`), meets `Sheet₀` at
`(±1, 0, 0, 0, 0)`, avoids `H₊` (`s = 1`), is a positive cone inside `a4CubeBox 1`,
and is radially invariant in `v` outside `a4CubeBox 1`. -/
def a4ModelSheet1 : Set (BoundaryS1 × Euc 3) :=
  {p | p.2 2 = 0 ∧ p.2 1 = -(max 1 (a4CubeNorm p.2) * max 0 (4 * p.1.1 1))}

/-- Combined two-sheet model obstacle in `S¹ × ℝ³`. -/
def a4ModelObstacle : Set (BoundaryS1 × Euc 3) :=
  a4ModelSheet0 ∪ a4ModelSheet1

lemma a4ModelObstacle_smul_ge_one {p : BoundaryS1 × Euc 3} {c : ℝ}
    (hp : 1 ≤ a4CubeNorm p.2) (hc : 1 ≤ c) :
    (p.1, c • p.2) ∈ a4ModelObstacle ↔ p ∈ a4ModelObstacle := by
  have hc_pos : 0 < c := by linarith
  have hnorm : a4CubeNorm (c • p.2) = c * a4CubeNorm p.2 := a4CubeNorm_smul hc_pos.le p.2
  have hge : 1 ≤ a4CubeNorm (c • p.2) := by
    rw [hnorm]; nlinarith
  have hmax1 : max 1 (a4CubeNorm p.2) = a4CubeNorm p.2 := max_eq_right hp
  have hmax2 : max 1 (a4CubeNorm (c • p.2)) = c * a4CubeNorm p.2 := by
    rw [max_eq_right hge, hnorm]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h2, h1⟩)
    · left
      have h0' : c * p.2 0 = 0 := h0
      have h1' : c * p.2 1 = (c * a4CubeNorm p.2) * max 0 (-4 * p.1.1 1) := by
        simpa [hmax2] using h1
      exact ⟨(mul_eq_zero.mp h0').resolve_left hc_pos.ne', by
        rw [hmax1]; exact mul_left_cancel₀ hc_pos.ne' (by linarith)⟩
    · right
      have h2' : c * p.2 2 = 0 := h2
      have h1' : c * p.2 1 = -((c * a4CubeNorm p.2) * max 0 (4 * p.1.1 1)) := by
        simpa [hmax2] using h1
      exact ⟨(mul_eq_zero.mp h2').resolve_left hc_pos.ne', by
        rw [hmax1]; exact mul_left_cancel₀ hc_pos.ne' (by linarith)⟩
  · rintro (⟨h0, h1⟩ | ⟨h2, h1⟩)
    · left
      refine ⟨by change c * p.2 0 = 0; rw [h0, mul_zero], ?_⟩
      change c * p.2 1 = max 1 (a4CubeNorm (c • p.2)) * max 0 (-4 * p.1.1 1)
      rw [hmax2, h1, hmax1]; ring
    · right
      refine ⟨by change c * p.2 2 = 0; rw [h2, mul_zero], ?_⟩
      change c * p.2 1 = -(max 1 (a4CubeNorm (c • p.2)) * max 0 (4 * p.1.1 1))
      rw [hmax2, h1, hmax1]; ring

/-- Helper: positive scalar rescaling in `a4CubeBox 1` preserves `a4ModelObstacle` when
the second component of `BoundaryS1` is also rescaled by the same positive factor. -/
private lemma a4ModelObstacle_cone_iff {p q : BoundaryS1 × Euc 3} {c : ℝ}
    (hc : 0 < c) (hp : a4CubeNorm p.2 ≤ 1) (hq : a4CubeNorm q.2 ≤ 1)
    (hs : q.1.1 1 = c * p.1.1 1) (hv : q.2 = c • p.2) :
    q ∈ a4ModelObstacle ↔ p ∈ a4ModelObstacle := by
  have hmaxp : max 1 (a4CubeNorm p.2) = 1 := max_eq_left hp
  have hmaxq : max 1 (a4CubeNorm q.2) = 1 := max_eq_left hq
  have hpos_neg : max 0 (-4 * q.1.1 1) = c * max 0 (-4 * p.1.1 1) := by
    rw [hs, mul_max_of_nonneg 0 (-4 * p.1.1 1) hc.le, mul_zero]; ring_nf
  have hpos_pos : max 0 (4 * q.1.1 1) = c * max 0 (4 * p.1.1 1) := by
    rw [hs, mul_max_of_nonneg 0 (4 * p.1.1 1) hc.le, mul_zero]; ring_nf
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h2, h1⟩)
    · left
      rw [hmaxq, one_mul, hpos_neg, hv] at h1
      have h0' : c * p.2 0 = 0 := by simpa [hv] using h0
      have h1' : c * p.2 1 = c * max 0 (-4 * p.1.1 1) := h1
      exact ⟨(mul_eq_zero.mp h0').resolve_left hc.ne', by
        rw [hmaxp, one_mul]; exact mul_left_cancel₀ hc.ne' h1'⟩
    · right
      rw [hmaxq, one_mul, hpos_pos, hv] at h1
      have h2' : c * p.2 2 = 0 := by simpa [hv] using h2
      have h1' : c * p.2 1 = -(c * max 0 (4 * p.1.1 1)) := h1
      exact ⟨(mul_eq_zero.mp h2').resolve_left hc.ne', by
        rw [hmaxp, one_mul]; exact mul_left_cancel₀ hc.ne' (by linarith)⟩
  · rintro (⟨h0, h1⟩ | ⟨h2, h1⟩)
    · left
      refine ⟨by rw [hv]; change c * p.2 0 = 0; rw [h0, mul_zero], ?_⟩
      rw [hmaxq, one_mul, hpos_neg, hv]
      change c * p.2 1 = c * max 0 (-4 * p.1.1 1)
      rw [hmaxp, one_mul] at h1
      rw [h1]
    · right
      refine ⟨by rw [hv]; change c * p.2 2 = 0; rw [h2, mul_zero], ?_⟩
      rw [hmaxq, one_mul, hpos_pos, hv]
      change c * p.2 1 = -(c * max 0 (4 * p.1.1 1))
      rw [hmaxp, one_mul] at h1
      rw [h1]; ring

/-- Step-1 radial norm `M(p) = max(|s|, ‖v‖_∞)` on `S¹ × ℝ³`. -/
private def a4Step1Norm (p : BoundaryS1 × Euc 3) : ℝ :=
  max |p.1.1 1| (a4CubeNorm p.2)

private lemma a4Step1Norm_continuous : Continuous a4Step1Norm :=
  (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    (continuous_subtype_val.comp continuous_fst))).max
    (a4CubeNorm_continuous.comp continuous_snd)

private lemma a4_s1_sq_sum (θ : BoundaryS1) : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
  have h1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : ‖θ.1‖ ^ 2 = 1 := by rw [h1, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

private lemma a4_s1_abs_le_one (θ : BoundaryS1) (i : Fin 2) : |θ.1 i| ≤ 1 := by
  have hsum := a4_s1_sq_sum θ
  have hsq : (θ.1 i) ^ 2 ≤ 1 := by
    fin_cases i
    · change (θ.1 0) ^ 2 ≤ 1; nlinarith [sq_nonneg (θ.1 1)]
    · change (θ.1 1) ^ 2 ≤ 1; nlinarith [sq_nonneg (θ.1 0)]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (θ.1 i)]

private lemma a4Step1Norm_le_one {p : BoundaryS1 × Euc 3} (hp : p ∈ a4CubeBox 1) :
    a4Step1Norm p ≤ 1 :=
  max_le (a4_s1_abs_le_one p.1 1) hp

private lemma a4Step1Norm_pos_of_compl {p : BoundaryS1 × Euc 3}
    (_hpBox : p ∈ a4CubeBox 1) (hpObs : p ∉ a4ModelObstacle) :
    0 < a4Step1Norm p := by
  have hnn : 0 ≤ a4Step1Norm p := le_trans (abs_nonneg _) (le_max_left _ _)
  refine lt_of_le_of_ne hnn fun hzero => hpObs (Or.inl ?_)
  have hM : a4Step1Norm p = 0 := hzero.symm
  have hs0 : p.1.1 1 = 0 :=
    abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hM.le) (abs_nonneg _))
  have hv0 : p.2 = 0 := (a4CubeNorm_eq_zero_iff p.2).mp
    (le_antisymm ((le_max_right _ _).trans hM.le) (a4CubeNorm_nonneg p.2))
  refine ⟨by rw [hv0]; rfl, ?_⟩
  rw [hv0, hs0]
  simp [a4CubeNorm]

private def a4BoxCompl : Set (BoundaryS1 × Euc 3) :=
  {p | p ∈ a4CubeBox 1 ∧ p ∉ a4ModelObstacle}

private def a4Step1Target : Set (BoundaryS1 × Euc 3) :=
  {p | p ∈ a4BoxCompl ∧ (a4CubeNorm p.2 = 1 ∨ |p.1.1 1| = 1)}

/-- Step-1 retraction `B \ A → (∂B ∪ H₊ ∪ H₋) \ A` scaling `(s, v)` by `1 / max(|s|, ‖v‖_∞)`. -/
private def a4Retract1 (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  let M := a4Step1Norm p
  let s' := if M = 0 then 0 else p.1.1 1 / M
  let r := Real.sqrt (max 0 (1 - s' ^ 2))
  let c' := if 0 ≤ p.1.1 0 then r else -r
  let θ' : BoundaryS1 := ⟨WithLp.toLp 2 ![c', s'], by
    rw [mem_sphere_zero_iff_norm]
    have hs'_le : |s'| ≤ 1 := by
      dsimp only [s']
      split_ifs with hM
      · simp
      · have hMpos : 0 < M :=
          lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hM)
        rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
        exact le_max_left _ _
    have h1s : 0 ≤ 1 - s' ^ 2 := by
      rw [← sq_abs] at *; nlinarith [abs_nonneg s']
    have hsq : ‖(WithLp.toLp 2 ![c', s'] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hc_sq : c' ^ 2 = r ^ 2 := by dsimp only [c']; split_ifs <;> ring
      rw [hc_sq]
      dsimp only [r]
      rw [Real.sq_sqrt (le_max_left _ _), max_eq_right h1s]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c', s'] : Euc 2)]⟩
  (θ', (if M = 0 then 1 else M⁻¹) • p.2)

private lemma a4Retract1_mapsTo {p : BoundaryS1 × Euc 3} (hp : p ∈ a4BoxCompl) :
    a4Retract1 p ∈ a4Step1Target := by
  have hMpos : 0 < a4Step1Norm p := a4Step1Norm_pos_of_compl hp.1 hp.2
  have hMne : a4Step1Norm p ≠ 0 := hMpos.ne'
  have hs_eq : (a4Retract1 p).1.1 1 = (a4Step1Norm p)⁻¹ * p.1.1 1 := by
    simp [a4Retract1, hMne, div_eq_inv_mul]
  have hv_eq : (a4Retract1 p).2 = (a4Step1Norm p)⁻¹ • p.2 := by
    simp [a4Retract1, hMne]
  have hnorm_eq : a4CubeNorm (a4Retract1 p).2 = a4CubeNorm p.2 / a4Step1Norm p := by
    rw [hv_eq, a4CubeNorm_smul (inv_nonneg.mpr hMpos.le), inv_mul_eq_div]
  have hbox : a4Retract1 p ∈ a4CubeBox 1 := by
    change a4CubeNorm (a4Retract1 p).2 ≤ 1
    rw [hnorm_eq, div_le_one hMpos]
    exact le_max_right _ _
  have hobs : a4Retract1 p ∉ a4ModelObstacle := by
    rw [a4ModelObstacle_cone_iff (inv_pos.mpr hMpos) hp.1 hbox hs_eq hv_eq]
    exact hp.2
  refine ⟨⟨hbox, hobs⟩, ?_⟩
  rcases le_total |p.1.1 1| (a4CubeNorm p.2) with hle | hle
  · left
    have hM : a4Step1Norm p = a4CubeNorm p.2 := max_eq_right hle
    rw [hnorm_eq, hM, div_self (hM ▸ hMne)]
  · right
    have hM : a4Step1Norm p = |p.1.1 1| := max_eq_left hle
    rw [hs_eq, abs_mul, abs_inv, abs_of_pos hMpos, hM, inv_mul_cancel₀ (hM ▸ hMne)]

private lemma a4Retract1_eq_self {p : BoundaryS1 × Euc 3} (hp : p ∈ a4Step1Target) :
    a4Retract1 p = p := by
  have hM1 : a4Step1Norm p = 1 := by
    refine le_antisymm (a4Step1Norm_le_one hp.1.1) ?_
    rcases hp.2 with hcube | hs1
    · exact hcube ▸ le_max_right _ _
    · exact hs1 ▸ le_max_left _ _
  have hMne : a4Step1Norm p ≠ 0 := by rw [hM1]; norm_num
  have hcsq : 1 - (p.1.1 1) ^ 2 = (p.1.1 0) ^ 2 := by
    linarith [a4_s1_sq_sum p.1]
  have hsqrt : Real.sqrt (max 0 (1 - (p.1.1 1) ^ 2)) = |p.1.1 0| := by
    rw [hcsq, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
  ext1
  · apply Subtype.ext
    ext i
    fin_cases i
    · change (if 0 ≤ p.1.1 0 then Real.sqrt (max 0 (1 - (if a4Step1Norm p = 0 then 0 else p.1.1 1 / a4Step1Norm p) ^ 2))
        else -Real.sqrt (max 0 (1 - (if a4Step1Norm p = 0 then 0 else p.1.1 1 / a4Step1Norm p) ^ 2))) = p.1.1 0
      rw [ite_eq_right (fun h => (hMne h).elim), hM1, div_one, hsqrt]
      split_ifs with hc
      · exact abs_of_nonneg hc
      · rw [abs_of_neg (lt_of_not_ge hc), neg_neg]
    · change (if a4Step1Norm p = 0 then 0 else p.1.1 1 / a4Step1Norm p) = p.1.1 1
      rw [ite_eq_right (fun h => (hMne h).elim), hM1, div_one]
  · change (if a4Step1Norm p = 0 then 1 else (a4Step1Norm p)⁻¹) • p.2 = p.2
    rw [ite_eq_right (fun h => (hMne h).elim), hM1, inv_one, one_smul]

private lemma a4Retract1_continuousOn : ContinuousOn a4Retract1 a4BoxCompl := by
  rw [continuousOn_iff_continuous_domRestrict]
  let M : a4BoxCompl → ℝ := fun p => a4Step1Norm p.1
  have hM_cont : Continuous M := a4Step1Norm_continuous.comp continuous_subtype_val
  have hM_ne : ∀ p : a4BoxCompl, M p ≠ 0 := fun p =>
    (a4Step1Norm_pos_of_compl p.2.1 p.2.2).ne'
  have hs_cont : Continuous (fun p : a4BoxCompl => p.1.1.1 1 / M p) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).div hM_cont hM_ne)
  have hr_cont : Continuous (fun p : a4BoxCompl =>
      Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (hs_cont.pow 2)))
  have hc0_cont : Continuous (fun p : a4BoxCompl => p.1.1.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hc_cont : Continuous (fun p : a4BoxCompl =>
      if (0 : ℝ) ≤ p.1.1.1 0 then Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))
      else -Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))) := by
    refine Continuous.if_le hr_cont hr_cont.neg continuous_const hc0_cont ?_
    intro p hzero
    have hc0 : p.1.1.1 0 = 0 := hzero.symm
    have hs1 : (p.1.1.1 1) ^ 2 = 1 := by
      have hsum := a4_s1_sq_sum p.1.1
      rw [hc0] at hsum; linarith
    have habs : |p.1.1.1 1| = 1 := by
      rw [← sq_abs] at hs1; nlinarith [abs_nonneg (p.1.1.1 1)]
    have hM1 : M p = 1 :=
      le_antisymm (a4Step1Norm_le_one p.2.1) (habs ▸ le_max_left _ _)
    rw [hM1, div_one, hs1, sub_self, max_self, Real.sqrt_zero, neg_zero]
  have hθ_cont : Continuous (fun p : a4BoxCompl => (a4Retract1 p.1).1) := by
    refine Continuous.subtype_mk ?_ _
    have hpi : Continuous (fun p : a4BoxCompl => fun i : Fin 2 =>
        ![if (0 : ℝ) ≤ p.1.1.1 0 then Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))
          else -Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2)),
          p.1.1.1 1 / M p] i) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · simpa using hc_cont
      · simpa using hs_cont
    have hEuc := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    refine hEuc.congr fun p => ?_
    ext i
    fin_cases i
    · change (if 0 ≤ p.1.1.1 0 then _ else _) = (if 0 ≤ p.1.1.1 0 then _ else _)
      simp only [hM_ne p, ↓reduceIte, M]
    · change p.1.1.1 1 / M p = if M p = 0 then 0 else p.1.1.1 1 / M p
      simp only [hM_ne p, ↓reduceIte]
  have hv_cont : Continuous (fun p : a4BoxCompl => (a4Retract1 p.1).2) := by
    have hsm := (hM_cont.inv₀ hM_ne).smul (continuous_snd.comp continuous_subtype_val)
    refine hsm.congr fun p => ?_
    change (M p)⁻¹ • p.1.2 = (if M p = 0 then 1 else (M p)⁻¹) • p.1.2
    simp only [hM_ne p, ↓reduceIte]
  exact hθ_cont.prodMk hv_cont

/-- Step-2 radial projection on `H₊ = {s = 1}` away from `{v₀ = 0, v₁ = 0}`. -/
private def a4RetractPos (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  let r := max |p.2 0| |p.2 1|
  let denom := max ((r + 1) / 2) |p.2 2|
  let μ := 1 / denom
  let r' := -1 + μ * (r + 1)
  let sc := r' / r
  (p.1, WithLp.toLp 2 ![sc * p.2 0, sc * p.2 1, μ * p.2 2])

/-- Step-2 radial projection on `H₋ = {s = -1}` away from `{v₂ = 0, v₁ = 0}`. -/
private def a4RetractNeg (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  let r := max |p.2 2| |p.2 1|
  let denom := max ((r + 1) / 2) |p.2 0|
  let μ := 1 / denom
  let r' := -1 + μ * (r + 1)
  let sc := r' / r
  (p.1, WithLp.toLp 2 ![μ * p.2 0, sc * p.2 1, sc * p.2 2])

private lemma a4RetractPos_r_pos {p : BoundaryS1 × Euc 3}
    (hp : p ∈ a4Step1Target) (hs : p.1.1 1 = 1) :
    0 < max |p.2 0| |p.2 1| := by
  have hnn : 0 ≤ max |p.2 0| |p.2 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  refine lt_of_le_of_ne hnn fun h0 => hp.1.2 (Or.inl ?_)
  have hmax0 : max |p.2 0| |p.2 1| = 0 := h0.symm
  have hv0 : p.2 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax0.le) (abs_nonneg _))
  have hv1 : p.2 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hmax0.le) (abs_nonneg _))
  refine ⟨hv0, ?_⟩
  rw [hv1, hs, max_eq_left (by norm_num : (-4 * (1 : ℝ)) ≤ 0), mul_zero]

private lemma a4RetractNeg_r_pos {p : BoundaryS1 × Euc 3}
    (hp : p ∈ a4Step1Target) (hs : p.1.1 1 = -1) :
    0 < max |p.2 2| |p.2 1| := by
  have hnn : 0 ≤ max |p.2 2| |p.2 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  refine lt_of_le_of_ne hnn fun h0 => hp.1.2 (Or.inr ?_)
  have hmax0 : max |p.2 2| |p.2 1| = 0 := h0.symm
  have hv2 : p.2 2 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax0.le) (abs_nonneg _))
  have hv1 : p.2 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hmax0.le) (abs_nonneg _))
  refine ⟨hv2, ?_⟩
  rw [hv1, hs, max_eq_left (by norm_num : (4 * (-1 : ℝ)) ≤ 0), mul_zero, neg_zero]

/-- Elementary algebra of the `(-1, 0)` radial projection on `(0, 1] × [-1, 1]`. -/
private lemma a4_rect_proj_props {r z : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1) :
    let denom := max ((r + 1) / 2) |z|
    let μ := 1 / denom
    let r' := -1 + μ * (r + 1)
    0 < denom ∧ denom ≤ 1 ∧ 1 ≤ μ ∧ r ≤ r' ∧ r' ≤ 1 ∧ |μ * z| ≤ 1 ∧
      max r' |μ * z| = 1 := by
  intro denom μ r'
  have hd_pos : 0 < denom := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hd_le : denom ≤ 1 := max_le (by linarith) hz
  have hμ_ge : 1 ≤ μ := (one_le_div hd_pos).mpr hd_le
  have hr'_ge : r ≤ r' := by
    dsimp only [r']; nlinarith
  have hr'_le : r' ≤ 1 := by
    have h1 : (r + 1) / 2 ≤ denom := le_max_left _ _
    have h2 : μ * (r + 1) ≤ 2 := by
      dsimp only [μ]
      rw [one_div_mul_eq_div, div_le_iff₀ hd_pos]
      linarith
    dsimp only [r']; linarith
  have hμz_le : |μ * z| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < μ)]
    dsimp only [μ]
    rw [one_div_mul_eq_div, div_le_one hd_pos]
    exact le_max_right _ _
  have hmax_eq : max r' |μ * z| = 1 := by
    refine le_antisymm (max_le hr'_le hμz_le) ?_
    rcases le_total ((r + 1) / 2) |z| with hle | hle
    · have hd : denom = |z| := max_eq_right hle
      have hμz : |μ * z| = 1 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < μ)]
        dsimp only [μ]
        rw [one_div_mul_eq_div, hd, div_self (hd ▸ hd_pos.ne')]
      exact hμz ▸ le_max_right _ _
    · have hd : denom = (r + 1) / 2 := max_eq_left hle
      have hr'1 : r' = 1 := by
        dsimp only [r', μ]
        rw [hd]
        have hne : r + 1 ≠ 0 := by linarith
        field_simp [hne]
        ring
      exact hr'1 ▸ le_max_left _ _
  exact ⟨hd_pos, hd_le, hμ_ge, hr'_ge, hr'_le, hμz_le, hmax_eq⟩

private lemma a4RetractPos_props {p : BoundaryS1 × Euc 3}
    (hp : p ∈ a4Step1Target) (hs : p.1.1 1 = 1) :
    a4CubeNorm (a4RetractPos p).2 = 1 ∧ a4RetractPos p ∉ a4ModelObstacle := by
  have hr0 : 0 < max |p.2 0| |p.2 1| := a4RetractPos_r_pos hp hs
  have hr1 : max |p.2 0| |p.2 1| ≤ 1 := (le_max_left _ _).trans hp.1.1
  have hz1 : |p.2 2| ≤ 1 := (le_max_right _ _).trans hp.1.1
  obtain ⟨hd_pos, _, hμ_ge, hr'_ge, hr'_le, _, hmax_eq⟩ := a4_rect_proj_props hr0 hr1 hz1
  set r := max |p.2 0| |p.2 1|
  set μ := 1 / max ((r + 1) / 2) |p.2 2|
  set r' := -1 + μ * (r + 1)
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr0 hr'_ge
  have hsc_pos : 0 < r' / r := div_pos hr'_pos hr0
  have hmax01 : max |(a4RetractPos p).2 0| |(a4RetractPos p).2 1| = r' := by
    change max |(r' / r) * p.2 0| |(r' / r) * p.2 1| = r'
    rw [abs_mul, abs_mul, abs_of_pos hsc_pos, ← mul_max_of_nonneg _ _ hsc_pos.le]
    exact div_mul_cancel₀ r' hr0.ne'
  have hnorm : a4CubeNorm (a4RetractPos p).2 = 1 := by
    unfold a4CubeNorm
    rw [hmax01]
    exact hmax_eq
  refine ⟨hnorm, ?_⟩
  rintro (⟨h0, h1⟩ | ⟨_, h1⟩)
  · have hv0 : (a4RetractPos p).2 0 = 0 := h0
    have hv1 : (a4RetractPos p).2 1 = 0 := by
      have hs' : (a4RetractPos p).1.1 1 = 1 := hs
      rw [hs', max_eq_left (by norm_num : (-4 * (1 : ℝ)) ≤ 0), mul_zero] at h1
      exact h1
    rw [hv0, hv1, abs_zero, max_self] at hmax01
    linarith
  · have hs' : (a4RetractPos p).1.1 1 = 1 := hs
    rw [hnorm, max_self, hs', max_eq_right (by norm_num : (0 : ℝ) ≤ 4 * 1)] at h1
    have hle1 : |(a4RetractPos p).2 1| ≤ 1 := (a4CubeNorm_le_iff.mp hnorm.le).2.1
    have hge : -1 ≤ (a4RetractPos p).2 1 := (abs_le.mp hle1).1
    linarith

private lemma a4RetractNeg_props {p : BoundaryS1 × Euc 3}
    (hp : p ∈ a4Step1Target) (hs : p.1.1 1 = -1) :
    a4CubeNorm (a4RetractNeg p).2 = 1 ∧ a4RetractNeg p ∉ a4ModelObstacle := by
  have hr0 : 0 < max |p.2 2| |p.2 1| := a4RetractNeg_r_pos hp hs
  have hr1 : max |p.2 2| |p.2 1| ≤ 1 :=
    max_le ((a4CubeNorm_le_iff.mp hp.1.1).2.2) ((a4CubeNorm_le_iff.mp hp.1.1).2.1)
  have hz1 : |p.2 0| ≤ 1 := (a4CubeNorm_le_iff.mp hp.1.1).1
  obtain ⟨_, _, _, hr'_ge, _, _, hmax_eq⟩ := a4_rect_proj_props hr0 hr1 hz1
  set r := max |p.2 2| |p.2 1|
  set μ := 1 / max ((r + 1) / 2) |p.2 0|
  set r' := -1 + μ * (r + 1)
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr0 hr'_ge
  have hsc_pos : 0 < r' / r := div_pos hr'_pos hr0
  have hmax21 : max |(a4RetractNeg p).2 2| |(a4RetractNeg p).2 1| = r' := by
    change max |(r' / r) * p.2 2| |(r' / r) * p.2 1| = r'
    rw [abs_mul, abs_mul, abs_of_pos hsc_pos, ← mul_max_of_nonneg _ _ hsc_pos.le]
    exact div_mul_cancel₀ r' hr0.ne'
  have hnorm : a4CubeNorm (a4RetractNeg p).2 = 1 := by
    unfold a4CubeNorm
    have hcomm : max (max |(a4RetractNeg p).2 0| |(a4RetractNeg p).2 1|) |(a4RetractNeg p).2 2| =
        max (max |(a4RetractNeg p).2 2| |(a4RetractNeg p).2 1|) |(a4RetractNeg p).2 0| := by
      rw [max_assoc, max_comm |(a4RetractNeg p).2 1| |(a4RetractNeg p).2 2|, max_comm]
    rw [hcomm, hmax21]
    exact hmax_eq
  refine ⟨hnorm, ?_⟩
  rintro (⟨_, h1⟩ | ⟨h2, h1⟩)
  · have hs' : (a4RetractNeg p).1.1 1 = -1 := hs
    rw [hnorm, max_self, hs', max_eq_right (by norm_num : (0 : ℝ) ≤ -4 * (-1))] at h1
    have hle1 : |(a4RetractNeg p).2 1| ≤ 1 := (a4CubeNorm_le_iff.mp hnorm.le).2.1
    have hle : (a4RetractNeg p).2 1 ≤ 1 := (abs_le.mp hle1).2
    linarith
  · have hv2 : (a4RetractNeg p).2 2 = 0 := h2
    have hv1 : (a4RetractNeg p).2 1 = 0 := by
      have hs' : (a4RetractNeg p).1.1 1 = -1 := hs
      rw [hs', max_eq_left (by norm_num : (4 * (-1 : ℝ)) ≤ 0), mul_zero, neg_zero] at h1
      exact h1
    rw [hv2, hv1, abs_zero, max_self] at hmax21
    linarith

private lemma a4RetractPos_eq_self {p : BoundaryS1 × Euc 3}
    (hp : p ∈ a4Step1Target) (hs : p.1.1 1 = 1) (hb : a4CubeNorm p.2 = 1) :
    a4RetractPos p = p := by
  have hr0 : 0 < max |p.2 0| |p.2 1| := a4RetractPos_r_pos hp hs
  have hr1 : max |p.2 0| |p.2 1| ≤ 1 := (le_max_left _ _).trans hp.1.1
  have hz1 : |p.2 2| ≤ 1 := (le_max_right _ _).trans hp.1.1
  have hd1 : max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2| = 1 := by
    refine le_antisymm (max_le (by linarith) hz1) ?_
    rcases le_total (max |p.2 0| |p.2 1|) |p.2 2| with hle | hle
    · have hz : |p.2 2| = 1 := by rw [← hb]; exact (max_eq_right hle).symm
      exact hz ▸ le_max_right _ _
    · have hr : max |p.2 0| |p.2 1| = 1 := by rw [← hb]; exact (max_eq_left hle).symm
      have h1 : (max |p.2 0| |p.2 1| + 1) / 2 = 1 := by rw [hr]; norm_num
      exact le_trans h1.ge (le_max_left _ _)
  ext1
  · rfl
  · ext i
    dsimp only [a4RetractPos]
    have hsc1 : (-1 + 1 / max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2| *
        (max |p.2 0| |p.2 1| + 1)) / max |p.2 0| |p.2 1| = 1 := by
      rw [hd1, div_one, one_mul]
      have hne : max |p.2 0| |p.2 1| ≠ 0 := hr0.ne'
      field_simp [hne]; ring
    rw [hsc1, hd1, div_one]
    fin_cases i <;> simp

private lemma a4RetractNeg_eq_self {p : BoundaryS1 × Euc 3}
    (hp : p ∈ a4Step1Target) (hs : p.1.1 1 = -1) (hb : a4CubeNorm p.2 = 1) :
    a4RetractNeg p = p := by
  have hr0 : 0 < max |p.2 2| |p.2 1| := a4RetractNeg_r_pos hp hs
  have hr1 : max |p.2 2| |p.2 1| ≤ 1 :=
    max_le ((a4CubeNorm_le_iff.mp hp.1.1).2.2) ((a4CubeNorm_le_iff.mp hp.1.1).2.1)
  have hz1 : |p.2 0| ≤ 1 := (a4CubeNorm_le_iff.mp hp.1.1).1
  have hb' : max (max |p.2 2| |p.2 1|) |p.2 0| = 1 := by
    rw [← hb]; unfold a4CubeNorm
    exact le_antisymm
      (max_le (max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)))
        ((le_max_left _ _).trans (le_max_left _ _)))
      (max_le (max_le (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)))
        ((le_max_left _ _).trans (le_max_left _ _)))
  have hd1 : max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0| = 1 := by
    refine le_antisymm (max_le (by linarith) hz1) ?_
    rcases le_total (max |p.2 2| |p.2 1|) |p.2 0| with hle | hle
    · have hz : |p.2 0| = 1 := by rw [← hb']; exact (max_eq_right hle).symm
      exact hz ▸ le_max_right _ _
    · have hr : max |p.2 2| |p.2 1| = 1 := by rw [← hb']; exact (max_eq_left hle).symm
      have h1 : (max |p.2 2| |p.2 1| + 1) / 2 = 1 := by rw [hr]; norm_num
      exact le_trans h1.ge (le_max_left _ _)
  ext1
  · rfl
  · ext i
    dsimp only [a4RetractNeg]
    have hsc1 : (-1 + 1 / max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0| *
        (max |p.2 2| |p.2 1| + 1)) / max |p.2 2| |p.2 1| = 1 := by
      rw [hd1, div_one, one_mul]
      have hne : max |p.2 2| |p.2 1| ≠ 0 := hr0.ne'
      field_simp [hne]; ring
    rw [hsc1, hd1, div_one]
    fin_cases i <;> simp

/-- Step-2 retraction `(∂B ∪ H₊ ∪ H₋) \ A → ∂B \ A`. -/
private def a4Retract2 (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  if a4CubeNorm p.2 = 1 then p
  else if 0 ≤ p.1.1 1 then a4RetractPos p
  else a4RetractNeg p

private lemma a4Retract2_mapsTo {p : BoundaryS1 × Euc 3} (hp : p ∈ a4Step1Target) :
    a4CubeNorm (a4Retract2 p).2 = 1 ∧ a4Retract2 p ∉ a4ModelObstacle := by
  unfold a4Retract2
  split_ifs with hb hs0
  · exact ⟨hb, hp.1.2⟩
  · have hs1 : p.1.1 1 = 1 := by
      rcases hp.2 with h1 | habs
      · exact (hb h1).elim
      · rwa [abs_of_nonneg hs0] at habs
    exact a4RetractPos_props hp hs1
  · have hs1 : p.1.1 1 = -1 := by
      rcases hp.2 with h1 | habs
      · exact (hb h1).elim
      · rw [abs_of_neg (lt_of_not_ge hs0)] at habs; linarith
    exact a4RetractNeg_props hp hs1

private lemma a4Retract2_eq_self {p : BoundaryS1 × Euc 3} (hb : a4CubeNorm p.2 = 1) :
    a4Retract2 p = p := by
  unfold a4Retract2; simp only [hb, ↓reduceIte]

private lemma a4Retract2_continuousOn : ContinuousOn a4Retract2 a4Step1Target := by
  let T_bdry : Set (BoundaryS1 × Euc 3) := a4Step1Target ∩ {p | a4CubeNorm p.2 = 1}
  let T_pos : Set (BoundaryS1 × Euc 3) := a4Step1Target ∩ {p | p.1.1 1 = 1}
  let T_neg : Set (BoundaryS1 × Euc 3) := a4Step1Target ∩ {p | p.1.1 1 = -1}
  have hcov : a4Step1Target = T_bdry ∪ (T_pos ∪ T_neg) := by
    ext p
    simp only [T_bdry, T_pos, T_neg, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hp
      rcases hp.2 with hb | hs
      · exact Or.inl ⟨hp, hb⟩
      · rcases eq_or_eq_neg_of_abs_eq hs with h1 | h2
        · exact Or.inr (Or.inl ⟨hp, h1⟩)
        · exact Or.inr (Or.inr ⟨hp, h2⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hcont_bdry : ContinuousOn a4Retract2 T_bdry :=
    continuousOn_id.congr fun p hp => a4Retract2_eq_self hp.2
  have hcont_pos : ContinuousOn a4Retract2 T_pos := by
    have hEq : Set.EqOn a4Retract2 a4RetractPos T_pos := fun p hp => by
      unfold a4Retract2
      by_cases hb : a4CubeNorm p.2 = 1
      · simp only [hb, ↓reduceIte]; exact (a4RetractPos_eq_self hp.1 hp.2 hb).symm
      · have h0 : (0 : ℝ) ≤ p.1.1 1 := by rw [hp.2]; norm_num
        simp only [hb, h0, ↓reduceIte]
    refine ContinuousOn.congr ?_ hEq
    have h0 : Continuous (fun p : BoundaryS1 × Euc 3 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_snd
    have h1 : Continuous (fun p : BoundaryS1 × Euc 3 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_snd
    have h2 : Continuous (fun p : BoundaryS1 × Euc 3 => p.2 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd
    have hr : Continuous (fun p : BoundaryS1 × Euc 3 => max |p.2 0| |p.2 1|) :=
      (continuous_abs.comp h0).max (continuous_abs.comp h1)
    have hd : Continuous (fun p : BoundaryS1 × Euc 3 =>
        max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2|) :=
      ((hr.add continuous_const).div_const 2).max (continuous_abs.comp h2)
    have hr_ne : ∀ p ∈ T_pos, max |p.2 0| |p.2 1| ≠ 0 := fun p hp =>
      (a4RetractPos_r_pos hp.1 hp.2).ne'
    have hd_ne : ∀ p ∈ T_pos, max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2| ≠ 0 := fun p hp => by
      have hpos : 0 < max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2| :=
        lt_of_lt_of_le (by linarith [a4RetractPos_r_pos hp.1 hp.2]) (le_max_left _ _)
      exact hpos.ne'
    have hμ : ContinuousOn (fun p : BoundaryS1 × Euc 3 =>
        1 / max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2|) T_pos :=
      continuousOn_const.div hd.continuousOn hd_ne
    have hsc : ContinuousOn (fun p : BoundaryS1 × Euc 3 =>
        (-1 + (1 / max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2|) *
          (max |p.2 0| |p.2 1| + 1)) / max |p.2 0| |p.2 1|) T_pos :=
      (continuousOn_const.add (hμ.mul (hr.continuousOn.add continuousOn_const))).div
        hr.continuousOn hr_ne
    refine continuousOn_fst.prodMk ?_
    have hpi : ContinuousOn (fun p : BoundaryS1 × Euc 3 => fun i : Fin 3 =>
        ![((-1 + (1 / max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2|) *
              (max |p.2 0| |p.2 1| + 1)) / max |p.2 0| |p.2 1|) * p.2 0,
          ((-1 + (1 / max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2|) *
              (max |p.2 0| |p.2 1| + 1)) / max |p.2 0| |p.2 1|) * p.2 1,
          (1 / max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2|) * p.2 2] i) T_pos := by
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · exact hsc.mul h0.continuousOn
      · exact hsc.mul h1.continuousOn
      · exact hμ.mul h2.continuousOn
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
  have hcont_neg : ContinuousOn a4Retract2 T_neg := by
    have hEq : Set.EqOn a4Retract2 a4RetractNeg T_neg := fun p hp => by
      unfold a4Retract2
      by_cases hb : a4CubeNorm p.2 = 1
      · simp only [hb, ↓reduceIte]; exact (a4RetractNeg_eq_self hp.1 hp.2 hb).symm
      · have h0 : ¬ (0 : ℝ) ≤ p.1.1 1 := by rw [hp.2]; norm_num
        simp only [hb, h0, ↓reduceIte]
    refine ContinuousOn.congr ?_ hEq
    have h0 : Continuous (fun p : BoundaryS1 × Euc 3 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_snd
    have h1 : Continuous (fun p : BoundaryS1 × Euc 3 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_snd
    have h2 : Continuous (fun p : BoundaryS1 × Euc 3 => p.2 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd
    have hr : Continuous (fun p : BoundaryS1 × Euc 3 => max |p.2 2| |p.2 1|) :=
      (continuous_abs.comp h2).max (continuous_abs.comp h1)
    have hd : Continuous (fun p : BoundaryS1 × Euc 3 =>
        max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0|) :=
      ((hr.add continuous_const).div_const 2).max (continuous_abs.comp h0)
    have hr_ne : ∀ p ∈ T_neg, max |p.2 2| |p.2 1| ≠ 0 := fun p hp =>
      (a4RetractNeg_r_pos hp.1 hp.2).ne'
    have hd_ne : ∀ p ∈ T_neg, max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0| ≠ 0 := fun p hp => by
      have hpos : 0 < max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0| :=
        lt_of_lt_of_le (by linarith [a4RetractNeg_r_pos hp.1 hp.2]) (le_max_left _ _)
      exact hpos.ne'
    have hμ : ContinuousOn (fun p : BoundaryS1 × Euc 3 =>
        1 / max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0|) T_neg :=
      continuousOn_const.div hd.continuousOn hd_ne
    have hsc : ContinuousOn (fun p : BoundaryS1 × Euc 3 =>
        (-1 + (1 / max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0|) *
          (max |p.2 2| |p.2 1| + 1)) / max |p.2 2| |p.2 1|) T_neg :=
      (continuousOn_const.add (hμ.mul (hr.continuousOn.add continuousOn_const))).div
        hr.continuousOn hr_ne
    refine continuousOn_fst.prodMk ?_
    have hpi : ContinuousOn (fun p : BoundaryS1 × Euc 3 => fun i : Fin 3 =>
        ![(1 / max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0|) * p.2 0,
          ((-1 + (1 / max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0|) *
              (max |p.2 2| |p.2 1| + 1)) / max |p.2 2| |p.2 1|) * p.2 1,
          ((-1 + (1 / max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0|) *
              (max |p.2 2| |p.2 1| + 1)) / max |p.2 2| |p.2 1|) * p.2 2] i) T_neg := by
      refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · exact hμ.mul h0.continuousOn
      · exact hsc.mul h1.continuousOn
      · exact hsc.mul h2.continuousOn
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn hpi
  have hcl_bdry : IsClosed {p : BoundaryS1 × Euc 3 | a4CubeNorm p.2 = 1} :=
    isClosed_eq (a4CubeNorm_continuous.comp continuous_snd) continuous_const
  have hs1_cont : Continuous (fun p : BoundaryS1 × Euc 3 => p.1.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hcl_pos : IsClosed {p : BoundaryS1 × Euc 3 | p.1.1 1 = 1} :=
    isClosed_eq hs1_cont continuous_const
  have hcl_neg : IsClosed {p : BoundaryS1 × Euc 3 | p.1.1 1 = -1} :=
    isClosed_eq hs1_cont continuous_const
  have hcont_pn : ContinuousOn a4Retract2 (T_pos ∪ T_neg) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let C1 : Set ↥(T_pos ∪ T_neg) := {q | q.1.1.1 1 = 1}
    let C2 : Set ↥(T_pos ∪ T_neg) := {q | q.1.1.1 1 = -1}
    have hC1 : IsClosed C1 := hcl_pos.preimage continuous_subtype_val
    have hC2 : IsClosed C2 := hcl_neg.preimage continuous_subtype_val
    have hunion : C1 ∪ C2 = Set.univ := by
      ext q; simp only [C1, C2, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases q.2 with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC1 hC2
    · exact hcont_pos.comp continuous_subtype_val.continuousOn fun q hq => by
        rcases q.2 with h | h
        · exact h
        · exfalso; have h1 : q.1.1.1 1 = 1 := hq; have h2 : q.1.1.1 1 = -1 := h.2; linarith
    · exact hcont_neg.comp continuous_subtype_val.continuousOn fun q hq => by
        rcases q.2 with h | h
        · exfalso; have h1 : q.1.1.1 1 = -1 := hq; have h2 : q.1.1.1 1 = 1 := h.2; linarith
        · exact h
  rw [hcov]
  rw [continuousOn_iff_continuous_domRestrict]
  let D1 : Set ↥(T_bdry ∪ (T_pos ∪ T_neg)) := {q | a4CubeNorm q.1.2 = 1}
  let D2 : Set ↥(T_bdry ∪ (T_pos ∪ T_neg)) := {q | q.1.1.1 1 = 1 ∨ q.1.1.1 1 = -1}
  have hD1 : IsClosed D1 := hcl_bdry.preimage continuous_subtype_val
  have hD2 : IsClosed D2 := (hcl_pos.union hcl_neg).preimage continuous_subtype_val
  have hunion2 : D1 ∪ D2 = Set.univ := by
    ext q; simp only [D1, D2, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases q.2 with h | h | h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h.2)
    · exact Or.inr (Or.inr h.2)
  rw [← continuousOn_univ, ← hunion2]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hD1 hD2
  · exact hcont_bdry.comp continuous_subtype_val.continuousOn fun q hq => by
      have hmem : q.1 ∈ a4Step1Target := by
        rw [hcov]; exact q.2
      exact ⟨hmem, hq⟩
  · exact hcont_pn.comp continuous_subtype_val.continuousOn fun q hq => by
      have hmem : q.1 ∈ a4Step1Target := by
        rw [hcov]; exact q.2
      rcases hq with h1 | h2
      · exact Or.inl ⟨hmem, h1⟩
      · exact Or.inr ⟨hmem, h2⟩

/-- Combined strong deformation retraction `a4CubeBox 1 \ a4ModelObstacle → ∂(a4CubeBox 1) \ a4ModelObstacle`
fixing `∂(a4CubeBox 1) \ a4ModelObstacle` pointwise. -/
def a4ModelRetract (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  a4Retract2 (a4Retract1 p)

theorem a4ModelRetract_mapsTo {p : BoundaryS1 × Euc 3}
    (hpBox : p ∈ a4CubeBox 1) (hpObs : p ∉ a4ModelObstacle) :
    a4CubeNorm (a4ModelRetract p).2 = 1 ∧ a4ModelRetract p ∉ a4ModelObstacle :=
  a4Retract2_mapsTo (a4Retract1_mapsTo ⟨hpBox, hpObs⟩)

theorem a4ModelRetract_eq_self {p : BoundaryS1 × Euc 3}
    (hb : a4CubeNorm p.2 = 1) (hpObs : p ∉ a4ModelObstacle) :
    a4ModelRetract p = p := by
  unfold a4ModelRetract
  rw [a4Retract1_eq_self ⟨⟨hb.le, hpObs⟩, Or.inl hb⟩, a4Retract2_eq_self hb]

theorem a4ModelRetract_continuousOn :
    ContinuousOn a4ModelRetract {p | p ∈ a4CubeBox 1 ∧ p ∉ a4ModelObstacle} :=
  a4Retract2_continuousOn.comp a4Retract1_continuousOn fun _ hp => a4Retract1_mapsTo hp

/-- Collar push in the model `S¹ × (-1 - δ, 1 + δ)³` pushing `a4CubeBox 1 \ a4ModelObstacle`
into `{1 + ε ≤ ‖v‖_∞ < 1 + δ} \ a4ModelObstacle` while fixing `{1 + 2ε ≤ ‖v‖_∞}` pointwise. -/
def a4ModelPush (ε : ℝ) (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  if a4CubeNorm p.2 ≤ 1 then
    let q := a4ModelRetract p
    (q.1, (1 + ε) • q.2)
  else if a4CubeNorm p.2 ≤ 1 + 2 * ε then
    (p.1, (((1 + ε) + (a4CubeNorm p.2 - 1) / 2) / a4CubeNorm p.2) • p.2)
  else p

theorem a4ModelPush_props {δ ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < δ)
    {p : BoundaryS1 × Euc 3} (hpOpen : p ∈ a4CubeOpen (1 + δ)) (hpObs : p ∉ a4ModelObstacle) :
    a4ModelPush ε p ∈ a4CubeOpen (1 + δ) ∧
      a4ModelPush ε p ∉ a4CubeBox 1 ∧
      a4ModelPush ε p ∉ a4ModelObstacle ∧
      (1 + 2 * ε ≤ a4CubeNorm p.2 → a4ModelPush ε p = p) := by
  have h1ε_pos : 0 < 1 + ε := by linarith
  unfold a4ModelPush
  split_ifs with h1 h2
  · obtain ⟨hq_norm, hq_obs⟩ := a4ModelRetract_mapsTo h1 hpObs
    have hnorm : a4CubeNorm ((1 + ε) • (a4ModelRetract p).2) = 1 + ε := by
      rw [a4CubeNorm_smul h1ε_pos.le, hq_norm, mul_one]
    refine ⟨?_, ?_, ?_, fun hge => by linarith⟩
    · change a4CubeNorm ((1 + ε) • (a4ModelRetract p).2) < 1 + δ
      rw [hnorm]; linarith
    · change ¬ a4CubeNorm ((1 + ε) • (a4ModelRetract p).2) ≤ 1
      rw [hnorm]; linarith
    · rw [a4ModelObstacle_smul_ge_one hq_norm.ge (by linarith)]
      exact hq_obs
  · have hgt1 : 1 < a4CubeNorm p.2 := lt_of_not_ge h1
    have hs_pos : 0 < a4CubeNorm p.2 := by linarith
    set c : ℝ := ((1 + ε) + (a4CubeNorm p.2 - 1) / 2) / a4CubeNorm p.2
    have hc_ge : 1 ≤ c := (one_le_div hs_pos).mpr (by linarith)
    have hnorm : a4CubeNorm (c • p.2) = (1 + ε) + (a4CubeNorm p.2 - 1) / 2 := by
      rw [a4CubeNorm_smul (by linarith : 0 ≤ c)]
      exact div_mul_cancel₀ _ hs_pos.ne'
    refine ⟨?_, ?_, ?_, fun hge => ?_⟩
    · change a4CubeNorm (c • p.2) < 1 + δ
      rw [hnorm]; linarith
    · change ¬ a4CubeNorm (c • p.2) ≤ 1
      rw [hnorm]; linarith
    · rw [a4ModelObstacle_smul_ge_one hgt1.le hc_ge]
      exact hpObs
    · have heq : a4CubeNorm p.2 = 1 + 2 * ε := le_antisymm h2 hge
      have hc1 : c = 1 := by
        dsimp only [c]; rw [heq]; field_simp [(by linarith : 1 + 2 * ε ≠ 0)]; ring
      ext1
      · rfl
      · change c • p.2 = p.2; rw [hc1, one_smul]
  · have hgt : 1 + 2 * ε < a4CubeNorm p.2 := lt_of_not_ge h2
    refine ⟨hpOpen, ?_, hpObs, fun _ => rfl⟩
    change ¬ a4CubeNorm p.2 ≤ 1; linarith

theorem a4ModelPush_continuousOn {δ ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (a4ModelPush ε) {p | p ∈ a4CubeOpen (1 + δ) ∧ p ∉ a4ModelObstacle} := by
  let U : Set (BoundaryS1 × Euc 3) := {p | p ∈ a4CubeOpen (1 + δ) ∧ p ∉ a4ModelObstacle}
  rw [continuousOn_iff_continuous_domRestrict]
  let C1 : Set U := {q | a4CubeNorm q.1.2 ≤ 1}
  let C2 : Set U := {q | 1 ≤ a4CubeNorm q.1.2 ∧ a4CubeNorm q.1.2 ≤ 1 + 2 * ε}
  let C3 : Set U := {q | 1 + 2 * ε ≤ a4CubeNorm q.1.2}
  have hnorm_cont : Continuous (fun q : U => a4CubeNorm q.1.2) :=
    a4CubeNorm_continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hC1 : IsClosed C1 := isClosed_le hnorm_cont continuous_const
  have hC2 : IsClosed C2 :=
    (isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const)
  have hC3 : IsClosed C3 := isClosed_le continuous_const hnorm_cont
  have hunion : C1 ∪ (C2 ∪ C3) = Set.univ := by
    ext q; simp only [C1, C2, C3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h1 : a4CubeNorm q.1.2 ≤ 1
    · exact Or.inl h1
    · by_cases h2 : a4CubeNorm q.1.2 ≤ 1 + 2 * ε
      · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr (le_of_not_ge h2))
  rw [← continuousOn_univ, ← hunion]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hC2 hC3) hC1
    (hC2.union hC3)
  · have hEq : Set.EqOn (fun q : U => a4ModelPush ε q.1)
        (fun q : U => ((a4ModelRetract q.1).1, (1 + ε) • (a4ModelRetract q.1).2)) C1 := fun q hq => by
      have hq' : a4CubeNorm q.1.2 ≤ 1 := hq
      change a4ModelPush ε q.1 = _
      unfold a4ModelPush
      simp only [hq', ↓reduceIte]
    refine ContinuousOn.congr ?_ hEq
    have hret : ContinuousOn (fun q : U => a4ModelRetract q.1) C1 :=
      a4ModelRetract_continuousOn.comp continuous_subtype_val.continuousOn fun q hq =>
        ⟨hq, q.2.2⟩
    have hsm : ContinuousOn (fun q : U => (1 + ε) • (a4ModelRetract q.1).2) C1 :=
      (continuousOn_const : ContinuousOn (fun _ : U => (1 + ε)) C1).smul
        (continuous_snd.comp_continuousOn hret)
    exact (continuous_fst.comp_continuousOn hret).prodMk hsm
  · have hEq : Set.EqOn (fun q : U => a4ModelPush ε q.1)
        (fun q : U => (q.1.1,
          (((1 + ε) + (a4CubeNorm q.1.2 - 1) / 2) / a4CubeNorm q.1.2) • q.1.2)) C2 := fun q hq => by
      change a4ModelPush ε q.1 = _
      unfold a4ModelPush
      by_cases h1 : a4CubeNorm q.1.2 ≤ 1
      · have hnorm1 : a4CubeNorm q.1.2 = 1 := le_antisymm h1 hq.1
        simp only [h1, ↓reduceIte]
        rw [a4ModelRetract_eq_self hnorm1 q.2.2, hnorm1]
        ext1
        · rfl
        · change (1 + ε) • q.1.2 = _
          congr 1; ring
      · have hq2 : a4CubeNorm q.1.2 ≤ 1 + 2 * ε := hq.2
        simp only [h1, hq2, ↓reduceIte]
    refine ContinuousOn.congr ?_ hEq
    have hsc : ContinuousOn (fun q : U =>
        ((1 + ε) + (a4CubeNorm q.1.2 - 1) / 2) / a4CubeNorm q.1.2) C2 :=
      (continuousOn_const.add ((hnorm_cont.continuousOn.sub continuousOn_const).div_const 2)).div
        hnorm_cont.continuousOn fun q hq => by linarith [hq.1]
    exact (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
      (hsc.smul (continuous_snd.comp continuous_subtype_val).continuousOn)
  · have hEq : Set.EqOn (fun q : U => a4ModelPush ε q.1) (fun q : U => q.1) C3 := fun q hq => by
      have hq' : 1 + 2 * ε ≤ a4CubeNorm q.1.2 := hq
      change a4ModelPush ε q.1 = q.1
      unfold a4ModelPush
      by_cases h1 : a4CubeNorm q.1.2 ≤ 1
      · linarith
      · by_cases h2 : a4CubeNorm q.1.2 ≤ 1 + 2 * ε
        · have heq : a4CubeNorm q.1.2 = 1 + 2 * ε := le_antisymm h2 hq'
          simp only [h1, h2, ↓reduceIte]
          rw [heq]
          ext1
          · rfl
          · change (((1 + ε) + (1 + 2 * ε - 1) / 2) / (1 + 2 * ε)) • q.1.2 = q.1.2
            have h1c : ((1 + ε) + (1 + 2 * ε - 1) / 2) / (1 + 2 * ε) = 1 := by
              field_simp [(by linarith : 1 + 2 * ε ≠ 0)]; ring
            rw [h1c, one_smul]
        · simp only [h1, h2, ↓reduceIte]
    exact continuous_subtype_val.continuousOn.congr hEq

end ModelCubeRetraction

section RelativeExcisionBuilder

variable {M : Type} [MetricSpace M] {κ : Type}
  {B : κ → Set M} {r : M → HalfLine} {η_fill : ControlRadius} {A : Set M}

/-- **General `P1ARelativeCollarExcision` constructor from model collar charts**:
Given any locally finite, pairwise disjoint, small family of open neighborhoods `U k ⊇ B k`
each homeomorphic to `a4CubeOpen (1 + δ k)` sending `B k` onto `a4CubeBox 1` and `A ∩ U k`
onto `a4ModelObstacle ∩ a4CubeOpen (1 + δ k)`, we construct a full `P1ARelativeCollarExcision`
certificate unconditionally (zero `C.center`/`C.ray` hypothesis). -/
def p1aRelativeCollarExcision_of_modelCharts_A4
    (U : κ → Set M) (U_open : ∀ k, IsOpen (U k))
    (U_lf : LocallyFinite U) (U_pw : Pairwise (Disjoint on U))
    (contains : ∀ k, B k ⊆ U k)
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (U k))
    (δ : κ → ℝ) (hδ : ∀ k, 0 < δ k)
    (e : ∀ k, U k ≃ₜ a4CubeOpen (1 + δ k))
    (heB : ∀ k (x : U k), x.1 ∈ B k ↔ (e k x).1 ∈ a4CubeBox 1)
    (heA : ∀ k (x : U k), x.1 ∈ A ↔ (e k x).1 ∈ a4ModelObstacle) :
    P1ARelativeCollarExcision B r η_fill A where
  U := U
  U_open := U_open
  U_lf := U_lf
  U_pw := U_pw
  contains := contains
  small := small
  move := fun k D hD hbdy => by
    classical
    let C₀_mod : Set (a4CubeOpen (1 + δ k)) :=
      {q | q.1 ∈ a4CubeBox (1 + δ k / 2)}
    have hC₀_mod_cpt : IsCompact C₀_mod := by
      have hsub : a4CubeBox (1 + δ k / 2) ⊆ a4CubeOpen (1 + δ k) := fun p hp => by
        change a4CubeNorm p.2 < 1 + δ k
        have hp' : a4CubeNorm p.2 ≤ 1 + δ k / 2 := hp
        linarith [hδ k]
      have hEq : Subtype.val '' C₀_mod = a4CubeBox (1 + δ k / 2) := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
      exact (Topology.IsInducing.subtypeVal'.isCompact_iff).mpr (hEq ▸ isCompact_a4CubeBox _)
    let C₀ : Set M := Subtype.val '' ((e k).symm '' C₀_mod)
    have hC₀_cpt : IsCompact C₀ :=
      (hC₀_mod_cpt.image (e k).symm.continuous).image continuous_subtype_val
    have hC₀_sub : C₀ ⊆ U k := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    have hS1_cpt : IsCompact (Set.univ : Set BoundaryS1) := by
      have : CompactSpace BoundaryS1 :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      exact isCompact_univ
    let K_bdy : Set M := (fun z : BoundaryS1 => D (boundaryS1ToD2 z)) '' Set.univ
    have hKbdy_cpt : IsCompact K_bdy :=
      hS1_cpt.image (D.continuous.comp continuous_boundaryS1ToD2)
    have hInter_cpt : IsCompact (K_bdy ∩ C₀) := hKbdy_cpt.inter hC₀_cpt
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ δ k / 2 ∧
        ∀ z : BoundaryS1, ∀ hU : D (boundaryS1ToD2 z) ∈ U k,
          1 + 2 * ε < a4CubeNorm (e k ⟨D (boundaryS1ToD2 z), hU⟩).1.2 := by
      by_cases hne : (K_bdy ∩ C₀).Nonempty
      · let K_sub : Set (U k) := {x | x.1 ∈ K_bdy ∩ C₀}
        have hKsub_cpt : IsCompact K_sub := by
          have hEq : Subtype.val '' K_sub = K_bdy ∩ C₀ := by
            ext y
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hy; exact ⟨⟨y, hC₀_sub hy.2⟩, hy, rfl⟩
          exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (hEq ▸ hInter_cpt)
        have hKsub_ne : K_sub.Nonempty := by
          obtain ⟨y, hy⟩ := hne
          exact ⟨⟨y, hC₀_sub hy.2⟩, hy⟩
        let φ : U k → ℝ := fun x => a4CubeNorm (e k x).1.2
        have hφ_cont : Continuous φ :=
          a4CubeNorm_continuous.comp (continuous_snd.comp (continuous_subtype_val.comp (e k).continuous))
        obtain ⟨x₀, hx₀, hmin⟩ := hKsub_cpt.exists_isMinOn hKsub_ne hφ_cont.continuousOn
        have hx₀_gt : 1 < φ x₀ := by
          obtain ⟨⟨z, _, hz⟩, _⟩ := hx₀
          by_contra hle
          have hbox : (e k x₀).1 ∈ a4CubeBox 1 := not_lt.mp hle
          have hxB : x₀.1 ∈ B k := (heB k x₀).mpr hbox
          have hz' : D (boundaryS1ToD2 z) = x₀.1 := hz
          exact hbdy z (hz'.symm ▸ hxB)
        let ε := min (δ k / 4) ((φ x₀ - 1) / 3)
        refine ⟨ε, lt_min (by linarith [hδ k]) (by linarith), by linarith [min_le_left (δ k / 4) ((φ x₀ - 1) / 3)],
          fun z hU => ?_⟩
        by_cases hC : D (boundaryS1ToD2 z) ∈ C₀
        · have hmem : (⟨D (boundaryS1ToD2 z), hU⟩ : U k) ∈ K_sub :=
            ⟨⟨z, trivial, rfl⟩, hC⟩
          have hle_min : φ x₀ ≤ φ ⟨D (boundaryS1ToD2 z), hU⟩ := hmin hmem
          have hε_le : ε ≤ (φ x₀ - 1) / 3 := min_le_right _ _
          linarith
        · have hgt : 1 + δ k / 2 < a4CubeNorm (e k ⟨D (boundaryS1ToD2 z), hU⟩).1.2 := by
            by_contra hle
            apply hC
            exact ⟨⟨D (boundaryS1ToD2 z), hU⟩, ⟨e k ⟨D (boundaryS1ToD2 z), hU⟩, not_lt.mp hle,
              (e k).symm_apply_apply _⟩, rfl⟩
          linarith [min_le_left (δ k / 4) ((φ x₀ - 1) / 3)]
      · refine ⟨δ k / 4, by linarith [hδ k], by linarith, fun z hU => ?_⟩
        have hnotC : D (boundaryS1ToD2 z) ∉ C₀ := fun hC => hne ⟨_, ⟨z, trivial, rfl⟩, hC⟩
        have hgt : 1 + δ k / 2 < a4CubeNorm (e k ⟨D (boundaryS1ToD2 z), hU⟩).1.2 := by
          by_contra hle
          apply hnotC
          exact ⟨⟨D (boundaryS1ToD2 z), hU⟩, ⟨e k ⟨D (boundaryS1ToD2 z), hU⟩, not_lt.mp hle,
            (e k).symm_apply_apply _⟩, rfl⟩
        linarith
    obtain ⟨ε, hε_pos, h2ε_le, hε_bdy⟩ := hε_ex
    have h2ε_lt : 2 * ε < δ k := by linarith [hδ k]
    let L_mod : Set (a4CubeOpen (1 + δ k)) := {q | q.1 ∈ a4CubeBox (1 + 2 * ε)}
    have hL_mod_cpt : IsCompact L_mod := by
      have hsub : a4CubeBox (1 + 2 * ε) ⊆ a4CubeOpen (1 + δ k) := fun p hp => by
        change a4CubeNorm p.2 < 1 + δ k
        have hp' : a4CubeNorm p.2 ≤ 1 + 2 * ε := hp
        linarith
      have hEq : Subtype.val '' L_mod = a4CubeBox (1 + 2 * ε) := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
      exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (hEq ▸ isCompact_a4CubeBox _)
    let L : Set M := Subtype.val '' ((e k).symm '' L_mod)
    have hL_cpt : IsCompact L :=
      (hL_mod_cpt.image (e k).symm.continuous).image continuous_subtype_val
    have hL_sub : L ⊆ U k := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hL_bdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) ∉ L := by
      rintro z ⟨x, ⟨q, hq, rfl⟩, hx⟩
      have hU : D (boundaryS1ToD2 z) ∈ U k := hx ▸ ((e k).symm q).2
      have hsub_eq : (⟨D (boundaryS1ToD2 z), hU⟩ : U k) = (e k).symm q := Subtype.ext hx.symm
      have hgt := hε_bdy z hU
      rw [hsub_eq, (e k).apply_symm_apply] at hgt
      have hle : a4CubeNorm q.1.2 ≤ 1 + 2 * ε := hq
      linarith
    have hpush_open : ∀ u : D ⁻¹' U k,
        a4ModelPush ε (e k ⟨D u.1, u.2⟩).1 ∈ a4CubeOpen (1 + δ k) := fun u =>
      (a4ModelPush_props hε_pos h2ε_lt (e k ⟨D u.1, u.2⟩).2
        (fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs))).1
    let f_val : D ⁻¹' U k → U k := fun u =>
      (e k).symm ⟨a4ModelPush ε (e k ⟨D u.1, u.2⟩).1, hpush_open u⟩
    have hf_cont : Continuous (fun u : D ⁻¹' U k => (f_val u).1) := by
      refine continuous_subtype_val.comp ((e k).symm.continuous.comp ?_)
      refine Continuous.subtype_mk ?_ _
      let g : D ⁻¹' U k → BoundaryS1 × Euc 3 := fun u => (e k ⟨D u.1, u.2⟩).1
      have hg_cont : Continuous g :=
        continuous_subtype_val.comp ((e k).continuous.comp
          ((D.continuous.comp continuous_subtype_val).subtype_mk fun u => u.2))
      have hg_mem : ∀ u : D ⁻¹' U k,
          g u ∈ {p | p ∈ a4CubeOpen (1 + δ k) ∧ p ∉ a4ModelObstacle} := fun u =>
        ⟨(e k ⟨D u.1, u.2⟩).2, fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs)⟩
      exact (a4ModelPush_continuousOn hε_pos).comp_continuous hg_cont hg_mem
    refine ⟨L, hL_cpt, hL_sub, hL_bdy, ⟨fun u => (f_val u).1, hf_cont⟩, ?_, ?_⟩
    · intro u
      have hprops := a4ModelPush_props hε_pos h2ε_lt (e k ⟨D u.1, u.2⟩).2
        (fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs))
      refine ⟨(f_val u).2, ?_⟩
      rintro (hA | hB)
      · exact hprops.2.2.1 (by simpa [f_val] using (heA k (f_val u)).mp hA)
      · exact hprops.2.1 (by simpa [f_val] using (heB k (f_val u)).mp hB)
    · intro u huNotL
      have hgt : 1 + 2 * ε < a4CubeNorm (e k ⟨D u.1, u.2⟩).1.2 := by
        by_contra hle
        apply huNotL
        exact ⟨⟨D u.1, u.2⟩, ⟨e k ⟨D u.1, u.2⟩, not_lt.mp hle, (e k).symm_apply_apply _⟩, rfl⟩
      have hprops := a4ModelPush_props hε_pos h2ε_lt (e k ⟨D u.1, u.2⟩).2
        (fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs))
      have hfix := hprops.2.2.2 hgt.le
      change ((e k).symm ⟨a4ModelPush ε (e k ⟨D u.1, u.2⟩).1, hpush_open u⟩).1 = D u.1
      have hsub : (⟨a4ModelPush ε (e k ⟨D u.1, u.2⟩).1, hpush_open u⟩ : a4CubeOpen (1 + δ k)) =
          e k ⟨D u.1, u.2⟩ := Subtype.ext hfix
      rw [hsub, (e k).symm_apply_apply]

end RelativeExcisionBuilder

#print axioms a4ModelRetract_mapsTo
#print axioms a4ModelRetract_continuousOn
#print axioms a4ModelPush_props
#print axioms a4ModelPush_continuousOn
#print axioms p1aRelativeCollarExcision_of_modelCharts_A4

end Poincare4DModern.Core
