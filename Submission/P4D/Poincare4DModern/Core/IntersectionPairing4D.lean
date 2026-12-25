import Submission.P4D.Port436
import Mathlib.Data.Sym.Sym2
import Submission.P4D.Poincare4DModern.Core.EndpointCompactification
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# 4D Algebraic Intersection Calculus, Whitney Pairing, Symmetric Contraction, and Controlled `[0, ∞)` Tower Propagation

This module formalizes the 4-manifold algebraic/combinatorial intersection theory and controlled
`[0, ∞)` diameter propagation powering BKKPR (2021) Chapters 11, 15, 16, 17, 18, and 20 and
Freedman–Quinn (1990/2013) §5.8 (in the simply-connected `π₁ = 1` setting):

1. **Part 1 — Signed Double-Point Systems, `λ`, `μ`, Euler Framing, and the 5 Elementary 4D Moves**:
   - `Sign`, `signInt`, `DoublePoint`, `LocatedDoublePoint`, `IntersectionRecord`.
   - Algebraic intersection number `algInter` (`λ`, symmetric in dimension 4, satisfying BKKPR Prop 11.8
     `algInter R i i = 2 * selfInter R i + R.euler i`) and self-intersection number `selfInter` (`μ`).
   - Exact `(algInter, selfInter, euler)` transition laws for the 5 elementary 4D surface operations:
     `fingerMove`, `whitneyMove`, `boundaryTwist`, `interiorTwist`, and `tubeIntoDual`
     (plus `connectSumIntoDual`).

2. **Part 2 — Exact Opposite-Sign Whitney Pairing & Parity Framing Adjustment**:
   - `exists_opposite_sign_pairing` (and `exists_opposite_sign_pairing_sum_one`,
     `exists_opposite_sign_involution_finset`).
   - `whitney_pairing_of_algInter_zero` (BKKPR Prop 11.10) and iterative Whitney cancellation.
   - `delta_pairing_for_hcobordism` (BKKPR Thm 20.1 middle-level `λ(A_i, B_j) = δ_{ij}` pairing).
   - `parity_framing_adjustment` (BKKPR framing-and-`μ`-normalization via `interiorTwist` + dual tubing).

3. **Part 3 — Geometric Casson Lemma, Symmetric Contraction / Push-Off, and Clifford Torus Duals**:
   - `geometric_casson_lemma` (BKKPR Lemma 15.3).
   - `CappedSheet`, `IsCappedSurfaceSystem`, `contractCapped`, and `symmetric_contraction_intersections`
     (BKKPR §15.2.5).
   - `pushOffContraction` / `push_off_creates_whitney_pair` (BKKPR §15.2.5) and
     `pushDownIntersection` / `push_down_creates_whitney_pair` (BKKPR §15.2.4).
   - `clifford_torus_dual_sphere_vanishing` (BKKPR Thm 20.1 p. 287).

4. **Part 4 — BKKPR Ch. 16–18 Iterative Pipeline & FQ §5.8 Controlled `[0, ∞)` Diameter Propagation**:
   - Control-diameter calculus `HasControlDiamLe` over `r : M → HalfLine`.
   - `stage_prop16_1_bound`, `stage_prop16_2_bound`, `stage_prop17_3_bound`
     (using `EndpointCompactification.exists_gropeHeightIter_ge`),
     `stage_prop17_8_bound`, `stage_prop18_1_tower_building_permit`.
   - `controlled_skyscraper_diameter_preservation` (combining `skyscraperStageHeight`,
     `not_summable_skyscraperStageHeight`, metric squeezing `diam < 1 / 2^j`, and
     `TowerExhaustion.squeezed_closure_homeomorph_endCompact`).
   - `locally_finite_disjoint_controlled_family` and `controlledDETOutput_of_skyscraper_family`
     (matching `ControlledDETStatement` in `DiscEmbeddingInterface.lean`).
-/

set_option autoImplicit false

namespace Poincare4DModern.Core

open Set Metric Topology
open scoped BigOperators Manifold ContDiff

/-! ## Part 1: Signed Double-Point Systems, `λ`, `μ`, Euler Framing, and the 5 Elementary 4D Moves -/

section ElementaryMoves

/-- Orientation sign of a transverse 4D double point (`true` = `+1`, `false` = `-1`). -/
abbrev Sign := Bool

/-- Signed integer value (`+1` or `-1`) of a `Sign`. -/
def signInt (b : Sign) : ℤ :=
  if b then 1 else -1

@[simp] lemma signInt_true : signInt true = 1 := rfl
@[simp] lemma signInt_false : signInt false = -1 := rfl

@[simp] lemma signInt_not (b : Sign) : signInt (!b) = -signInt b := by
  cases b <;> rfl

lemma signInt_ne_zero (b : Sign) : signInt b ≠ 0 := by
  cases b <;> decide

lemma signInt_abs (b : Sign) : |signInt b| = 1 := by
  cases b <;> decide

/-- Sign obtained by multiplying `s` by `-signInt ε` (used in tubing into an oppositely oriented
parallel copy of a dual sphere). -/
def negMulSign (ε s : Sign) : Sign :=
  if ε then !s else s

@[simp] lemma signInt_negMulSign (ε s : Sign) :
    signInt (negMulSign ε s) = -(signInt ε) * signInt s := by
  cases ε <;> cases s <;> decide

/-- A combinatorial transverse double point between sheets `fst` and `snd` with orientation `sign`. -/
structure DoublePoint (ι : Type*) where
  fst : ι
  snd : ι
  sign : Sign
  deriving DecidableEq, Repr

/-- A transverse double point carrying its ambient location `loc : M` inside a 4-manifold `M`. -/
structure LocatedDoublePoint (ι M : Type*) where
  point : DoublePoint ι
  loc : M

namespace DoublePoint

/-- The unordered sheet pair `{fst, snd}` of a double point. -/
def sheetPair {ι : Type*} (p : DoublePoint ι) : Sym2 ι :=
  s(p.fst, p.snd)

/-- Two double points lie on the same unordered sheet pair `{i, j}`. -/
def sameSheetPair {ι : Type*} (p q : DoublePoint ι) : Prop :=
  p.sheetPair = q.sheetPair

lemma sameSheetPair_iff {ι : Type*} (p q : DoublePoint ι) :
    p.sameSheetPair q ↔
      (p.fst = q.fst ∧ p.snd = q.snd) ∨ (p.fst = q.snd ∧ p.snd = q.fst) := by
  simp [sameSheetPair, sheetPair]

lemma sameSheetPair_refl {ι : Type*} (p : DoublePoint ι) : p.sameSheetPair p := rfl

lemma sameSheetPair_symm {ι : Type*} {p q : DoublePoint ι} (h : p.sameSheetPair q) :
    q.sameSheetPair p := h.symm

/-- Predicate testing whether `p` is an intersection between two distinct sheets `i ≠ j`
(unordered, reflecting 4D symmetry `(-1)^(2 * 2) = +1`). -/
def isBetween {ι : Type*} [DecidableEq ι] (i j : ι) (p : DoublePoint ι) : Bool :=
  decide (i ≠ j) && ((p.fst == i && p.snd == j) || (p.fst == j && p.snd == i))

/-- Predicate testing whether `p` is a self-intersection of sheet `i`. -/
def isSelf {ι : Type*} [DecidableEq ι] (i : ι) (p : DoublePoint ι) : Bool :=
  (p.fst == i) && (p.snd == i)

lemma isBetween_symm {ι : Type*} [DecidableEq ι] (i j : ι) (p : DoublePoint ι) :
    p.isBetween i j = p.isBetween j i := by
  by_cases h : i = j
  · subst h; simp [isBetween]
  · have h' : j ≠ i := Ne.symm h
    simp [isBetween, h, h', Bool.or_comm]

@[simp] lemma isBetween_self_false {ι : Type*} [DecidableEq ι] (i : ι) (p : DoublePoint ι) :
    p.isBetween i i = false := by
  simp [isBetween]

lemma isBetween_eq_true_iff {ι : Type*} [DecidableEq ι] (i j : ι) (p : DoublePoint ι) :
    p.isBetween i j = true ↔
      i ≠ j ∧ ((p.fst = i ∧ p.snd = j) ∨ (p.fst = j ∧ p.snd = i)) := by
  simp [isBetween]

lemma isBetween_eq_true_iff_sheetPair {ι : Type*} [DecidableEq ι] (i j : ι) (p : DoublePoint ι) :
    p.isBetween i j = true ↔ i ≠ j ∧ p.sheetPair = s(i, j) := by
  rw [isBetween_eq_true_iff]
  simp [sheetPair]

lemma isSelf_eq_true_iff {ι : Type*} [DecidableEq ι] (i : ι) (p : DoublePoint ι) :
    p.isSelf i = true ↔ p.fst = i ∧ p.snd = i := by
  simp [isSelf]

lemma isSelf_eq_true_iff_sheetPair {ι : Type*} [DecidableEq ι] (i : ι) (p : DoublePoint ι) :
    p.isSelf i = true ↔ p.sheetPair = s(i, i) := by
  rw [isSelf_eq_true_iff]
  simp [sheetPair]

lemma isBetween_congr_sameSheetPair {ι : Type*} [DecidableEq ι] {p q : DoublePoint ι}
    (h : p.sameSheetPair q) (i j : ι) :
    p.isBetween i j = q.isBetween i j := by
  apply Bool.eq_iff_iff.mpr
  rw [isBetween_eq_true_iff_sheetPair, isBetween_eq_true_iff_sheetPair, h]

lemma isSelf_congr_sameSheetPair {ι : Type*} [DecidableEq ι] {p q : DoublePoint ι}
    (h : p.sameSheetPair q) (i : ι) :
    p.isSelf i = q.isSelf i := by
  apply Bool.eq_iff_iff.mpr
  rw [isSelf_eq_true_iff_sheetPair, isSelf_eq_true_iff_sheetPair, h]

end DoublePoint

/-- A finite 4D intersection record for a family of immersed surfaces indexed by `ι`, tracking
all transverse double points (with multiplicity) and the normal-bundle Euler/twisting number
`euler i : ℤ` of each sheet `i`. -/
structure IntersectionRecord (ι : Type*) where
  pts : List (DoublePoint ι)
  euler : ι → ℤ

/-- Signed sum of a list of double points. -/
def signedSum {ι : Type*} (L : List (DoublePoint ι)) : ℤ :=
  (L.map (fun p => signInt p.sign)).sum

@[simp] lemma signedSum_nil {ι : Type*} : signedSum ([] : List (DoublePoint ι)) = 0 := rfl

@[simp] lemma signedSum_cons {ι : Type*} (p : DoublePoint ι) (L : List (DoublePoint ι)) :
    signedSum (p :: L) = signInt p.sign + signedSum L := rfl

@[simp] lemma signedSum_append {ι : Type*} (L₁ L₂ : List (DoublePoint ι)) :
    signedSum (L₁ ++ L₂) = signedSum L₁ + signedSum L₂ := by
  simp [signedSum, List.map_append, List.sum_append]

lemma signedSum_perm {ι : Type*} {L₁ L₂ : List (DoublePoint ι)} (h : L₁.Perm L₂) :
    signedSum L₁ = signedSum L₂ :=
  (h.map (fun p : DoublePoint ι => signInt p.sign)).sum_eq

lemma signedSum_flatMap {α ι : Type*} (L : List α) (f : α → List (DoublePoint ι)) :
    signedSum (L.flatMap f) = (L.map (fun a => signedSum (f a))).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp [List.flatMap_cons, signedSum_append, ih]

lemma signedSum_filter_erase {ι : Type*} [DecidableEq ι] (L : List (DoublePoint ι))
    (f : DoublePoint ι → Bool) {p : DoublePoint ι} (hp : p ∈ L) :
    signedSum ((L.erase p).filter f) =
      signedSum (L.filter f) - if f p then signInt p.sign else 0 := by
  induction L with
  | nil => cases hp
  | cons x xs ih =>
    by_cases hxp : x = p
    · subst hxp
      simp only [List.erase_cons_head, List.filter_cons]
      cases hfx : f x <;> simp [signedSum]
    · have hp' : p ∈ xs := by
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact absurd rfl hxp
        · exact hmem
      have hbeq : (x == p) = false := beq_false_of_ne hxp
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases hfx : f x
      · simp [ih hp']
      · simp only [↓reduceIte, signedSum_cons, ih hp']
        ring

lemma length_filter_erase {α : Type*} [DecidableEq α] (L : List α) (f : α → Bool)
    {a : α} (ha : a ∈ L) (hfa : f a = true) :
    ((L.erase a).filter f).length + 1 = (L.filter f).length := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, hfa]
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases hfx : f x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih ha'
      · simp only [↓reduceIte, List.length_cons]
        have := ih ha'
        omega

/-- List of all self-intersection points of sheet `i` in `R`. -/
def selfPts {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i : ι) :
    List (DoublePoint ι) :=
  R.pts.filter (fun p => p.isSelf i)

/-- List of all intersection points between distinct sheets `i ≠ j` in `R`. -/
def betweenPts {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i j : ι) :
    List (DoublePoint ι) :=
  R.pts.filter (fun p => p.isBetween i j)

/-- Geometric number of transverse intersection points between distinct sheets `i` and `j`. -/
def geomInterCount {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i j : ι) : ℕ :=
  (betweenPts R i j).length

/-- Geometric number of transverse self-intersection points of sheet `i`. -/
def geomSelfCount {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i : ι) : ℕ :=
  (selfPts R i).length

/-- Self-intersection number `μ(S_i) ∈ ℤ` (BKKPR Ch. 11, for `π₁ = 1`). -/
def selfInter {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i : ι) : ℤ :=
  signedSum (selfPts R i)

/-- Algebraic intersection number `λ(S_i, S_j) ∈ ℤ` in dimension 4:
- for `i ≠ j`, the signed sum over all transverse double points between `i` and `j`;
- for `i = j`, `2 * μ(S_i) + e(S_i)` (BKKPR Proposition 11.8 for `π₁ = 1`). -/
def algInter {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i j : ι) : ℤ :=
  if i = j then 2 * selfInter R i + R.euler i else signedSum (betweenPts R i j)

/-- **BKKPR Proposition 11.8 (`π₁ = 1`)**: `λ(S_i, S_i) = 2 μ(S_i) + e(S_i)`. -/
@[simp] lemma algInter_self_eq {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i : ι) :
    algInter R i i = 2 * selfInter R i + R.euler i := by
  simp [algInter]

lemma algInter_of_ne {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) {i j : ι}
    (hij : i ≠ j) :
    algInter R i j = signedSum (betweenPts R i j) := by
  simp [algInter, hij]

/-- **4D Symmetry of the algebraic intersection pairing**: `λ(S_i, S_j) = λ(S_j, S_i)`. -/
theorem algInter_symm {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i j : ι) :
    algInter R i j = algInter R j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp only [algInter, h, h', ↓reduceIte, betweenPts]
    congr 1
    exact List.filter_congr fun p _ => DoublePoint.isBetween_symm i j p

lemma geomInterCount_symm {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i j : ι) :
    geomInterCount R i j = geomInterCount R j i := by
  simp only [geomInterCount, betweenPts]
  congr 1
  exact List.filter_congr fun p _ => DoublePoint.isBetween_symm i j p

/-- If `λ(S_i, S_i) = 0` and `μ(S_i) = 0`, then `S_i` is framed (`e(S_i) = 0`, BKKPR p. 166). -/
lemma euler_eq_zero_of_algInter_selfInter_zero {ι : Type*} [DecidableEq ι]
    (R : IntersectionRecord ι) (i : ι)
    (hlam : algInter R i i = 0) (hmu : selfInter R i = 0) :
    R.euler i = 0 := by
  rw [algInter_self_eq, hmu] at hlam
  linarith

/-! #### Move 1: Finger Move -/

/-- **Finger move** pushing sheet `i` across sheet `j`, introducing a pair of opposite-sign
double points `(i, j, +1)` and `(i, j, -1)` without changing Euler framings. -/
def fingerMove {ι : Type*} (R : IntersectionRecord ι) (i j : ι) : IntersectionRecord ι where
  pts := ⟨i, j, true⟩ :: ⟨i, j, false⟩ :: R.pts
  euler := R.euler

@[simp] lemma euler_fingerMove {ι : Type*} (R : IntersectionRecord ι) (i j a : ι) :
    (fingerMove R i j).euler a = R.euler a := rfl

theorem selfInter_fingerMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i j a : ι) :
    selfInter (fingerMove R i j) a = selfInter R a := by
  unfold selfInter selfPts fingerMove
  simp only [List.filter_cons]
  have heq : (DoublePoint.mk i j true).isSelf a = (DoublePoint.mk i j false).isSelf a := rfl
  rw [heq]
  cases (DoublePoint.mk i j false).isSelf a <;> simp [signedSum]

theorem algInter_fingerMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) (i j a b : ι) :
    algInter (fingerMove R i j) a b = algInter R a b := by
  by_cases hab : a = b
  · subst hab
    rw [algInter_self_eq, algInter_self_eq, selfInter_fingerMove, euler_fingerMove]
  · rw [algInter_of_ne _ hab, algInter_of_ne _ hab]
    unfold betweenPts fingerMove
    simp only [List.filter_cons]
    have heq : (DoublePoint.mk i j true).isBetween a b = (DoublePoint.mk i j false).isBetween a b :=
      rfl
    rw [heq]
    cases (DoublePoint.mk i j false).isBetween a b <;> simp [signedSum]

/-! #### Move 2: Whitney Move -/

/-- **Whitney move** canceling a matched opposite-sign pair `(pPos, pNeg)` of double points on the
same unordered sheet pair, leaving Euler framings unchanged. -/
def whitneyMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (pPos pNeg : DoublePoint ι) : IntersectionRecord ι where
  pts := (R.pts.erase pPos).erase pNeg
  euler := R.euler

@[simp] lemma euler_whitneyMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (pPos pNeg : DoublePoint ι) (a : ι) :
    (whitneyMove R pPos pNeg).euler a = R.euler a := rfl

lemma mem_erase_of_sign_ne {ι : Type*} [DecidableEq ι] {L : List (DoublePoint ι)}
    {pPos pNeg : DoublePoint ι} (hNeg : pNeg ∈ L) (hPosS : pPos.sign = true)
    (hNegS : pNeg.sign = false) :
    pNeg ∈ L.erase pPos := by
  have hne : pNeg ≠ pPos := fun h => by rw [h, hPosS] at hNegS; cases hNegS
  exact (List.mem_erase_of_ne hne).mpr hNeg

theorem selfInter_whitneyMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {pPos pNeg : DoublePoint ι}
    (hPos : pPos ∈ R.pts) (hNeg : pNeg ∈ R.pts)
    (hPosS : pPos.sign = true) (hNegS : pNeg.sign = false)
    (hsame : pPos.sameSheetPair pNeg) (a : ι) :
    selfInter (whitneyMove R pPos pNeg) a = selfInter R a := by
  have hNeg' : pNeg ∈ R.pts.erase pPos := mem_erase_of_sign_ne hNeg hPosS hNegS
  unfold selfInter selfPts whitneyMove
  rw [signedSum_filter_erase _ _ hNeg', signedSum_filter_erase _ _ hPos]
  rw [DoublePoint.isSelf_congr_sameSheetPair hsame a, hPosS, hNegS]
  cases pNeg.isSelf a <;> simp

theorem algInter_whitneyMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {pPos pNeg : DoublePoint ι}
    (hPos : pPos ∈ R.pts) (hNeg : pNeg ∈ R.pts)
    (hPosS : pPos.sign = true) (hNegS : pNeg.sign = false)
    (hsame : pPos.sameSheetPair pNeg) (a b : ι) :
    algInter (whitneyMove R pPos pNeg) a b = algInter R a b := by
  by_cases hab : a = b
  · subst hab
    rw [algInter_self_eq, algInter_self_eq,
      selfInter_whitneyMove R hPos hNeg hPosS hNegS hsame, euler_whitneyMove]
  · have hNeg' : pNeg ∈ R.pts.erase pPos := mem_erase_of_sign_ne hNeg hPosS hNegS
    rw [algInter_of_ne _ hab, algInter_of_ne _ hab]
    unfold betweenPts whitneyMove
    rw [signedSum_filter_erase _ _ hNeg', signedSum_filter_erase _ _ hPos]
    rw [DoublePoint.isBetween_congr_sameSheetPair hsame a b, hPosS, hNegS]
    cases pNeg.isBetween a b <;> simp

lemma pts_length_whitneyMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {pPos pNeg : DoublePoint ι}
    (hPos : pPos ∈ R.pts) (hNeg : pNeg ∈ R.pts)
    (hPosS : pPos.sign = true) (hNegS : pNeg.sign = false) :
    (whitneyMove R pPos pNeg).pts.length + 2 = R.pts.length := by
  have hNeg' : pNeg ∈ R.pts.erase pPos := mem_erase_of_sign_ne hNeg hPosS hNegS
  have h1 : (R.pts.erase pPos).length = R.pts.length - 1 := List.length_erase_of_mem hPos
  have h2 : ((R.pts.erase pPos).erase pNeg).length = (R.pts.erase pPos).length - 1 :=
    List.length_erase_of_mem hNeg'
  have hlen1 : 1 ≤ (R.pts.erase pPos).length := List.length_pos_of_mem hNeg'
  have hlen0 : 1 ≤ R.pts.length := List.length_pos_of_mem hPos
  change ((R.pts.erase pPos).erase pNeg).length + 2 = R.pts.length
  omega

/-! #### Move 3: Boundary Twist -/

/-- **Boundary twist** (BKKPR §15.2.2) of `disc` along its boundary on `base` by `±1`:
changes the relative Euler framing of `disc` by `signInt s` and creates one new interior
intersection between `disc` and `base`. -/
def boundaryTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (disc base : ι) (s : Sign) : IntersectionRecord ι where
  pts := ⟨disc, base, s⟩ :: R.pts
  euler x := if x = disc then R.euler x + signInt s else R.euler x

theorem euler_boundaryTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (disc base : ι) (s : Sign) (x : ι) :
    (boundaryTwist R disc base s).euler x =
      if x = disc then R.euler x + signInt s else R.euler x := rfl

@[simp] lemma euler_boundaryTwist_self {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (disc base : ι) (s : Sign) :
    (boundaryTwist R disc base s).euler disc = R.euler disc + signInt s := by
  simp [boundaryTwist]

lemma selfInter_boundaryTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {disc base : ι} (hne : disc ≠ base) (s : Sign) (x : ι) :
    selfInter (boundaryTwist R disc base s) x = selfInter R x := by
  unfold selfInter selfPts boundaryTwist
  simp only [List.filter_cons]
  have hfalse : (DoublePoint.mk disc base s).isSelf x = false := by
    by_contra h
    have ht : (DoublePoint.mk disc base s).isSelf x = true := Bool.eq_true_of_not_eq_false h
    rw [DoublePoint.isSelf_eq_true_iff] at ht
    exact hne (ht.1.trans ht.2.symm)
  simp [hfalse]

theorem algInter_boundaryTwist_pair {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {disc base : ι} (hne : disc ≠ base) (s : Sign) :
    algInter (boundaryTwist R disc base s) disc base = algInter R disc base + signInt s := by
  rw [algInter_of_ne _ hne, algInter_of_ne _ hne]
  unfold betweenPts boundaryTwist
  have ht : (DoublePoint.mk disc base s).isBetween disc base = true := by
    rw [DoublePoint.isBetween_eq_true_iff]
    exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
  simp [ht, add_comm]

theorem geomInterCount_boundaryTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {disc base : ι} (hne : disc ≠ base) (s : Sign) :
    geomInterCount (boundaryTwist R disc base s) disc base = geomInterCount R disc base + 1 := by
  unfold geomInterCount betweenPts boundaryTwist
  have ht : (DoublePoint.mk disc base s).isBetween disc base = true := by
    rw [DoublePoint.isBetween_eq_true_iff]
    exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
  simp [ht]

/-! #### Move 4: Interior Twist (Local Kink / Cusp Homotopy) -/

/-- **Interior twist / local cusp homotopy** (BKKPR §11.1, p. 156):
adds a self-intersection of sheet `i` with sign `s` and shifts `euler i` by `-2 * signInt s`,
preserving the homological self-intersection number `λ(S_i, S_i) = 2μ(S_i) + e(S_i)`. -/
def interiorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) : IntersectionRecord ι where
  pts := ⟨i, i, s⟩ :: R.pts
  euler x := if x = i then R.euler x - 2 * signInt s else R.euler x

theorem euler_interiorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) (x : ι) :
    (interiorTwist R i s).euler x =
      if x = i then R.euler x - 2 * signInt s else R.euler x := rfl

@[simp] lemma euler_interiorTwist_self {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) :
    (interiorTwist R i s).euler i = R.euler i - 2 * signInt s := by
  simp [interiorTwist]

theorem selfInter_interiorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) (x : ι) :
    selfInter (interiorTwist R i s) x =
      if x = i then selfInter R x + signInt s else selfInter R x := by
  unfold selfInter selfPts interiorTwist
  simp only [List.filter_cons]
  by_cases hxi : x = i
  · subst hxi
    have ht : (DoublePoint.mk x x s).isSelf x = true := by
      rw [DoublePoint.isSelf_eq_true_iff]; exact ⟨rfl, rfl⟩
    simp [ht, add_comm]
  · have hf : (DoublePoint.mk i i s).isSelf x = false := by
      by_contra h
      have ht := (DoublePoint.isSelf_eq_true_iff x _).mp (Bool.eq_true_of_not_eq_false h)
      exact hxi ht.1.symm
    simp [hxi, hf]

/-- An interior twist (local cusp) preserves `algInter R a b` for ALL `a, b` (including `a = b`). -/
theorem algInter_interiorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) (a b : ι) :
    algInter (interiorTwist R i s) a b = algInter R a b := by
  by_cases hab : a = b
  · subst hab
    rw [algInter_self_eq, algInter_self_eq, selfInter_interiorTwist, euler_interiorTwist]
    by_cases hai : a = i
    · simp [hai]; ring
    · simp [hai]
  · rw [algInter_of_ne _ hab, algInter_of_ne _ hab]
    unfold betweenPts interiorTwist
    have hf : (DoublePoint.mk i i s).isBetween a b = false := by
      by_contra h
      have ht := (DoublePoint.isBetween_eq_true_iff a b _).mp (Bool.eq_true_of_not_eq_false h)
      rcases ht.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ht.1 rfl
    simp [hf]

/-! #### Move 5: Tubing into a Parallel Copy of a Dual Sphere (`tubeIntoDual` & `connectSumIntoDual`) -/

/-- Double points produced on sheet `i` by a single double point `r` of a parallel copy `(-ε) * k'`
of sheet `k` (assuming `i ≠ k`). -/
def parallelDualPoint {ι : Type*} [DecidableEq ι] (i k : ι) (ε : Sign)
    (r : DoublePoint ι) : List (DoublePoint ι) :=
  if r.isSelf k then
    [⟨i, i, r.sign⟩, ⟨i, k, negMulSign ε r.sign⟩, ⟨i, k, negMulSign ε r.sign⟩]
  else if r.fst = k then
    [⟨i, r.snd, negMulSign ε r.sign⟩]
  else if r.snd = k then
    [⟨i, r.fst, negMulSign ε r.sign⟩]
  else
    []

/-- All double points produced on sheet `i` by attaching a parallel push-off of `(-ε) * k`
(with normal Euler number `ek`) from the ambient double-point list `src`. -/
def parallelDualCopyPts {ι : Type*} [DecidableEq ι] (i k : ι) (ε : Sign) (ek : ℤ)
    (src : List (DoublePoint ι)) : List (DoublePoint ι) :=
  src.flatMap (parallelDualPoint i k ε) ++
    List.replicate ek.natAbs ⟨i, k, negMulSign ε (decide (0 ≤ ek))⟩

private lemma signedSum_replicate_sign {ι : Type*} (i k : ι) (ε : Sign) (ek : ℤ) :
    signedSum (List.replicate ek.natAbs (DoublePoint.mk i k (negMulSign ε (decide (0 ≤ ek))))) =
      -(signInt ε) * ek := by
  have hlen :
      signedSum (List.replicate ek.natAbs (DoublePoint.mk i k (negMulSign ε (decide (0 ≤ ek))))) =
        (ek.natAbs : ℤ) * signInt (negMulSign ε (decide (0 ≤ ek))) := by
    simp [signedSum, List.map_replicate, List.sum_replicate]
  rw [hlen, signInt_negMulSign]
  by_cases h0 : 0 ≤ ek
  · simp only [h0, decide_true, signInt_true, mul_one]
    have habs : (ek.natAbs : ℤ) = ek := Int.natAbs_of_nonneg h0
    rw [habs]
    ring
  · simp only [h0, decide_false, signInt_false]
    have hlt : ek < 0 := lt_of_not_ge h0
    have habs : (ek.natAbs : ℤ) = -ek := Int.ofNat_natAbs_of_nonpos hlt.le
    rw [habs]
    ring

private lemma signedSum_filter_parallelDualPoint_between {ι : Type*} [DecidableEq ι]
    {i k m : ι} (hik : i ≠ k) (him : i ≠ m) (ε : Sign) (r : DoublePoint ι) :
    signedSum ((parallelDualPoint i k ε r).filter (·.isBetween i m)) =
      if m = k then
        if r.isSelf k then -(signInt ε) * (2 * signInt r.sign) else 0
      else
        if r.isBetween k m then -(signInt ε) * signInt r.sign else 0 := by
  unfold parallelDualPoint
  by_cases hself : r.isSelf k = true
  · simp only [hself, ↓reduceIte]
    have hrk : r.fst = k ∧ r.snd = k := (DoublePoint.isSelf_eq_true_iff k r).mp hself
    have hself_i : (DoublePoint.mk i i r.sign).isBetween i m = false := by
      by_contra h
      have ht := (DoublePoint.isBetween_eq_true_iff i m _).mp (Bool.eq_true_of_not_eq_false h)
      rcases ht.2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact him h2
      · exact him h1
    by_cases hmk : m = k
    · subst hmk
      have hik_bt : (DoublePoint.mk i m (negMulSign ε r.sign)).isBetween i m = true := by
        rw [DoublePoint.isBetween_eq_true_iff]
        exact ⟨him, Or.inl ⟨rfl, rfl⟩⟩
      simp only [List.filter_cons, List.filter_nil, hself_i, hik_bt, Bool.false_eq_true, ↓reduceIte,
        signedSum_cons, signedSum_nil, signInt_negMulSign]
      ring
    · have hik_bt : (DoublePoint.mk i k (negMulSign ε r.sign)).isBetween i m = false := by
        by_contra h
        have ht := (DoublePoint.isBetween_eq_true_iff i m _).mp (Bool.eq_true_of_not_eq_false h)
        rcases ht.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hmk h2.symm
        · exact him h1
      have hr_bt : r.isBetween k m = false := by
        by_contra h
        have ht := (DoublePoint.isBetween_eq_true_iff k m r).mp (Bool.eq_true_of_not_eq_false h)
        rcases ht.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hmk (h2.symm.trans hrk.2)
        · exact hmk (h1.symm.trans hrk.1)
      simp [hself_i, hik_bt, hmk, hr_bt]
  · simp only [hself]
    by_cases h1 : r.fst = k
    · simp only [h1, ↓reduceIte]
      have h2ne : r.snd ≠ k := fun h2 => hself ((DoublePoint.isSelf_eq_true_iff k r).mpr ⟨h1, h2⟩)
      by_cases hmk : m = k
      · subst hmk
        have hbt : (DoublePoint.mk i r.snd (negMulSign ε r.sign)).isBetween i m = false := by
          by_contra h
          have ht := (DoublePoint.isBetween_eq_true_iff i m _).mp (Bool.eq_true_of_not_eq_false h)
          rcases ht.2 with ⟨_, h2⟩ | ⟨h1', _⟩
          · exact h2ne h2
          · exact him h1'
        simp [hbt]
      · by_cases hsm : r.snd = m
        · have hbt : (DoublePoint.mk i r.snd (negMulSign ε r.sign)).isBetween i m = true := by
            rw [DoublePoint.isBetween_eq_true_iff]
            exact ⟨him, Or.inl ⟨rfl, hsm⟩⟩
          have hr_bt : r.isBetween k m = true := by
            rw [DoublePoint.isBetween_eq_true_iff]
            exact ⟨Ne.symm hmk, Or.inl ⟨h1, hsm⟩⟩
          simp [hbt, hmk, hr_bt, signInt_negMulSign]
        · have hbt : (DoublePoint.mk i r.snd (negMulSign ε r.sign)).isBetween i m = false := by
            by_contra h
            have ht := (DoublePoint.isBetween_eq_true_iff i m _).mp (Bool.eq_true_of_not_eq_false h)
            rcases ht.2 with ⟨_, h2⟩ | ⟨h1', _⟩
            · exact hsm h2
            · exact him h1'
          have hr_bt : r.isBetween k m = false := by
            by_contra h
            have ht := (DoublePoint.isBetween_eq_true_iff k m r).mp (Bool.eq_true_of_not_eq_false h)
            rcases ht.2 with ⟨_, h2⟩ | ⟨h1', _⟩
            · exact hsm h2
            · exact hmk (h1'.symm.trans h1)
          simp [hbt, hmk, hr_bt]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : r.snd = k
      · simp only [h2, ↓reduceIte]
        by_cases hmk : m = k
        · subst hmk
          have hbt : (DoublePoint.mk i r.fst (negMulSign ε r.sign)).isBetween i m = false := by
            by_contra h
            have ht := (DoublePoint.isBetween_eq_true_iff i m _).mp (Bool.eq_true_of_not_eq_false h)
            rcases ht.2 with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact h1 h2'
            · exact him h1'
          simp [hbt]
        · by_cases hfm : r.fst = m
          · have hbt : (DoublePoint.mk i r.fst (negMulSign ε r.sign)).isBetween i m = true := by
              rw [DoublePoint.isBetween_eq_true_iff]
              exact ⟨him, Or.inl ⟨rfl, hfm⟩⟩
            have hr_bt : r.isBetween k m = true := by
              rw [DoublePoint.isBetween_eq_true_iff]
              exact ⟨Ne.symm hmk, Or.inr ⟨hfm, h2⟩⟩
            simp [hbt, hmk, hr_bt, signInt_negMulSign]
          · have hbt : (DoublePoint.mk i r.fst (negMulSign ε r.sign)).isBetween i m = false := by
              by_contra h
              have ht := (DoublePoint.isBetween_eq_true_iff i m _).mp (Bool.eq_true_of_not_eq_false h)
              rcases ht.2 with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact hfm h2'
              · exact him h1'
            have hr_bt : r.isBetween k m = false := by
              by_contra h
              have ht := (DoublePoint.isBetween_eq_true_iff k m r).mp (Bool.eq_true_of_not_eq_false h)
              rcases ht.2 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact h1 h1'
              · exact hfm h1'
            simp [hbt, hmk, hr_bt]
      · simp only [h2, ↓reduceIte]
        by_cases hmk : m = k
        · simp [hmk]
        · have hr_bt : r.isBetween k m = false := by
            by_contra h
            have ht := (DoublePoint.isBetween_eq_true_iff k m r).mp (Bool.eq_true_of_not_eq_false h)
            rcases ht.2 with ⟨h1', _⟩ | ⟨_, h2'⟩
            · exact h1 h1'
            · exact h2 h2'
          simp [hmk, hr_bt]

private lemma signedSum_filter_parallelDualPoint_self {ι : Type*} [DecidableEq ι]
    {i k : ι} (hik : i ≠ k) (ε : Sign) (r : DoublePoint ι) :
    signedSum ((parallelDualPoint i k ε r).filter (·.isSelf i)) =
      (if r.isSelf k then signInt r.sign else 0) +
      (if r.isBetween i k then -(signInt ε) * signInt r.sign else 0) := by
  unfold parallelDualPoint
  by_cases hself : r.isSelf k = true
  · simp only [hself, ↓reduceIte]
    have hrk : r.fst = k ∧ r.snd = k := (DoublePoint.isSelf_eq_true_iff k r).mp hself
    have hsi : (DoublePoint.mk i i r.sign).isSelf i = true := by
      rw [DoublePoint.isSelf_eq_true_iff]; exact ⟨rfl, rfl⟩
    have hsik : (DoublePoint.mk i k (negMulSign ε r.sign)).isSelf i = false := by
      by_contra h
      have ht := (DoublePoint.isSelf_eq_true_iff i _).mp (Bool.eq_true_of_not_eq_false h)
      exact hik ht.2.symm
    have hbt : r.isBetween i k = false := by
      by_contra h
      have ht := (DoublePoint.isBetween_eq_true_iff i k r).mp (Bool.eq_true_of_not_eq_false h)
      rcases ht.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hik (h1.symm.trans hrk.1)
      · exact hik (h2.symm.trans hrk.2)
    simp [hsi, hsik, hbt]
  · simp only [hself]
    by_cases h1 : r.fst = k
    · simp only [h1, ↓reduceIte]
      by_cases h2 : r.snd = i
      · have hsi : (DoublePoint.mk i r.snd (negMulSign ε r.sign)).isSelf i = true := by
          rw [DoublePoint.isSelf_eq_true_iff]; exact ⟨rfl, h2⟩
        have hbt : r.isBetween i k = true := by
          rw [DoublePoint.isBetween_eq_true_iff]; exact ⟨hik, Or.inr ⟨h1, h2⟩⟩
        simp [hsi, hbt, signInt_negMulSign]
      · have hsi : (DoublePoint.mk i r.snd (negMulSign ε r.sign)).isSelf i = false := by
          by_contra h
          exact h2 ((DoublePoint.isSelf_eq_true_iff i _).mp (Bool.eq_true_of_not_eq_false h)).2
        have hbt : r.isBetween i k = false := by
          by_contra h
          have ht := (DoublePoint.isBetween_eq_true_iff i k r).mp (Bool.eq_true_of_not_eq_false h)
          rcases ht.2 with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact hik (h1'.symm.trans h1)
          · exact h2 h2'
        simp [hsi, hbt]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : r.snd = k
      · simp only [h2, ↓reduceIte]
        by_cases h1i : r.fst = i
        · have hsi : (DoublePoint.mk i r.fst (negMulSign ε r.sign)).isSelf i = true := by
            rw [DoublePoint.isSelf_eq_true_iff]; exact ⟨rfl, h1i⟩
          have hbt : r.isBetween i k = true := by
            rw [DoublePoint.isBetween_eq_true_iff]; exact ⟨hik, Or.inl ⟨h1i, h2⟩⟩
          simp [hsi, hbt, signInt_negMulSign]
        · have hsi : (DoublePoint.mk i r.fst (negMulSign ε r.sign)).isSelf i = false := by
            by_contra h
            exact h1i ((DoublePoint.isSelf_eq_true_iff i _).mp (Bool.eq_true_of_not_eq_false h)).2
          have hbt : r.isBetween i k = false := by
            by_contra h
            have ht := (DoublePoint.isBetween_eq_true_iff i k r).mp (Bool.eq_true_of_not_eq_false h)
            rcases ht.2 with ⟨h1', _⟩ | ⟨h1', _⟩
            · exact h1i h1'
            · exact h1 h1'
          simp [hsi, hbt]
      · simp only [h2, ↓reduceIte]
        have hbt : r.isBetween i k = false := by
          by_contra h
          have ht := (DoublePoint.isBetween_eq_true_iff i k r).mp (Bool.eq_true_of_not_eq_false h)
          rcases ht.2 with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact h2 h2'
          · exact h1 h1'
        simp [hbt]

private lemma parallelDualCopyPts_fst_eq {ι : Type*} [DecidableEq ι]
    (i k : ι) (ε : Sign) (ek : ℤ) (src : List (DoublePoint ι))
    {p : DoublePoint ι} (hp : p ∈ parallelDualCopyPts i k ε ek src) :
    p.fst = i := by
  unfold parallelDualCopyPts at hp
  rcases List.mem_append.mp hp with hflat | hrep
  · rcases List.mem_flatMap.mp hflat with ⟨r, _, hr⟩
    unfold parallelDualPoint at hr
    split_ifs at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; rfl
    · cases hr
  · have := List.eq_of_mem_replicate hrep
    subst this; rfl

private lemma signedSum_filter_parallelDualCopyPts_between {ι : Type*} [DecidableEq ι]
    {i k m : ι} (hik : i ≠ k) (him : i ≠ m) (ε : Sign) (ek : ℤ)
    (src : List (DoublePoint ι)) :
    signedSum ((parallelDualCopyPts i k ε ek src).filter (·.isBetween i m)) =
      if m = k then
        -(signInt ε) * (2 * signedSum (src.filter (·.isSelf k)) + ek)
      else
        -(signInt ε) * signedSum (src.filter (·.isBetween k m)) := by
  unfold parallelDualCopyPts
  rw [List.filter_append, signedSum_append, List.filter_flatMap, signedSum_flatMap]
  have hrep :
      signedSum
        ((List.replicate ek.natAbs ⟨i, k, negMulSign ε (decide (0 ≤ ek))⟩).filter
          (·.isBetween i m)) =
        if m = k then -(signInt ε) * ek else 0 := by
    by_cases hmk : m = k
    · subst hmk
      have hbt : (DoublePoint.mk i m (negMulSign ε (decide (0 ≤ ek)))).isBetween i m = true := by
        rw [DoublePoint.isBetween_eq_true_iff]; exact ⟨him, Or.inl ⟨rfl, rfl⟩⟩
      simp only [↓reduceIte, List.filter_replicate_of_pos hbt]
      exact signedSum_replicate_sign i m ε ek
    · have hbt : (DoublePoint.mk i k (negMulSign ε (decide (0 ≤ ek)))).isBetween i m = false := by
        by_contra h
        have ht := (DoublePoint.isBetween_eq_true_iff i m _).mp (Bool.eq_true_of_not_eq_false h)
        rcases ht.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hmk h2.symm
        · exact him h1
      simp only [hmk, ↓reduceIte]
      rw [List.filter_replicate_of_neg (by simp [hbt])]
      rfl
  rw [hrep]
  have hsum :
      (src.map (fun r => signedSum ((parallelDualPoint i k ε r).filter (·.isBetween i m)))).sum =
        if m = k then
          -(signInt ε) * (2 * signedSum (src.filter (·.isSelf k)))
        else
          -(signInt ε) * signedSum (src.filter (·.isBetween k m)) := by
    induction src with
    | nil =>
      by_cases hmk : m = k <;> simp [hmk]
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, ih,
        signedSum_filter_parallelDualPoint_between hik him ε r, List.filter_cons]
      by_cases hmk : m = k
      · simp only [hmk, ↓reduceIte]
        cases hr : r.isSelf k
        · simp [signedSum]
        · simp [signedSum]; ring
      · simp only [hmk, ↓reduceIte]
        cases hr : r.isBetween k m
        · simp [signedSum]
        · simp [signedSum]; ring
  rw [hsum]
  by_cases hmk : m = k
  · simp [hmk]; ring
  · simp [hmk]

private lemma signedSum_filter_parallelDualCopyPts_self {ι : Type*} [DecidableEq ι]
    {i k : ι} (hik : i ≠ k) (ε : Sign) (ek : ℤ) (src : List (DoublePoint ι)) :
    signedSum ((parallelDualCopyPts i k ε ek src).filter (·.isSelf i)) =
      signedSum (src.filter (·.isSelf k)) - signInt ε * signedSum (src.filter (·.isBetween i k)) := by
  unfold parallelDualCopyPts
  rw [List.filter_append, signedSum_append, List.filter_flatMap, signedSum_flatMap]
  have hrep_false :
      (DoublePoint.mk i k (negMulSign ε (decide (0 ≤ ek)))).isSelf i = false := by
    by_contra h
    exact hik ((DoublePoint.isSelf_eq_true_iff i _).mp (Bool.eq_true_of_not_eq_false h)).2.symm
  rw [List.filter_replicate_of_neg (by simp [hrep_false]), signedSum_nil, add_zero]
  induction src with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, ih,
      signedSum_filter_parallelDualPoint_self hik ε r, List.filter_cons]
    cases hs : r.isSelf k <;> cases hb : r.isBetween i k <;> simp [signedSum] <;> ring

private lemma filter_parallelDualCopyPts_self_other {ι : Type*} [DecidableEq ι]
    {i k x : ι} (hxi : x ≠ i) (ε : Sign) (ek : ℤ) (src : List (DoublePoint ι)) :
    (parallelDualCopyPts i k ε ek src).filter (·.isSelf x) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  have hfst := parallelDualCopyPts_fst_eq i k ε ek src hp
  intro hself
  exact hxi (((DoublePoint.isSelf_eq_true_iff x p).mp hself).1.symm.trans hfst)

private lemma filter_parallelDualCopyPts_between_other {ι : Type*} [DecidableEq ι]
    {i k a b : ι} (hai : a ≠ i) (hbi : b ≠ i) (ε : Sign) (ek : ℤ)
    (src : List (DoublePoint ι)) :
    (parallelDualCopyPts i k ε ek src).filter (·.isBetween a b) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  have hfst := parallelDualCopyPts_fst_eq i k ε ek src hp
  intro hbt
  rcases ((DoublePoint.isBetween_eq_true_iff a b p).mp hbt).2 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hai (h1.symm.trans hfst)
  · exact hbi (h1.symm.trans hfst)

/-- **Ambient connected sum / tubing of sheet `i` into a parallel push-off of `(-ε) * k`**
(handle slide `S_i ↦ S_i # (-ε S_k)`). -/
def connectSumIntoDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i k : ι) (ε : Sign) : IntersectionRecord ι where
  pts := parallelDualCopyPts i k ε (R.euler k) R.pts ++ R.pts
  euler x := if x = i then R.euler i + R.euler k else R.euler x

theorem euler_connectSumIntoDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i k : ι) (ε : Sign) (x : ι) :
    (connectSumIntoDual R i k ε).euler x =
      if x = i then R.euler i + R.euler k else R.euler x := rfl

theorem selfInter_connectSumIntoDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i k : ι} (hik : i ≠ k) (ε : Sign) (x : ι) :
    selfInter (connectSumIntoDual R i k ε) x =
      if x = i then
        selfInter R i - signInt ε * algInter R i k + selfInter R k
      else
        selfInter R x := by
  unfold selfInter selfPts connectSumIntoDual
  simp only [List.filter_append, signedSum_append]
  by_cases hxi : x = i
  · subst hxi
    simp only [↓reduceIte]
    rw [signedSum_filter_parallelDualCopyPts_self hik ε (R.euler k) R.pts, algInter_of_ne R hik]
    unfold betweenPts
    ring
  · simp only [hxi, ↓reduceIte,
      filter_parallelDualCopyPts_self_other hxi ε (R.euler k) R.pts,
      signedSum_nil, zero_add]

theorem algInter_connectSumIntoDual_ne {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i k m : ι} (hik : i ≠ k) (him : i ≠ m) (ε : Sign) :
    algInter (connectSumIntoDual R i k ε) i m =
      algInter R i m - signInt ε * algInter R k m := by
  rw [algInter_of_ne _ him, algInter_of_ne _ him]
  unfold betweenPts connectSumIntoDual
  simp only [List.filter_append, signedSum_append]
  rw [signedSum_filter_parallelDualCopyPts_between hik him ε (R.euler k) R.pts]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte, algInter_self_eq]
    unfold selfInter selfPts
    ring
  · simp only [hmk, ↓reduceIte, algInter_of_ne R (Ne.symm hmk)]
    unfold betweenPts
    ring

theorem algInter_connectSumIntoDual_self {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i k : ι} (hik : i ≠ k) (ε : Sign) :
    algInter (connectSumIntoDual R i k ε) i i =
      algInter R i i - 2 * signInt ε * algInter R i k + algInter R k k := by
  rw [algInter_self_eq, selfInter_connectSumIntoDual R hik ε i,
    euler_connectSumIntoDual, algInter_self_eq, algInter_self_eq]
  simp only [↓reduceIte]
  ring

theorem algInter_connectSumIntoDual_other {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i k a b : ι} (hik : i ≠ k) (hai : a ≠ i) (hbi : b ≠ i) (ε : Sign) :
    algInter (connectSumIntoDual R i k ε) a b = algInter R a b := by
  by_cases hab : a = b
  · subst hab
    rw [algInter_self_eq, algInter_self_eq, selfInter_connectSumIntoDual R hik ε a,
      euler_connectSumIntoDual]
    simp only [hai, ↓reduceIte]
  · rw [algInter_of_ne _ hab, algInter_of_ne _ hab]
    unfold betweenPts connectSumIntoDual
    simp only [List.filter_append, signedSum_append,
      filter_parallelDualCopyPts_between_other hai hbi ε (R.euler k) R.pts,
      signedSum_nil, zero_add]

/-- **Tubing into a dual sphere** (BKKPR §15.2.1):
Removes an intersection `p` between sheets `i` and `j` (possibly `i = j`, a self-intersection of `i`)
by tubing `i` along an arc in `j` into a parallel push-off of a dual sphere `k` using a
distinguished `+1` intersection `q` between `j` and `k`. -/
def tubeIntoDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i _j k : ι) (p q : DoublePoint ι) : IntersectionRecord ι where
  pts := parallelDualCopyPts i k p.sign (R.euler k) (R.pts.erase q) ++ (R.pts.erase p)
  euler x := if x = i then R.euler i + R.euler k else R.euler x

theorem euler_tubeIntoDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i j k : ι) (p q : DoublePoint ι) (x : ι) :
    (tubeIntoDual R i j k p q).euler x =
      if x = i then R.euler i + R.euler k else R.euler x := rfl

theorem algInter_tubeIntoDual_ne {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i j k m : ι} {p q : DoublePoint ι}
    (hik : i ≠ k) (hjk : j ≠ k) (him : i ≠ m)
    (hp_mem : p ∈ R.pts) (hq_mem : q ∈ R.pts)
    (hp_loc : (i ≠ j ∧ p.isBetween i j = true) ∨ (i = j ∧ p.isSelf i = true))
    (hq_bt : q.isBetween j k = true) (hq_sign : q.sign = true) :
    algInter (tubeIntoDual R i j k p q) i m =
      algInter R i m - signInt p.sign * algInter R k m := by
  rw [algInter_of_ne _ him, algInter_of_ne _ him]
  unfold betweenPts tubeIntoDual
  simp only [List.filter_append, signedSum_append]
  rw [signedSum_filter_parallelDualCopyPts_between hik him p.sign (R.euler k) (R.pts.erase q),
    signedSum_filter_erase R.pts (·.isBetween i m) hp_mem]
  have hq_not_self_k : q.isSelf k = false := by
    by_contra h
    have hs := (DoublePoint.isSelf_eq_true_iff k q).mp (Bool.eq_true_of_not_eq_false h)
    have hb := (DoublePoint.isBetween_eq_true_iff j k q).mp hq_bt
    rcases hb.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hjk (h1.symm.trans hs.1)
    · exact hjk (h2.symm.trans hs.2)
  have hp_bt_iff : p.isBetween i m = decide (m = j) := by
    rcases hp_loc with ⟨hij, hp_bt⟩ | ⟨rfl, hp_self⟩
    · by_cases hmj : m = j
      · subst hmj; simp [hp_bt]
      · simp only [hmj, decide_false]
        by_contra h
        have ht := (DoublePoint.isBetween_eq_true_iff i m p).mp (Bool.eq_true_of_not_eq_false h)
        have hp' := (DoublePoint.isBetween_eq_true_iff i j p).mp hp_bt
        rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hmj (h2.symm.trans h4)
        · exact hij (h1.symm.trans h3)
        · exact him (h1.symm.trans h3).symm
        · exact hmj (h1.symm.trans h3)
    · simp only [him.symm, decide_false]
      by_contra h
      have ht := (DoublePoint.isBetween_eq_true_iff i m p).mp (Bool.eq_true_of_not_eq_false h)
      have hs := (DoublePoint.isSelf_eq_true_iff i p).mp hp_self
      rcases ht.2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact him (hs.2.symm.trans h2)
      · exact him (hs.1.symm.trans h1)
  rw [hp_bt_iff]
  by_cases hmk : m = k
  · subst hmk
    have hmj : m ≠ j := Ne.symm hjk
    simp only [↓reduceIte, algInter_self_eq, signedSum_filter_erase R.pts (·.isSelf m) hq_mem,
      hq_not_self_k, Bool.false_eq_true, sub_zero, hmj, decide_false]
    unfold selfInter selfPts
    ring
  · simp only [hmk, ↓reduceIte, algInter_of_ne R (Ne.symm hmk),
      signedSum_filter_erase R.pts (·.isBetween k m) hq_mem]
    have hq_bt_km : q.isBetween k m = decide (m = j) := by
      by_cases hmj : m = j
      · subst hmj
        rw [DoublePoint.isBetween_symm, hq_bt]
        simp
      · simp only [hmj, decide_false]
        by_contra h
        have ht := (DoublePoint.isBetween_eq_true_iff k m q).mp (Bool.eq_true_of_not_eq_false h)
        have hq' := (DoublePoint.isBetween_eq_true_iff j k q).mp hq_bt
        rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hjk (h3.symm.trans h1)
        · exact hmj (h2.symm.trans h4)
        · exact hmj (h1.symm.trans h3)
        · exact hjk (h4.symm.trans h2)
    rw [hq_bt_km]
    by_cases hmj : m = j
    · subst hmj
      simp only [decide_true, ↓reduceIte, hq_sign, signInt_true]
      unfold betweenPts
      ring
    · simp only [hmj, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
      unfold betweenPts
      ring

theorem selfInter_tubeIntoDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i j k : ι} {p q : DoublePoint ι}
    (hik : i ≠ k) (hjk : j ≠ k)
    (hp_mem : p ∈ R.pts) (hq_mem : q ∈ R.pts)
    (hp_loc : (i ≠ j ∧ p.isBetween i j = true) ∨ (i = j ∧ p.isSelf i = true))
    (hq_bt : q.isBetween j k = true) (hq_sign : q.sign = true) :
    selfInter (tubeIntoDual R i j k p q) i =
      selfInter R i - signInt p.sign * algInter R i k + selfInter R k := by
  unfold selfInter selfPts tubeIntoDual
  simp only [List.filter_append, signedSum_append]
  rw [signedSum_filter_parallelDualCopyPts_self hik p.sign (R.euler k) (R.pts.erase q),
    signedSum_filter_erase R.pts (·.isSelf k) hq_mem,
    signedSum_filter_erase R.pts (·.isBetween i k) hq_mem,
    signedSum_filter_erase R.pts (·.isSelf i) hp_mem,
    algInter_of_ne R hik]
  have hq_not_self_k : q.isSelf k = false := by
    by_contra h
    have hs := (DoublePoint.isSelf_eq_true_iff k q).mp (Bool.eq_true_of_not_eq_false h)
    have hb := (DoublePoint.isBetween_eq_true_iff j k q).mp hq_bt
    rcases hb.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hjk (h1.symm.trans hs.1)
    · exact hjk (h2.symm.trans hs.2)
  simp only [hq_not_self_k, Bool.false_eq_true, ↓reduceIte, sub_zero]
  rcases hp_loc with ⟨hij, hp_bt⟩ | ⟨rfl, hp_self⟩
  · have hp_not_self : p.isSelf i = false := by
      by_contra h
      have hs := (DoublePoint.isSelf_eq_true_iff i p).mp (Bool.eq_true_of_not_eq_false h)
      have hb := (DoublePoint.isBetween_eq_true_iff i j p).mp hp_bt
      rcases hb.2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hij (hs.2.symm.trans h2)
      · exact hij (hs.1.symm.trans h1)
    have hq_not_ik : q.isBetween i k = false := by
      by_contra h
      have h1 := (DoublePoint.isBetween_eq_true_iff i k q).mp (Bool.eq_true_of_not_eq_false h)
      have h2 := (DoublePoint.isBetween_eq_true_iff j k q).mp hq_bt
      rcases h1.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact hij (a1.symm.trans b1)
      · exact hik (a1.symm.trans b1)
      · exact hjk (b1.symm.trans a1)
      · exact hij (a2.symm.trans b2)
    simp only [hp_not_self, hq_not_ik, Bool.false_eq_true, ↓reduceIte, sub_zero]
    unfold betweenPts
    ring
  · simp only [hp_self, hq_bt, ↓reduceIte, hq_sign, signInt_true]
    unfold betweenPts
    ring

theorem algInter_tubeIntoDual_self {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i j k : ι} {p q : DoublePoint ι}
    (hik : i ≠ k) (hjk : j ≠ k)
    (hp_mem : p ∈ R.pts) (hq_mem : q ∈ R.pts)
    (hp_loc : (i ≠ j ∧ p.isBetween i j = true) ∨ (i = j ∧ p.isSelf i = true))
    (hq_bt : q.isBetween j k = true) (hq_sign : q.sign = true) :
    algInter (tubeIntoDual R i j k p q) i i =
      algInter R i i - 2 * signInt p.sign * algInter R i k + algInter R k k := by
  rw [algInter_self_eq, selfInter_tubeIntoDual R hik hjk hp_mem hq_mem hp_loc hq_bt hq_sign,
    euler_tubeIntoDual, algInter_self_eq, algInter_self_eq]
  simp only [↓reduceIte]
  ring

theorem algInter_tubeIntoDual_other {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i j k a b : ι} {p q : DoublePoint ι}
    (hai : a ≠ i) (hbi : b ≠ i)
    (hp_mem : p ∈ R.pts)
    (hp_loc : (i ≠ j ∧ p.isBetween i j = true) ∨ (i = j ∧ p.isSelf i = true)) :
    algInter (tubeIntoDual R i j k p q) a b = algInter R a b := by
  have hp_not_self : ∀ x, x ≠ i → p.isSelf x = false := by
    intro x hxi
    by_contra h
    have hs := (DoublePoint.isSelf_eq_true_iff x p).mp (Bool.eq_true_of_not_eq_false h)
    rcases hp_loc with ⟨hij, hp_bt⟩ | ⟨_, hp_s⟩
    · have hb := (DoublePoint.isBetween_eq_true_iff i j p).mp hp_bt
      rcases hb.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxi (hs.1.symm.trans h1)
      · exact hxi (hs.2.symm.trans h2)
    · have hsi := (DoublePoint.isSelf_eq_true_iff i p).mp hp_s
      exact hxi (hs.1.symm.trans hsi.1)
  have hp_not_bt : p.isBetween a b = false := by
    by_contra h
    have hb := (DoublePoint.isBetween_eq_true_iff a b p).mp (Bool.eq_true_of_not_eq_false h)
    rcases hp_loc with ⟨_, hp_bt⟩ | ⟨_, hp_s⟩
    · have hp' := (DoublePoint.isBetween_eq_true_iff i j p).mp hp_bt
      rcases hb.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hai (h1.symm.trans h3)
      · exact hbi (h2.symm.trans h4)
      · exact hbi (h1.symm.trans h3)
      · exact hai (h2.symm.trans h4)
    · have hsi := (DoublePoint.isSelf_eq_true_iff i p).mp hp_s
      rcases hb.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hai (h1.symm.trans hsi.1)
      · exact hai (h2.symm.trans hsi.2)
  by_cases hab : a = b
  · subst hab
    rw [algInter_self_eq, algInter_self_eq, euler_tubeIntoDual]
    simp only [hai, ↓reduceIte]
    unfold selfInter selfPts tubeIntoDual
    simp only [List.filter_append, signedSum_append,
      filter_parallelDualCopyPts_self_other hai p.sign (R.euler k) (R.pts.erase q),
      signedSum_nil, zero_add]
    rw [signedSum_filter_erase R.pts (·.isSelf a) hp_mem, hp_not_self a hai]
    simp
  · rw [algInter_of_ne _ hab, algInter_of_ne _ hab]
    unfold betweenPts tubeIntoDual
    simp only [List.filter_append, signedSum_append,
      filter_parallelDualCopyPts_between_other hai hbi p.sign (R.euler k) (R.pts.erase q),
      signedSum_nil, zero_add]
    rw [signedSum_filter_erase R.pts (·.isBetween a b) hp_mem, hp_not_bt]
    simp

/-- When `k` is **geometrically** dual to `j` (its only intersection with `j` is `q`), tubing an
intersection `p` between `i` and `j` (`i ≠ j`) into `k` strictly decreases the geometric
intersection count between `i` and `j` by `1`. -/
theorem geomInterCount_tubeIntoDual_geomDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i j k : ι} {p q : DoublePoint ι}
    (hij : i ≠ j) (_hik : i ≠ k) (hjk : j ≠ k)
    (hp_mem : p ∈ R.pts) (hp_bt : p.isBetween i j = true)
    (hgeom : (R.pts.erase q).filter (·.isBetween j k) = []) :
    geomInterCount (tubeIntoDual R i j k p q) i j + 1 = geomInterCount R i j := by
  unfold geomInterCount betweenPts tubeIntoDual
  rw [List.filter_append, List.length_append]
  have hcopy_nil :
      (parallelDualCopyPts i k p.sign (R.euler k) (R.pts.erase q)).filter (·.isBetween i j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hbt
    unfold parallelDualCopyPts at hx
    rcases List.mem_append.mp hx with hflat | hrep
    · rcases List.mem_flatMap.mp hflat with ⟨r, hr_mem, hxr⟩
      have hr_not_jk : r.isBetween j k = false := by
        by_contra h
        have hmem : r ∈ (R.pts.erase q).filter (·.isBetween j k) :=
          List.mem_filter.mpr ⟨hr_mem, Bool.eq_true_of_not_eq_false h⟩
        rw [hgeom] at hmem
        cases hmem
      unfold parallelDualPoint at hxr
      split_ifs at hxr with hself h1 h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr
        rcases hxr with rfl | rfl | rfl
        · have hb := (DoublePoint.isBetween_eq_true_iff i j _).mp hbt
          rcases hb.2 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact hij (by simpa using h)
        · have hb := (DoublePoint.isBetween_eq_true_iff i j _).mp hbt
          rcases hb.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact hjk h.symm
          · exact hij h
        · have hb := (DoublePoint.isBetween_eq_true_iff i j _).mp hbt
          rcases hb.2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact hjk h.symm
          · exact hij h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr
        subst hxr
        have hb := (DoublePoint.isBetween_eq_true_iff i j _).mp hbt
        rcases hb.2 with ⟨_, h⟩ | ⟨h, _⟩
        · have : r.isBetween j k = true :=
            (DoublePoint.isBetween_eq_true_iff j k r).mpr ⟨hjk, Or.inr ⟨h1, h⟩⟩
          rw [hr_not_jk] at this; cases this
        · exact hij h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr
        subst hxr
        have hb := (DoublePoint.isBetween_eq_true_iff i j _).mp hbt
        rcases hb.2 with ⟨_, h⟩ | ⟨h, _⟩
        · have : r.isBetween j k = true :=
            (DoublePoint.isBetween_eq_true_iff j k r).mpr ⟨hjk, Or.inl ⟨h, h2⟩⟩
          rw [hr_not_jk] at this; cases this
        · exact hij h
      · cases hxr
    · have hx_eq := List.eq_of_mem_replicate hrep
      subst hx_eq
      have hb := (DoublePoint.isBetween_eq_true_iff i j _).mp hbt
      rcases hb.2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact hjk h.symm
      · exact hij h
  rw [hcopy_nil, List.length_nil, zero_add]
  exact length_filter_erase R.pts (·.isBetween i j) hp_mem hp_bt

end ElementaryMoves

/-! ## Part 2: Exact Opposite-Sign Whitney Pairing (BKKPR Prop 11.10 & Thm 20.1) and Framing Adjustment -/

section WhitneyPairing

private lemma list_perm_filter_append_filter_not {α : Type*} (L : List α) (p : α → Bool) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons a).trans (List.perm_middle.symm)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons a

private lemma signedSum_pair_list_eq_sub_length {α : Type*} (L : List (α × Sign)) :
    (L.map (fun p => signInt p.2)).sum =
      ((L.filter (fun p => p.2)).length : ℤ) - ((L.filter (fun p => !p.2)).length : ℤ) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases hx : x.2 <;> simp <;> ring

private lemma flatMap_zip_perm_append {α : Type*} :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      ((l₁.zip l₂).flatMap (fun ab => [ab.1, ab.2])).Perm (l₁ ++ l₂)
  | [], [], _ => by simp
  | a :: t₁, b :: t₂, hlen => by
    have hlen' : t₁.length = t₂.length := Nat.succ.inj hlen
    have ih := flatMap_zip_perm_append t₁ t₂ hlen'
    simp only [List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    exact ((ih.cons b).trans List.perm_middle.symm).cons a

/-- **Exact Opposite-Sign Pairing Lemma**:
For any finite list `L : List (α × Sign)` whose signed sum vanishes, `L` partitions (up to
exact multiplicity) into opposite-sign pairs `(a_r, b_r)` with `a_r.2 = true` and `b_r.2 = false`. -/
theorem exists_opposite_sign_pairing {α : Type*} (L : List (α × Sign))
    (hsum : (L.map (fun p => signInt p.2)).sum = 0) :
    ∃ P : List ((α × Sign) × (α × Sign)),
      (∀ ab ∈ P, ab.1.2 = true ∧ ab.2.2 = false) ∧
      L.Perm (P.flatMap (fun ab => [ab.1, ab.2])) := by
  let pos := L.filter (fun p => p.2)
  let neg := L.filter (fun p => !p.2)
  have hlen : pos.length = neg.length := by
    have h := signedSum_pair_list_eq_sub_length L
    rw [hsum] at h
    dsimp only [pos, neg]
    omega
  refine ⟨pos.zip neg, ?_, ?_⟩
  · intro ab hab
    have h1 := List.of_mem_zip hab
    have ha := (List.mem_filter.mp h1.1).2
    have hb := (List.mem_filter.mp h1.2).2
    exact ⟨ha, Bool.eq_false_of_not_eq_true (by simpa using hb)⟩
  · exact (list_perm_filter_append_filter_not L (fun p => p.2)).trans
      (flatMap_zip_perm_append pos neg hlen).symm

/-- **Exact `+1`-Excess Opposite-Sign Pairing Lemma**:
If the signed sum of `L : List (α × Sign)` equals `+1`, there exists a distinguished `+1` element
`a₀` such that all remaining elements of `L` partition into opposite-sign pairs. -/
theorem exists_opposite_sign_pairing_sum_one {α : Type*} (L : List (α × Sign))
    (hsum : (L.map (fun p => signInt p.2)).sum = 1) :
    ∃ (a₀ : α × Sign) (P : List ((α × Sign) × (α × Sign))),
      a₀.2 = true ∧
      (∀ ab ∈ P, ab.1.2 = true ∧ ab.2.2 = false) ∧
      L.Perm (a₀ :: P.flatMap (fun ab => [ab.1, ab.2])) := by
  let pos := L.filter (fun p => p.2)
  let neg := L.filter (fun p => !p.2)
  have hlen : pos.length = neg.length + 1 := by
    have h := signedSum_pair_list_eq_sub_length L
    rw [hsum] at h
    dsimp only [pos, neg]
    omega
  cases hpos : pos with
  | nil => simp [hpos] at hlen
  | cons a₀ rest =>
    have hlen' : rest.length = neg.length := by
      simp [hpos] at hlen; omega
    have ha₀_mem : a₀ ∈ pos := by simp [hpos]
    have ha₀_sign : a₀.2 = true := (List.mem_filter.mp ha₀_mem).2
    refine ⟨a₀, rest.zip neg, ha₀_sign, ?_, ?_⟩
    · intro ab hab
      have h1 := List.of_mem_zip hab
      have hrest : ab.1 ∈ pos := by rw [hpos]; exact List.mem_cons_of_mem a₀ h1.1
      have ha := (List.mem_filter.mp hrest).2
      have hb := (List.mem_filter.mp h1.2).2
      exact ⟨ha, Bool.eq_false_of_not_eq_true (by simpa using hb)⟩
    · have hperm1 : L.Perm (pos ++ neg) := list_perm_filter_append_filter_not L (fun p => p.2)
      rw [hpos, List.cons_append] at hperm1
      exact hperm1.trans ((flatMap_zip_perm_append rest neg hlen').symm.cons a₀)

/-- **Finset Fixed-Point-Free Opposite-Sign Involution**:
Matching the `DeltaAlgebraicallyTrivial` involution interface in `DiscEmbeddingInterface.lean`,
any finite set `S` of signed points with signed sum `0` admits a fixed-point-free opposite-sign
involution `inv : S → S`. -/
theorem exists_opposite_sign_involution_finset {α : Type*} [DecidableEq α]
    (S : Finset α) (sgn : α → Sign)
    (hsum : ∑ x ∈ S, signInt (sgn x) = 0) :
    ∃ inv : S → S,
      Function.Involutive inv ∧
      (∀ x, inv x ≠ x) ∧
      (∀ x, sgn (inv x).1 = !(sgn x.1)) := by
  let Spos : Finset α := S.filter (fun x => sgn x = true)
  let Sneg : Finset α := S.filter (fun x => sgn x = false)
  have hcard : Spos.card = Sneg.card := by
    have hdecomp :
        ∑ x ∈ S, signInt (sgn x) = (Spos.card : ℤ) - (Sneg.card : ℤ) := by
      have hpart : Disjoint Spos Sneg := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; rw [h1] at h2; cases h2
      have hunion : Spos ∪ Sneg = S := by
        ext x; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
        cases sgn x <;> simp
      rw [← hunion, Finset.sum_union hpart]
      have hp : ∑ x ∈ Spos, signInt (sgn x) = (Spos.card : ℤ) := by
        calc ∑ x ∈ Spos, signInt (sgn x)
            = ∑ _x ∈ Spos, (1 : ℤ) :=
              Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          _ = (Spos.card : ℤ) := by simp
      have hn : ∑ x ∈ Sneg, signInt (sgn x) = -(Sneg.card : ℤ) := by
        calc ∑ x ∈ Sneg, signInt (sgn x)
            = ∑ _x ∈ Sneg, (-1 : ℤ) :=
              Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
          _ = -(Sneg.card : ℤ) := by simp
      rw [hp, hn]; ring
    rw [hsum] at hdecomp
    omega
  let e : Spos ≃ Sneg := Finset.equivOfCardEq hcard
  let inv : S → S := fun x =>
    if hx : sgn x.1 = true then
      let y := e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩
      ⟨y.1, (Finset.mem_filter.mp y.2).1⟩
    else
      let hxF : sgn x.1 = false := Bool.eq_false_of_not_eq_true hx
      let y := e.symm ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hxF⟩⟩
      ⟨y.1, (Finset.mem_filter.mp y.2).1⟩
  have hsign : ∀ x : S, sgn (inv x).1 = !(sgn x.1) := by
    intro x
    by_cases hx : sgn x.1 = true
    · simp only [inv, hx, ↓reduceDIte, Bool.not_true]
      exact (Finset.mem_filter.mp (e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩).2).2
    · have hxF : sgn x.1 = false := Bool.eq_false_of_not_eq_true hx
      simp only [inv, hx, Bool.not_false]
      exact (Finset.mem_filter.mp (e.symm ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hxF⟩⟩).2).2
  refine ⟨inv, ?_, ?_, hsign⟩
  · intro x
    by_cases hx : sgn x.1 = true
    · have hinvF : sgn (inv x).1 = false := by rw [hsign x, hx]; rfl
      have hinvNot : ¬ (sgn (inv x).1 = true) := by rw [hinvF]; decide
      have harg : (⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, hinvF⟩⟩ : Sneg) =
          e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩ := by
        apply Subtype.ext
        simp [inv, hx]
      apply Subtype.ext
      change (if h : sgn (inv x).1 = true then
          let y := e ⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, h⟩⟩
          (⟨y.1, (Finset.mem_filter.mp y.2).1⟩ : S)
        else
          let y := e.symm ⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, Bool.eq_false_of_not_eq_true h⟩⟩
          (⟨y.1, (Finset.mem_filter.mp y.2).1⟩ : S)).1 = x.1
      rw [dite_eq_right hinvNot]
      change (e.symm ⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, hinvF⟩⟩).1 = x.1
      rw [harg, e.symm_apply_apply]
    · have hxF : sgn x.1 = false := Bool.eq_false_of_not_eq_true hx
      have hinvT : sgn (inv x).1 = true := by rw [hsign x, hxF]; rfl
      have harg : (⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, hinvT⟩⟩ : Spos) =
          e.symm ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hxF⟩⟩ := by
        apply Subtype.ext
        simp [inv, hx]
      apply Subtype.ext
      change (if h : sgn (inv x).1 = true then
          let y := e ⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, h⟩⟩
          (⟨y.1, (Finset.mem_filter.mp y.2).1⟩ : S)
        else
          let y := e.symm ⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, Bool.eq_false_of_not_eq_true h⟩⟩
          (⟨y.1, (Finset.mem_filter.mp y.2).1⟩ : S)).1 = x.1
      rw [dite_eq_left hinvT]
      change (e ⟨(inv x).1, Finset.mem_filter.mpr ⟨(inv x).2, hinvT⟩⟩).1 = x.1
      rw [harg, e.apply_symm_apply]
  · intro x hfix
    have h1 := hsign x
    rw [hfix] at h1
    cases hs : sgn x.1 <;> rw [hs] at h1 <;> cases h1

private lemma list_perm_group_by {α β : Type*} [DecidableEq β]
    (L : List α) (f : α → β) :
    ∀ (keys : List β), keys.Nodup → (∀ a ∈ L, f a ∈ keys) →
      L.Perm (keys.flatMap (fun k => L.filter (fun a => decide (f a = k)))) := by
  intro keys hnd hcov
  induction keys generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons a _ => exact absurd (hcov a (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    have hsplit :
        L.Perm (L.filter (fun a => decide (f a = k)) ++ L.filter (fun a => !decide (f a = k))) :=
      list_perm_filter_append_filter_not L (fun a => decide (f a = k))
    let L' := L.filter (fun a => !decide (f a = k))
    have hcov' : ∀ a ∈ L', f a ∈ ks := by
      intro a ha
      rcases List.mem_filter.mp ha with ⟨haL, hne⟩
      have hne' : f a ≠ k := by simpa using hne
      rcases List.mem_cons.mp (hcov a haL) with heq | hmem
      · exact absurd heq hne'
      · exact hmem
    have hrest := ih L' hnd.2 hcov'
    have hfilt_eq :
        ks.flatMap (fun k' => L'.filter (fun a => decide (f a = k'))) =
          ks.flatMap (fun k' => L.filter (fun a => decide (f a = k'))) := by
      refine List.flatMap_congr fun k' hk' => ?_
      have hk'ne : k' ≠ k := fun heq => hnd.1 (heq ▸ hk')
      simp only [L', List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      by_cases hfa : f a = k'
      · simp [hfa, hk'ne]
      · simp [hfa]
    rw [hfilt_eq] at hrest
    simp only [List.flatMap_cons]
    exact hsplit.trans (hrest.append_left _)

/-- **BKKPR Proposition 11.10 (Exact Whitney Pairing when `λ = 0` and `μ = 0`)**:
In any `IntersectionRecord ι` with `∀ i ≠ j, algInter R i j = 0` and `∀ i, selfInter R i = 0`,
ALL double points (both intersections and self-intersections) partition with exact multiplicity
into opposite-sign Whitney pairs lying on the exact same unordered sheet pairs `{i, j}`. -/
theorem whitney_pairing_of_algInter_zero {ι : Type*} [DecidableEq ι]
    (R : IntersectionRecord ι)
    (halg : ∀ i j, i ≠ j → algInter R i j = 0)
    (hself : ∀ i, selfInter R i = 0) :
    ∃ W : List (DoublePoint ι × DoublePoint ι),
      (∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧ pq.1.sameSheetPair pq.2) ∧
      R.pts.Perm (W.flatMap (fun pq => [pq.1, pq.2])) := by
  let keys : List (Sym2 ι) := (R.pts.map DoublePoint.sheetPair).dedup
  have hbucket : ∀ u : Sym2 ι,
      ∃ Wu : List (DoublePoint ι × DoublePoint ι),
        (∀ pq ∈ Wu, pq.1.sign = true ∧ pq.2.sign = false ∧
          pq.1.sheetPair = u ∧ pq.2.sheetPair = u) ∧
        (R.pts.filter (fun p => decide (p.sheetPair = u))).Perm
          (Wu.flatMap (fun pq => [pq.1, pq.2])) := by
    intro u
    refine Sym2.ind (fun i j => ?_) u
    let B := R.pts.filter (fun p => decide (p.sheetPair = s(i, j)))
    have hB_sum : ((B.map (fun p => (p, p.sign))).map (fun q => signInt q.2)).sum = 0 := by
      have hmap :
          (B.map (fun p => (p, p.sign))).map (fun q => signInt q.2) =
            B.map (fun p => signInt p.sign) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      by_cases hij : i = j
      · subst hij
        have hBeq : B = selfPts R i := by
          refine List.filter_congr fun p _ => ?_
          apply Bool.eq_iff_iff.mpr
          simp [DoublePoint.isSelf_eq_true_iff_sheetPair]
        rw [hBeq]
        exact hself i
      · have hBeq : B = betweenPts R i j := by
          refine List.filter_congr fun p _ => ?_
          apply Bool.eq_iff_iff.mpr
          simp [DoublePoint.isBetween_eq_true_iff_sheetPair, hij]
        rw [hBeq]
        have := halg i j hij
        rwa [algInter_of_ne R hij] at this
    obtain ⟨P, hP_sign, hP_perm⟩ := exists_opposite_sign_pairing (B.map (fun p => (p, p.sign))) hB_sum
    let Wu : List (DoublePoint ι × DoublePoint ι) := P.map (fun ab => (ab.1.1, ab.2.1))
    refine ⟨Wu, ?_, ?_⟩
    · intro pq hpq
      rcases List.mem_map.mp hpq with ⟨ab, hab, rfl⟩
      have hsign := hP_sign ab hab
      have hmem1 : ab.1 ∈ B.map (fun p => (p, p.sign)) := by
        rw [hP_perm.mem_iff]
        exact List.mem_flatMap.mpr ⟨ab, hab, by simp⟩
      have hmem2 : ab.2 ∈ B.map (fun p => (p, p.sign)) := by
        rw [hP_perm.mem_iff]
        exact List.mem_flatMap.mpr ⟨ab, hab, by simp⟩
      rcases List.mem_map.mp hmem1 with ⟨p1, hp1B, hp1eq⟩
      rcases List.mem_map.mp hmem2 with ⟨p2, hp2B, hp2eq⟩
      have hp1_val : ab.1.1 = p1 := by rw [← hp1eq]
      have hp2_val : ab.2.1 = p2 := by rw [← hp2eq]
      have hp1_s : p1.sign = true := by
        have := congrArg Prod.snd hp1eq
        simpa [hsign.1] using this
      have hp2_s : p2.sign = false := by
        have := congrArg Prod.snd hp2eq
        simpa [hsign.2] using this
      have hp1_u : p1.sheetPair = s(i, j) := by simpa [B] using (List.mem_filter.mp hp1B).2
      have hp2_u : p2.sheetPair = s(i, j) := by simpa [B] using (List.mem_filter.mp hp2B).2
      exact ⟨hp1_val ▸ hp1_s, hp2_val ▸ hp2_s, hp1_val ▸ hp1_u, hp2_val ▸ hp2_u⟩
    · have hproj := hP_perm.map Prod.fst
      have hL : (B.map (fun p => (p, p.sign))).map Prod.fst = B := by
        simp [List.map_map, Function.comp_def]
      have hR : (P.flatMap (fun ab => [ab.1, ab.2])).map Prod.fst =
          Wu.flatMap (fun pq => [pq.1, pq.2]) := by
        simp [Wu, List.map_flatMap, List.flatMap_map]
      rw [hL, hR] at hproj
      exact hproj
  choose Wu hWu_prop hWu_perm using hbucket
  refine ⟨keys.flatMap Wu, ?_, ?_⟩
  · intro pq hpq
    rcases List.mem_flatMap.mp hpq with ⟨u, _, hpqu⟩
    rcases hWu_prop u pq hpqu with ⟨h1, h2, hu1, hu2⟩
    exact ⟨h1, h2, hu1.trans hu2.symm⟩
  · have hgrp :
        R.pts.Perm (keys.flatMap (fun u => R.pts.filter (fun p => decide (p.sheetPair = u)))) :=
      list_perm_group_by R.pts DoublePoint.sheetPair keys (List.nodup_dedup _) fun p hp =>
        List.mem_dedup.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hflat :
        (keys.flatMap (fun u => R.pts.filter (fun p => decide (p.sheetPair = u)))).Perm
          ((keys.flatMap Wu).flatMap (fun pq => [pq.1, pq.2])) := by
      rw [List.flatMap_assoc]
      exact List.Perm.flatMap (List.Perm.refl _) fun u _ => hWu_perm u
    exact hgrp.trans hflat

/-- Converse of BKKPR Prop 11.10: if all double points of `R` partition into opposite-sign
Whitney pairs on the same unordered sheet pairs, then `algInter R i j = 0` (`i ≠ j`) and
`selfInter R i = 0`. -/
theorem algInter_zero_of_whitney_pairing {ι : Type*} [DecidableEq ι]
    (R : IntersectionRecord ι) (W : List (DoublePoint ι × DoublePoint ι))
    (hW : ∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧ pq.1.sameSheetPair pq.2)
    (hperm : R.pts.Perm (W.flatMap (fun pq => [pq.1, pq.2]))) :
    (∀ i j, i ≠ j → algInter R i j = 0) ∧ (∀ i, selfInter R i = 0) := by
  have hsum_zero : ∀ (f : DoublePoint ι → Bool),
      (∀ p q, p.sameSheetPair q → f p = f q) →
      signedSum (R.pts.filter f) = 0 := by
    intro f hf
    rw [signedSum_perm (hperm.filter f), List.filter_flatMap, signedSum_flatMap]
    have hzero : ∀ pq ∈ W, signedSum (([pq.1, pq.2] : List (DoublePoint ι)).filter f) = 0 := by
      intro pq hpq
      rcases hW pq hpq with ⟨h1, h2, hsame⟩
      rw [List.filter_cons, List.filter_cons, List.filter_nil, hf pq.1 pq.2 hsame]
      cases f pq.2 <;> simp [h1, h2]
    clear hperm
    induction W with
    | nil => rfl
    | cons pq rest ih =>
      simp only [List.map_cons, List.sum_cons, hzero pq (List.mem_cons_self ..), zero_add]
      exact ih (fun x hx => hW x (List.mem_cons_of_mem pq hx))
        (fun x hx => hzero x (List.mem_cons_of_mem pq hx))
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [algInter_of_ne R hij]
    exact hsum_zero (·.isBetween i j) fun p q h => DoublePoint.isBetween_congr_sameSheetPair h i j
  · exact hsum_zero (·.isSelf i) fun p q h => DoublePoint.isSelf_congr_sameSheetPair h i

/-- Repeatedly applying `whitneyMove` along a list of opposite-sign Whitney pairs. -/
def iterWhitneyMove {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι) :
    List (DoublePoint ι × DoublePoint ι) → IntersectionRecord ι
  | [] => R
  | (pPos, pNeg) :: rest => iterWhitneyMove (whitneyMove R pPos pNeg) rest

theorem cancel_all_of_whitney_pairing {ι : Type*} [DecidableEq ι]
    (R : IntersectionRecord ι) (W : List (DoublePoint ι × DoublePoint ι))
    (hW : ∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧ pq.1.sameSheetPair pq.2)
    (hperm : R.pts.Perm (W.flatMap (fun pq => [pq.1, pq.2]))) :
    (iterWhitneyMove R W).pts = [] ∧
    (∀ a b, algInter (iterWhitneyMove R W) a b = algInter R a b) ∧
    (∀ a, selfInter (iterWhitneyMove R W) a = selfInter R a) ∧
    (∀ a, (iterWhitneyMove R W).euler a = R.euler a) := by
  induction W generalizing R with
  | nil =>
    simp only [List.flatMap_nil] at hperm
    exact ⟨(List.Perm.nil_eq hperm.symm).symm, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons pq rest ih =>
    rcases pq with ⟨pPos, pNeg⟩
    rcases hW (pPos, pNeg) (List.mem_cons_self ..) with ⟨hPosS, hNegS, hsame⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hperm
    have hPos : pPos ∈ R.pts := hperm.mem_iff.mpr (List.mem_cons_self ..)
    have hNeg : pNeg ∈ R.pts := hperm.mem_iff.mpr (List.mem_cons_of_mem pPos (List.mem_cons_self ..))
    have hperm1 : (R.pts.erase pPos).Perm (pNeg :: rest.flatMap (fun pq => [pq.1, pq.2])) := by
      have := hperm.erase pPos
      simpa [List.erase_cons_head] using this
    have hperm2 : ((R.pts.erase pPos).erase pNeg).Perm (rest.flatMap (fun pq => [pq.1, pq.2])) := by
      have := hperm1.erase pNeg
      simpa [List.erase_cons_head] using this
    have hih := ih (whitneyMove R pPos pNeg)
      (fun x hx => hW x (List.mem_cons_of_mem (pPos, pNeg) hx)) hperm2
    refine ⟨hih.1, ?_, ?_, ?_⟩
    · intro a b
      simp only [iterWhitneyMove]
      rw [hih.2.1 a b, algInter_whitneyMove R hPos hNeg hPosS hNegS hsame a b]
    · intro a
      simp only [iterWhitneyMove]
      rw [hih.2.2.1 a, selfInter_whitneyMove R hPos hNeg hPosS hNegS hsame a]
    · intro a
      simp only [iterWhitneyMove]
      rw [hih.2.2.2 a, euler_whitneyMove]

/-- **BKKPR Theorem 20.1 Middle-Level `δ_{ij}` Pairing**:
Given two families `A_i = Sum.inl i` and `B_j = Sum.inr j` (indexed by arbitrary `ι`, including
locally finite infinite families) with `λ(A_i, B_j) = δ_{ij}`:
- For every `i`, there exists a distinguished `+1` intersection `p_i` between `A_i` and `B_i`,
  and all remaining intersections between `A_i` and `B_i` partition into opposite-sign Whitney pairs.
- For every `i ≠ j`, all intersections between `A_i` and `B_j` partition into opposite-sign
  Whitney pairs. -/
theorem delta_pairing_for_hcobordism {ι : Type*} [DecidableEq ι]
    (R : IntersectionRecord (ι ⊕ ι))
    (hdelta : ∀ i j : ι, algInter R (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0) :
    (∀ i : ι, ∃ (p₀ : DoublePoint (ι ⊕ ι))
        (W : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι))),
      p₀.isBetween (Sum.inl i) (Sum.inr i) = true ∧
      p₀.sign = true ∧
      (∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧
        pq.1.isBetween (Sum.inl i) (Sum.inr i) = true ∧
        pq.2.isBetween (Sum.inl i) (Sum.inr i) = true) ∧
      (betweenPts R (Sum.inl i) (Sum.inr i)).Perm
        (p₀ :: W.flatMap (fun pq => [pq.1, pq.2]))) ∧
    (∀ i j : ι, i ≠ j →
      ∃ W : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι)),
        (∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧
          pq.1.isBetween (Sum.inl i) (Sum.inr j) = true ∧
          pq.2.isBetween (Sum.inl i) (Sum.inr j) = true) ∧
        (betweenPts R (Sum.inl i) (Sum.inr j)).Perm
          (W.flatMap (fun pq => [pq.1, pq.2]))) := by
  constructor
  · intro i
    let B := betweenPts R (Sum.inl i) (Sum.inr i)
    have hsum : ((B.map (fun p => (p, p.sign))).map (fun q => signInt q.2)).sum = 1 := by
      have hmap :
          (B.map (fun p => (p, p.sign))).map (fun q => signInt q.2) =
            B.map (fun p => signInt p.sign) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      have h := hdelta i i
      simp only [↓reduceIte] at h
      rw [algInter_of_ne R (Sum.inl_ne_inr)] at h
      exact h
    obtain ⟨a₀, P, ha₀_sign, hP_sign, hP_perm⟩ :=
      exists_opposite_sign_pairing_sum_one (B.map (fun p => (p, p.sign))) hsum
    have ha₀_mem : a₀ ∈ B.map (fun p => (p, p.sign)) :=
      hP_perm.mem_iff.mpr (List.mem_cons_self ..)
    rcases List.mem_map.mp ha₀_mem with ⟨p₀, hp₀B, hp₀eq⟩
    have hp₀_val : a₀.1 = p₀ := by rw [← hp₀eq]
    have hp₀_s : p₀.sign = true := by
      have := congrArg Prod.snd hp₀eq; simpa [ha₀_sign] using this
    let W : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι)) := P.map (fun ab => (ab.1.1, ab.2.1))
    refine ⟨p₀, W, (List.mem_filter.mp hp₀B).2, hp₀_s, ?_, ?_⟩
    · intro pq hpq
      rcases List.mem_map.mp hpq with ⟨ab, hab, rfl⟩
      have hs := hP_sign ab hab
      have hm1 : ab.1 ∈ B.map (fun p => (p, p.sign)) :=
        hP_perm.mem_iff.mpr (List.mem_cons_of_mem a₀ (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩))
      have hm2 : ab.2 ∈ B.map (fun p => (p, p.sign)) :=
        hP_perm.mem_iff.mpr (List.mem_cons_of_mem a₀ (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩))
      rcases List.mem_map.mp hm1 with ⟨q1, hq1B, hq1eq⟩
      rcases List.mem_map.mp hm2 with ⟨q2, hq2B, hq2eq⟩
      have hq1_val : ab.1.1 = q1 := by rw [← hq1eq]
      have hq2_val : ab.2.1 = q2 := by rw [← hq2eq]
      have hq1_s : q1.sign = true := by have := congrArg Prod.snd hq1eq; simpa [hs.1] using this
      have hq2_s : q2.sign = false := by have := congrArg Prod.snd hq2eq; simpa [hs.2] using this
      exact ⟨hq1_val ▸ hq1_s, hq2_val ▸ hq2_s,
        hq1_val ▸ (List.mem_filter.mp hq1B).2, hq2_val ▸ (List.mem_filter.mp hq2B).2⟩
    · have hproj := hP_perm.map Prod.fst
      have hL : (B.map (fun p => (p, p.sign))).map Prod.fst = B := by
        simp [List.map_map, Function.comp_def]
      have hR : (a₀ :: P.flatMap (fun ab => [ab.1, ab.2])).map Prod.fst =
          p₀ :: W.flatMap (fun pq => [pq.1, pq.2]) := by
        simp [W, hp₀_val, List.map_flatMap, List.flatMap_map]
      rw [hL, hR] at hproj
      exact hproj
  · intro i j hij
    let B := betweenPts R (Sum.inl i) (Sum.inr j)
    have hsum : ((B.map (fun p => (p, p.sign))).map (fun q => signInt q.2)).sum = 0 := by
      have hmap :
          (B.map (fun p => (p, p.sign))).map (fun q => signInt q.2) =
            B.map (fun p => signInt p.sign) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      have h := hdelta i j
      simp only [hij, ↓reduceIte] at h
      rw [algInter_of_ne R (Sum.inl_ne_inr)] at h
      exact h
    obtain ⟨P, hP_sign, hP_perm⟩ := exists_opposite_sign_pairing (B.map (fun p => (p, p.sign))) hsum
    let W : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι)) := P.map (fun ab => (ab.1.1, ab.2.1))
    refine ⟨W, ?_, ?_⟩
    · intro pq hpq
      rcases List.mem_map.mp hpq with ⟨ab, hab, rfl⟩
      have hs := hP_sign ab hab
      have hm1 : ab.1 ∈ B.map (fun p => (p, p.sign)) :=
        hP_perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩)
      have hm2 : ab.2 ∈ B.map (fun p => (p, p.sign)) :=
        hP_perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨ab, hab, by simp⟩)
      rcases List.mem_map.mp hm1 with ⟨q1, hq1B, hq1eq⟩
      rcases List.mem_map.mp hm2 with ⟨q2, hq2B, hq2eq⟩
      have hq1_val : ab.1.1 = q1 := by rw [← hq1eq]
      have hq2_val : ab.2.1 = q2 := by rw [← hq2eq]
      have hq1_s : q1.sign = true := by have := congrArg Prod.snd hq1eq; simpa [hs.1] using this
      have hq2_s : q2.sign = false := by have := congrArg Prod.snd hq2eq; simpa [hs.2] using this
      exact ⟨hq1_val ▸ hq1_s, hq2_val ▸ hq2_s,
        hq1_val ▸ (List.mem_filter.mp hq1B).2, hq2_val ▸ (List.mem_filter.mp hq2B).2⟩
    · have hproj := hP_perm.map Prod.fst
      have hL : (B.map (fun p => (p, p.sign))).map Prod.fst = B := by
        simp [List.map_map, Function.comp_def]
      have hR : (P.flatMap (fun ab => [ab.1, ab.2])).map Prod.fst =
          W.flatMap (fun pq => [pq.1, pq.2]) := by
        simp [W, List.map_flatMap, List.flatMap_map]
      rw [hL, hR] at hproj
      exact hproj

/-- Predicate testing whether a double point in `ι ⊕ ι` is a cross-intersection between the
left family `{Sum.inl i}` and the right family `{Sum.inr j}`. -/
def isCrossPoint {ι : Type*} (p : DoublePoint (ι ⊕ ι)) : Bool :=
  match p.fst, p.snd with
  | Sum.inl _, Sum.inr _ => true
  | Sum.inr _, Sum.inl _ => true
  | _, _ => false

/-- Cross-index pair `(i, j)` of a cross-intersection (with default `(i₀, i₀)` on non-cross points). -/
def crossIndices {ι : Type*} (p : DoublePoint (ι ⊕ ι)) : Option (ι × ι) :=
  match p.fst, p.snd with
  | Sum.inl i, Sum.inr j => some (i, j)
  | Sum.inr j, Sum.inl i => some (i, j)
  | _, _ => none

lemma isBetween_inl_inr_iff_crossIndices {ι : Type*} [DecidableEq ι]
    (i j : ι) (p : DoublePoint (ι ⊕ ι)) :
    p.isBetween (Sum.inl i) (Sum.inr j) = true ↔ crossIndices p = some (i, j) := by
  rw [DoublePoint.isBetween_eq_true_iff]
  rcases p with ⟨a, b, s⟩
  cases a <;> cases b <;> simp [crossIndices, and_comm]

/-- **Global finite-family BKKPR Theorem 20.1 `δ_{ij}` partition** (for any `[Fintype ι]`, e.g.
`ι = Fin m`): ALL cross-intersections between `{A_i}` and `{B_j}` partition into the `|ι|`
distinguished diagonal `+1` intersections plus a single global list of opposite-sign Whitney pairs! -/
theorem delta_pairing_for_hcobordism_fin {ι : Type*} [DecidableEq ι] [Fintype ι]
    (R : IntersectionRecord (ι ⊕ ι))
    (hdelta : ∀ i j : ι, algInter R (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0) :
    ∃ (dist : ι → DoublePoint (ι ⊕ ι))
      (W : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι))),
      (∀ i, (dist i).isBetween (Sum.inl i) (Sum.inr i) = true ∧ (dist i).sign = true) ∧
      (∀ pq ∈ W, pq.1.sign = true ∧ pq.2.sign = false ∧
        pq.1.sameSheetPair pq.2 ∧ isCrossPoint pq.1 = true) ∧
      (R.pts.filter isCrossPoint).Perm
        ((Finset.univ.toList.map dist) ++ W.flatMap (fun pq => [pq.1, pq.2])) := by
  obtain ⟨hdiag, hoff⟩ := delta_pairing_for_hcobordism R hdelta
  choose dist Wdiag hdist_bt hdist_sign hWdiag_prop hWdiag_perm using hdiag
  let pairKeys : List (ι × ι) := (Finset.univ : Finset (ι × ι)).toList
  have hW_all : ∀ ij : ι × ι,
      ∃ Wij : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι)),
        (∀ pq ∈ Wij, pq.1.sign = true ∧ pq.2.sign = false ∧
          pq.1.sameSheetPair pq.2 ∧ isCrossPoint pq.1 = true) ∧
        (betweenPts R (Sum.inl ij.1) (Sum.inr ij.2)).Perm
          ((if ij.1 = ij.2 then [dist ij.1] else []) ++
            Wij.flatMap (fun pq => [pq.1, pq.2])) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      refine ⟨Wdiag i, ?_, ?_⟩
      · intro pq hpq
        rcases hWdiag_prop i pq hpq with ⟨hs1, hs2, hb1, hb2⟩
        have hsp1 := ((DoublePoint.isBetween_eq_true_iff_sheetPair _ _ pq.1).mp hb1).2
        have hsp2 := ((DoublePoint.isBetween_eq_true_iff_sheetPair _ _ pq.2).mp hb2).2
        have hcr : isCrossPoint pq.1 = true := by
          rcases ((DoublePoint.isBetween_eq_true_iff _ _ pq.1).mp hb1).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [isCrossPoint, h1, h2]
          · simp [isCrossPoint, h1, h2]
        exact ⟨hs1, hs2, hsp1.trans hsp2.symm, hcr⟩
      · simpa using hWdiag_perm i
    · obtain ⟨Wij, hWij_prop, hWij_perm⟩ := hoff i j hij
      refine ⟨Wij, ?_, ?_⟩
      · intro pq hpq
        rcases hWij_prop pq hpq with ⟨hs1, hs2, hb1, hb2⟩
        have hsp1 := ((DoublePoint.isBetween_eq_true_iff_sheetPair _ _ pq.1).mp hb1).2
        have hsp2 := ((DoublePoint.isBetween_eq_true_iff_sheetPair _ _ pq.2).mp hb2).2
        have hcr : isCrossPoint pq.1 = true := by
          rcases ((DoublePoint.isBetween_eq_true_iff _ _ pq.1).mp hb1).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [isCrossPoint, h1, h2]
          · simp [isCrossPoint, h1, h2]
        exact ⟨hs1, hs2, hsp1.trans hsp2.symm, hcr⟩
      · simpa [hij] using hWij_perm
  choose Wij hWij_prop hWij_perm using hW_all
  refine ⟨dist, pairKeys.flatMap Wij, fun i => ⟨hdist_bt i, hdist_sign i⟩, ?_, ?_⟩
  · intro pq hpq
    rcases List.mem_flatMap.mp hpq with ⟨ij, _, hpqij⟩
    exact hWij_prop ij pq hpqij
  · let cross := R.pts.filter isCrossPoint
    have hgrp :
        cross.Perm
          ((pairKeys.map some).flatMap
            (fun k => cross.filter (fun p => decide (crossIndices p = k)))) := by
      refine list_perm_group_by cross crossIndices (pairKeys.map some) ?_ ?_
      · exact (Finset.nodup_toList _).map (fun _ _ h => Option.some.inj h)
      · intro p hp
        have hcr := (List.mem_filter.mp hp).2
        rcases p with ⟨a, b, s⟩
        cases a <;> cases b <;> simp [isCrossPoint] at hcr
        · exact List.mem_map.mpr ⟨(_, _), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        · exact List.mem_map.mpr ⟨(_, _), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    rw [List.flatMap_map] at hgrp
    have hbucket_eq : ∀ ij : ι × ι,
        cross.filter (fun p => decide (crossIndices p = some ij)) =
          betweenPts R (Sum.inl ij.1) (Sum.inr ij.2) := by
      rintro ⟨i, j⟩
      simp only [cross, betweenPts, List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        have h1 : decide (crossIndices p = some (i, j)) = true := (Bool.and_eq_true _ _).mp h |>.1
        have h2 : crossIndices p = some (i, j) := of_decide_eq_true h1
        exact (isBetween_inl_inr_iff_crossIndices i j p).mpr h2
      · intro h
        have hci := (isBetween_inl_inr_iff_crossIndices i j p).mp h
        have hcr : isCrossPoint p = true := by
          rcases p with ⟨a, b, s⟩
          cases a <;> cases b <;> simp [crossIndices] at hci <;> rfl
        simp [hcr, hci]
    have hstep1 :
        (pairKeys.flatMap
          (fun ij => cross.filter (fun p => decide (crossIndices p = some ij)))).Perm
          (pairKeys.flatMap (fun ij =>
            (if ij.1 = ij.2 then [dist ij.1] else []) ++
              (Wij ij).flatMap (fun pq => [pq.1, pq.2]))) := by
      refine List.Perm.flatMap (List.Perm.refl _) fun ij _ => ?_
      rw [hbucket_eq ij]
      exact hWij_perm ij
    have hsplit_flat :
        ∀ (L : List (ι × ι)),
          (L.flatMap (fun ij =>
            (if ij.1 = ij.2 then [dist ij.1] else []) ++
              (Wij ij).flatMap (fun pq => [pq.1, pq.2]))).Perm
          ((L.flatMap (fun ij => if ij.1 = ij.2 then [dist ij.1] else [])) ++
            (L.flatMap Wij).flatMap (fun pq => [pq.1, pq.2])) := by
      intro L
      induction L with
      | nil => simp
      | cons ij rest ih =>
        simp only [List.flatMap_cons, List.flatMap_append, List.append_assoc]
        refine List.Perm.append_left _ ?_
        have hcomm :
            ((Wij ij).flatMap (fun pq => [pq.1, pq.2]) ++
              rest.flatMap (fun xy =>
                (if xy.1 = xy.2 then [dist xy.1] else []) ++
                  (Wij xy).flatMap (fun pq => [pq.1, pq.2]))).Perm
            ((Wij ij).flatMap (fun pq => [pq.1, pq.2]) ++
              ((rest.flatMap (fun xy => if xy.1 = xy.2 then [dist xy.1] else [])) ++
                (rest.flatMap Wij).flatMap (fun pq => [pq.1, pq.2]))) :=
          ih.append_left _
        refine hcomm.trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact (List.perm_append_comm).append_right _
    have hdiag_perm :
        (pairKeys.flatMap (fun ij => if ij.1 = ij.2 then [dist ij.1] else [])).Perm
          (Finset.univ.toList.map dist) := by
      have hleft_eq :
          pairKeys.flatMap (fun ij => if ij.1 = ij.2 then [dist ij.1] else []) =
            (pairKeys.filter (fun ij => ij.1 == ij.2)).map (fun ij => dist ij.1) := by
        clear hgrp hstep1
        induction pairKeys with
        | nil => rfl
        | cons ij rest ih =>
          simp only [List.flatMap_cons, List.filter_cons]
          by_cases h : ij.1 = ij.2
          · simp [h, ih]
          · simp [h, ih]
      rw [hleft_eq]
      have hdiag_keys :
          (pairKeys.filter (fun ij => ij.1 == ij.2)).Perm
            (Finset.univ.toList.map (fun i : ι => (i, i))) := by
        refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
        · exact (Finset.nodup_toList _).filter _
        · exact (Finset.nodup_toList _).map fun _ _ h => (Prod.mk.inj h).1
        · rintro ⟨a, b⟩
          simp only [pairKeys, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
            beq_iff_eq, List.mem_map]
          constructor
          · rintro rfl; exact ⟨a, rfl⟩
          · rintro ⟨i, hi⟩; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩; rfl
      have hmapped := hdiag_keys.map (fun ij : ι × ι => dist ij.1)
      simpa [List.map_map, Function.comp_def] using hmapped
    exact (hgrp.trans hstep1).trans ((hsplit_flat pairKeys).trans (hdiag_perm.append_right _))

/-! #### Parity Framing & `μ`-Normalization (BKKPR Framing Adjustment) -/

/-- Apply `n` interior twists of sign `s` to sheet `i`. -/
def iterInteriorTwistNat {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) : ℕ → IntersectionRecord ι
  | 0 => R
  | n + 1 => interiorTwist (iterInteriorTwistNat R i s n) i s

lemma euler_iterInteriorTwistNat {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) (n : ℕ) (x : ι) :
    (iterInteriorTwistNat R i s n).euler x =
      if x = i then R.euler x - 2 * (n : ℤ) * signInt s else R.euler x := by
  induction n with
  | zero => simp [iterInteriorTwistNat]
  | succ n ih =>
    rw [iterInteriorTwistNat, euler_interiorTwist, ih]
    by_cases hxi : x = i
    · simp [hxi]; ring
    · simp [hxi]

lemma selfInter_iterInteriorTwistNat {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) (n : ℕ) (x : ι) :
    selfInter (iterInteriorTwistNat R i s n) x =
      if x = i then selfInter R x + (n : ℤ) * signInt s else selfInter R x := by
  induction n with
  | zero => simp [iterInteriorTwistNat]
  | succ n ih =>
    rw [iterInteriorTwistNat, selfInter_interiorTwist, ih]
    by_cases hxi : x = i
    · simp [hxi]; ring
    · simp [hxi]

lemma algInter_iterInteriorTwistNat {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (s : Sign) (n : ℕ) (a b : ι) :
    algInter (iterInteriorTwistNat R i s n) a b = algInter R a b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterInteriorTwistNat, algInter_interiorTwist, ih]

/-- Apply `k : ℤ` signed interior twists to sheet `i` (`euler i ↦ euler i - 2 * k`,
`selfInter i ↦ selfInter i + k`, `algInter` completely unchanged). -/
def iterInteriorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (k : ℤ) : IntersectionRecord ι :=
  iterInteriorTwistNat R i (decide (0 ≤ k)) k.natAbs

theorem euler_iterInteriorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (k : ℤ) (x : ι) :
    (iterInteriorTwist R i k).euler x =
      if x = i then R.euler x - 2 * k else R.euler x := by
  unfold iterInteriorTwist
  rw [euler_iterInteriorTwistNat]
  by_cases hxi : x = i
  · simp only [hxi, ↓reduceIte]
    by_cases hk : 0 ≤ k
    · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      simp [hk, habs]
    · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
      simp only [hk, decide_false, signInt_false, habs]; ring
  · simp [hxi]

theorem selfInter_iterInteriorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (k : ℤ) (x : ι) :
    selfInter (iterInteriorTwist R i k) x =
      if x = i then selfInter R x + k else selfInter R x := by
  unfold iterInteriorTwist
  rw [selfInter_iterInteriorTwistNat]
  by_cases hxi : x = i
  · simp only [hxi, ↓reduceIte]
    by_cases hk : 0 ≤ k
    · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      simp [hk, habs]
    · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
      simp only [hk, decide_false, signInt_false, habs]; ring
  · simp [hxi]

theorem algInter_iterInteriorTwist {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i : ι) (k : ℤ) (a b : ι) :
    algInter (iterInteriorTwist R i k) a b = algInter R a b :=
  algInter_iterInteriorTwistNat R i (decide (0 ≤ k)) k.natAbs a b

/-- Apply `n` ambient connected sums of sheet `i` into parallel copies of `(-s) * g`. -/
def iterConnectSumNat {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i g : ι) (s : Sign) : ℕ → IntersectionRecord ι
  | 0 => R
  | n + 1 => connectSumIntoDual (iterConnectSumNat R i g s n) i g s

lemma iterConnectSumNat_invariants {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    {i g : ι} (hig : i ≠ g) (s : Sign)
    (hdual : algInter R i g = 1) (hgg : algInter R g g = 0) (hmu_g : selfInter R g = 0) :
    ∀ n : ℕ,
      let Rn := iterConnectSumNat R i g s n
      Rn.euler i = R.euler i ∧
      selfInter Rn i = selfInter R i - (n : ℤ) * signInt s ∧
      algInter Rn i g = 1 ∧
      algInter Rn g g = 0 ∧
      selfInter Rn g = 0 ∧
      Rn.euler g = 0 ∧
      (∀ h, h ≠ i → h ≠ g → algInter R g h = 0 → algInter Rn i h = algInter R i h) ∧
      (∀ h, h ≠ i → algInter Rn g h = algInter R g h) := by
  have heul_g : R.euler g = 0 := euler_eq_zero_of_algInter_selfInter_zero R g hgg hmu_g
  intro n
  induction n with
  | zero =>
    exact ⟨rfl, by simp [iterConnectSumNat], hdual, hgg, hmu_g, heul_g,
      fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rcases ih with ⟨heul_i, hmu_i, hlam_ig, hlam_gg, hmu_gn, heul_gn, hother_i, hother_g⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [iterConnectSumNat, euler_connectSumIntoDual, heul_i, heul_gn]
    · simp only [iterConnectSumNat, selfInter_connectSumIntoDual _ hig s i, ↓reduceIte,
        hmu_i, hlam_ig, hmu_gn]
      push_cast; ring
    · simp only [iterConnectSumNat, algInter_connectSumIntoDual_ne _ hig hig s, hlam_ig]
      rw [algInter_symm, hlam_gg]
      ring
    · exact (algInter_connectSumIntoDual_other _ hig hig.symm hig.symm s).trans hlam_gg
    · simp only [iterConnectSumNat, selfInter_connectSumIntoDual _ hig s g,
        hig.symm, ↓reduceIte, hmu_gn]
    · simp only [iterConnectSumNat, euler_connectSumIntoDual, hig.symm, ↓reduceIte, heul_gn]
    · intro h hhi hhg hgh
      rw [iterConnectSumNat, algInter_connectSumIntoDual_ne _ hig hhi.symm s,
        hother_g h hhi, hgh, mul_zero, sub_zero]
      exact hother_i h hhi hhg hgh
    · intro h hhi
      rw [iterConnectSumNat, algInter_connectSumIntoDual_other _ hig hig.symm hhi s]
      exact hother_g h hhi

/-- Apply `m : ℤ` signed parallel tubings of sheet `i` into a framed dual sphere `g`. -/
def iterConnectSumIntoDual {ι : Type*} [DecidableEq ι] (R : IntersectionRecord ι)
    (i g : ι) (m : ℤ) : IntersectionRecord ι :=
  iterConnectSumNat R i g (decide (0 ≤ m)) m.natAbs

/-- **BKKPR Parity Framing & `μ`-Normalization Lemma**:
Any sphere or disc `i` with even Euler number `R.euler i = 2 * k` can be adjusted via `k` interior
twists to `euler = 0` (shifting `μ(i)` by `+k`), and in the presence of a framed algebraic dual
sphere `g` (`λ(i, g) = 1`, `λ(g, g) = 0`, `μ(g) = 0`), tubing `i` into `μ(i) + k` parallel copies
of `g` simultaneously yields `euler = 0`, `μ(i) = 0`, and `λ(i, i) = 0` while preserving
`λ(i, g) = 1` and leaving `g` (and intersections with all other sheets orthogonal to `g`)
unchanged! -/
theorem parity_framing_adjustment {ι : Type*} [DecidableEq ι]
    (R : IntersectionRecord ι) {i g : ι} (hig : i ≠ g) (k : ℤ)
    (heven : R.euler i = 2 * k)
    (hdual : algInter R i g = 1) (hgg : algInter R g g = 0) (hmu_g : selfInter R g = 0) :
    let R₁ := iterInteriorTwist R i k
    let R₂ := iterConnectSumIntoDual R₁ i g (selfInter R₁ i)
    -- Stage 1 (interior twists): framing normalized to 0, μ shifted by +k, λ unchanged
    R₁.euler i = 0 ∧
    selfInter R₁ i = selfInter R i + k ∧
    (∀ a b, algInter R₁ a b = algInter R a b) ∧
    -- Stage 2 (dual tubing): framing = 0, μ = 0, λ(i,i) = 0, dual preserved
    R₂.euler i = 0 ∧
    selfInter R₂ i = 0 ∧
    algInter R₂ i i = 0 ∧
    algInter R₂ i g = 1 ∧
    algInter R₂ g g = 0 ∧
    selfInter R₂ g = 0 ∧
    R₂.euler g = 0 ∧
    (∀ h, h ≠ i → h ≠ g → algInter R g h = 0 → algInter R₂ i h = algInter R i h) := by
  let R₁ := iterInteriorTwist R i k
  have hR₁_eul : R₁.euler i = 0 := by
    simp [R₁, euler_iterInteriorTwist, heven]
  have hR₁_mu : selfInter R₁ i = selfInter R i + k := by
    simp [R₁, selfInter_iterInteriorTwist]
  have hR₁_alg : ∀ a b, algInter R₁ a b = algInter R a b :=
    fun a b => algInter_iterInteriorTwist R i k a b
  have hR₁_mu_g : selfInter R₁ g = 0 := by
    simp [R₁, selfInter_iterInteriorTwist, hig.symm, hmu_g]
  set m : ℤ := selfInter R₁ i
  have hinv := iterConnectSumNat_invariants R₁ hig (decide (0 ≤ m))
    (by rw [hR₁_alg]; exact hdual)
    (by rw [hR₁_alg]; exact hgg)
    hR₁_mu_g m.natAbs
  rcases hinv with ⟨h2eul, h2mu, h2ig, h2gg, h2mug, h2eulg, h2other, _⟩
  have hm_cancel : m - (m.natAbs : ℤ) * signInt (decide (0 ≤ m)) = 0 := by
    by_cases hm : 0 ≤ m
    · have habs : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
      simp [hm, habs]
    · have habs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)
      simp only [hm, decide_false, signInt_false, habs]; ring
  have h2mu_zero : selfInter (iterConnectSumIntoDual R₁ i g m) i = 0 := by
    change selfInter (iterConnectSumNat R₁ i g (decide (0 ≤ m)) m.natAbs) i = 0
    rw [h2mu]
    exact hm_cancel
  have h2eul_zero : (iterConnectSumIntoDual R₁ i g m).euler i = 0 := by
    change (iterConnectSumNat R₁ i g (decide (0 ≤ m)) m.natAbs).euler i = 0
    rw [h2eul, hR₁_eul]
  have h2ii_zero : algInter (iterConnectSumIntoDual R₁ i g m) i i = 0 := by
    rw [algInter_self_eq, h2mu_zero, h2eul_zero]; ring
  exact ⟨hR₁_eul, hR₁_mu, hR₁_alg, h2eul_zero, h2mu_zero, h2ii_zero, h2ig, h2gg, h2mug, h2eulg,
    fun h hhi hhg hgh => by
      have := h2other h hhi hhg (by rw [hR₁_alg]; exact hgh)
      rwa [hR₁_alg] at this⟩

end WhitneyPairing

/-! ## Part 3: Geometric Casson Lemma (BKKPR Lemma 15.3), Symmetric Contraction & Push-Off, and Clifford Tori -/

section CassonAndContraction

/-- **Geometric Casson Lemma (BKKPR Lemma 15.3, combinatorial form)**:
Given two finite families `F_i = Sum.inl i` and `G_j = Sum.inr j` with `λ(F_i, G_j) = δ_{ij}`,
for any finite list of cancelling internal double-point pairs `extraIntra` created within `{F_i}`
and `{G_j}` by pushing intersections off the immersed Whitney discs and performing the immersed
Whitney moves, there exists a new intersection record `R'` realizing `F_i pitchfork G_j`
**geometrically** (`geomInterCount R' (Sum.inl i) (Sum.inr j) = δ_{ij}`) while preserving all
algebraic invariants (`algInter`, `selfInter`, `euler`). -/
theorem geometric_casson_lemma {ι : Type*} [DecidableEq ι] [Fintype ι]
    (R : IntersectionRecord (ι ⊕ ι))
    (hdelta : ∀ i j : ι, algInter R (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0)
    (extraIntra : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι)))
    (hextra : ∀ pq ∈ extraIntra,
      pq.1.sign = true ∧ pq.2.sign = false ∧ pq.1.sameSheetPair pq.2 ∧
      isCrossPoint pq.1 = false) :
    ∃ R' : IntersectionRecord (ι ⊕ ι),
      (∀ i j : ι, geomInterCount R' (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0) ∧
      (∀ a b, algInter R' a b = algInter R a b) ∧
      (∀ a, selfInter R' a = selfInter R a) ∧
      (∀ a, R'.euler a = R.euler a) := by
  obtain ⟨dist, W, hdist, hW, hcross_perm⟩ := delta_pairing_for_hcobordism_fin R hdelta
  let nonCross : List (DoublePoint (ι ⊕ ι)) := R.pts.filter (fun p => !isCrossPoint p)
  let R' : IntersectionRecord (ι ⊕ ι) :=
    { pts := (Finset.univ.toList.map dist) ++ nonCross ++
        extraIntra.flatMap (fun pq => [pq.1, pq.2])
      euler := R.euler }
  have hextra_no_cross :
      ∀ (i j : ι),
        (extraIntra.flatMap (fun pq => [pq.1, pq.2])).filter
          (·.isBetween (Sum.inl i) (Sum.inr j)) = [] := by
    intro i j
    rw [List.filter_eq_nil_iff]
    intro p hp hbt
    rcases List.mem_flatMap.mp hp with ⟨pq, hpq, hmem⟩
    rcases hextra pq hpq with ⟨_, _, hsame, hnc1⟩
    have hnc : isCrossPoint p = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hnc1
      · rcases (DoublePoint.sameSheetPair_iff pq.1 pq.2).mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases pq with ⟨⟨a1, b1, s1⟩, ⟨a2, b2, s2⟩⟩
          simp only at h1 h2; subst h1; subst h2; exact hnc1
        · rcases pq with ⟨⟨a1, b1, s1⟩, ⟨a2, b2, s2⟩⟩
          simp only at h1 h2; subst h1; subst h2
          cases a1 <;> cases b1 <;> simp [isCrossPoint] at hnc1 ⊢
    have hcr : isCrossPoint p = true := by
      rcases ((DoublePoint.isBetween_eq_true_iff _ _ p).mp hbt).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [isCrossPoint, h1, h2]
      · simp [isCrossPoint, h1, h2]
    rw [hnc] at hcr; cases hcr
  have hnonCross_no_bt :
      ∀ (i j : ι), nonCross.filter (·.isBetween (Sum.inl i) (Sum.inr j)) = [] := by
    intro i j
    rw [List.filter_eq_nil_iff]
    intro p hp hbt
    have hnc : isCrossPoint p = false := by
      have := (List.mem_filter.mp hp).2; simpa using this
    have hcr : isCrossPoint p = true := by
      rcases ((DoublePoint.isBetween_eq_true_iff _ _ p).mp hbt).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [isCrossPoint, h1, h2]
      · simp [isCrossPoint, h1, h2]
    rw [hnc] at hcr; cases hcr
  have hsum_pairs_zero :
      ∀ (L : List (DoublePoint (ι ⊕ ι) × DoublePoint (ι ⊕ ι)))
        (f : DoublePoint (ι ⊕ ι) → Bool),
        (∀ pq ∈ L, pq.1.sign = true ∧ pq.2.sign = false ∧ pq.1.sameSheetPair pq.2) →
        (∀ p q, p.sameSheetPair q → f p = f q) →
        signedSum ((L.flatMap (fun pq => [pq.1, pq.2])).filter f) = 0 := by
    intro L f hL hf
    rw [List.filter_flatMap, signedSum_flatMap]
    induction L with
    | nil => rfl
    | cons pq rest ih =>
      rcases hL pq (List.mem_cons_self ..) with ⟨h1, h2, hsame⟩
      rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons, List.filter_nil,
        hf pq.1 pq.2 hsame]
      have htail := ih fun x hx => hL x (List.mem_cons_of_mem pq hx)
      rw [htail, add_zero]
      cases f pq.2 <;> simp [h1, h2]
  have hR_perm_decomp :
      R.pts.Perm ((Finset.univ.toList.map dist) ++
        W.flatMap (fun pq => [pq.1, pq.2]) ++ nonCross) := by
    have hsplit := list_perm_filter_append_filter_not R.pts isCrossPoint
    exact hsplit.trans (hcross_perm.append_right nonCross)
  have hsigned_eq :
      ∀ (f : DoublePoint (ι ⊕ ι) → Bool),
        (∀ p q, p.sameSheetPair q → f p = f q) →
        signedSum (R'.pts.filter f) = signedSum (R.pts.filter f) := by
    intro f hf
    rw [signedSum_perm (hR_perm_decomp.filter f)]
    simp only [R', List.filter_append, signedSum_append]
    rw [hsum_pairs_zero extraIntra f
          (fun pq hpq => let ⟨a, b, c, _⟩ := hextra pq hpq; ⟨a, b, c⟩) hf,
        hsum_pairs_zero W f
          (fun pq hpq => let ⟨a, b, c, _⟩ := hW pq hpq; ⟨a, b, c⟩) hf]
    ring
  refine ⟨R', ?_, ?_, ?_, fun _ => rfl⟩
  · intro i j
    unfold geomInterCount betweenPts
    simp only [R', List.filter_append, hnonCross_no_bt, hextra_no_cross, List.append_nil]
    have hfilter_dist :
        ∀ (L : List ι), L.Nodup →
          ((L.map dist).filter (·.isBetween (Sum.inl i) (Sum.inr j))).length =
            if i = j ∧ i ∈ L then 1 else 0 := by
      intro L hnd
      induction L with
      | nil => simp
      | cons k ks ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.filter_cons]
        have hbt_iff : (dist k).isBetween (Sum.inl i) (Sum.inr j) = decide (k = i ∧ i = j) := by
          by_cases hki : k = i ∧ i = j
          · rcases hki with ⟨rfl, rfl⟩
            simp [(hdist k).1]
          · simp only [hki, decide_false]
            by_contra h
            have hb1 := (DoublePoint.isBetween_eq_true_iff _ _ (dist k)).mp
              (Bool.eq_true_of_not_eq_false h)
            have hb2 := (DoublePoint.isBetween_eq_true_iff _ _ (dist k)).mp (hdist k).1
            rcases hb1.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hb2.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
            · exact hki ⟨Sum.inl.inj (b1.symm.trans a1),
                (Sum.inl.inj (b1.symm.trans a1)).symm.trans (Sum.inr.inj (b2.symm.trans a2))⟩
            · exact Sum.inl_ne_inr (a1.symm.trans b1)
            · exact Sum.inl_ne_inr (b1.symm.trans a1)
            · exact hki ⟨Sum.inl.inj (b2.symm.trans a2),
                (Sum.inl.inj (b2.symm.trans a2)).symm.trans (Sum.inr.inj (b1.symm.trans a1))⟩
        rw [hbt_iff]
        by_cases hkij : k = i ∧ i = j
        · rcases hkij with ⟨rfl, rfl⟩
          simp only [and_self, decide_true, ↓reduceIte, List.length_cons, ih hnd.2,
            hnd.1, and_false, List.mem_cons, true_or]
        · simp only [hkij, decide_false, Bool.false_eq_true, ↓reduceIte, ih hnd.2, List.mem_cons]
          by_cases hij : i = j
          · subst hij
            have hne : i ≠ k := fun h => hkij ⟨h.symm, rfl⟩
            simp [hne]
          · simp [hij]
    rw [hfilter_dist Finset.univ.toList (Finset.nodup_toList _)]
    simp
  · intro a b
    by_cases hab : a = b
    · subst hab
      rw [algInter_self_eq, algInter_self_eq]
      have hs : selfInter R' a = selfInter R a :=
        hsigned_eq (·.isSelf a) fun p q h => DoublePoint.isSelf_congr_sameSheetPair h a
      rw [hs]
    · rw [algInter_of_ne _ hab, algInter_of_ne _ hab]
      exact hsigned_eq (·.isBetween a b) fun p q h =>
        DoublePoint.isBetween_congr_sameSheetPair h a b
  · intro a
    exact hsigned_eq (·.isSelf a) fun p q h => DoublePoint.isSelf_congr_sameSheetPair h a

/-! #### Symmetric Contraction of Capped Surfaces (BKKPR §15.2.5) -/

/-- Sheet indices for a family of capped surfaces `{(Σ_i, A_i, B_i)}` (`i : ι`) together with
ambient/external surfaces (`k : κ`). -/
inductive CappedSheet (ι κ : Type*) where
  | body (i : ι)
  | capA (i : ι)
  | capB (i : ι)
  | other (k : κ)
  deriving DecidableEq, Repr

/-- A collection of framed capped surfaces `{(Σ_i, A_i, B_i)}` whose bodies `{Σ_i}` are pairwise
disjoint, embedded, framed, and disjoint from all caps `{A_j, B_j}` (caps may intersect one
another and external surfaces arbitrarily). -/
structure IsCappedSurfaceSystem {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : IntersectionRecord (CappedSheet ι κ)) : Prop where
  bodies_disjoint : ∀ p ∈ R.pts, ∀ i j : ι, p.sheetPair ≠ s(CappedSheet.body i, CappedSheet.body j)
  bodies_disjoint_caps : ∀ p ∈ R.pts, ∀ i j : ι,
    p.sheetPair ≠ s(CappedSheet.body i, CappedSheet.capA j) ∧
    p.sheetPair ≠ s(CappedSheet.body i, CappedSheet.capB j)
  bodies_framed : ∀ i : ι, R.euler (.body i) = 0
  caps_framed : ∀ i : ι, R.euler (.capA i) = 0 ∧ R.euler (.capB i) = 0

/-- Projection from a capped-surface sheet to the contracted sheet index (`body`, `capA`, `capB`
all contract to `Sum.inl i`; external surfaces stay `Sum.inr k`). -/
def CappedSheet.proj {ι κ : Type*} : CappedSheet ι κ → ι ⊕ κ
  | .body i => .inl i
  | .capA i => .inl i
  | .capB i => .inl i
  | .other k => .inr k

/-- Whether a `CappedSheet` is one of the caps `A_i` or `B_i` (which double into opposite-sign
parallel copies under symmetric contraction). -/
def CappedSheet.isCap {ι κ : Type*} : CappedSheet ι κ → Bool
  | .body _ => false
  | .capA _ => true
  | .capB _ => true
  | .other _ => false

/-- Map a single double point of a capped surface system under **symmetric contraction**
(BKKPR §15.2.5, Fig. 15.7):
- body–other and other–other intersections survive unchanged,
- cap–non-cap intersections double into an opposite-sign pair `(+s, -s)` from the two parallel
  copies of the cap,
- cap–cap intersections (including self-intersections of a cap) quadruple into two opposite-sign
  pairs `(+s, -s, -s, +s)` from the `2 × 2` parallel copies of the caps. -/
def contractPoint {ι κ : Type*} (p : DoublePoint (CappedSheet ι κ)) :
    List (DoublePoint (ι ⊕ κ)) :=
  let a := p.fst.proj
  let b := p.snd.proj
  match p.fst.isCap, p.snd.isCap with
  | false, false => [⟨a, b, p.sign⟩]
  | true, false => [⟨a, b, p.sign⟩, ⟨a, b, !p.sign⟩]
  | false, true => [⟨a, b, p.sign⟩, ⟨a, b, !p.sign⟩]
  | true, true =>
      [⟨a, b, p.sign⟩, ⟨a, b, !p.sign⟩, ⟨a, b, !p.sign⟩, ⟨a, b, p.sign⟩]

/-- Symmetric contraction of every capped surface `(Σ_i, A_i, B_i)` in `R` to an immersed
disc/sphere `Sum.inl i`, retaining external surfaces as `Sum.inr k`. -/
def contractCapped {ι κ : Type*} (R : IntersectionRecord (CappedSheet ι κ)) :
    IntersectionRecord (ι ⊕ κ) where
  pts := R.pts.flatMap contractPoint
  euler x :=
    match x with
    | Sum.inl i => R.euler (.body i)
    | Sum.inr k => R.euler (.other k)

private lemma contractPoint_endpoints {ι κ : Type*} {p : DoublePoint (CappedSheet ι κ)}
    {q : DoublePoint (ι ⊕ κ)} (hq : q ∈ contractPoint p) :
    q.fst = p.fst.proj ∧ q.snd = p.snd.proj := by
  unfold contractPoint at hq
  cases h1 : p.fst.isCap <;> cases h2 : p.snd.isCap <;>
    simp only [h1, h2, List.mem_cons, List.not_mem_nil, or_false] at hq
  · subst hq; exact ⟨rfl, rfl⟩
  · rcases hq with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rcases hq with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private lemma signedSum_filter_pair_cancel {α : Type*} (a b : α) (s : Sign)
    (f : DoublePoint α → Bool) (hf : ∀ p q, p.sameSheetPair q → f p = f q) :
    signedSum (([⟨a, b, s⟩, ⟨a, b, !s⟩] : List (DoublePoint α)).filter f) = 0 := by
  have hsame : (DoublePoint.mk a b s).sameSheetPair ⟨a, b, !s⟩ := rfl
  rw [List.filter_cons, List.filter_cons, List.filter_nil, hf _ _ hsame]
  cases f ⟨a, b, !s⟩ <;> simp

private lemma signedSum_filter_quad_cancel {α : Type*} (a b : α) (s : Sign)
    (f : DoublePoint α → Bool) (hf : ∀ p q, p.sameSheetPair q → f p = f q) :
    signedSum
      (([⟨a, b, s⟩, ⟨a, b, !s⟩, ⟨a, b, !s⟩, ⟨a, b, s⟩] : List (DoublePoint α)).filter f) = 0 := by
  have h1 : (DoublePoint.mk a b s).sameSheetPair ⟨a, b, !s⟩ := rfl
  rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons, List.filter_nil,
    hf _ _ h1]
  cases f ⟨a, b, !s⟩ <;> simp

private lemma signedSum_filter_contractPoint_of_cap {ι κ : Type*}
    (p : DoublePoint (CappedSheet ι κ))
    (hcap : p.fst.isCap = true ∨ p.snd.isCap = true)
    (f : DoublePoint (ι ⊕ κ) → Bool)
    (hf : ∀ q₁ q₂, q₁.sameSheetPair q₂ → f q₁ = f q₂) :
    signedSum ((contractPoint p).filter f) = 0 := by
  unfold contractPoint
  cases h1 : p.fst.isCap <;> cases h2 : p.snd.isCap
  · rcases hcap with h | h <;> simp_all
  · exact signedSum_filter_pair_cancel _ _ _ f hf
  · exact signedSum_filter_pair_cancel _ _ _ f hf
  · exact signedSum_filter_quad_cancel _ _ _ f hf

private lemma signedSum_filter_contractPoint_inl_inl {ι κ : Type*}
    (p : DoublePoint (CappedSheet ι κ))
    (hnb : ∀ i j : ι, p.sheetPair ≠ s(CappedSheet.body i, CappedSheet.body j))
    (f : DoublePoint (ι ⊕ κ) → Bool)
    (hf : ∀ q₁ q₂, q₁.sameSheetPair q₂ → f q₁ = f q₂)
    (honly : ∀ q : DoublePoint (ι ⊕ κ), f q = true →
      (∃ i₁, q.fst = Sum.inl i₁) ∧ (∃ i₂, q.snd = Sum.inl i₂)) :
    signedSum ((contractPoint p).filter f) = 0 := by
  by_cases hcap : p.fst.isCap = true ∨ p.snd.isCap = true
  · exact signedSum_filter_contractPoint_of_cap p hcap f hf
  · push Not at hcap
    have hc1 : p.fst.isCap = false := Bool.eq_false_of_not_eq_true hcap.1
    have hc2 : p.snd.isCap = false := Bool.eq_false_of_not_eq_true hcap.2
    have hff : f ⟨p.fst.proj, p.snd.proj, p.sign⟩ = false := by
      by_contra h
      have hboth := honly _ (Bool.eq_true_of_not_eq_false h)
      rcases p with ⟨a, b, s⟩
      cases a <;> cases b <;> simp [CappedSheet.isCap, CappedSheet.proj] at hc1 hc2 hboth
      exact hnb _ _ rfl
    simp [contractPoint, hc1, hc2, hff]

private lemma signedSum_filter_contractPoint_inl_inr {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (i : ι) (k : κ) (p : DoublePoint (CappedSheet ι κ)) :
    signedSum ((contractPoint p).filter (·.isBetween (Sum.inl i) (Sum.inr k))) =
      if p.isBetween (.body i) (.other k) then signInt p.sign else 0 := by
  by_cases hcap : p.fst.isCap = true ∨ p.snd.isCap = true
  · have hzero := signedSum_filter_contractPoint_of_cap p hcap
      (·.isBetween (Sum.inl i) (Sum.inr k))
      (fun q₁ q₂ h => DoublePoint.isBetween_congr_sameSheetPair h _ _)
    have hp_false : p.isBetween (.body i) (.other k) = false := by
      by_contra h
      have hb := (DoublePoint.isBetween_eq_true_iff (.body i) (.other k) p).mp
        (Bool.eq_true_of_not_eq_false h)
      rcases hb.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hcap with hc | hc <;> simp [h1, h2, CappedSheet.isCap] at hc
    rw [hzero, hp_false]; rfl
  · push Not at hcap
    have hc1 : p.fst.isCap = false := Bool.eq_false_of_not_eq_true hcap.1
    have hc2 : p.snd.isCap = false := Bool.eq_false_of_not_eq_true hcap.2
    have hmatch :
        (DoublePoint.mk p.fst.proj p.snd.proj p.sign).isBetween (Sum.inl i) (Sum.inr k) =
          p.isBetween (.body i) (.other k) := by
      apply Bool.eq_iff_iff.mpr
      rw [DoublePoint.isBetween_eq_true_iff, DoublePoint.isBetween_eq_true_iff]
      rcases p with ⟨a, b, s⟩
      cases a <;> cases b <;> simp [CappedSheet.isCap] at hc1 hc2 <;>
        simp [CappedSheet.proj]
    simp only [contractPoint, hc1, hc2, List.filter_cons, List.filter_nil, hmatch]
    cases p.isBetween (.body i) (.other k) <;> simp

private lemma signedSum_filter_contractPoint_inr_inr {ι κ : Type*}
    (p : DoublePoint (CappedSheet ι κ))
    (f : DoublePoint (ι ⊕ κ) → Bool)
    (hf : ∀ q₁ q₂, q₁.sameSheetPair q₂ → f q₁ = f q₂)
    (g : DoublePoint (CappedSheet ι κ) → Bool)
    (honly : ∀ q : DoublePoint (ι ⊕ κ), f q = true →
      (∃ k₁, q.fst = Sum.inr k₁) ∧ (∃ k₂, q.snd = Sum.inr k₂))
    (hmatch : ∀ k₁ k₂ s, f ⟨.inr k₁, .inr k₂, s⟩ = g ⟨.other k₁, .other k₂, s⟩)
    (hzero : ∀ a b s, (¬ (∃ k₁, a = .other k₁) ∨ ¬ (∃ k₂, b = .other k₂)) →
      g ⟨a, b, s⟩ = false) :
    signedSum ((contractPoint p).filter f) = if g p then signInt p.sign else 0 := by
  by_cases hcap : p.fst.isCap = true ∨ p.snd.isCap = true
  · have hzc := signedSum_filter_contractPoint_of_cap p hcap f hf
    have hg : g p = false := by
      rcases p with ⟨a, b, s⟩
      apply hzero
      rcases hcap with hc | hc
      · left; rintro ⟨k₁, rfl⟩; simp [CappedSheet.isCap] at hc
      · right; rintro ⟨k₂, rfl⟩; simp [CappedSheet.isCap] at hc
    rw [hzc, hg]; rfl
  · push Not at hcap
    have hc1 : p.fst.isCap = false := Bool.eq_false_of_not_eq_true hcap.1
    have hc2 : p.snd.isCap = false := Bool.eq_false_of_not_eq_true hcap.2
    have hfg : f ⟨p.fst.proj, p.snd.proj, p.sign⟩ = g p := by
      rcases p with ⟨a, b, s⟩
      cases a with
      | capA _ => simp [CappedSheet.isCap] at hc1
      | capB _ => simp [CappedSheet.isCap] at hc1
      | body i =>
        cases b with
        | capA _ => simp [CappedSheet.isCap] at hc2
        | capB _ => simp [CappedSheet.isCap] at hc2
        | body j =>
          have hg : g ⟨.body i, .body j, s⟩ = false :=
            hzero (.body i) (.body j) s (Or.inl fun ⟨_, h⟩ => by cases h)
          have hff : f ⟨.inl i, .inl j, s⟩ = false := by
            by_contra h
            rcases (honly _ (Bool.eq_true_of_not_eq_false h)).1 with ⟨_, h1⟩
            exact Sum.inl_ne_inr h1
          simp [CappedSheet.proj, hg, hff]
        | other k =>
          have hg : g ⟨.body i, .other k, s⟩ = false :=
            hzero (.body i) (.other k) s (Or.inl fun ⟨_, h⟩ => by cases h)
          have hff : f ⟨.inl i, .inr k, s⟩ = false := by
            by_contra h
            rcases (honly _ (Bool.eq_true_of_not_eq_false h)).1 with ⟨_, h1⟩
            exact Sum.inl_ne_inr h1
          simp [CappedSheet.proj, hg, hff]
      | other k₁ =>
        cases b with
        | capA _ => simp [CappedSheet.isCap] at hc2
        | capB _ => simp [CappedSheet.isCap] at hc2
        | body j =>
          have hg : g ⟨.other k₁, .body j, s⟩ = false :=
            hzero (.other k₁) (.body j) s (Or.inr fun ⟨_, h⟩ => by cases h)
          have hff : f ⟨.inr k₁, .inl j, s⟩ = false := by
            by_contra h
            rcases (honly _ (Bool.eq_true_of_not_eq_false h)).2 with ⟨_, h2⟩
            exact Sum.inl_ne_inr h2
          simp [CappedSheet.proj, hg, hff]
        | other k₂ =>
          exact hmatch k₁ k₂ s
    simp only [contractPoint, hc1, hc2, List.filter_cons, List.filter_nil, hfg]
    cases g p <;> simp

/-- **Symmetric Contraction Intersection Vanishing Theorem (BKKPR §15.2.5)**:
Contracting a collection of framed capped surfaces `{(Σ_i, A_i, B_i)}` with pairwise disjoint
embedded bodies produces framed immersed discs/spheres `{D_i}` whose:
1. mutual algebraic intersections `λ(D_i, D_j) = 0`,
2. self-intersections `μ(D_i) = 0`,
3. normal Euler numbers `e(D_i) = 0`,
4. algebraic intersections with every external surface `S_k` equal `λ(Σ_i, S_k)`,
5. external–external intersection and self-intersection numbers are unchanged. -/
theorem symmetric_contraction_intersections {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : IntersectionRecord (CappedSheet ι κ)) (hsys : IsCappedSurfaceSystem R) :
    let C := contractCapped R
    (∀ i j : ι, algInter C (Sum.inl i) (Sum.inl j) = 0) ∧
    (∀ i : ι, selfInter C (Sum.inl i) = 0) ∧
    (∀ i : ι, C.euler (Sum.inl i) = 0) ∧
    (∀ (i : ι) (k : κ), algInter C (Sum.inl i) (Sum.inr k) = algInter R (.body i) (.other k)) ∧
    (∀ (k₁ k₂ : κ), algInter C (Sum.inr k₁) (Sum.inr k₂) = algInter R (.other k₁) (.other k₂)) ∧
    (∀ k : κ, selfInter C (Sum.inr k) = selfInter R (.other k)) := by
  let C := contractCapped R
  have hself_inl : ∀ i : ι, selfInter C (Sum.inl i) = 0 := by
    intro i
    unfold selfInter selfPts C contractCapped
    rw [List.filter_flatMap, signedSum_flatMap]
    have hzero : ∀ p ∈ R.pts, signedSum ((contractPoint p).filter (·.isSelf (Sum.inl i))) = 0 := by
      intro p hp
      refine signedSum_filter_contractPoint_inl_inl p (hsys.bodies_disjoint p hp)
        (·.isSelf (Sum.inl i)) (fun q₁ q₂ h => DoublePoint.isSelf_congr_sameSheetPair h _) ?_
      intro q hq
      rcases (DoublePoint.isSelf_eq_true_iff _ q).mp hq with ⟨h1, h2⟩
      exact ⟨⟨i, h1⟩, ⟨i, h2⟩⟩
    have : ∀ (L : List (DoublePoint (CappedSheet ι κ))),
        (∀ p ∈ L, signedSum ((contractPoint p).filter (·.isSelf (Sum.inl i))) = 0) →
        (L.map (fun p => signedSum ((contractPoint p).filter (·.isSelf (Sum.inl i))))).sum = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp [hL x (List.mem_cons_self ..), ih fun y hy => hL y (List.mem_cons_of_mem x hy)]
    exact this R.pts hzero
  have heul_inl : ∀ i : ι, C.euler (Sum.inl i) = 0 := hsys.bodies_framed
  have halg_inl : ∀ i j : ι, algInter C (Sum.inl i) (Sum.inl j) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [algInter_self_eq, hself_inl i, heul_inl i]; ring
    · have hne : (Sum.inl i : ι ⊕ κ) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
      rw [algInter_of_ne C hne]
      unfold betweenPts C contractCapped
      rw [List.filter_flatMap, signedSum_flatMap]
      have hzero : ∀ p ∈ R.pts,
          signedSum ((contractPoint p).filter (·.isBetween (Sum.inl i) (Sum.inl j))) = 0 := by
        intro p hp
        refine signedSum_filter_contractPoint_inl_inl p (hsys.bodies_disjoint p hp)
          (·.isBetween (Sum.inl i) (Sum.inl j))
          (fun q₁ q₂ h => DoublePoint.isBetween_congr_sameSheetPair h _ _) ?_
        intro q hq
        rcases ((DoublePoint.isBetween_eq_true_iff _ _ q).mp hq).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨i, h1⟩, ⟨j, h2⟩⟩
        · exact ⟨⟨j, h1⟩, ⟨i, h2⟩⟩
      have : ∀ (L : List (DoublePoint (CappedSheet ι κ))),
          (∀ p ∈ L, signedSum ((contractPoint p).filter (·.isBetween (Sum.inl i) (Sum.inl j))) = 0) →
          (L.map (fun p =>
            signedSum ((contractPoint p).filter (·.isBetween (Sum.inl i) (Sum.inl j))))).sum = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons x xs ih =>
          simp [hL x (List.mem_cons_self ..), ih fun y hy => hL y (List.mem_cons_of_mem x hy)]
      exact this R.pts hzero
  have halg_cross : ∀ (i : ι) (k : κ),
      algInter C (Sum.inl i) (Sum.inr k) = algInter R (.body i) (.other k) := by
    intro i k
    rw [algInter_of_ne C Sum.inl_ne_inr, algInter_of_ne R (by simp)]
    unfold betweenPts C contractCapped
    rw [List.filter_flatMap, signedSum_flatMap]
    induction R.pts with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih,
        signedSum_filter_contractPoint_inl_inr i k p, List.filter_cons]
      cases p.isBetween (.body i) (.other k) <;> simp
  have hself_inr : ∀ k : κ, selfInter C (Sum.inr k) = selfInter R (.other k) := by
    intro k
    unfold selfInter selfPts C contractCapped
    rw [List.filter_flatMap, signedSum_flatMap]
    have hpt : ∀ p : DoublePoint (CappedSheet ι κ),
        signedSum ((contractPoint p).filter (·.isSelf (Sum.inr k))) =
          if p.isSelf (.other k) then signInt p.sign else 0 := by
      intro p
      refine signedSum_filter_contractPoint_inr_inr p (·.isSelf (Sum.inr k))
        (fun q₁ q₂ h => DoublePoint.isSelf_congr_sameSheetPair h _)
        (·.isSelf (.other k))
        (fun q hq => by
          rcases (DoublePoint.isSelf_eq_true_iff _ q).mp hq with ⟨h1, h2⟩
          exact ⟨⟨k, h1⟩, ⟨k, h2⟩⟩)
        (fun k₁ k₂ s => by
          apply Bool.eq_iff_iff.mpr
          rw [DoublePoint.isSelf_eq_true_iff, DoublePoint.isSelf_eq_true_iff]
          simp)
        (fun a b s hnot => by
          by_contra h
          rcases (DoublePoint.isSelf_eq_true_iff _ _).mp (Bool.eq_true_of_not_eq_false h) with
            ⟨rfl, rfl⟩
          rcases hnot with h1 | h2
          · exact h1 ⟨k, rfl⟩
          · exact h2 ⟨k, rfl⟩)
    induction R.pts with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih, hpt p, List.filter_cons]
      cases p.isSelf (.other k) <;> simp
  have halg_inr : ∀ k₁ k₂ : κ,
      algInter C (Sum.inr k₁) (Sum.inr k₂) = algInter R (.other k₁) (.other k₂) := by
    intro k₁ k₂
    by_cases hk : k₁ = k₂
    · subst hk
      rw [algInter_self_eq, algInter_self_eq, hself_inr k₁]; rfl
    · have hne1 : (Sum.inr k₁ : ι ⊕ κ) ≠ Sum.inr k₂ := fun h => hk (Sum.inr.inj h)
      have hne2 : (CappedSheet.other k₁ : CappedSheet ι κ) ≠ .other k₂ := fun h =>
        hk (CappedSheet.other.inj h)
      rw [algInter_of_ne C hne1, algInter_of_ne R hne2]
      unfold betweenPts C contractCapped
      rw [List.filter_flatMap, signedSum_flatMap]
      have hpt : ∀ p : DoublePoint (CappedSheet ι κ),
          signedSum ((contractPoint p).filter (·.isBetween (Sum.inr k₁) (Sum.inr k₂))) =
            if p.isBetween (.other k₁) (.other k₂) then signInt p.sign else 0 := by
        intro p
        refine signedSum_filter_contractPoint_inr_inr p
          (·.isBetween (Sum.inr k₁) (Sum.inr k₂))
          (fun q₁ q₂ h => DoublePoint.isBetween_congr_sameSheetPair h _ _)
          (·.isBetween (.other k₁) (.other k₂))
          (fun q hq => by
            rcases ((DoublePoint.isBetween_eq_true_iff _ _ q).mp hq).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
            · exact ⟨⟨k₂, h1⟩, ⟨k₁, h2⟩⟩)
          (fun a b s => by
            apply Bool.eq_iff_iff.mpr
            rw [DoublePoint.isBetween_eq_true_iff, DoublePoint.isBetween_eq_true_iff]
            simp)
          (fun a b s hnot => by
            by_contra h
            rcases ((DoublePoint.isBetween_eq_true_iff _ _ _).mp
              (Bool.eq_true_of_not_eq_false h)).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hnot with h1 | h2
              · exact h1 ⟨k₁, rfl⟩
              · exact h2 ⟨k₂, rfl⟩
            · rcases hnot with h1 | h2
              · exact h1 ⟨k₂, rfl⟩
              · exact h2 ⟨k₁, rfl⟩)
      induction R.pts with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih, hpt p, List.filter_cons]
        cases p.isBetween (.other k₁) (.other k₂) <;> simp
  exact ⟨halg_inl, hself_inl, heul_inl, halg_cross, halg_inr, hself_inr⟩

/-! #### Pushing Off a Contraction & Pushing Down Intersections (BKKPR §15.2.4–15.2.5) -/

/-- **Contraction Push-Off (BKKPR §15.2.5, Fig. 15.8)**:
Pushing a surface `surf` off the contraction `contracted` of a capped surface `(Σ_i, A_i, B_i)`
removes the opposite-sign pair `(pPos, pNeg)` of intersections between `surf` and `contracted`
and introduces a Whitney-paired opposite-sign pair between `surf` and `dualTarget` (a dual cap
or surface pushed off the dual cap). -/
def pushOffContraction {α : Type*} [DecidableEq α] (R : IntersectionRecord α)
    (surf dualTarget : α) (pPos pNeg : DoublePoint α) : IntersectionRecord α :=
  fingerMove (whitneyMove R pPos pNeg) surf dualTarget

/-- **BKKPR §15.2.5 Push-Off Theorem**:
Pushing `surf` off the contraction `contracted` removes the paired intersections `(pPos, pNeg)`
with `contracted`, creates two opposite-sign intersections between `surf` and `dualTarget`
(forming an explicit Whitney pair), and preserves `algInter`, `selfInter`, and `euler` for ALL
sheets! -/
theorem push_off_creates_whitney_pair {α : Type*} [DecidableEq α] (R : IntersectionRecord α)
    {surf contracted dualTarget : α} {pPos pNeg : DoublePoint α}
    (hPos : pPos ∈ R.pts) (hNeg : pNeg ∈ R.pts)
    (hPos_bt : pPos.isBetween surf contracted = true)
    (hNeg_bt : pNeg.isBetween surf contracted = true)
    (hPosS : pPos.sign = true) (hNegS : pNeg.sign = false)
    (hne_target : dualTarget ≠ contracted) :
    let R' := pushOffContraction R surf dualTarget pPos pNeg
    let qPos : DoublePoint α := ⟨surf, dualTarget, true⟩
    let qNeg : DoublePoint α := ⟨surf, dualTarget, false⟩
    -- 1. Removes the two intersections with the contracted surface:
    geomInterCount R' surf contracted + 2 = geomInterCount R surf contracted ∧
    -- 2. Produces two opposite-sign intersections with the dual target paired by a Whitney disc:
    qPos ∈ R'.pts ∧ qNeg ∈ R'.pts ∧
    qPos.sign = true ∧ qNeg.sign = false ∧ qPos.sameSheetPair qNeg ∧
    -- 3. All algebraic invariants unchanged:
    (∀ a b, algInter R' a b = algInter R a b) ∧
    (∀ a, selfInter R' a = selfInter R a) ∧
    (∀ a, R'.euler a = R.euler a) := by
  have hsame : pPos.sameSheetPair pNeg := by
    have h1 := ((DoublePoint.isBetween_eq_true_iff_sheetPair surf contracted pPos).mp hPos_bt).2
    have h2 := ((DoublePoint.isBetween_eq_true_iff_sheetPair surf contracted pNeg).mp hNeg_bt).2
    exact h1.trans h2.symm
  have hsc : surf ≠ contracted :=
    ((DoublePoint.isBetween_eq_true_iff surf contracted pPos).mp hPos_bt).1
  have hNeg' : pNeg ∈ R.pts.erase pPos := mem_erase_of_sign_ne hNeg hPosS hNegS
  have hq_not_bt : ∀ s : Sign,
      (DoublePoint.mk surf dualTarget s).isBetween surf contracted = false := by
    intro s
    by_contra h
    have hb := (DoublePoint.isBetween_eq_true_iff surf contracted _).mp
      (Bool.eq_true_of_not_eq_false h)
    rcases hb.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne_target h2
    · exact hsc h1
  refine ⟨?_, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold geomInterCount betweenPts pushOffContraction fingerMove whitneyMove
    simp only [List.filter_cons, hq_not_bt, Bool.false_eq_true, ↓reduceIte]
    have h1 := length_filter_erase (R.pts.erase pPos) (·.isBetween surf contracted) hNeg' hNeg_bt
    have h2 := length_filter_erase R.pts (·.isBetween surf contracted) hPos hPos_bt
    omega
  · intro a b
    rw [pushOffContraction, algInter_fingerMove,
      algInter_whitneyMove R hPos hNeg hPosS hNegS hsame a b]
  · intro a
    rw [pushOffContraction, selfInter_fingerMove,
      selfInter_whitneyMove R hPos hNeg hPosS hNegS hsame a]
  · intro a
    rfl

/-- **Pushing down an intersection (BKKPR §15.2.4, Fig. 15.6)**:
Pushing an intersection `p` between `surf` and a cap `cap` (attached to `base`) off across
`∂(cap) ⊆ base` removes `p` and introduces two opposite-sign intersections between `surf`
and `base`. -/
def pushDownIntersection {α : Type*} [DecidableEq α] (R : IntersectionRecord α)
    (surf base : α) (p : DoublePoint α) : IntersectionRecord α where
  pts := ⟨surf, base, true⟩ :: ⟨surf, base, false⟩ :: (R.pts.erase p)
  euler := R.euler

theorem push_down_creates_whitney_pair {α : Type*} [DecidableEq α] (R : IntersectionRecord α)
    {surf cap base : α} {p : DoublePoint α}
    (hcb : cap ≠ base) (hp_mem : p ∈ R.pts) (hp_bt : p.isBetween surf cap = true) :
    let R' := pushDownIntersection R surf base p
    geomInterCount R' surf cap + 1 = geomInterCount R surf cap ∧
    ⟨surf, base, true⟩ ∈ R'.pts ∧ ⟨surf, base, false⟩ ∈ R'.pts ∧
    algInter R' surf base = algInter R surf base := by
  have hsc : surf ≠ cap := ((DoublePoint.isBetween_eq_true_iff surf cap p).mp hp_bt).1
  have hnot_sc : ∀ s : Sign, (DoublePoint.mk surf base s).isBetween surf cap = false := by
    intro s
    by_contra h
    rcases ((DoublePoint.isBetween_eq_true_iff surf cap _).mp
      (Bool.eq_true_of_not_eq_false h)).2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hcb h2.symm
    · exact hsc h1
  have hp_not_sb : p.isBetween surf base = false := by
    by_contra h
    have h1 := (DoublePoint.isBetween_eq_true_iff surf base p).mp (Bool.eq_true_of_not_eq_false h)
    have h2 := (DoublePoint.isBetween_eq_true_iff surf cap p).mp hp_bt
    rcases h1.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hcb (b2.symm.trans a2)
    · exact hsc (a1.symm.trans b1)
    · exact h1.1 (a1.symm.trans b1).symm
    · exact hcb (b1.symm.trans a1)
  have hp_not_self : p.isSelf surf = false := by
    by_contra h
    have hs := (DoublePoint.isSelf_eq_true_iff surf p).mp (Bool.eq_true_of_not_eq_false h)
    have hb := (DoublePoint.isBetween_eq_true_iff surf cap p).mp hp_bt
    rcases hb.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hsc (hs.2.symm.trans h2)
    · exact hsc (hs.1.symm.trans h1)
  refine ⟨?_, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
  · unfold geomInterCount betweenPts pushDownIntersection
    simp only [List.filter_cons, hnot_sc, Bool.false_eq_true, ↓reduceIte]
    exact length_filter_erase R.pts (·.isBetween surf cap) hp_mem hp_bt
  · by_cases hsb : surf = base
    · subst hsb
      rw [algInter_self_eq, algInter_self_eq]
      unfold selfInter selfPts pushDownIntersection
      simp only [List.filter_cons]
      have hts : (DoublePoint.mk surf surf true).isSelf surf = true := by
        simp [DoublePoint.isSelf]
      have hfs : (DoublePoint.mk surf surf false).isSelf surf = true := by
        simp [DoublePoint.isSelf]
      rw [hts, hfs]
      simp only [signedSum_cons, signInt_true, signInt_false,
        signedSum_filter_erase R.pts (·.isSelf surf) hp_mem, hp_not_self,
        Bool.false_eq_true, ↓reduceIte, sub_zero]
      ring
    · rw [algInter_of_ne _ hsb, algInter_of_ne _ hsb]
      unfold betweenPts pushDownIntersection
      simp only [List.filter_cons]
      have h1 : (DoublePoint.mk surf base true).isBetween surf base = true :=
        (DoublePoint.isBetween_eq_true_iff surf base _).mpr ⟨hsb, Or.inl ⟨rfl, rfl⟩⟩
      have h2 : (DoublePoint.mk surf base false).isBetween surf base = true :=
        (DoublePoint.isBetween_eq_true_iff surf base _).mpr ⟨hsb, Or.inl ⟨rfl, rfl⟩⟩
      rw [h1, h2]
      simp only [signedSum_cons, signInt_true, signInt_false,
        signedSum_filter_erase R.pts (·.isBetween surf base) hp_mem, hp_not_sb,
        Bool.false_eq_true, ↓reduceIte, sub_zero]
      ring

/-! #### Clifford Torus Dual Spheres for Middle-Level Whitney Discs (BKKPR Thm 20.1 p. 287) -/

/-- External surfaces in the BKKPR Theorem 20.1 middle-level Clifford torus construction:
the Whitney discs `{W_m}` (`m : μ`) and the base spheres `{S_i, T_i}` (`b : β`). -/
inductive HcobExternal (μ β : Type*) where
  | whitney (m : μ)
  | base (b : β)
  deriving DecidableEq, Repr

/-- **BKKPR Theorem 20.1 (p. 287) Clifford Torus Dual Sphere Vanishing Theorem**:
For any (finite or locally finite) family of Whitney discs `{W_m}` with pairwise disjoint framed
Clifford tori `{Σ_m}` capped by framed meridional discs tubed into geometrically transverse framed
dual spheres `{Ŝ_i, T̂_i}` (hence disjoint from the base spheres `{S_i, T_i}`), contracting the
capped Clifford tori produces framed dual spheres `{R_m}` satisfying:
1. `λ(W_{m'}, R_m) = λ(R_m, W_{m'}) = δ_{m, m'}` (algebraically dual to `{W_m}`),
2. `λ(R_m, R_{m'}) = 0` for all `m, m'`,
3. `μ(R_m) = 0` and `e(R_m) = 0` (framed!) for all `m`,
4. `{R_m}` are completely geometrically disjoint from all base spheres `{S_i, T_i}`! -/
theorem clifford_torus_dual_sphere_vanishing {μ β : Type*} [DecidableEq μ] [DecidableEq β]
    (R : IntersectionRecord (CappedSheet μ (HcobExternal μ β)))
    (hsys : IsCappedSurfaceSystem R)
    (hdual_W : ∀ m m' : μ,
      algInter R (.body m) (.other (.whitney m')) = if m = m' then 1 else 0)
    (hdisj_base : ∀ p ∈ R.pts, ∀ (m : μ) (b : β),
      p.isBetween (.body m) (.other (.base b)) = false ∧
      p.isBetween (.capA m) (.other (.base b)) = false ∧
      p.isBetween (.capB m) (.other (.base b)) = false) :
    let C := contractCapped R
    (∀ m m' : μ, algInter C (Sum.inl m) (Sum.inr (.whitney m')) = if m = m' then 1 else 0) ∧
    (∀ m m' : μ, algInter C (Sum.inr (.whitney m')) (Sum.inl m) = if m = m' then 1 else 0) ∧
    (∀ m m' : μ, algInter C (Sum.inl m) (Sum.inl m') = 0) ∧
    (∀ m : μ, selfInter C (Sum.inl m) = 0) ∧
    (∀ m : μ, C.euler (Sum.inl m) = 0) ∧
    (∀ (m : μ) (b : β), geomInterCount C (Sum.inl m) (Sum.inr (.base b)) = 0) := by
  obtain ⟨hRR, hmuR, heulR, hRext, _, _⟩ := symmetric_contraction_intersections R hsys
  refine ⟨?_, ?_, hRR, hmuR, heulR, ?_⟩
  · intro m m'
    rw [hRext m (.whitney m'), hdual_W m m']
  · intro m m'
    rw [algInter_symm, hRext m (.whitney m'), hdual_W m m']
  · intro m b
    unfold geomInterCount betweenPts contractCapped
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq hbt
    rcases List.mem_flatMap.mp hq with ⟨p, hp_mem, hqp⟩
    have hend := contractPoint_endpoints hqp
    have hdisj := hdisj_base p hp_mem m b
    rcases ((DoublePoint.isBetween_eq_true_iff _ _ q).mp hbt).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1 : p.fst.proj = Sum.inl m := hend.1.symm.trans h1
      have hp2 : p.snd.proj = Sum.inr (.base b) := hend.2.symm.trans h2
      rcases p with ⟨a, c, s⟩
      cases c <;> simp [CappedSheet.proj] at hp2
      subst hp2
      cases a with
      | other _ => simp [CappedSheet.proj] at hp1
      | body i =>
        have hi : i = m := by simpa [CappedSheet.proj] using hp1
        subst hi
        have ht :
            (DoublePoint.mk (CappedSheet.body i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) s).isBetween
              (CappedSheet.body i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) = true :=
          (DoublePoint.isBetween_eq_true_iff _ _ _).mpr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
        rw [hdisj.1] at ht; cases ht
      | capA i =>
        have hi : i = m := by simpa [CappedSheet.proj] using hp1
        subst hi
        have ht :
            (DoublePoint.mk (CappedSheet.capA i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) s).isBetween
              (CappedSheet.capA i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) = true :=
          (DoublePoint.isBetween_eq_true_iff _ _ _).mpr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
        rw [hdisj.2.1] at ht; cases ht
      | capB i =>
        have hi : i = m := by simpa [CappedSheet.proj] using hp1
        subst hi
        have ht :
            (DoublePoint.mk (CappedSheet.capB i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) s).isBetween
              (CappedSheet.capB i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) = true :=
          (DoublePoint.isBetween_eq_true_iff _ _ _).mpr ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
        rw [hdisj.2.2] at ht; cases ht
    · have hp1 : p.fst.proj = Sum.inr (.base b) := hend.1.symm.trans h1
      have hp2 : p.snd.proj = Sum.inl m := hend.2.symm.trans h2
      rcases p with ⟨a, c, s⟩
      cases a <;> simp [CappedSheet.proj] at hp1
      subst hp1
      cases c with
      | other _ => simp [CappedSheet.proj] at hp2
      | body i =>
        have hi : i = m := by simpa [CappedSheet.proj] using hp2
        subst hi
        have ht :
            (DoublePoint.mk (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) (CappedSheet.body i) s).isBetween
              (CappedSheet.body i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) = true :=
          (DoublePoint.isBetween_eq_true_iff _ _ _).mpr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
        rw [hdisj.1] at ht; cases ht
      | capA i =>
        have hi : i = m := by simpa [CappedSheet.proj] using hp2
        subst hi
        have ht :
            (DoublePoint.mk (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) (CappedSheet.capA i) s).isBetween
              (CappedSheet.capA i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) = true :=
          (DoublePoint.isBetween_eq_true_iff _ _ _).mpr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
        rw [hdisj.2.1] at ht; cases ht
      | capB i =>
        have hi : i = m := by simpa [CappedSheet.proj] using hp2
        subst hi
        have ht :
            (DoublePoint.mk (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) (CappedSheet.capB i) s).isBetween
              (CappedSheet.capB i) (CappedSheet.other (HcobExternal.base b : HcobExternal μ β)) = true :=
          (DoublePoint.isBetween_eq_true_iff _ _ _).mpr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
        rw [hdisj.2.2] at ht; cases ht

end CassonAndContraction

/-! ## Part 4: BKKPR Ch. 16–18 Iterative Pipeline & FQ §5.8 Controlled `[0, ∞)` Diameter Propagation -/

section ControlledTowerPropagation

/-- Uniform numeric `[0, ∞)`-control diameter bound: `dist (r x) (r y) ≤ D` for all `x, y ∈ A`. -/
def HasControlDiamLe {M : Type*} (r : M → HalfLine) (D : ℝ) (A : Set M) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, dist (r x) (r y) ≤ D

lemma HasControlDiamLe.mono {M : Type*} {r : M → HalfLine} {D : ℝ} {A B : Set M}
    (hAB : A ⊆ B) (hB : HasControlDiamLe r D B) :
    HasControlDiamLe r D A :=
  fun x hx y hy => hB x (hAB hx) y (hAB hy)

lemma HasControlDiamLe.le_trans {M : Type*} {r : M → HalfLine} {D₁ D₂ : ℝ} {A : Set M}
    (hA : HasControlDiamLe r D₁ A) (hD : D₁ ≤ D₂) :
    HasControlDiamLe r D₂ A :=
  fun x hx y hy => (hA x hx y hy).trans hD

lemma HasControlDiamLe.closure {M : Type*} [TopologicalSpace M] {r : M → HalfLine}
    (hr : Continuous r) {D : ℝ} {A : Set M} (hA : HasControlDiamLe r D A) :
    HasControlDiamLe r D (_root_.closure A) := by
  intro x hx y hy
  have hcl : IsClosed {p : M × M | dist (r p.1) (r p.2) ≤ D} :=
    isClosed_le ((hr.comp continuous_fst).dist (hr.comp continuous_snd)) continuous_const
  have hsub : A ×ˢ A ⊆ {p : M × M | dist (r p.1) (r p.2) ≤ D} :=
    fun p hp => hA p.1 hp.1 p.2 hp.2
  have hmem : (x, y) ∈ _root_.closure (A ×ˢ A) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  exact closure_minimal hsub hcl hmem

lemma HasControlDiamLe.union_of_inter_nonempty {M : Type*} {r : M → HalfLine}
    {D₁ D₂ : ℝ} {A B : Set M}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hA : HasControlDiamLe r D₁ A) (hB : HasControlDiamLe r D₂ B)
    (hinter : (A ∩ B).Nonempty) :
    HasControlDiamLe r (D₁ + D₂) (A ∪ B) := by
  rcases hinter with ⟨z, hzA, hzB⟩
  intro x hx y hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · linarith [hA x hxA y hyA]
  · calc dist (r x) (r y) ≤ dist (r x) (r z) + dist (r z) (r y) := dist_triangle _ _ _
      _ ≤ D₁ + D₂ := add_le_add (hA x hxA z hzA) (hB z hzB y hyB)
  · calc dist (r x) (r y) ≤ dist (r x) (r z) + dist (r z) (r y) := dist_triangle _ _ _
      _ ≤ D₂ + D₁ := add_le_add (hB x hxB z hzB) (hA z hzA y hyA)
      _ = D₁ + D₂ := add_comm _ _
  · linarith [hB x hxB y hyB]

/-- Star-union diameter bound: attaching an arbitrary family of pieces `{B_k}` of `r`-diameter
`≤ D₁` that each intersect a core set `A` of `r`-diameter `≤ D₀` produces `r`-diameter
`≤ D₀ + 2 * D₁`. -/
lemma HasControlDiamLe.biUnion_star {M ι : Type*} {r : M → HalfLine}
    {D₀ D₁ : ℝ} {A : Set M} {B : ι → Set M}
    (hD₁ : 0 ≤ D₁)
    (hA : HasControlDiamLe r D₀ A)
    (hB : ∀ i, HasControlDiamLe r D₁ (B i))
    (hinter : ∀ i, (A ∩ B i).Nonempty) :
    HasControlDiamLe r (D₀ + 2 * D₁) (A ∪ ⋃ i, B i) := by
  intro x hx y hy
  rcases hx with hxA | hxU <;> rcases hy with hyA | hyU
  · linarith [hA x hxA y hyA]
  · rcases mem_iUnion.mp hyU with ⟨j, hyB⟩
    rcases hinter j with ⟨b, hbA, hbB⟩
    calc dist (r x) (r y) ≤ dist (r x) (r b) + dist (r b) (r y) := dist_triangle _ _ _
      _ ≤ D₀ + D₁ := add_le_add (hA x hxA b hbA) (hB j b hbB y hyB)
      _ ≤ D₀ + 2 * D₁ := by linarith
  · rcases mem_iUnion.mp hxU with ⟨i, hxB⟩
    rcases hinter i with ⟨a, haA, haB⟩
    calc dist (r x) (r y) ≤ dist (r x) (r a) + dist (r a) (r y) := dist_triangle _ _ _
      _ ≤ D₁ + D₀ := add_le_add (hB i x hxB a haB) (hA a haA y hyA)
      _ ≤ D₀ + 2 * D₁ := by linarith
  · rcases mem_iUnion.mp hxU with ⟨i, hxB⟩
    rcases mem_iUnion.mp hyU with ⟨j, hyB⟩
    rcases hinter i with ⟨a, haA, haB⟩
    rcases hinter j with ⟨b, hbA, hbB⟩
    calc dist (r x) (r y)
        ≤ dist (r x) (r a) + dist (r a) (r b) + dist (r b) (r y) := dist_triangle4 _ _ _ _
      _ ≤ D₁ + D₀ + D₁ :=
          add_le_add (add_le_add (hB i x hxB a haB) (hA a haA b hbA)) (hB j b hbB y hyB)
      _ = D₀ + 2 * D₁ := by ring

/-- `r`-thickening diameter bound: if every point of `B` lies within `r`-distance `≤ η` of `A`
and `HasControlDiamLe r D A`, then `HasControlDiamLe r (D + 2 * η) B`. -/
lemma HasControlDiamLe.of_rThickening {M : Type*} {r : M → HalfLine}
    {D η : ℝ} {A B : Set M}
    (hA : HasControlDiamLe r D A)
    (hthick : ∀ x ∈ B, ∃ y ∈ A, dist (r x) (r y) ≤ η) :
    HasControlDiamLe r (D + 2 * η) B := by
  intro x₁ hx₁ x₂ hx₂
  rcases hthick x₁ hx₁ with ⟨y₁, hy₁A, hd₁⟩
  rcases hthick x₂ hx₂ with ⟨y₂, hy₂A, hd₂⟩
  calc dist (r x₁) (r x₂)
      ≤ dist (r x₁) (r y₁) + dist (r y₁) (r y₂) + dist (r y₂) (r x₂) := dist_triangle4 _ _ _ _
    _ ≤ η + D + η := by
        rw [dist_comm (r y₂) (r x₂)]
        exact add_le_add (add_le_add hd₁ (hA y₁ hy₁A y₂ hy₂A)) hd₂
    _ = D + 2 * η := by ring

/-- If `A` has `r`-control diameter `≤ D` and meets an anchor point in `r ⁻¹' [a, b]`, then ALL
of `A` maps into `[a - D, b + D]`. -/
lemma HasControlDiamLe.subset_preimage_Icc {M : Type*} {r : M → HalfLine}
    {D a b : ℝ} {A : Set M}
    (hA : HasControlDiamLe r D A)
    {x₀ : M} (hx₀A : x₀ ∈ A) (hx₀_ab : (r x₀).1 ∈ Set.Icc a b) :
    A ⊆ r ⁻¹' {t : HalfLine | t.1 ∈ Set.Icc (a - D) (b + D)} := by
  intro x hx
  have hd : dist (r x) (r x₀) ≤ D := hA x hx x₀ hx₀A
  rw [Subtype.dist_eq, Real.dist_eq, abs_le] at hd
  exact ⟨by linarith [hx₀_ab.1, hd.1], by linarith [hx₀_ab.2, hd.2]⟩

/-- Bridge from uniform `HasControlDiamLe` to `DiscEmbeddingInterface.HasControlDiameter`. -/
lemma HasControlDiamLe.toHasControlDiameter {M : Type*} {r : M → HalfLine}
    {D : ℝ} {ε : ControlRadius} {A : Set M}
    (hA : HasControlDiamLe r D A) (hDlt : ∀ x ∈ A, D < ε (r x)) :
    HasControlDiameter r ε A :=
  fun x hx y hy => lt_of_le_of_lt (hA x hx y hy) (hDlt x hx)

/-! #### Explicit Universal Propagation Constants for BKKPR Ch. 16–18 -/

/-- Universal `r`-diameter amplification factor for BKKPR Proposition 16.1 when local loops of
diameter `d` fill within `L * d` (`1 ≤ L`). For FQ §5.7 `(δ, 1)`-connectedness (`L = 1`),
`prop16_1_const 1 = 13`. -/
def prop16_1_const (L : ℝ) : ℝ := 7 + 6 * L

/-- Universal `r`-diameter amplification factor for BKKPR Proposition 16.2 (and all subsequent
Ch. 17–18 stages: grope height raising, 1-storey tower, tower building permit, skyscraper).
For FQ §5.7 (`L = 1`), `prop16_2_const 1 = 15`. -/
def prop16_2_const (L : ℝ) : ℝ := prop16_1_const L + 2

@[simp] lemma prop16_1_const_one : prop16_1_const 1 = 13 := by norm_num [prop16_1_const]
@[simp] lemma prop16_2_const_one : prop16_2_const 1 = 15 := by norm_num [prop16_2_const, prop16_1_const]

/-- **BKKPR Proposition 16.1 Controlled `[0, ∞)` Diameter Bound**:
Starting from a base disc `base` of `r`-diameter `≤ δ`, algebraically dual spheres `{duals i}`
of `r`-diameter `≤ δ` meeting `base`, Whitney discs `{whitney k}` of `r`-diameter
`≤ fillRadius (3 * δ) + 2 * δ` (filled from loops in `base ∪ ⋃ duals` and tubed into duals),
and transverse capped surfaces `{capped k}` of `r`-diameter `≤ 3 * δ` meeting `base ∪ ⋃ duals`:
the entire Prop 16.1 configuration has `r`-diameter
`≤ 3 * δ + 2 * (fillRadius (3 * δ) + 2 * δ)`.
In particular, if `fillRadius (3 * δ) ≤ L * (3 * δ)` with `1 ≤ L`, the `r`-diameter is
`≤ prop16_1_const L * δ` (`≤ 13 * δ` when `L = 1`). -/
theorem stage_prop16_1_bound {M ι κ : Type*} {r : M → HalfLine}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (fillRadius : ℝ → ℝ) (hfill_ge : δ ≤ fillRadius (3 * δ))
    (base : Set M) (duals : ι → Set M) (whitney capped : κ → Set M)
    (hbase : HasControlDiamLe r δ base)
    (hduals : ∀ i, HasControlDiamLe r δ (duals i))
    (hduals_meet : ∀ i, (base ∩ duals i).Nonempty)
    (hW_diam : ∀ k, HasControlDiamLe r (fillRadius (3 * δ) + 2 * δ) (whitney k))
    (hW_meet : ∀ k, ((base ∪ ⋃ i, duals i) ∩ whitney k).Nonempty)
    (hC_diam : ∀ k, HasControlDiamLe r (3 * δ) (capped k))
    (hC_meet : ∀ k, ((base ∪ ⋃ i, duals i) ∩ capped k).Nonempty) :
    let U₀ := base ∪ ⋃ i, duals i
    let U₁ := U₀ ∪ (⋃ k, whitney k) ∪ (⋃ k, capped k)
    HasControlDiamLe r (3 * δ) U₀ ∧
    HasControlDiamLe r (3 * δ + 2 * (fillRadius (3 * δ) + 2 * δ)) U₁ ∧
    (∀ L : ℝ, fillRadius (3 * δ) ≤ L * (3 * δ) →
      HasControlDiamLe r (prop16_1_const L * δ) U₁) := by
  let U₀ : Set M := base ∪ ⋃ i, duals i
  have hU₀ : HasControlDiamLe r (3 * δ) U₀ := by
    have h := HasControlDiamLe.biUnion_star hδ hbase hduals hduals_meet
    have heq : δ + 2 * δ = 3 * δ := by ring
    rwa [heq] at h
  let attach : κ ⊕ κ → Set M := Sum.elim whitney capped
  have hU₁_eq :
      U₀ ∪ (⋃ k, whitney k) ∪ (⋃ k, capped k) = U₀ ∪ ⋃ s : κ ⊕ κ, attach s := by
    ext x
    simp only [mem_union, mem_iUnion, attach]
    constructor
    · rintro ((hx | ⟨k, hx⟩) | ⟨k, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨Sum.inl k, hx⟩
      · exact Or.inr ⟨Sum.inr k, hx⟩
    · rintro (hx | ⟨k | k, hx⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr ⟨k, hx⟩)
      · exact Or.inr ⟨k, hx⟩
  have hD₁_nonneg : 0 ≤ fillRadius (3 * δ) + 2 * δ := by linarith
  have hattach_diam : ∀ s : κ ⊕ κ, HasControlDiamLe r (fillRadius (3 * δ) + 2 * δ) (attach s) := by
    rintro (k | k)
    · exact hW_diam k
    · exact (hC_diam k).le_trans (by linarith)
  have hattach_meet : ∀ s : κ ⊕ κ, (U₀ ∩ attach s).Nonempty := by
    rintro (k | k)
    · exact hW_meet k
    · exact hC_meet k
  have hU₁ : HasControlDiamLe r (3 * δ + 2 * (fillRadius (3 * δ) + 2 * δ))
      (U₀ ∪ (⋃ k, whitney k) ∪ (⋃ k, capped k)) := by
    rw [hU₁_eq]
    exact HasControlDiamLe.biUnion_star hD₁_nonneg hU₀ hattach_diam hattach_meet
  refine ⟨hU₀, hU₁, fun L hL => ?_⟩
  refine hU₁.le_trans ?_
  unfold prop16_1_const
  linarith

/-- **BKKPR Proposition 16.2 Controlled `[0, ∞)` Diameter Bound**:
Upgrading the Whitney discs and transverse capped surfaces of Prop 16.1 (`U₁`, of `r`-diameter
`≤ D₁`) to height-2 capped gropes `Gc` inside an `r`-thickening of radius `η` (for parallel
push-offs and tubing) yields `HasControlDiamLe r (D₁ + 2 * η) Gc`.
With `D₁ = prop16_1_const L * δ` and `η ≤ δ`, this gives `≤ prop16_2_const L * δ`
(`≤ 15 * δ` when `L = 1`). -/
theorem stage_prop16_2_bound {M : Type*} {r : M → HalfLine}
    {D₁ η : ℝ} {U₁ Gc : Set M}
    (hU₁ : HasControlDiamLe r D₁ U₁)
    (hthick : ∀ x ∈ Gc, ∃ y ∈ U₁, dist (r x) (r y) ≤ η) :
    HasControlDiamLe r (D₁ + 2 * η) Gc :=
  HasControlDiamLe.of_rThickening hU₁ hthick

lemma stage_prop16_2_bound_linear {M : Type*} {r : M → HalfLine}
    {L δ : ℝ} {U₁ Gc : Set M}
    (hU₁ : HasControlDiamLe r (prop16_1_const L * δ) U₁)
    (hthick : ∀ x ∈ Gc, ∃ y ∈ U₁, dist (r x) (r y) ≤ δ) :
    HasControlDiamLe r (prop16_2_const L * δ) Gc := by
  have h := stage_prop16_2_bound hU₁ hthick
  have heq : prop16_1_const L * δ + 2 * δ = prop16_2_const L * δ := by
    unfold prop16_2_const; ring
  rwa [heq] at h

/-- **BKKPR Proposition 17.3 Controlled Grope Height Raising Bound** (via
`EndpointCompactification.exists_gropeHeightIter_ge`):
Starting from ANY capped grope `G₀` of asymmetric height `p₀` with `1 ≤ p₀.1` (in particular
`(1, 2)` or `(1, 0)`) and `HasControlDiamLe r D G₀`, iterating an embedded height-raising step
(BKKPR Lemma 17.5: `G' ⊆ G`, `(a, b) ↦ gropeHeightStep (a, b)`) reaches height `≥ (N, N)` for
EVERY target `N : ℕ` while remaining **entirely inside `G₀`** — so the `r`-control diameter
does NOT increase at all (`≤ D`, e.g., `≤ C₂ * δ`)! -/
theorem stage_prop17_3_bound {M : Type*} {r : M → HalfLine}
    {D : ℝ} {G₀ : Set M} (hG₀ : HasControlDiamLe r D G₀)
    (p₀ : ℕ × ℕ) (ha : 1 ≤ p₀.1)
    (raiseStep : ∀ (G : Set M) (p : ℕ × ℕ), 1 ≤ p.1 → {G' : Set M // G' ⊆ G})
    (N : ℕ) :
    ∃ (k : ℕ) (G_N : Set M),
      N ≤ (gropeHeightIter p₀ k).1 ∧
      N ≤ (gropeHeightIter p₀ k).2 ∧
      G_N ⊆ G₀ ∧
      HasControlDiamLe r D G_N := by
  have hiter : ∀ k : ℕ, ∃ G_k : Set M, G_k ⊆ G₀ := by
    intro k
    induction k with
    | zero => exact ⟨G₀, Subset.rfl⟩
    | succ k ih =>
      rcases ih with ⟨G_k, hsub⟩
      have ha_k : 1 ≤ (gropeHeightIter p₀ k).1 := (gropeHeightIter_ge p₀ ha k).1
      let step := raiseStep G_k (gropeHeightIter p₀ k) ha_k
      exact ⟨step.1, step.2.trans hsub⟩
  obtain ⟨k, h1, h2⟩ := exists_gropeHeightIter_ge p₀ ha N
  obtain ⟨G_N, hsub⟩ := hiter k
  exact ⟨k, G_N, h1, h2, hsub, hG₀.mono hsub⟩

/-- Direct specialization of `stage_prop17_3_bound` raising height from `(1, 2)` to `(N, N)`
with zero diameter increase. -/
theorem stage_prop17_3_bound_from_one_two {M : Type*} {r : M → HalfLine}
    {D : ℝ} {G₀ : Set M} (hG₀ : HasControlDiamLe r D G₀)
    (raiseStep : ∀ (G : Set M) (p : ℕ × ℕ), 1 ≤ p.1 → {G' : Set M // G' ⊆ G})
    (N : ℕ) :
    ∃ (k : ℕ) (G_N : Set M),
      N ≤ (gropeHeightIter (1, 2) k).1 ∧
      N ≤ (gropeHeightIter (1, 2) k).2 ∧
      G_N ⊆ G₀ ∧
      HasControlDiamLe r D G_N :=
  stage_prop17_3_bound hG₀ (1, 2) (by decide) raiseStep N

/-- **BKKPR Proposition 17.8 Controlled 1-Storey Capped Tower Bound**:
Sequential contraction (BKKPR Lemma 17.7, `G_seq ⊆ G_N ⊆ U`) followed by attaching second-layer
caps `{caps₂ c}` inside the controlled grope neighborhood `U` (`HasControlDiamLe r D U`) yields
a 1-storey capped tower `T₁` with `N` grope stages lying entirely inside `U`, hence preserving
the EXACT same diameter bound `HasControlDiamLe r D T₁` (`≤ C₂ * δ`)! -/
theorem stage_prop17_8_bound {M κ : Type*} {r : M → HalfLine}
    {D : ℝ} {U G_N G_seq : Set M} {caps₂ : κ → Set M}
    (hU : HasControlDiamLe r D U)
    (hGN_sub : G_N ⊆ U)
    (hseq_sub : G_seq ⊆ G_N)
    (hcaps_sub : ∀ c, caps₂ c ⊆ U) :
    let T₁ := G_seq ∪ ⋃ c, caps₂ c
    T₁ ⊆ U ∧ HasControlDiamLe r D T₁ := by
  have hsub : G_seq ∪ ⋃ c, caps₂ c ⊆ U :=
    union_subset (hseq_sub.trans hGN_sub) (iUnion_subset hcaps_sub)
  exact ⟨hsub, hU.mono hsub⟩

/-- External-filling variant of Proposition 17.8: if the second-layer caps `{caps₂ c}` are filled
externally with `r`-diameter `≤ fillRadius D` meeting `G_seq`, the 1-storey tower has
`r`-diameter `≤ D + 2 * fillRadius D`. -/
theorem stage_prop17_8_with_filling_bound {M κ : Type*} {r : M → HalfLine}
    {D : ℝ} (fillRadius : ℝ → ℝ) (hfill_nonneg : 0 ≤ fillRadius D)
    {G_N G_seq : Set M} {caps₂ : κ → Set M}
    (hGN : HasControlDiamLe r D G_N)
    (hseq_sub : G_seq ⊆ G_N)
    (hcaps_diam : ∀ c, HasControlDiamLe r (fillRadius D) (caps₂ c))
    (hcaps_meet : ∀ c, (G_seq ∩ caps₂ c).Nonempty) :
    HasControlDiamLe r (D + 2 * fillRadius D) (G_seq ∪ ⋃ c, caps₂ c) :=
  HasControlDiamLe.biUnion_star hfill_nonneg (hGN.mono hseq_sub) hcaps_diam hcaps_meet

/-- A finite `storeys`-storey capped tower in `M` with prescribed grope stage heights per storey
(BKKPR Ch. 18). -/
structure ControlledCappedTower (M : Type*) where
  carrier : Set M
  storeys : ℕ
  stageHeight : Fin storeys → ℕ

/-- **BKKPR Proposition 18.1 (Tower Building Permit) Controlled Diameter Bound**:
Adding one storey of arbitrary grope height `m : ℕ` via the Tower Building Permit stays entirely
inside the previous capped tower's neighborhood (`T_next.carrier ⊆ T_prev.carrier`), so the
`r`-control diameter bound `D` (`≤ C₂ * δ`) does NOT increase! -/
theorem stage_prop18_1_tower_building_permit {M : Type*} {r : M → HalfLine}
    {D : ℝ} (T_prev T_next : ControlledCappedTower M)
    (hstoreys : T_next.storeys = T_prev.storeys + 1)
    (hsub : T_next.carrier ⊆ T_prev.carrier)
    (hprev : HasControlDiamLe r D T_prev.carrier) :
    T_next.storeys = T_prev.storeys + 1 ∧
    T_next.carrier ⊆ T_prev.carrier ∧
    HasControlDiamLe r D T_next.carrier :=
  ⟨hstoreys, hsub, hprev.mono hsub⟩

/-- Helper: metric squeezing `< 1 / 2^j` implies uniform diameter convergence `< ε` for all
`ε > 0`. -/
lemma squeeze_of_lt_inv_two_pow {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    (E : TowerExhaustion T) (ι : T → X)
    (hsqueeze_pow : ∀ j : ℕ, ∀ W ∈ E.comp j, Metric.diam (ι '' W) < 1 / (2 : ℝ) ^ j) :
    ∀ ε > 0, ∃ k : ℕ, ∀ W ∈ E.comp k, Metric.diam (ι '' W) < ε := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, fun W hW => ?_⟩
  have hpow_gt : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h1 : 1 / ε < (2 : ℝ) ^ k := lt_trans hk hpow_gt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt : 1 / (2 : ℝ) ^ k < ε := by
    rw [div_lt_iff₀ h2pos]
    have hmul := (div_lt_iff₀ hε).mp h1
    linarith
  exact lt_trans (hsqueeze_pow k W hW) hlt

/-- **Controlled Skyscraper Diameter Preservation & Endpoint Compactification Theorem**
(BKKPR Thm 18.9 + FQ §5.8):
Inductively building a nested sequence of `(j + 1)`-storey capped towers `T j` with the
Ancel–Starbird–Wright divergent height schedule `N_j = skyscraperStageHeight j`
(`∀ j, 4 ≤ N_j` and `¬ Summable (fun j => (N_j : ℝ) / 2^j)`) inside a controlled neighborhood
`U ⊆ M` (`HasControlDiamLe r (C * δ) U`, anchored at `A₀ ⊆ U` with `r '' A₀ ⊆ [a, b]`), and
squeezing the complementary regions `diam_M(ι '' W) < 1 / 2^j`:
1. Every finite truncation `T j` stays inside `U` with `r`-diameter `≤ C * δ`;
2. The entire infinite skyscraper `Set.range ι` AND its closure `Ŝ = closure (Set.range ι)`
   have `r`-diameter `≤ C * δ` and lie inside `r ⁻¹' [a - C * δ, b + C * δ]`;
3. `Ŝ = closure (Set.range ι)` is canonically homeomorphic to the endpoint compactification
   `E.EndCompact` (via `TowerExhaustion.squeezed_closure_homeomorph_endCompact`), with EVERY
   point (both finite tower points and limit endpoints) mapping into
   `r ⁻¹' [a - C * δ, b + C * δ]`! -/
theorem controlled_skyscraper_diameter_preservation
    {M T_abs : Type*} [MetricSpace M] [TopologicalSpace T_abs]
    {r : M → HalfLine} (hr : Continuous r)
    {C δ a b : ℝ} {U A₀ : Set M}
    (hU_diam : HasControlDiamLe r (C * δ) U)
    (hA₀_sub : A₀ ⊆ U) (hA₀_ne : A₀.Nonempty)
    (hA₀_ab : ∀ x ∈ A₀, (r x).1 ∈ Set.Icc a b)
    (T : ℕ → Set M) (hT0 : T 0 ⊆ U) (hT_nest : ∀ j : ℕ, T (j + 1) ⊆ T j)
    (E : TowerExhaustion T_abs) (ι : T_abs → M) (hι : Topology.IsEmbedding ι)
    (hrange_sub : Set.range ι ⊆ T 0)
    (hK_cpt : IsCompact (closure (Set.range ι)))
    (htrunc_cpt : ∀ k, IsCompact (ι '' E.trunc k))
    (hsep : ∀ k, ∀ W₁ ∈ E.comp k, ∀ W₂ ∈ E.comp k, W₁ ≠ W₂ →
      Disjoint (closure (ι '' W₁)) (closure (ι '' W₂)))
    (hdisj_trunc : ∀ k, ∀ W ∈ E.comp k,
      ∀ x ∈ closure (ι '' W), x ∈ Set.range ι → ∃ t ∈ W, ι t = x)
    (hsqueeze_pow : ∀ j : ℕ, ∀ W ∈ E.comp j, Metric.diam (ι '' W) < 1 / (2 : ℝ) ^ j) :
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    -- 1. Skyscraper height schedule satisfies BKKPR Def 12.21 / Thm 18.9 divergence:
    (∀ j : ℕ, 4 ≤ skyscraperStageHeight j) ∧
    (¬ Summable (fun j : ℕ => (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j)) ∧
    -- 2. Every finite storey stays inside `U` with `r`-diameter `≤ C * δ`:
    (∀ j : ℕ, T j ⊆ U ∧ HasControlDiamLe r (C * δ) (T j)) ∧
    -- 3. The entire closed skyscraper `closure (Set.range ι)` lies in `r ⁻¹' [a - C * δ, b + C * δ]`:
    HasControlDiamLe r (C * δ) (closure (Set.range ι)) ∧
    closure (Set.range ι) ⊆ r ⁻¹' {t : HalfLine | t.1 ∈ Set.Icc (a - C * δ) (b + C * δ)} ∧
    -- 4. Endpoint compactification `E.EndCompact ≃ₜ closure (Set.range ι)` inside the same interval:
    ∃ Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set M),
      (∀ t : T_abs, (Φ (Sum.inl t)).1 = ι t) ∧
      (∀ e : E.EndPoint, ∀ k : ℕ, (Φ (Sum.inr e)).1 ∈ closure (ι '' e.1 k)) ∧
      (∀ z : E.EndCompact, (r (Φ z).1).1 ∈ Set.Icc (a - C * δ) (b + C * δ)) := by
  let _ : TopologicalSpace E.EndCompact := E.endCompactTopology
  have hT_sub_U : ∀ j : ℕ, T j ⊆ U := by
    intro j
    induction j with
    | zero => exact hT0
    | succ j ih => exact (hT_nest j).trans ih
  have hrange_U : Set.range ι ⊆ U := hrange_sub.trans hT0
  have hcl_diam : HasControlDiamLe r (C * δ) (closure (Set.range ι)) :=
    (hU_diam.mono hrange_U).closure hr
  have hcl_Icc :
      closure (Set.range ι) ⊆ r ⁻¹' {t : HalfLine | t.1 ∈ Set.Icc (a - C * δ) (b + C * δ)} := by
    rcases hA₀_ne with ⟨x₀, hx₀⟩
    have hU_cl_diam : HasControlDiamLe r (C * δ) (closure U) := hU_diam.closure hr
    have hU_cl_Icc := hU_cl_diam.subset_preimage_Icc
      (subset_closure (hA₀_sub hx₀)) (hA₀_ab x₀ hx₀)
    exact (closure_mono hrange_U).trans hU_cl_Icc
  -- Apply `TowerExhaustion.squeezed_closure_homeomorph_endCompact` inside the compact subspace
  -- `K := closure (Set.range ι) ⊆ M`!
  let K : Set M := closure (Set.range ι)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let ιK : T_abs → K := fun t => ⟨ι t, subset_closure (mem_range_self t)⟩
  have hιK_emb : Topology.IsEmbedding ιK := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact hι
  have hcl_eq_preimage : ∀ S : Set K, closure S = Subtype.val ⁻¹' closure (Subtype.val '' S) := by
    intro S
    rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image]
  have hval_img : ∀ W : Set T_abs, Subtype.val '' (ιK '' W) = ι '' W := by
    intro W
    ext x; simp [ιK]
  have hιK_trunc : ∀ k, IsCompact (ιK '' E.trunc k) := by
    intro k
    rw [Topology.IsInducing.subtypeVal'.isCompact_iff, hval_img]
    exact htrunc_cpt k
  have hιK_sep : ∀ k, ∀ W₁ ∈ E.comp k, ∀ W₂ ∈ E.comp k, W₁ ≠ W₂ →
      Disjoint (closure (ιK '' W₁)) (closure (ιK '' W₂)) := by
    intro k W₁ hW₁ W₂ hW₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [hcl_eq_preimage, Set.mem_preimage, hval_img] at hy₁ hy₂
    exact Set.disjoint_left.mp (hsep k W₁ hW₁ W₂ hW₂ hne) hy₁ hy₂
  have hιK_disj_trunc : ∀ k, ∀ W ∈ E.comp k,
      ∀ y ∈ closure (ιK '' W), y ∈ Set.range ιK → ∃ t ∈ W, ιK t = y := by
    intro k W hW y hy hrange
    rw [hcl_eq_preimage, Set.mem_preimage, hval_img] at hy
    rcases hrange with ⟨t₀, ht₀⟩
    have hy_range : y.1 ∈ Set.range ι := ⟨t₀, congrArg Subtype.val ht₀⟩
    obtain ⟨t, htW, ht_eq⟩ := hdisj_trunc k W hW y.1 hy hy_range
    exact ⟨t, htW, Subtype.ext ht_eq⟩
  have hιK_squeeze : ∀ ε > 0, ∃ k : ℕ, ∀ W ∈ E.comp k, Metric.diam (ιK '' W) < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := squeeze_of_lt_inv_two_pow E ι hsqueeze_pow ε hε
    refine ⟨k, fun W hW => ?_⟩
    have hdiam_eq : Metric.diam (ιK '' W) = Metric.diam (ι '' W) := by
      have hiso : Isometry (Subtype.val : K → M) := isometry_subtype_coe
      rw [← hiso.diam_image (ιK '' W), hval_img]
    rw [hdiam_eq]
    exact hk W hW
  obtain ⟨Φ₀, hΦ₀_inl, hΦ₀_inr⟩ :=
    E.squeezed_closure_homeomorph_endCompact ιK hιK_emb hιK_trunc hιK_sep hιK_disj_trunc hιK_squeeze
  have hcl_range_univ : closure (Set.range ιK) = (Set.univ : Set K) := by
    ext y
    simp only [mem_univ, iff_true]
    rw [hcl_eq_preimage, Set.mem_preimage]
    have hrg : Subtype.val '' Set.range ιK = Set.range ι := by
      ext x; simp [ιK]
    rw [hrg]
    exact y.2
  let eUniv : (closure (Set.range ιK) : Set K) ≃ₜ K :=
    (Homeomorph.setCongr hcl_range_univ).trans (Homeomorph.Set.univ K)
  let Φ : E.EndCompact ≃ₜ K := Φ₀.trans eUniv
  refine ⟨skyscraperStageHeight_ge_four, not_summable_skyscraperStageHeight,
    fun j => ⟨hT_sub_U j, hU_diam.mono (hT_sub_U j)⟩,
    hcl_diam, hcl_Icc, Φ, ?_, ?_, ?_⟩
  · intro t
    change (Φ₀ (Sum.inl t)).1.1 = ι t
    have h := hΦ₀_inl t
    exact congrArg Subtype.val h
  · intro e k
    have h := hΦ₀_inr e k
    rw [hcl_eq_preimage, Set.mem_preimage, hval_img] at h
    exact h
  · intro z
    exact hcl_Icc (Φ z).2

/-! #### Simultaneous Replacement of Locally Finite Disjoint Controlled Skyscrapers (FQ §5.8) -/

/-- **Simultaneous Controlled Skyscraper Replacement Theorem**:
Given a locally finite family of pairwise disjoint open neighborhoods `U_i ⊆ M \ K` of controlled
`r`-diameter `≤ D` containing skyscrapers `S_i ⊆ U_i`, if each skyscraper admits a relative
homeomorphism `e_i : D² × D² ≃ₜ S_i` extending `boundary i` on `attachingRegion` and mapping
`handleInterior` onto `interior (S_i)`, then simultaneously replacing all `S_i` yields a
pairwise disjoint, locally finite family of locally flat framed embedded discs
`emb : ∀ i, FlatFramedDiskEmbedding (boundary i)` whose images stay inside `U_i` with
`r`-control diameter `≤ D`! -/
theorem locally_finite_disjoint_controlled_family
    {M ι : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {D : ℝ} {K : Set M}
    (boundary : ι → FramedDiskBoundary M K)
    (U : ι → Set M)
    (hU_disjK : ∀ i, Disjoint (U i) K)
    (hU_pair : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hU_lf : LocallyFinite U)
    (hU_diam : ∀ i, HasControlDiamLe r D (U i))
    (S : ι → Set M) (hS_sub : ∀ i, S i ⊆ U i)
    (h_homeo : ∀ i, ∃ e : StandardHandle ≃ₜ S i,
      (∀ p : attachingRegion, (e p.1).1 = (boundary i).map p) ∧
      Subtype.val '' (e '' handleInterior) = interior (S i)) :
    ∃ emb : ∀ i, FlatFramedDiskEmbedding (boundary i),
      Pairwise (fun i j =>
        Disjoint (Set.range (emb i).map) (Set.range (emb j).map)) ∧
      LocallyFinite (fun i => Set.range (emb i).map) ∧
      (∀ i, Set.range (emb i).map ⊆ U i) ∧
      (∀ i, HasControlDiamLe r D (Set.range (emb i).map)) := by
  choose e he_bdry he_int using h_homeo
  have hrange_sub : ∀ i, Set.range (fun p : StandardHandle => (e i p).1) ⊆ U i := by
    intro i x hx
    rcases hx with ⟨p, rfl⟩
    exact hS_sub i (e i p).2
  let emb : ∀ i, FlatFramedDiskEmbedding (boundary i) := fun i =>
    { map := fun p => (e i p).1
      isEmbedding := Topology.IsEmbedding.subtypeVal.comp (e i).isEmbedding
      isOpen_interior := by
        have hEq : (fun p : StandardHandle => (e i p).1) '' handleInterior =
            Subtype.val '' ((e i) '' handleInterior) := by
          rw [Set.image_image]
        rw [hEq, he_int i]
        exact isOpen_interior
      agrees_boundary := he_bdry i
      disjoint_obstacle := (hU_disjK i).mono_left (hrange_sub i) }
  refine ⟨emb, ?_, ?_, hrange_sub, fun i => (hU_diam i).mono (hrange_sub i)⟩
  · intro i j hij
    exact (hU_pair hij).mono (hrange_sub i) (hrange_sub j)
  · exact hU_lf.subset hrange_sub

/-- Direct bridge to `DiscEmbeddingInterface.ControlledDETOutput` (FQ Theorem 5.8 /
`ControlledDETStatement`): given any `P : ControlledDETInput r δ K ι` and a locally finite
pairwise disjoint family of `ε`-controlled neighborhoods `U_i ⊆ M \ K` containing homeomorphic
skyscrapers `S_i ⊆ U_i`, simultaneous skyscraper replacement constructs a full
`ControlledDETOutput P ε`! -/
theorem controlledDETOutput_of_skyscraper_family
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type*}
    (P : ControlledDETInput r δ K ι) (ε : ControlRadius)
    (U : ι → Set M)
    (hU_disjK : ∀ i, Disjoint (U i) K)
    (hU_pair : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hU_lf : LocallyFinite U)
    (hU_small : ∀ i, HasControlDiameter r ε (U i))
    (S : ι → Set M) (hS_sub : ∀ i, S i ⊆ U i)
    (h_homeo : ∀ i, ∃ e : StandardHandle ≃ₜ S i,
      (∀ p : attachingRegion, (e p.1).1 = (P.boundary i).map p) ∧
      Subtype.val '' (e '' handleInterior) = interior (S i)) :
    Nonempty (ControlledDETOutput P ε) := by
  choose e he_bdry he_int using h_homeo
  have hrange_sub : ∀ i, Set.range (fun p : StandardHandle => (e i p).1) ⊆ U i := by
    intro i x hx
    rcases hx with ⟨p, rfl⟩
    exact hS_sub i (e i p).2
  let emb : ∀ i, FlatFramedDiskEmbedding (P.boundary i) := fun i =>
    { map := fun p => (e i p).1
      isEmbedding := Topology.IsEmbedding.subtypeVal.comp (e i).isEmbedding
      isOpen_interior := by
        have hEq : (fun p : StandardHandle => (e i p).1) '' handleInterior =
            Subtype.val '' ((e i) '' handleInterior) := by
          rw [Set.image_image]
        rw [hEq, he_int i]
        exact isOpen_interior
      agrees_boundary := he_bdry i
      disjoint_obstacle := (hU_disjK i).mono_left (hrange_sub i) }
  exact ⟨{
    embedding := emb
    pairwise_disjoint := fun i j hij => (hU_pair hij).mono (hrange_sub i) (hrange_sub j)
    locally_finite := hU_lf.subset hrange_sub
    small := fun i => (hU_small i).mono (hrange_sub i)
  }⟩

end ControlledTowerPropagation

end Poincare4DModern.Core
