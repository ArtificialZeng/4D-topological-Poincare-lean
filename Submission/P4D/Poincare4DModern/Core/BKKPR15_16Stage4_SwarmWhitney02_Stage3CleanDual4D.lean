import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney01_ParabolaExcision4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CassonTransverse4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_DiscWhitneyFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 02 — `Stage3CleanDualOutput` from Casson data and Whitney disc data

`Stage3CleanDualOutput P δ_3` has 40 fields (39 named fields plus the index type `κ`). This module
sorts them by source and assembles the structure (18 + 3 + 4 + 15 = 40).

- **18 fields come directly from the Casson data** `A : Stage3CassonGeometricData P δ` (with
  `F' := A.F`, `G' := A.G`). They are the disc and dual families, their smallness, local finiteness
  and boundary disjointness, the derivative bijectivity, the geometric dual conditions (transversality
  through `Stage3CassonGeometricData.geom_dual_transverse`), the balanced counts and `no_triple`.
- **3 fields come from A4's compiled global pairing** (`exists_stage3_disc_whitney_arcs_A4`):
  `κ`, `whitneyPair`, `whitneyPair_covers` (see `swarmW02_pairCovers_of_A4`).
- **4 moving-patch fields** (`movingDisc`, `movingPatch`, `movingPatch_open`, `moving_inj`) have a
  canonical empty default `SwarmW02MovingData.empty`. Whether the empty patch suits the later
  `OuterCollarMatchesTwistedModel` field is NOT decided here.
- **15 fields are the actual Whitney discs and outer collars**: `SwarmW02WhitneyDiscData`. They need
  Whitney discs whose whole framing avoids `stage3WhitneyObstacle P F'`, so it also avoids the
  `F'` cores. **No producer of this structure exists in general.** This module does not construct one.

Exported results:
- `swarmW02CleanDualOutput`: assembly from `A`, a covering pairing, Whitney disc data and moving data.
  It is definitionally faithful: `F' = A.F`, `G' = A.G`.
- `swarmW02_exists_cleanDualOutput_of_A4`: from `A` and Whitney disc data for A4's pairing,
  a `Stage3CleanDualOutput` with the same disc and dual cores as `A`.
- `swarmW02_exists_cleanDualOutput_of_noDoublePoint`: **unconditional** when the discs of `A` have no
  double points (`κ = Empty`).
- `SwarmW02WhitneyDiscObligation` and `swarmW02_stage3_of_obligation`: the remaining global
  obligation as one named `Prop`, and the reduction of the piece-scale Stage 3 producer to it.
- `swarmW02_pair_in_collar_of_parabCorner`: the `whitneyPair_in_collar` field from Module 01's
  parabola-corner fact, for collars built on `Φ k ∘ swarmW01AnnulusToParab`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

section Data

/-- The Whitney disc and outer collar fields of `Stage3CleanDualOutput` for fixed discs `F'` and a
fixed pairing `pair`. This is the part of Stage 3 with no general producer. -/
structure SwarmW02WhitneyDiscData (F' : ∀ i, CInfFramedDisc (P.boundary i)) (δ_3 : ControlRadius)
    {κ : Type} (pair : κ → Stage3WhitneyDoublePointPair P F') where
  b_W : κ → FramedDiskBoundary M (stage3WhitneyObstacle P F')
  b_W_pw : Pairwise (fun k l => Disjoint (Set.range (b_W k).map) (Set.range (b_W l).map))
  whitney : ∀ k, CInfFramedDisc (b_W k)
  whitney_small : ∀ k, HasControlDiameter r δ_3 (Set.range (whitney k).framing)
  whitney_lf : LocallyFinite (fun k => Set.range (whitney k).framing)
  whitney_bij_fderiv : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((whitney k).extMap (handleToEuc4 p)) ∘ (whitney k).extMap)
      (handleToEuc4 p))
  whitney_dp_open : ∀ k (x y : ClosedD2), x ≠ y → (whitney k).core x = (whitney k).core y →
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  whitney_finite_dp : ∀ k,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (whitney k).core p.1 = (whitney k).core p.2}.Finite
  b_W_K : κ → FramedDiskBoundary M K
  outerCollar : ∀ k, OuterWhitneyCollar4D (b_W k) (b_W_K k)
  pair_in_collar : ∀ k s,
    (F' (pair k).firstDisc).core ((pair k).firstPoint s) ∈
      (outerCollar k).collarMap '' outerCollarClosedHalf
  outerCollar_small : ∀ k, HasControlDiameter r δ_3 (Set.range (outerCollar k).collarMap)
  outerCollar_lf : LocallyFinite (fun k => Set.range (outerCollar k).collarMap)
  outerCollar_pw : Pairwise (fun k l =>
    Disjoint (Set.range (outerCollar k).collarMap) (Set.range (outerCollar l).collarMap))
  outerCollar_avoid_bdy : ∀ k i,
    Disjoint (Set.range (outerCollar k).collarMap) (Set.range (P.boundary i).map)

/-- The moving-patch fields of `Stage3CleanDualOutput`. -/
structure SwarmW02MovingData (F' : ∀ i, CInfFramedDisc (P.boundary i)) (κ : Type) where
  movingDisc : κ → ι
  movingPatch : κ → Set StandardHandle
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  moving_inj : ∀ k, Set.InjOn (F' (movingDisc k)).framing (movingPatch k)

/-- Empty moving patches on prescribed discs. -/
def SwarmW02MovingData.empty (F' : ∀ i, CInfFramedDisc (P.boundary i)) {κ : Type}
    (d : κ → ι) : SwarmW02MovingData F' κ where
  movingDisc := d
  movingPatch := fun _ => ∅
  movingPatch_open := fun _ => isOpen_empty
  moving_inj := fun _ => Set.injOn_empty _

/-- The covering condition `whitneyPair_covers` of `Stage3CleanDualOutput`. -/
def SwarmW02PairCovers (F' : ∀ i, CInfFramedDisc (P.boundary i)) {κ : Type}
    (pair : κ → Stage3WhitneyDoublePointPair P F') : Prop :=
  ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (F' i).core x = (F' j).core y →
    ∃ k s, (F' i).core x = (F' (pair k).firstDisc).core ((pair k).firstPoint s)

end Data

section Assembly

variable {δ δ_3 : ControlRadius}

/-- **Assembly of `Stage3CleanDualOutput`** from Casson data `A`, a covering pairing on `A.F`,
Whitney disc data and moving data. The disc and dual families are exactly `A.F` and `A.G`. -/
def swarmW02CleanDualOutput (A : Stage3CassonGeometricData P δ) (hδ : ∀ t, δ t ≤ δ_3 t)
    {κ : Type} (pair : κ → Stage3WhitneyDoublePointPair P A.F)
    (hcov : SwarmW02PairCovers A.F pair)
    (W : SwarmW02WhitneyDiscData A.F δ_3 pair) (mv : SwarmW02MovingData A.F κ) :
    Stage3CleanDualOutput P δ_3 where
  F' := A.F
  G' := A.G
  F'_bij := A.F_bij
  F'_dp_open := fun i x y hne heq =>
    ⟨mem_ball_zero_iff.mpr (A.F_dp_open i x y hne heq).1,
      mem_ball_zero_iff.mpr (A.F_dp_open i x y hne heq).2⟩
  F'_small := fun i => hasControlDiameter_mono_radius hδ (A.F_small i)
  G'_small := fun i => hasControlDiameter_mono_radius hδ (A.G_small i)
  FG'_lf := A.FG_lf
  F'_int_disj_bdy := A.F_int_disj_bdy
  F'_disj_bdy_ne := A.F_disj_bdy_ne
  G'_bij := A.G_bij
  G'_disj_bdy := A.G_disj_bdy
  geom_dual_diag := A.diag
  geom_dual_diag_unique := A.diag_unique
  geom_dual_off_diag := A.off_diag
  geom_dual_transverse := fun i x u hhit => A.geom_dual_transverse i x u hhit
  FF_ne_balanced := A.FF_ne_balanced
  FF_self_balanced := A.FF_self_balanced
  no_triple := A.no_triple
  κ := κ
  whitneyPair := pair
  whitneyPair_covers := hcov
  b_W := W.b_W
  b_W_pw := W.b_W_pw
  whitney := W.whitney
  whitney_small := W.whitney_small
  whitney_lf := W.whitney_lf
  whitney_bij_fderiv := W.whitney_bij_fderiv
  whitney_dp_open := W.whitney_dp_open
  whitney_finite_dp := W.whitney_finite_dp
  b_W_K := W.b_W_K
  outerCollar := W.outerCollar
  whitneyPair_in_collar := W.pair_in_collar
  outerCollar_small := W.outerCollar_small
  outerCollar_lf := W.outerCollar_lf
  outerCollar_pw := W.outerCollar_pw
  outerCollar_avoid_bdy := W.outerCollar_avoid_bdy
  movingDisc := mv.movingDisc
  movingPatch := mv.movingPatch
  movingPatch_open := mv.movingPatch_open
  moving_inj := mv.moving_inj

theorem swarmW02CleanDualOutput_F' (A : Stage3CassonGeometricData P δ) (hδ : ∀ t, δ t ≤ δ_3 t)
    {κ : Type} (pair : κ → Stage3WhitneyDoublePointPair P A.F)
    (hcov : SwarmW02PairCovers A.F pair)
    (W : SwarmW02WhitneyDiscData A.F δ_3 pair) (mv : SwarmW02MovingData A.F κ) :
    (swarmW02CleanDualOutput A hδ pair hcov W mv).F' = A.F := rfl

theorem swarmW02CleanDualOutput_G' (A : Stage3CassonGeometricData P δ) (hδ : ∀ t, δ t ≤ δ_3 t)
    {κ : Type} (pair : κ → Stage3WhitneyDoublePointPair P A.F)
    (hcov : SwarmW02PairCovers A.F pair)
    (W : SwarmW02WhitneyDiscData A.F δ_3 pair) (mv : SwarmW02MovingData A.F κ) :
    (swarmW02CleanDualOutput A hδ pair hcov W mv).G' = A.G := rfl

/-- A4's compiled global pairing covers every double point in the sense of `whitneyPair_covers`. -/
theorem swarmW02_pairCovers_of_A4 (A : Stage3CassonGeometricData P δ)
    (D : Stage3DiscWhitneyArcs_A4 A) : SwarmW02PairCovers A.F D.pair := by
  intro i j x y hne heq
  obtain ⟨k, s, h | h⟩ := D.covers i j x y hne heq
  · refine ⟨k, s, ?_⟩
    obtain ⟨h1, _⟩ := h
    have hd : (D.pair k).firstDisc = i := congrArg Prod.fst h1
    have hp : (D.pair k).firstPoint s = x := congrArg Prod.snd h1
    rw [hd, hp]
  · refine ⟨k, s, ?_⟩
    obtain ⟨h1, _⟩ := h
    have hd : (D.pair k).firstDisc = j := congrArg Prod.fst h1
    have hp : (D.pair k).firstPoint s = y := congrArg Prod.snd h1
    rw [hd, hp]
    exact heq

/-- From `A` and Whitney disc data for A4's pairing, a `Stage3CleanDualOutput` with exactly the
disc and dual cores of `A`. -/
theorem swarmW02_exists_cleanDualOutput_of_A4 (A : Stage3CassonGeometricData P δ)
    (hδ : ∀ t, δ t ≤ δ_3 t) (D : Stage3DiscWhitneyArcs_A4 A)
    (W : SwarmW02WhitneyDiscData A.F δ_3 D.pair) :
    ∃ S : Stage3CleanDualOutput P δ_3,
      (∀ i, (S.F' i).core = (A.F i).core) ∧ (∀ i, (S.G' i).core = (A.G i).core) :=
  ⟨swarmW02CleanDualOutput A hδ D.pair (swarmW02_pairCovers_of_A4 A D) W
      (SwarmW02MovingData.empty A.F fun k => (D.pair k).firstDisc),
    fun _ => rfl, fun _ => rfl⟩

/-- **Unconditional** `Stage3CleanDualOutput` when the discs of `A` have no double points: the
Whitney family is empty. -/
theorem swarmW02_exists_cleanDualOutput_of_noDoublePoint (A : Stage3CassonGeometricData P δ)
    (hδ : ∀ t, δ t ≤ δ_3 t)
    (hno : ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (A.F i).core x ≠ (A.F j).core y) :
    ∃ S : Stage3CleanDualOutput P δ_3,
      (∀ i, (S.F' i).core = (A.F i).core) ∧ (∀ i, (S.G' i).core = (A.G i).core) ∧
        IsEmpty S.κ := by
  let pair : Empty → Stage3WhitneyDoublePointPair P A.F := Empty.elim
  have hcov : SwarmW02PairCovers A.F pair := fun i j x y hne heq => absurd heq (hno i j x y hne)
  let W : SwarmW02WhitneyDiscData A.F δ_3 pair :=
    { b_W := Empty.elim
      b_W_pw := fun k => k.elim
      whitney := fun k => k.elim
      whitney_small := fun k => k.elim
      whitney_lf := locallyFinite_of_finite _
      whitney_bij_fderiv := fun k => k.elim
      whitney_dp_open := fun k => k.elim
      whitney_finite_dp := fun k => k.elim
      b_W_K := Empty.elim
      outerCollar := fun k => k.elim
      pair_in_collar := fun k => k.elim
      outerCollar_small := fun k => k.elim
      outerCollar_lf := locallyFinite_of_finite _
      outerCollar_pw := fun k => k.elim
      outerCollar_avoid_bdy := fun k => k.elim }
  exact ⟨swarmW02CleanDualOutput A hδ pair hcov W (SwarmW02MovingData.empty A.F Empty.elim),
    fun _ => rfl, fun _ => rfl, inferInstanceAs (IsEmpty Empty)⟩

end Assembly

section PieceScale

/-- Radius bookkeeping: the Casson radius of the piece-scale input is below the Stage 3 piece
radius. -/
lemma swarmW02_cassonRadius_le_piece (η_fill : ControlRadius) (t : HalfLine) :
    p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤ stage4PieceRadius_A3 η_fill t :=
  (stage3WhitneySourceRadius_le_loop _ t).trans
    ((stage3WhitneyLoopRadius_le_self _ t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (p1aFineStage3Radius_le_outer _ t |>.trans
          ((chainControlRadius_le_self _ (by omega) t).trans
            ((chainControlRadius_le_self _ (by omega) t).trans
              (chainControlRadius_le_self _ (by omega) t))))))

/-- **The remaining global Stage 3 obligation**, at the piece scale of Frontier #2: Whitney disc and
outer collar data for A4's pairing of the Casson discs. -/
def SwarmW02WhitneyDiscObligation : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ D : Stage3DiscWhitneyArcs_A4 A,
      Nonempty (SwarmW02WhitneyDiscData A.F (stage4PieceRadius_A3 η_fill) D.pair)

/-- **Reduction of the global piece-scale `Stage3CleanDualOutput` producer** to
`SwarmW02WhitneyDiscObligation`. The output keeps the disc and dual cores of `A`, as the Frontier #2
statement requires. -/
theorem swarmW02_stage3_of_obligation (hW : SwarmW02WhitneyDiscObligation)
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill),
      (∀ i, (S.F' i).core = (A.F i).core) ∧ (∀ i, (S.G' i).core = (A.G i).core) := by
  obtain ⟨D, ⟨W⟩⟩ := hW η_fill P A
  exact swarmW02_exists_cleanDualOutput_of_A4 A (swarmW02_cassonRadius_le_piece η_fill) D W

/-- The A4 pairing exists for every Casson datum, so the obligation is exactly the existence of
Whitney disc data on some A4 pairing. -/
theorem swarmW02_A4_pairing_exists
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ D : Stage3DiscWhitneyArcs_A4 A, SwarmW02PairCovers A.F D.pair :=
  let ⟨D⟩ := exists_stage3_disc_whitney_arcs_A4 A
  ⟨D, swarmW02_pairCovers_of_A4 A D⟩

end PieceScale

section CollarLink

/-- `whitneyPair_in_collar` from Module 01: if the collar agrees on its closed half with
`Φ ∘ swarmW01AnnulusToParab` and the paired double point is `Φ (0, σ, 0, 0)` with `σ = ±1`, then the
double point lies in the closed half of the collar. -/
theorem swarmW02_pair_in_collar_of_parabCorner {N : Type} {K₁ K₂ : Set N} [MetricSpace N]
    {b₁ : FramedDiskBoundary N K₁} {b₂ : FramedDiskBoundary N K₂}
    (C : OuterWhitneyCollar4D b₁ b₂) (Φ : Euc4 → N) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hc : ∀ (p : outerCollarAnnulus) (hp : p ∈ outerCollarClosedHalf),
      C.collarMap p = Φ (swarmW01AnnulusToParab hr₀ hr₀' hδ'
        ⟨handleToEuc4 p.1, boostAnnulusBox_subset_open hδ
          (swarmW01_handleToEuc4_closedHalf ▸ Set.mem_image_of_mem _ hp)⟩).1)
    {q : N} (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hq : q = Φ (WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0])) :
    q ∈ C.collarMap '' outerCollarClosedHalf := by
  let h := swarmW01AnnulusToParab hr₀ hr₀' hδ'
  have hcB : (WithLp.toLp 2 ![(0 : ℝ), σ, 0, 0] : Euc4) ∈ boostParabBox r₀ :=
    swarmW01_parabCorner_mem_box hr₀ σ hσ
  let c : boostParabOpen r₀ δ := ⟨_, boostParabBox_subset_open hr₀ hδ hcB⟩
  let a : boostAnnulusOpen δ := h.symm c
  have haB : a.1 ∈ boostAnnulusBox := by
    rw [swarmW01AnnulusToParab_mem_box_iff hr₀ hr₀' hδ' a]
    change (h (h.symm c)).1 ∈ boostParabBox r₀
    rw [Homeomorph.apply_symm_apply]
    exact hcB
  rw [← swarmW01_handleToEuc4_closedHalf] at haB
  obtain ⟨p, hp, hpa⟩ := haB
  refine ⟨p, hp, ?_⟩
  rw [hc p hp, hq]
  have hsub : (⟨handleToEuc4 p.1, boostAnnulusBox_subset_open hδ
      (swarmW01_handleToEuc4_closedHalf ▸ Set.mem_image_of_mem _ hp)⟩ : boostAnnulusOpen δ) = a :=
    Subtype.ext hpa
  rw [hsub]
  change Φ (h (h.symm c)).1 = _
  rw [Homeomorph.apply_symm_apply]

end CollarLink

#print axioms swarmW02CleanDualOutput
#print axioms swarmW02CleanDualOutput_F'
#print axioms swarmW02CleanDualOutput_G'
#print axioms swarmW02_pairCovers_of_A4
#print axioms swarmW02_exists_cleanDualOutput_of_A4
#print axioms swarmW02_exists_cleanDualOutput_of_noDoublePoint
#print axioms swarmW02_cassonRadius_le_piece
#print axioms swarmW02_stage3_of_obligation
#print axioms swarmW02_A4_pairing_exists
#print axioms swarmW02_pair_in_collar_of_parabCorner

end Poincare4DModern.Core
