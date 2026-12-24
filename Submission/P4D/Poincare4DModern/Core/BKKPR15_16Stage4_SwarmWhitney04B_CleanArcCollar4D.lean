import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04_Stage3WhitneyDiscs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04B — clean collar along the Whitney arcs

Item 1 of `SWARM_STAGE4_REPORT.md` §00.2 (collar-region general position). A4's control
neighbourhoods `N k` avoid `K ∪ ⋃ boundary ∪ ⋃ G'`, but not the other `F'` sheets. This module
shrinks A4's collar charts `Φ_col k` so that, in the collar, the obstacle
`stage3WhitneyObstacle P A.F` is **exactly the two strip sheets**. It also records the explicit
Euclidean model obstacle `Z` of the collar.

Method (Module 05's clean-chart argument, along the whole Whitney circle instead of at one point):
- **Windows.** Each side `b` of pair `k` gets an open window `swarmW04BWindow D k b c` on the
  parameter disc of `pairArcIndex (k, b)`: the strip map image of `{|u₀| < 1/4 + c, |u₁ - Y| < c}`.
- **Partner lemma** (`swarmW04B_window_partner`). A double point with one preimage in a window of pair
  `k` is a corner of pair `k`, with the partner preimage in the other window of pair `k`.
  Proof: `covers` gives a pair `l` and side `b'`; `stripMap_same` and `stripSep` force
  `(l, b') = (k, b)`.
- **Rest** (`swarmW04BRest`): `K ∪ ⋃ boundary` together with the `F'` cores off the windows of pair
  `k`. It is closed (`FG_lf`, compactness), and the Whitney circle misses it (partner lemma).
- **Shrink.** By compactness of the lens boundary, some thickening of radius `ρ'` maps off the rest.

Exported results (all unconditional):
- `swarmW04B_exists_cleanCollar`: for one Whitney pair, from A4's collar facts, there are `c ≤ ρ/16`
  and `ρ' ≤ ρ` such that `Φ z ∈ obstacle ↔ z ∈ swarmW04BModelObstacle c` for every `z` in the
  `ρ'`-thickening of the lens boundary. Model sheet points also lie on the correct `F'` core.
- `SwarmW04BCleanFamily` and `swarmW04B_exists_cleanFamily`: A4's whole Whitney family at the piece
  radii (all conclusions of Module 04's `swarmW04_exists_A4_family_F_generic`), with clean collars
  for every pair.
- `SwarmW04BCleanFamily.whitney_collar_clean`: the same statement for A4's twisted Whitney disc
  `Ψ_W = Φ_col ∘ topTwistDiffeo m` near its boundary. Where `|z₁| ≥ 1/4`, which covers both corner
  regions, `Ψ_W = Φ_col` and `Ψ_W z ∈ obstacle ↔ z ∈ Z`.
- Corner straightening `swarmW04BCornerStraighten x = (1 - x₁² - x₂, x₃, x₂ - x₁² + 1, x₀)`:
  - preimage of `PlaneA` = `range parabSheetF`;
  - preimage of `PlaneB` = `range parabSheetG`;
  - preimage of `ModelWhitneyQuarter` = `parabLens4D` (exact);
  - explicit local inverse `swarmW04BCornerUnstraighten σ` at the corner `(0, σ, 0, 0)`.
- `SwarmW04BCleanFamily.corner_normalForm`: real quarter-plane corner geometry in collar coordinates,
  at both corners of every pair. Near `0` and through `Φ_col k ∘ swarmW04BCornerUnstraighten σ`:
  - the obstacle is exactly `PlaneA ∪ PlaneB`;
  - `PlaneA` lies on the first sheet and `PlaneB` on the second;
  - the model lens is exactly `ModelWhitneyQuarter`.

Not done here:
- packaging `Φ_col k ∘ swarmW04BCornerUnstraighten σ` as a `SmoothChart4D` (this needs the inverse
  function theorem for `Φ_col`), so the corner normal form is not yet fed into
  `swarmW05_body_hit_of_quarterNormalForm`;
- tubing (04C) and reparametrisation (04D). The Whitney discs still meet `F'` at finitely many
  interior points (Module 04) and at the `|m|` boundary-twist points.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Window

/-- Open rectangle `{|u₀| < 1/4 + c, |u₁ - y| < c}` in strip coordinates. -/
def swarmW04BRect (y c : ℝ) : Set (Euc 2) := {u | |u 0| < 1 / 4 + c ∧ |u 1 - y| < c}

lemma swarmW04B_isOpen_rect (y c : ℝ) : IsOpen (swarmW04BRect y c) := by
  have h0 : Continuous (fun u : Euc 2 => u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun u : Euc 2 => u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (isOpen_lt h0.abs continuous_const).inter
    (isOpen_lt (h1.sub continuous_const).abs continuous_const)

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)

/-- The open window of half-width `c` around the arc of side `b` of pair `k`. -/
def swarmW04BWindow (k : D.κ) (b : Bool) (c : ℝ) : Set (Euc 2) :=
  (D.stripMap k b).symm ⁻¹' swarmW04BRect (D.stripY k b) c

lemma swarmW04B_isOpen_window (k : D.κ) (b : Bool) (c : ℝ) :
    IsOpen (swarmW04BWindow D k b c) :=
  (swarmW04B_isOpen_rect _ _).preimage (D.stripMap k b).symm.continuous

lemma swarmW04B_mem_window_iff {k : D.κ} {b : Bool} {c : ℝ} {x : Euc 2} :
    x ∈ swarmW04BWindow D k b c ↔
      ∃ u ∈ swarmW04BRect (D.stripY k b) c, D.stripMap k b u = x := by
  constructor
  · intro hx
    exact ⟨_, hx, (D.stripMap k b).apply_symm_apply x⟩
  · rintro ⟨u, hu, rfl⟩
    change (D.stripMap k b).symm (D.stripMap k b u) ∈ swarmW04BRect (D.stripY k b) c
    rwa [Homeomorph.symm_apply_apply]

lemma swarmW04B_window_open {k : D.κ} {b : Bool} {c : ℝ} (hc : c ≤ D.stripMargin k b)
    {x : Euc 2} (hx : x ∈ swarmW04BWindow D k b c) : x ∈ OpenD2 := by
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := (swarmW04B_mem_window_iff D).mp hx
  exact (D.stripRect k b u (by linarith) (by linarith)).1

lemma swarmW04B_endpoint_mem_window (k : D.κ) (b s : Bool) {c : ℝ} (hc : 0 < c) :
    (((D.pair k).endpoint b s).2 : Euc 2) ∈ swarmW04BWindow D k b c := by
  cases s
  · refine (swarmW04B_mem_window_iff D).mpr
      ⟨WithLp.toLp 2 ![-(1 / 4 : ℝ), D.stripY k b], ⟨?_, ?_⟩, D.stripLo k b⟩
    · simp; linarith
    · simpa using hc
  · refine (swarmW04B_mem_window_iff D).mpr
      ⟨WithLp.toLp 2 ![(1 / 4 : ℝ), D.stripY k b], ⟨?_, ?_⟩, D.stripHi k b⟩
    · simp; linarith
    · simpa using hc

/-- **Window partner lemma.** A double point with one preimage in the window of side `b` of pair `k`
is a corner of pair `k`: the two preimages are the two tagged endpoints of pair `k` with the same
sign. -/
theorem swarmW04B_window_partner {k : D.κ} {b : Bool} {c : ℝ} (hc : c ≤ D.stripMargin k b)
    {x : ClosedD2} (hx : (x : Euc 2) ∈ swarmW04BWindow D k b c) {j : ι} {y : ClosedD2}
    (hne : (pairArcIndex A D.pair (k, b), x) ≠ (j, y))
    (heq : (A.F (pairArcIndex A D.pair (k, b))).core x = (A.F j).core y) :
    ∃ s, (pairArcIndex A D.pair (k, b), x) = (D.pair k).endpoint b s ∧
      (j, y) = (D.pair k).endpoint (!b) s := by
  have hstep : ∃ (l : D.κ) (b' s : Bool),
      (pairArcIndex A D.pair (k, b), x) = (D.pair l).endpoint b' s ∧
        (j, y) = (D.pair l).endpoint (!b') s := by
    obtain ⟨l, s, h | h⟩ := D.covers _ j x y hne heq
    · exact ⟨l, true, s, h.1.symm, h.2.symm⟩
    · exact ⟨l, false, s, h.2.symm, h.1.symm⟩
  obtain ⟨l, b', s, h1, h2⟩ := hstep
  by_cases hlb : (k, b) = (l, b')
  · have hk : k = l := congrArg Prod.fst hlb
    have hb : b = b' := congrArg Prod.snd hlb
    subst hk hb
    exact ⟨s, h1, h2⟩
  · exfalso
    have hidx : pairArcIndex A D.pair (k, b) = pairArcIndex A D.pair (l, b') := by
      exact (congrArg Prod.fst h1).trans (pairArcIndex_sign_independent A D.pair (l, b') s)
    have hsep := D.stripSep k l b b' hlb hidx
    have hsame := D.stripMap_same k l b b' hidx
    obtain ⟨u, ⟨_, hu1⟩, hux⟩ := (swarmW04B_mem_window_iff D).mp hx
    have hx2 : (x : Euc 2) = (((D.pair l).endpoint b' s).2 : Euc 2) := by
      have h := congrArg Prod.snd h1
      rw [← h]
    have hv : ∃ v : Euc 2, v 1 = D.stripY l b' ∧
        D.stripMap l b' v = (((D.pair l).endpoint b' s).2 : Euc 2) := by
      cases s
      · exact ⟨_, by simp, D.stripLo l b'⟩
      · exact ⟨_, by simp, D.stripHi l b'⟩
    obtain ⟨v, hv1, hvx⟩ := hv
    have huv : u = v := (D.stripMap k b).injective (by rw [hux, hx2, ← hvx, hsame])
    rw [huv, hv1, abs_sub_comm] at hu1
    have hm := D.stripMargin_pos k b
    linarith

/-- The windows of pair `k` on the parameter disc of `j`. -/
def swarmW04BWindowSet (k : D.κ) (c : ℝ) (j : ι) : Set ClosedD2 :=
  {y | ∃ b, pairArcIndex A D.pair (k, b) = j ∧ (y : Euc 2) ∈ swarmW04BWindow D k b c}

lemma swarmW04B_isOpen_windowSet (k : D.κ) (c : ℝ) (j : ι) :
    IsOpen (swarmW04BWindowSet D k c j) := by
  simp only [swarmW04BWindowSet, Set.ofPred_exists]
  exact isOpen_iUnion fun b =>
    isOpen_const.and ((swarmW04B_isOpen_window D k b c).preimage continuous_subtype_val)

/-- The obstacle away from the windows of pair `k`. -/
def swarmW04BRest (k : D.κ) (c : ℝ) : Set M :=
  (K ∪ ⋃ i, Set.range (P.boundary i).map) ∪
    ⋃ j, (A.F j).core '' (swarmW04BWindowSet D k c j)ᶜ

theorem swarmW04BRest_closed (k : D.κ) (c : ℝ) : IsClosed (swarmW04BRest D k c) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine P.isClosed_K_union_bdy.union ?_
  refine LocallyFinite.isClosed_iUnion (A.FG_lf.subset fun j => ?_) fun j => ?_
  · rintro _ ⟨y, _, rfl⟩
    exact Or.inl ((A.F j).range_core_subset ⟨y, rfl⟩)
  · exact ((swarmW04B_isOpen_windowSet D k c j).isClosed_compl.isCompact.image
      (A.F j).core.continuous).isClosed

/-- A window point of pair `k` is not a core point off the windows of pair `k`. -/
theorem swarmW04B_window_core_not_mem_rest {k : D.κ} {b : Bool} {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ D.stripMargin k b) {x : ClosedD2} (hx : (x : Euc 2) ∈ swarmW04BWindow D k b c) :
    (A.F (pairArcIndex A D.pair (k, b))).core x ∉
      ⋃ j, (A.F j).core '' (swarmW04BWindowSet D k c j)ᶜ := by
  intro hmem
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨y, hy, hyx⟩ := hj
  apply hy
  by_cases hne : (pairArcIndex A D.pair (k, b), x) = (j, y)
  · have hj : pairArcIndex A D.pair (k, b) = j := congrArg Prod.fst hne
    have hxy : x = y := congrArg Prod.snd hne
    exact ⟨b, hj, hxy ▸ hx⟩
  · obtain ⟨s, -, h2⟩ := swarmW04B_window_partner D hc hx hne hyx.symm
    refine ⟨!b, ?_, ?_⟩
    · exact (pairArcIndex_sign_independent A D.pair (k, !b) s).symm.trans
        (congrArg Prod.fst h2).symm
    · have hy2 : (y : Euc 2) = (((D.pair k).endpoint (!b) s).2 : Euc 2) := by
        have h := congrArg Prod.snd h2
        rw [← h]
      rw [hy2]
      exact swarmW04B_endpoint_mem_window D k (!b) s hc0

end Window

section StripCore

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)

/-- The oriented first strip map on the sheet coordinates `(s, t, 0, 0)` is a core point of the
first disc, at strip parameter `(s/4, Y ± t)`. -/
theorem swarmW04B_orientedFirstStrip_eq (k : D.κ) (bb : Bool) (s t : ℝ) :
    D.orientedFirstStripMap k bb (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) =
      discCoreMap4D (A.F (D.pair k).firstDisc)
        (D.stripMap k true
          (WithLp.toLp 2 ![s / 4, D.stripY k true + (if bb then -t else t)])) := by
  have hv : euc4ToEuc2Prod (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) =
      (WithLp.toLp 2 ![s, t], (0 : Euc 2)) := by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
  have hlift : ∀ (φ : Euc 2 → Euc 2) (q : Euc 2),
      stage3StripBaseLift φ (euc2ProdToEuc4 (q, 0)) = euc2ProdToEuc4 (φ q, 0) := by
    intro φ q
    simp [stage3StripBaseLift]
  have hbase : D.firstStripBase k (flipEuc2 bb (WithLp.toLp 2 ![s, t])) =
      D.stripMap k true (WithLp.toLp 2 ![s / 4, D.stripY k true + (if bb then -t else t)]) := by
    cases bb <;> simp [Stage3DiscWhitneyArcs_A4.firstStripBase, stage3ArcAffine, flipEuc2]
  have h1 : stage3StripBaseLift (flipEuc2 bb) (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) =
      euc2ProdToEuc4 (flipEuc2 bb (WithLp.toLp 2 ![s, t]), 0) := by
    simp only [stage3StripBaseLift, hv]
  simp only [Stage3DiscWhitneyArcs_A4.orientedFirstStripMap,
    Stage3DiscWhitneyArcs_A4.firstStripMap, Function.comp_apply, h1, hlift, hbase, discCoreMap4D]

/-- The second strip map on the sheet coordinates `(t, s, 0, 0)` is a core point of the second
disc, at strip parameter `(s/4, Y' + t)`. -/
theorem swarmW04B_secondStrip_eq (k : D.κ) (t s : ℝ) :
    D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) =
      discCoreMap4D (A.F (D.pair k).secondDisc)
        (D.stripMap k false (WithLp.toLp 2 ![s / 4, D.stripY k false + t])) := by
  have hv : euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) =
      (WithLp.toLp 2 ![t, s], (0 : Euc 2)) := by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
  have hbase : D.secondStripBase k (WithLp.toLp 2 ![t, s]) =
      D.stripMap k false (WithLp.toLp 2 ![s / 4, D.stripY k false + t]) := by
    simp [Stage3DiscWhitneyArcs_A4.secondStripBase, stage3ArcAffine]
  simp only [Stage3DiscWhitneyArcs_A4.secondStripMap, Function.comp_apply, stage3StripBaseLift,
    hv, hbase, discCoreMap4D]

end StripCore

section SheetThickening

/-- A clamp of `s` to `[-1, 1]` with the bounds used below. -/
lemma swarmW04B_exists_clamp {ρ s : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1 / 4) (hs : |s| ≤ 1 + ρ / 4) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧ |s - σ| ≤ ρ / 4 ∧ |s + σ| ≤ 3 := by
  rcases le_or_gt |s| 1 with h | h
  · refine ⟨s, h, by simp; linarith, ?_⟩
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs h
      refine ⟨1, by simp, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg h0] at hs h
      refine ⟨-1, by simp, ?_, ?_⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith

lemma swarmW04B_sq_bounds {ρ s σ t : ℝ} (hρ : 0 < ρ) (h1 : |s - σ| ≤ ρ / 4)
    (h2 : |s + σ| ≤ 3) (ht : |t| < ρ / 4) :
    (s - σ) ^ 2 + (s ^ 2 - σ ^ 2) ^ 2 + t ^ 2 < ρ ^ 2 := by
  have e1 : (s - σ) ^ 2 ≤ (ρ / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e2 : (s ^ 2 - σ ^ 2) ^ 2 ≤ (3 * (ρ / 4)) ^ 2 := by
    have hf : s ^ 2 - σ ^ 2 = (s - σ) * (s + σ) := by ring
    have hab : |s ^ 2 - σ ^ 2| ≤ 3 * (ρ / 4) := by
      rw [hf, abs_mul]
      calc |s - σ| * |s + σ| ≤ (ρ / 4) * 3 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 3 * (ρ / 4) := by ring
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
  have e3 : t ^ 2 < (ρ / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ ht (abs_nonneg _) (by norm_num)
  nlinarith

/-- Sheet-`F` points near the bottom arc lie in the collar thickening. -/
lemma swarmW04B_parabSheetF_mem_thickening {ρ s t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hs : |s| ≤ 1 + ρ / 4) (ht : |t| < ρ / 4) :
    parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.thickening ρ parabLensBdry4D := by
  obtain ⟨σ, hσ, h1, h2⟩ := swarmW04B_exists_clamp hρ.le hρ1 hs
  rw [Metric.mem_thickening_iff]
  refine ⟨WithLp.toLp 2 ![0, σ, σ ^ 2 - 1, 0], ⟨by simp, by simp, by simpa using hσ, Or.inl (by simp)⟩, ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hρ]
  simp [Fin.sum_univ_four, parabSheetF, Real.dist_eq, sq_abs]
  have key := swarmW04B_sq_bounds hρ h1 h2 ht
  ring_nf at key ⊢
  linarith

/-- Sheet-`G` points near the top arc lie in the collar thickening. -/
lemma swarmW04B_parabSheetG_mem_thickening {ρ s t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hs : |s| ≤ 1 + ρ / 4) (ht : |t| < ρ / 4) :
    parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.thickening ρ parabLensBdry4D := by
  obtain ⟨σ, hσ, h1, h2⟩ := swarmW04B_exists_clamp hρ.le hρ1 hs
  rw [Metric.mem_thickening_iff]
  refine ⟨WithLp.toLp 2 ![0, σ, 1 - σ ^ 2, 0], ⟨by simp, by simp, by simpa using hσ, Or.inr (by simp)⟩, ?_⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hρ]
  simp [Fin.sum_univ_four, parabSheetG, Real.dist_eq, sq_abs]
  have key := swarmW04B_sq_bounds hρ h1 h2 ht
  ring_nf at key ⊢
  linarith

end SheetThickening

section CleanCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)

/-- **The explicit Euclidean model obstacle of the clean collar.** The two model sheets near the two
parabola arcs: half-width `c` across the arcs and overshoot `4c` past the two corners. -/
def swarmW04BModelObstacle (c : ℝ) : Set Euc4 :=
  {z | ∃ s t : ℝ, |s| < 1 + 4 * c ∧ |t| < c ∧
    (z = parabSheetF (WithLp.toLp 2 ![s, t]) ∨ z = parabSheetG (WithLp.toLp 2 ![t, s]))}

lemma swarmW04B_modelObstacle_subset_thickening {ρ c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hc0 : 0 < c) (hc : c ≤ ρ / 16) :
    swarmW04BModelObstacle c ⊆ Metric.thickening ρ parabLensBdry4D := by
  rintro z ⟨s, t, hs, ht, rfl | rfl⟩
  · exact swarmW04B_parabSheetF_mem_thickening hρ hρ1 (by linarith) (by linarith)
  · exact swarmW04B_parabSheetG_mem_thickening hρ hρ1 (by linarith) (by linarith)

/-- The model obstacle lies on the two model sheets. -/
lemma swarmW04B_modelObstacle_subset_sheets (c : ℝ) :
    swarmW04BModelObstacle c ⊆ Set.range parabSheetF ∪ Set.range parabSheetG := by
  rintro z ⟨s, t, -, -, rfl | rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- **Clean collar along the Whitney arcs (one Whitney pair).** Let `Φ` be a collar chart of pair `k`
in A4's form: continuous and injective on the `ρ`-thickening of the lens boundary, with image in a set
`N` missing `K ∪ ⋃ boundary`, and equal to the two strip maps on the model sheets. Then for a
half-width `c ≤ ρ/16` and a smaller radius `ρ' ≤ ρ`:
- the model obstacle `swarmW04BModelObstacle c` maps into `stage3WhitneyObstacle P A.F`;
- on the `ρ'`-thickening, `Φ z` lies in the obstacle **iff** `z` lies in the model obstacle.
So the collar meets the obstacle only in the two strip sheets: foreign `F'` sheets, other parts of
the two sheets, `K` and every boundary are excluded. -/
theorem swarmW04B_exists_cleanCollar (k : D.κ) {bb : Bool} {ρ : ℝ} {Φ : Euc4 → M} {N : Set M}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hΦc : ContinuousOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦN : Φ '' Metric.thickening ρ parabLensBdry4D ⊆ N)
    (hN : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map))
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
        D.orientedFirstStripMap k bb (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
        D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) :
    ∃ c ρ' : ℝ, 0 < c ∧ c ≤ ρ / 16 ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (A.F (D.pair k).firstDisc).core) ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ Set.range (A.F (D.pair k).secondDisc).core) ∧
      (∀ z ∈ swarmW04BModelObstacle c, Φ z ∈ stage3WhitneyObstacle P A.F) ∧
      ∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
        (Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c) := by
  set c : ℝ := min (ρ / 16) (min (D.stripMargin k true) (D.stripMargin k false)) with hc_def
  have hc0 : 0 < c :=
    lt_min (by positivity) (lt_min (D.stripMargin_pos k true) (D.stripMargin_pos k false))
  have hcρ : c ≤ ρ / 16 := min_le_left _ _
  have hcT : c ≤ D.stripMargin k true := (min_le_right _ _).trans (min_le_left _ _)
  have hcF : c ≤ D.stripMargin k false := (min_le_right _ _).trans (min_le_right _ _)
  have habs4 : ∀ x : ℝ, |x| < 1 + 4 * c → |x / 4| < 1 / 4 + c := by
    intro x hx
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  -- Sheet-`F` points of the model are first-disc core points in the window of side `true`.
  have hFcore : ∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
      ∃ x : ClosedD2, (x : Euc 2) ∈ swarmW04BWindow D k true c ∧
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) = (A.F (D.pair k).firstDisc).core x := by
    intro s t hs ht
    have hu : (WithLp.toLp 2 ![s / 4, D.stripY k true + (if bb then -t else t)] : Euc 2) ∈
        swarmW04BRect (D.stripY k true) c := by
      refine ⟨by simpa using habs4 s hs, ?_⟩
      cases bb <;> simpa using ht
    have hxw := (swarmW04B_mem_window_iff D).mpr ⟨_, hu, rfl⟩
    have hxo := swarmW04B_window_open D hcT hxw
    refine ⟨⟨_, Metric.ball_subset_closedBall hxo⟩, hxw, ?_⟩
    rw [hF s t (by linarith) (by linarith), swarmW04B_orientedFirstStrip_eq]
    exact discCoreMap4D_eq_core _ ⟨_, Metric.ball_subset_closedBall hxo⟩
  -- Sheet-`G` points of the model are second-disc core points in the window of side `false`.
  have hGcore : ∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
      ∃ x : ClosedD2, (x : Euc 2) ∈ swarmW04BWindow D k false c ∧
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) = (A.F (D.pair k).secondDisc).core x := by
    intro s t hs ht
    have hu : (WithLp.toLp 2 ![s / 4, D.stripY k false + t] : Euc 2) ∈
        swarmW04BRect (D.stripY k false) c :=
      ⟨by simpa using habs4 s hs, by simpa using ht⟩
    have hxw := (swarmW04B_mem_window_iff D).mpr ⟨_, hu, rfl⟩
    have hxo := swarmW04B_window_open D hcF hxw
    refine ⟨⟨_, Metric.ball_subset_closedBall hxo⟩, hxw, ?_⟩
    rw [hG t s (by linarith) (by linarith), swarmW04B_secondStrip_eq]
    exact discCoreMap4D_eq_core _ ⟨_, Metric.ball_subset_closedBall hxo⟩
  -- The model obstacle maps into the obstacle.
  have himg : ∀ z ∈ swarmW04BModelObstacle c, Φ z ∈ stage3WhitneyObstacle P A.F := by
    rintro z ⟨s, t, hs, ht, rfl | rfl⟩
    · obtain ⟨x, -, hx⟩ := hFcore s t hs ht
      rw [hx]
      exact Or.inr (Set.mem_iUnion.mpr ⟨_, x, rfl⟩)
    · obtain ⟨x, -, hx⟩ := hGcore s t hs ht
      rw [hx]
      exact Or.inr (Set.mem_iUnion.mpr ⟨_, x, rfl⟩)
  -- The Whitney circle misses the remainder.
  have hbdry : ∀ z ∈ parabLensBdry4D, Φ z ∉ swarmW04BRest D k c := by
    intro z hz
    have hzT : z ∈ Metric.thickening ρ parabLensBdry4D := Metric.self_subset_thickening hρ0 _ hz
    have hzN : Φ z ∈ N := hΦN ⟨z, hzT, rfl⟩
    rintro (hKB | hcore)
    · exact Set.disjoint_left.mp hN hzN hKB
    · obtain ⟨hz0, hz3, hz1, hz2 | hz2⟩ := hz
      · have hzF : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
          ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hz2]
        obtain ⟨x, hxw, hx⟩ := hFcore (z 1) 0 (by linarith) (by simpa using hc0)
        rw [hzF, hx] at hcore
        exact swarmW04B_window_core_not_mem_rest D hc0 hcT hxw hcore
      · have hzG : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
          ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, hz2]
        obtain ⟨x, hxw, hx⟩ := hGcore (z 1) 0 (by linarith) (by simpa using hc0)
        rw [hzG, hx] at hcore
        exact swarmW04B_window_core_not_mem_rest D hc0 hcF hxw hcore
  -- Shrink the collar so that it misses the remainder.
  have hU : IsOpen (Metric.thickening ρ parabLensBdry4D ∩ Φ ⁻¹' (swarmW04BRest D k c)ᶜ) :=
    hΦc.isOpen_inter_preimage Metric.isOpen_thickening (swarmW04BRest_closed D k c).isOpen_compl
  have hsub : parabLensBdry4D ⊆
      Metric.thickening ρ parabLensBdry4D ∩ Φ ⁻¹' (swarmW04BRest D k c)ᶜ :=
    fun z hz => ⟨Metric.self_subset_thickening hρ0 _ hz, hbdry z hz⟩
  obtain ⟨ρ'', hρ''0, hρ''sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hU hsub
  refine ⟨c, min ρ'' ρ, hc0, hcρ, lt_min hρ''0 hρ0, min_le_right _ _,
    fun s t hs ht => ?_, fun s t hs ht => ?_, himg, ?_⟩
  · obtain ⟨x, -, hx⟩ := hFcore s t hs ht
    exact ⟨x, hx.symm⟩
  · obtain ⟨x, -, hx⟩ := hGcore s t hs ht
    exact ⟨x, hx.symm⟩
  intro z hz
  have hz'' : z ∈ Metric.thickening ρ'' parabLensBdry4D :=
    Metric.thickening_mono (min_le_left _ _) _ hz
  have hzρ : z ∈ Metric.thickening ρ parabLensBdry4D :=
    Metric.thickening_mono (min_le_right _ _) _ hz
  have hnotRest : Φ z ∉ swarmW04BRest D k c := (hρ''sub hz'').2
  refine ⟨fun hobs => ?_, himg z⟩
  rcases hobs with hKB | hcore
  · exact absurd (Or.inl hKB) hnotRest
  · obtain ⟨j, y, hy⟩ := Set.mem_iUnion.mp hcore
    have hyW : y ∈ swarmW04BWindowSet D k c j := by
      by_contra hyW
      exact hnotRest (Or.inr (Set.mem_iUnion.mpr ⟨j, y, hyW, hy⟩))
    obtain ⟨bs, hbs, hyw⟩ := hyW
    obtain ⟨u, ⟨hu0, hu1⟩, hux⟩ := (swarmW04B_mem_window_iff D).mp hyw
    have hs : |4 * u 0| < 1 + 4 * c := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    cases bs
    · have hj : (D.pair k).secondDisc = j := hbs
      subst hj
      have hu_eq : (WithLp.toLp 2 ![4 * u 0 / 4, D.stripY k false + (u 1 - D.stripY k false)] :
          Euc 2) = u := by
        ext i; fin_cases i <;> simp
      have hmem := swarmW04B_parabSheetG_mem_thickening hρ0 hρ1 (s := 4 * u 0)
        (t := u 1 - D.stripY k false) (by linarith) (by linarith)
      have hΦeq : Φ (parabSheetG (WithLp.toLp 2 ![u 1 - D.stripY k false, 4 * u 0])) = Φ z := by
        rw [hG _ _ (by linarith) (by linarith), swarmW04B_secondStrip_eq, hu_eq, hux,
          discCoreMap4D_eq_core, hy]
      exact ⟨4 * u 0, u 1 - D.stripY k false, hs, hu1, Or.inr (hΦinj hzρ hmem hΦeq.symm)⟩
    · have hj : (D.pair k).firstDisc = j := hbs
      subst hj
      obtain ⟨t, ht, htu⟩ : ∃ t : ℝ, |t| < c ∧
          D.stripY k true + (if bb then -t else t) = u 1 := by
        cases bb
        · exact ⟨u 1 - D.stripY k true, hu1, by simp⟩
        · exact ⟨-(u 1 - D.stripY k true), by rwa [abs_neg], by simp⟩
      have hu_eq : (WithLp.toLp 2 ![4 * u 0 / 4, D.stripY k true + (if bb then -t else t)] :
          Euc 2) = u := by
        rw [htu]
        ext i; fin_cases i <;> simp
      have hmem := swarmW04B_parabSheetF_mem_thickening hρ0 hρ1 (s := 4 * u 0) (t := t)
        (by linarith) (by linarith)
      have hΦeq : Φ (parabSheetF (WithLp.toLp 2 ![4 * u 0, t])) = Φ z := by
        rw [hF _ _ (by linarith) (by linarith), swarmW04B_orientedFirstStrip_eq, hu_eq, hux,
          discCoreMap4D_eq_core, hy]
      exact ⟨4 * u 0, t, hs, ht, Or.inl (hΦinj hzρ hmem hΦeq.symm)⟩

end CleanCollar

section Family

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **A4's Whitney family at the piece radii, with clean collars.** The first block of fields is
exactly the conclusion of `swarmW04_exists_A4_family_F_generic` (Module 04). The last block is new:
for every Whitney pair `k`, a half-width `c k` and a collar radius `ρ_cl k ≤ ρ_c k` such that on the
`ρ_cl k`-thickening of the lens boundary, `Φ_col k z` lies in `stage3WhitneyObstacle P A.F` exactly
when `z` lies in the explicit Euclidean model obstacle `swarmW04BModelObstacle (c k)`. -/
structure SwarmW04BCleanFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  D : Stage3DiscWhitneyArcs_A4 A
  N : D.κ → Set M
  orient : D.κ → Bool
  ρ_c : D.κ → ℝ
  Φ_col : D.κ → Euc4 → M
  W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
    (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
    (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k)
  c : D.κ → ℝ
  ρ_cl : D.κ → ℝ
  N_compact : ∀ k, IsCompact (N k)
  image_sub : ∀ k, D.image k ⊆ interior (N k)
  N_avoid : ∀ k, Disjoint (N k)
    ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core)
  N_pw : Pairwise (Disjoint on N)
  N_lf : LocallyFinite N
  N_small : ∀ k, HasControlDiameter r
    (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))) (N k)
  ρ_c_pos : ∀ k, 0 < ρ_c k
  ρ_c_lt : ∀ k, ρ_c k < 1 / 4
  Φ_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col k)
    (Metric.thickening (ρ_c k) parabLensBdry4D)
  Φ_inj : ∀ k, Set.InjOn (Φ_col k) (Metric.thickening (ρ_c k) parabLensBdry4D)
  Φ_bij : ∀ k, ∀ z ∈ Metric.thickening (ρ_c k) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col k z) ∘ Φ_col k) z)
  Φ_sub : ∀ k, Φ_col k '' Metric.thickening (ρ_c k) parabLensBdry4D ⊆ interior (N k)
  Φ_F : ∀ (k : D.κ) (s t : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
    Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) =
      D.orientedFirstStripMap k (orient k) (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])
  Φ_G : ∀ (k : D.κ) (t s : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
    Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])) =
      D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])
  W_lf : LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D)
  inner_transverse : ∀ k i, ∀ p ∈ swarmW04InnerDisc (W k).ε,
    ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
      IsManifoldTransverseAt 4 (W k).wCore (discCoreMap4D (A.F i)) p y
  inner_finite : ∀ k, {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc (W k).ε ∧
    q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
    (W k).wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite
  c_pos : ∀ k, 0 < c k
  c_le : ∀ k, c k ≤ ρ_c k / 16
  ρ_cl_pos : ∀ k, 0 < ρ_cl k
  ρ_cl_le : ∀ k, ρ_cl k ≤ ρ_c k
  model_F_core : ∀ k (s t : ℝ), |s| < 1 + 4 * c k → |t| < c k →
    Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (A.F (D.pair k).firstDisc).core
  model_G_core : ∀ k (s t : ℝ), |s| < 1 + 4 * c k → |t| < c k →
    Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ Set.range (A.F (D.pair k).secondDisc).core
  model_in_obstacle : ∀ k, ∀ z ∈ swarmW04BModelObstacle (c k),
    Φ_col k z ∈ stage3WhitneyObstacle P A.F
  clean : ∀ k, ∀ z ∈ Metric.thickening (ρ_cl k) parabLensBdry4D,
    (Φ_col k z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle (c k))

/-- **Existence of A4's Whitney family with clean collars** for every Casson datum at the piece
radii (unconditional). -/
theorem swarmW04B_exists_cleanFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW04BCleanFamily A) := by
  obtain ⟨D, N, b, ρ, Φ, W, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall, hρ, hsm, hinj, hbij, hsub,
    hF, hG, hWlf, htr, hfin⟩ := swarmW04_exists_A4_family_F_generic A
  have hcl : ∀ k : D.κ, ∃ c ρ' : ℝ, 0 < c ∧ c ≤ ρ k / 16 ∧ 0 < ρ' ∧ ρ' ≤ ρ k ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ k (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (A.F (D.pair k).firstDisc).core) ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ k (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ Set.range (A.F (D.pair k).secondDisc).core) ∧
      (∀ z ∈ swarmW04BModelObstacle c, Φ k z ∈ stage3WhitneyObstacle P A.F) ∧
      ∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
        (Φ k z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c) := fun k =>
    swarmW04B_exists_cleanCollar D k (hρ k).1 (hρ k).2 (hsm k).continuousOn (hinj k) (hsub k)
      (((hNavoid k).mono_left interior_subset).mono_right Set.subset_union_left) (hF k) (hG k)
  choose c ρ' hc0 hcle hρ'0 hρ'le hFc hGc himg hclean using hcl
  exact ⟨{ D := D, N := N, orient := b, ρ_c := ρ, Φ_col := Φ, W := W, c := c, ρ_cl := ρ'
           N_compact := hNcpt, image_sub := hIN, N_avoid := hNavoid, N_pw := hNpw,
           N_lf := hNlf, N_small := hNsmall, ρ_c_pos := fun k => (hρ k).1,
           ρ_c_lt := fun k => (hρ k).2, Φ_smooth := hsm, Φ_inj := hinj, Φ_bij := hbij,
           Φ_sub := hsub, Φ_F := hF, Φ_G := hG, W_lf := hWlf, inner_transverse := htr,
           inner_finite := hfin, c_pos := hc0, c_le := hcle, ρ_cl_pos := hρ'0,
           ρ_cl_le := hρ'le, model_F_core := hFc, model_G_core := hGc,
           model_in_obstacle := himg, clean := hclean }⟩

/-- **The A4 Whitney disc near its boundary, against the obstacle.** Near the Whitney circle,
A4's disc is `Φ_col ∘ topTwistDiffeo m`. On a thickening of radius `ρ_w ≤ r_top` its points lie in
the obstacle exactly when the twisted point lies in the model obstacle; where `|z₁| ≥ 1/4` (both
corner regions) the twist is the identity, so there `Ψ_W z ∈ obstacle ↔ z ∈ model obstacle`. -/
theorem SwarmW04BCleanFamily.whitney_collar_clean {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04BCleanFamily A) (k : F.D.κ) :
    ∃ ρ_w : ℝ, 0 < ρ_w ∧ ρ_w ≤ (F.W k).r_top ∧
      ∀ z ∈ Metric.thickening ρ_w parabLensBdry4D,
        topTwistDiffeo (F.W k).m z ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D ∧
        ((F.W k).Ψ_W z ∈ stage3WhitneyObstacle P A.F ↔
          topTwistDiffeo (F.W k).m z ∈ swarmW04BModelObstacle (F.c k)) ∧
        ((1 / 4 : ℝ) ≤ |z 1| → ((F.W k).Ψ_W z = F.Φ_col k z ∧
          ((F.W k).Ψ_W z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle (F.c k)))) := by
  obtain ⟨ρtw, hρtw0, -, himg, -, -⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m
    (F.ρ_cl_pos k) (lt_of_le_of_lt (F.ρ_cl_le k) (F.ρ_c_lt k))
  refine ⟨min ρtw (F.W k).r_top, lt_min hρtw0 (F.W k).hrtop_pos, min_le_right _ _, ?_⟩
  intro z hz
  have hz1 : z ∈ Metric.thickening ρtw parabLensBdry4D :=
    Metric.thickening_mono (min_le_left _ _) _ hz
  have hz2 : z ∈ Metric.thickening (F.W k).r_top parabLensBdry4D :=
    Metric.thickening_mono (min_le_right _ _) _ hz
  have htw : topTwistDiffeo (F.W k).m z ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
    himg ⟨z, hz1, rfl⟩
  have hΨ : (F.W k).Ψ_W z = F.Φ_col k (topTwistDiffeo (F.W k).m z) :=
    (F.W k).eq_topTwist_near_bdry z hz2
  have hiff : (F.W k).Ψ_W z ∈ stage3WhitneyObstacle P A.F ↔
      topTwistDiffeo (F.W k).m z ∈ swarmW04BModelObstacle (F.c k) := by
    rw [hΨ]; exact F.clean k _ htw
  refine ⟨htw, hiff, fun h14 => ?_⟩
  have hfix : topTwistDiffeo (F.W k).m z = z := topTwistDiffeo_eq_self_of_abs_ge _ h14
  rw [hfix] at hiff hΨ
  exact ⟨hΨ, hiff⟩

end Family

section CornerStraighten

/-- **Polynomial straightening at the Whitney corners of the parabola lens.**
`x ↦ (1 - x₁² - x₂, x₃, x₂ - x₁² + 1, x₀)`. It sends the model sheet `parabSheetF` onto `PlaneA`, the
model sheet `parabSheetG` onto `PlaneB` and the lens `parabLens4D` onto `ModelWhitneyQuarter`
(exact preimages, see below), and both corners `(0, ±1, 0, 0)` to `0`. -/
def swarmW04BCornerStraighten (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![1 - x 1 ^ 2 - x 2, x 3, x 2 - x 1 ^ 2 + 1, x 0]

/-- Local inverse of `swarmW04BCornerStraighten` near the corner `(0, σ, 0, 0)`, `σ = ±1`. -/
def swarmW04BCornerUnstraighten (σ : ℝ) (y : Euc4) : Euc4 :=
  WithLp.toLp 2 ![y 3, σ * Real.sqrt (1 - (y 0 + y 2) / 2), (y 2 - y 0) / 2, y 1]

/-- The corner `(0, σ, 0, 0)` of the parabola lens. -/
def swarmW04BCorner (σ : ℝ) : Euc4 := WithLp.toLp 2 ![0, σ, 0, 0]

lemma swarmW04B_corner_mem_bdry {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    swarmW04BCorner σ ∈ parabLensBdry4D := by
  rcases hσ with rfl | rfl <;>
    exact ⟨by simp [swarmW04BCorner], by simp [swarmW04BCorner], by simp [swarmW04BCorner],
      Or.inl (by simp [swarmW04BCorner])⟩

lemma swarmW04B_straighten_corner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    swarmW04BCornerStraighten (swarmW04BCorner σ) = 0 := by
  rcases hσ with rfl | rfl <;>
    (ext i; fin_cases i <;> simp [swarmW04BCornerStraighten, swarmW04BCorner])

lemma swarmW04B_unstraighten_zero (σ : ℝ) :
    swarmW04BCornerUnstraighten σ 0 = swarmW04BCorner σ := by
  ext i; fin_cases i <;> simp [swarmW04BCornerUnstraighten, swarmW04BCorner]

lemma swarmW04B_straighten_mem_planeA_iff (x : Euc4) :
    swarmW04BCornerStraighten x ∈ PlaneA ↔ x ∈ Set.range parabSheetF := by
  constructor
  · rintro ⟨h2, h3⟩
    simp [swarmW04BCornerStraighten] at h2 h3
    refine ⟨WithLp.toLp 2 ![x 1, x 3], ?_⟩
    ext i; fin_cases i <;> simp [parabSheetF, h3]
    linarith
  · rintro ⟨p, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp [swarmW04BCornerStraighten, parabSheetF]

lemma swarmW04B_straighten_mem_planeB_iff (x : Euc4) :
    swarmW04BCornerStraighten x ∈ PlaneB ↔ x ∈ Set.range parabSheetG := by
  constructor
  · rintro ⟨h0, h1⟩
    simp [swarmW04BCornerStraighten] at h0 h1
    refine ⟨WithLp.toLp 2 ![x 0, x 1], ?_⟩
    ext i; fin_cases i <;> simp [parabSheetG, h1]
    linarith
  · rintro ⟨p, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp [swarmW04BCornerStraighten, parabSheetG]

lemma swarmW04B_straighten_mem_quarter_iff (x : Euc4) :
    swarmW04BCornerStraighten x ∈ ModelWhitneyQuarter ↔ x ∈ parabLens4D := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    simp [swarmW04BCornerStraighten] at h0 h1 h2 h3
    have hsq : x 1 ^ 2 ≤ 1 := by linarith
    refine ⟨h3, h1, ?_, by linarith, by linarith⟩
    rw [← sq_le_one_iff_abs_le_one]; exact hsq
  · rintro ⟨h0, h3, -, hlo, hhi⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swarmW04BCornerStraighten, h0, h3] <;> linarith

lemma swarmW04B_straighten_unstraighten {σ : ℝ} (hσ : σ ^ 2 = 1) {y : Euc4}
    (hy : y 0 + y 2 ≤ 2) :
    swarmW04BCornerStraighten (swarmW04BCornerUnstraighten σ y) = y := by
  have ha : 0 ≤ 1 - (y 0 + y 2) / 2 := by linarith
  have hsq : (σ * Real.sqrt (1 - (y 0 + y 2) / 2)) ^ 2 = 1 - (y 0 + y 2) / 2 := by
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt ha]
  ext i; fin_cases i <;> simp [swarmW04BCornerStraighten, swarmW04BCornerUnstraighten, hsq] <;> ring

lemma swarmW04B_unstraighten_straighten {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Euc4}
    (hx : 0 < σ * x 1) :
    swarmW04BCornerUnstraighten σ (swarmW04BCornerStraighten x) = x := by
  have hsqrt : Real.sqrt (1 - ((1 - x 1 ^ 2 - x 2) + (x 2 - x 1 ^ 2 + 1)) / 2) = |x 1| := by
    rw [show 1 - ((1 - x 1 ^ 2 - x 2) + (x 2 - x 1 ^ 2 + 1)) / 2 = x 1 ^ 2 by ring]
    exact Real.sqrt_sq_eq_abs _
  have hσx : σ * |x 1| = x 1 := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]; ring
  ext i; fin_cases i <;> simp [swarmW04BCornerStraighten, swarmW04BCornerUnstraighten, hsqrt, hσx]
  ring

lemma swarmW04B_contDiff_straighten : ContDiff ℝ ∞ swarmW04BCornerStraighten := by
  have c : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpi : ContDiff ℝ ∞ (fun x : Euc4 => fun i : Fin 4 =>
      ![1 - x 1 ^ 2 - x 2, x 3, x 2 - x 1 ^ 2 + 1, x 0] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiff_const.sub ((c 1).pow 2)).sub (c 2)
    · exact c 3
    · exact ((c 2).sub ((c 1).pow 2)).add contDiff_const
    · exact c 0
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma swarmW04B_continuous_unstraighten (σ : ℝ) :
    Continuous (swarmW04BCornerUnstraighten σ) := by
  have c : ∀ i : Fin 4, Continuous (fun x : Euc4 => x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hpi : Continuous (fun y : Euc4 => fun i : Fin 4 =>
      ![y 3, σ * Real.sqrt (1 - (y 0 + y 2) / 2), (y 2 - y 0) / 2, y 1] i) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact c 3
    · exact continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (((c 0).add (c 2)).div_const 2)))
    · exact ((c 2).sub (c 0)).div_const 2
    · exact c 1
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

lemma swarmW04B_contDiffOn_unstraighten (σ : ℝ) :
    ContDiffOn ℝ ∞ (swarmW04BCornerUnstraighten σ) {y : Euc4 | y 0 + y 2 < 2} := by
  have c : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpi : ContDiffOn ℝ ∞ (fun y : Euc4 => fun i : Fin 4 =>
      ![y 3, σ * Real.sqrt (1 - (y 0 + y 2) / 2), (y 2 - y 0) / 2, y 1] i)
      {y : Euc4 | y 0 + y 2 < 2} := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (c 3).contDiffOn
    · refine contDiffOn_const.mul ?_
      refine ContDiffOn.sqrt ((contDiff_const.sub (((c 0).add (c 2)).div_const 2)).contDiffOn) ?_
      intro y hy
      change y 0 + y 2 < 2 at hy
      change 1 - (y 0 + y 2) / 2 ≠ 0
      linarith
    · exact (((c 2).sub (c 0)).div_const 2).contDiffOn
    · exact (c 1).contDiffOn
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn hpi

end CornerStraighten

section CornerNormalForm

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma swarmW04B_abs_coord_le_dist (x y : Euc4) (i : Fin 4) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (x - y) i
  simpa [Real.norm_eq_abs] using h

/-- **Real quarter-plane corner geometry in collar coordinates, at both corners of every Whitney
pair.** Put `x = swarmW04BCornerUnstraighten σ y` (so `Φ_col k x` is the collar chart read through the
corner straightening). On a ball of radius `R` around `0`:
- `x` lies in the clean part of the collar and `swarmW04BCornerStraighten x = y`;
- `Φ_col k x` lies in `stage3WhitneyObstacle P A.F` **iff** `y ∈ PlaneA ∪ PlaneB`;
- `y ∈ PlaneA` puts `Φ_col k x` on the first sheet, `y ∈ PlaneB` on the second sheet;
- `x` lies in the model Whitney lens `parabLens4D` **iff** `y ∈ ModelWhitneyQuarter`. -/
theorem SwarmW04BCleanFamily.corner_normalForm {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04BCleanFamily A) (k : F.D.κ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ y ∈ Metric.ball (0 : Euc4) R,
      swarmW04BCornerUnstraighten σ y ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D ∧
      swarmW04BCornerStraighten (swarmW04BCornerUnstraighten σ y) = y ∧
      (F.Φ_col k (swarmW04BCornerUnstraighten σ y) ∈ stage3WhitneyObstacle P A.F ↔
        y ∈ PlaneA ∪ PlaneB) ∧
      (y ∈ PlaneA → F.Φ_col k (swarmW04BCornerUnstraighten σ y) ∈
        Set.range (A.F (F.D.pair k).firstDisc).core) ∧
      (y ∈ PlaneB → F.Φ_col k (swarmW04BCornerUnstraighten σ y) ∈
        Set.range (A.F (F.D.pair k).secondDisc).core) ∧
      (swarmW04BCornerUnstraighten σ y ∈ parabLens4D ↔ y ∈ ModelWhitneyQuarter) := by
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set ε : ℝ := min (F.c k) (F.ρ_cl k) with hε_def
  have hε0 : 0 < ε := lt_min (F.c_pos k) (F.ρ_cl_pos k)
  have hcont := (swarmW04B_continuous_unstraighten σ).continuousAt (x := (0 : Euc4))
  obtain ⟨R0, hR0, hR0sub⟩ := Metric.continuousAt_iff.mp hcont ε hε0
  refine ⟨min R0 1, lt_min hR0 one_pos, min_le_right _ _, fun y hy => ?_⟩
  have hyR0 : dist y 0 < R0 := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
  have hy1 : ‖y‖ < 1 := by
    have := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
    simpa [dist_zero_right] using this
  have hxd : dist (swarmW04BCornerUnstraighten σ y) (swarmW04BCorner σ) < ε := by
    have := hR0sub hyR0
    rwa [swarmW04B_unstraighten_zero] at this
  set x := swarmW04BCornerUnstraighten σ y with hx_def
  have hco : ∀ i : Fin 4, |x i - swarmW04BCorner σ i| < ε := fun i =>
    lt_of_le_of_lt (swarmW04B_abs_coord_le_dist _ _ i) hxd
  have hc0 : |x 0| < F.c k := by
    have := hco 0; simp [swarmW04BCorner] at this; exact lt_of_lt_of_le this (min_le_left _ _)
  have hc3 : |x 3| < F.c k := by
    have := hco 3; simp [swarmW04BCorner] at this; exact lt_of_lt_of_le this (min_le_left _ _)
  have hc1 : |x 1| < 1 + 4 * F.c k := by
    have h := hco 1
    simp [swarmW04BCorner] at h
    have h' : |x 1 - σ| < F.c k := lt_of_lt_of_le h (min_le_left _ _)
    have htri : |x 1| ≤ |x 1 - σ| + |σ| := by
      have := abs_add_le (x 1 - σ) σ
      simpa using this
    linarith [F.c_pos k]
  have hxT : x ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D := by
    rw [Metric.mem_thickening_iff]
    exact ⟨swarmW04BCorner σ, swarmW04B_corner_mem_bdry hσ,
      lt_of_lt_of_le hxd (min_le_right _ _)⟩
  have hy02 : y 0 + y 2 ≤ 2 := by
    have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 4)
    have h2 : |y 2| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (2 : Fin 4)
    linarith [le_abs_self (y 0), le_abs_self (y 2)]
  have hsy : swarmW04BCornerStraighten x = y := swarmW04B_straighten_unstraighten hσsq hy02
  have hFmem : y ∈ PlaneA → ∃ s t : ℝ, |s| < 1 + 4 * F.c k ∧ |t| < F.c k ∧
      x = parabSheetF (WithLp.toLp 2 ![s, t]) := by
    intro hyA
    rw [← hsy, swarmW04B_straighten_mem_planeA_iff] at hyA
    obtain ⟨p, hp⟩ := hyA
    have hp1 : p 0 = x 1 := by rw [← hp]; simp [parabSheetF]
    have hp3 : p 1 = x 3 := by rw [← hp]; simp [parabSheetF]
    refine ⟨p 0, p 1, by rw [hp1]; exact hc1, by rw [hp3]; exact hc3, ?_⟩
    rw [← hp]
    congr 1
    ext i; fin_cases i <;> simp
  have hGmem : y ∈ PlaneB → ∃ s t : ℝ, |s| < 1 + 4 * F.c k ∧ |t| < F.c k ∧
      x = parabSheetG (WithLp.toLp 2 ![t, s]) := by
    intro hyB
    rw [← hsy, swarmW04B_straighten_mem_planeB_iff] at hyB
    obtain ⟨q, hq⟩ := hyB
    have hq0 : q 0 = x 0 := by rw [← hq]; simp [parabSheetG]
    have hq1 : q 1 = x 1 := by rw [← hq]; simp [parabSheetG]
    refine ⟨q 1, q 0, by rw [hq1]; exact hc1, by rw [hq0]; exact hc0, ?_⟩
    rw [← hq]
    congr 1
    ext i; fin_cases i <;> simp
  refine ⟨hxT, hsy, ⟨fun hobs => ?_, fun hy' => ?_⟩, fun hyA => ?_, fun hyB => ?_, ?_⟩
  · have hZ := (F.clean k x hxT).mp hobs
    rcases swarmW04B_modelObstacle_subset_sheets _ hZ with hF' | hG'
    · left; rw [← hsy]; exact (swarmW04B_straighten_mem_planeA_iff x).mpr hF'
    · right; rw [← hsy]; exact (swarmW04B_straighten_mem_planeB_iff x).mpr hG'
  · rcases hy' with hyA | hyB
    · obtain ⟨s, t, hs, ht, hxe⟩ := hFmem hyA
      exact F.model_in_obstacle k x ⟨s, t, hs, ht, Or.inl hxe⟩
    · obtain ⟨s, t, hs, ht, hxe⟩ := hGmem hyB
      exact F.model_in_obstacle k x ⟨s, t, hs, ht, Or.inr hxe⟩
  · obtain ⟨s, t, hs, ht, hxe⟩ := hFmem hyA
    rw [hxe]; exact F.model_F_core k s t hs ht
  · obtain ⟨s, t, hs, ht, hxe⟩ := hGmem hyB
    rw [hxe]; exact F.model_G_core k s t hs ht
  · rw [← swarmW04B_straighten_mem_quarter_iff, hsy]

end CornerNormalForm


#print axioms swarmW04B_isOpen_rect
#print axioms swarmW04B_isOpen_window
#print axioms swarmW04B_mem_window_iff
#print axioms swarmW04B_window_open
#print axioms swarmW04B_endpoint_mem_window
#print axioms swarmW04B_window_partner
#print axioms swarmW04B_isOpen_windowSet
#print axioms swarmW04BRest_closed
#print axioms swarmW04B_window_core_not_mem_rest
#print axioms swarmW04B_orientedFirstStrip_eq
#print axioms swarmW04B_secondStrip_eq
#print axioms swarmW04B_exists_clamp
#print axioms swarmW04B_sq_bounds
#print axioms swarmW04B_parabSheetF_mem_thickening
#print axioms swarmW04B_parabSheetG_mem_thickening
#print axioms swarmW04B_modelObstacle_subset_thickening
#print axioms swarmW04B_modelObstacle_subset_sheets
#print axioms swarmW04B_exists_cleanCollar
#print axioms swarmW04B_exists_cleanFamily
#print axioms SwarmW04BCleanFamily.whitney_collar_clean
#print axioms swarmW04B_corner_mem_bdry
#print axioms swarmW04B_straighten_corner
#print axioms swarmW04B_unstraighten_zero
#print axioms swarmW04B_straighten_mem_planeA_iff
#print axioms swarmW04B_straighten_mem_planeB_iff
#print axioms swarmW04B_straighten_mem_quarter_iff
#print axioms swarmW04B_straighten_unstraighten
#print axioms swarmW04B_unstraighten_straighten
#print axioms swarmW04B_contDiff_straighten
#print axioms swarmW04B_continuous_unstraighten
#print axioms swarmW04B_contDiffOn_unstraighten
#print axioms swarmW04B_abs_coord_le_dist
#print axioms SwarmW04BCleanFamily.corner_normalForm

end Poincare4DModern.Core
