import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D

/-!
# Swarm Whitney 04H BandTube (Part 1) — Whole-Interior Arc-Avoiding Family & Band-Collar Setup

First modular piece of Frontier #2's band-localized Whitney tubing engine (`04H_BandTube`):

1. **Section 1 (`SwarmW04HBandWholeFamily`)**:
   Extends `04G`'s `SwarmW04GWholeFamily A` with whole-interior avoidance of EVERY Whitney loop
   `D.image l` (`whole_avoid_arcs : ∀ k l, ∀ p ∈ parabLensInt2D, (W k).wCore p ∉ D.image l`),
   proved unconditionally by feeding the finitely many nearby Whitney arcs `D.sideArc l true` and
   `D.sideArc l false` as smooth 1D `curve` probes into
   `exists_framed_whitney_disc_on_collar_band_margin_4d`.
2. **Section 2 (`swarmW04HBandCollarCompact`, `SwarmW04HBandCollarSetup`)**:
   Given `F : SwarmW04HBandWholeFamily A` and any positive per-pair radius cap `r_cap : F.D.κ → ℝ`,
   selects `r_e k > 0` below all `04G`/`04H_ThinF` bounds AND four band-tubing separation margins:
   - `δ_dp k / 2` (boundary double-point margin of `F.W k`),
   - `min (ρ_0 k / 2) (δ_own k)` (inner core clear of `collarExt k '' swarmW04HBandCollarCompact`),
   - `δ_for k` (foreign cores `(F.W l).wCore '' parabLens2D` clear of `collarExt k '' swarmW04HBandCollarCompact`),
   - `δ_box k side / 4` (tightened closed strip boxes `swarmW04HBandStripBox` containing every
     collar preimage on `A.F i` while avoiding ALL `F'`-hits of ALL `(F.W l).wCore` and
     `A.dualPreimage i`).
   Constructs `col : SwarmW04HCollarData A` and the matched pre-tubed inner discs `D₀ k`, proving
   `SwarmW04EDiscGP0 A (D₀ k)`, exact collar match on `13/32 ≤ ‖u‖ ≤ 1`, strict localization of all
   double points and `F'`/`G'` hits inside `{‖u‖ < 13/32}`, and own/foreign collar & strip-box
   clearance.

All results are unconditional (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Stage3MixedWhitneyArcs (stripLine endParam stripClock)
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-! ## Section 1: Whole-Interior Arc-Avoiding A4 Whitney Family -/

section BandWholeFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Whole-interior generic A4 Whitney family extending `SwarmW04GWholeFamily A` with whole-interior
avoidance of every Whitney boundary loop `D.image l` (`l = k` and `l ≠ k`). -/
structure SwarmW04HBandWholeFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    extends SwarmW04GWholeFamily A where
  whole_avoid_arcs : ∀ (k l : D.κ), ∀ p ∈ parabLensInt2D, (W k).wCore p ∉ D.image l

omit [SecondCountableTopology M] in
private lemma swarmW04HBand_GPlus_core_mem {K : Set M} (G : CInfFramedSphere M K) (u : Euc 2) :
    swarmW04EGPlus G u ∈ Set.range G.core :=
  ⟨⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩,
    (G.extMap_eq ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

omit [SecondCountableTopology M] in
private lemma swarmW04HBand_GMinus_core_mem {K : Set M} (G : CInfFramedSphere M K) (u : Euc 2) :
    swarmW04EGMinus G u ∈ Set.range G.core :=
  ⟨⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩,
    (G.extMap_eq ⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩
      ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

omit [SecondCountableTopology M] in
private lemma swarmW04HBand_sphereLocalCore_mem {K : Set M} (G : CInfFramedSphere M K)
    (s : SphereS2) (u : Euc 2) :
    sphereLocalCoreMap4D G s u ∈ Set.range G.core := by
  rw [swarmW04E_sphereLocalCoreMap4D_eq]
  split_ifs
  · exact swarmW04HBand_GPlus_core_mem G u
  · exact swarmW04HBand_GMinus_core_mem G u

private lemma swarmW04HBand_arcCurve_contMDiff {δ_geom δ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)
    (l : D.κ) (side : Bool) :
    ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞
      (fun t : Euc 1 =>
        discCoreMap4D (A.F (pairArcIndex A D.pair (l, side)))
          (D.stripMap l side (WithLp.toLp 2 ![t 0, D.stripY l side]))) := by
  have hline : ContDiff ℝ ∞ (fun t : Euc 1 => (WithLp.toLp 2 ![t 0, D.stripY l side] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    · exact contDiff_const
  exact (swarmW03_contMDiff_discCoreMap4D _).comp
    ((D.stripSmooth l side).comp hline).contMDiff

private lemma swarmW04HBand_sideArc_mem_curve {δ_geom δ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)
    (l : D.κ) (side : Bool) (t : unitInterval) :
    ∃ s : Euc 1, s ∈ Metric.closedBall (0 : Euc 1) (1 / 4) ∧
      D.sideArc l side t =
        discCoreMap4D (A.F (pairArcIndex A D.pair (l, side)))
          (D.stripMap l side (WithLp.toLp 2 ![s 0, D.stripY l side])) := by
  let x : ℝ := -(1 / 4 : ℝ) + (t : ℝ) / 2
  let s : Euc 1 := WithLp.toLp 2 ![x]
  have hx_abs : |x| ≤ 1 / 4 := by
    have h0 : (0 : ℝ) ≤ t := t.2.1
    have h1 : (t : ℝ) ≤ 1 := t.2.2
    rw [abs_le]; constructor <;> dsimp only [x] <;> linarith
  have hs_mem : s ∈ Metric.closedBall (0 : Euc 1) (1 / 4) := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa [s, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hx_abs
  refine ⟨s, hs_mem, ?_⟩
  change (A.F (pairArcIndex A D.pair (l, side))).core (D.sideParam l side t) = _
  rw [← discCoreMap4D_eq_core]
  congr 1

private lemma swarmW04HBand_sideArc_eq_Φ {δ_geom δ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)
    (k : D.κ) (b : Bool) {ρ : ℝ} (hρ : 0 < ρ) {Φ : Euc4 → M}
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
        D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
        D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]))
    (side : Bool) (t : unitInterval) :
    ∃ z ∈ parabLensBdry4D, D.sideArc k side t = Φ z := by
  let sv : ℝ := -1 + 2 * (t : ℝ)
  have hsv : |sv| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ t := t.2.1
    have h1 : (t : ℝ) ≤ 1 := t.2.2
    rw [abs_le]; constructor <;> dsimp only [sv] <;> linarith
  have hz4 : (WithLp.toLp 2 ![sv, (0 : ℝ), 0, 0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![sv, (0 : ℝ)], 0) := by
    ext j; fin_cases j <;> rfl
  have hz4' : (WithLp.toLp 2 ![(0 : ℝ), sv, 0, 0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), sv], 0) := by
    ext j; fin_cases j <;> rfl
  cases side
  · refine ⟨parabSheetG (WithLp.toLp 2 ![(0 : ℝ), sv]),
      ⟨by simp [parabSheetG], by simp [parabSheetG], by simpa [parabSheetG] using hsv,
        Or.inr (by simp [parabSheetG])⟩, ?_⟩
    rw [hG 0 sv (by linarith) (by rw [abs_zero]; linarith)]
    unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
    rw [hz4']
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hbase : D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), sv]) = (D.sideParam k false t : Euc 2) := by
      change D.stripMap k false (stage3ArcAffine (D.stripY k false) true (WithLp.toLp 2 ![(0 : ℝ), sv])) =
        D.stripMap k false (stripLine (D.stripY k false) t)
      congr 1; ext j; fin_cases j <;> simp [stage3ArcAffine, stripLine, sv]; ring
    have harg : euc2ProdToEuc4 (D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), sv]), 0) =
        handleToEuc4 (D.sideParam k false t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [hbase]; rfl
    rw [harg, (A.F (D.pair k).secondDisc).extMap_eq]
    rfl
  · refine ⟨parabSheetF (WithLp.toLp 2 ![sv, (0 : ℝ)]),
      ⟨by simp [parabSheetF], by simp [parabSheetF], by simpa [parabSheetF] using hsv,
        Or.inl (by simp [parabSheetF])⟩, ?_⟩
    rw [hF sv 0 (by linarith) (by rw [abs_zero]; linarith)]
    unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
      stage3StripBaseLift
    rw [hz4]
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hbase : D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![sv, (0 : ℝ)])) =
        (D.sideParam k true t : Euc 2) := by
      change D.stripMap k true (stage3ArcAffine (D.stripY k true) false
        (flipEuc2 b (WithLp.toLp 2 ![sv, (0 : ℝ)]))) =
        D.stripMap k true (stripLine (D.stripY k true) t)
      congr 1; cases b <;> (ext j; fin_cases j <;> simp [flipEuc2, stage3ArcAffine, stripLine, sv]; ring)
    have harg : euc2ProdToEuc4 (D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![sv, (0 : ℝ)])), 0) =
        handleToEuc4 (D.sideParam k true t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [hbase]; rfl
    rw [harg, (A.F (D.pair k).firstDisc).extMap_eq]
    rfl

set_option maxHeartbeats 1600000 in
/-- **Unconditional existence of a whole-interior arc-avoiding A4 Whitney family** extending
`SwarmW04GWholeFamily A`. -/
theorem swarmW04H_exists_bandWholeFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW04HBandWholeFamily A) := by
  classical
  let δW := p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)
  obtain ⟨D⟩ := exists_stage3_disc_whitney_arcs_A4 A
  obtain ⟨N, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall⟩ :=
    D.exists_control_neighborhoods_A4 δW (fun _ => le_rfl)
  have hgeom : ∀ t, p1aPieceInputRadius η_fill t ≤ stage3WhitneyLoopRadius δW t :=
    fun t => p1aPreparedGeometricRadius_le_discLoop (stage4PieceRadius_A3 η_fill) t
  have hz0 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLensBdry4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF], Or.inl ?_⟩
    simp [parabSheetF]
  have hz1 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLens4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF],
      by simp [parabSheetF], by simp [parabSheetF]⟩
  set Q_fg : Set M := (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core with hQ_fg_def
  have hQ_fg_closed : IsClosed Q_fg := swarmW04E_isClosed_ZFG A
  have hW_ex : ∀ k : D.κ, ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
      (c ρ_cl : ℝ),
      0 < ρ ∧ ρ < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      0 < c ∧ c ≤ ρ / 16 ∧ 0 < ρ_cl ∧ ρ_cl ≤ ρ ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (A.F (D.pair k).firstDisc).core) ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ Set.range (A.F (D.pair k).secondDisc).core) ∧
      (∀ z ∈ swarmW04BModelObstacle c, Φ z ∈ stage3WhitneyObstacle P A.F) ∧
      (∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c) ∧
      (∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG) ∧
      (∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y) ∧
      {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite ∧
      (∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite ∧
      (∀ p ∈ swarmW04InnerDisc W.ε, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a) ∧
      (∀ i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y.1) ∧
      (∀ i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      (∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a) ∧
      (∃ I_idx : Set ι, I_idx.Finite ∧ ∀ i, ∀ p ∈ parabLensInt2D,
        W.wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I_idx) ∧
      (∀ l : D.κ, ∀ p ∈ parabLensInt2D, W.wCore p ∉ D.image l) := fun k => by
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ N k, (r y).1 ≤ R := by
      obtain ⟨R, hR⟩ := ((hNcpt k).image (continuous_subtype_val.comp P.continuous_r)).bddAbove
      exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic δW R
    let Q_env : Set M := {x | (r x).1 ≤ R + C}
    have hQ_env : IsCompact Q_env := isCompact_preimage_halfLine_Iic P.continuous_r P.proper_r _
    let I_idx : Set ι := {i | ((Set.range (A.F i).framing ∪ Set.range (A.G i).framing) ∩ Q_env).Nonempty}
    have hIfin : I_idx.Finite := A.FG_lf.finite_nonempty_inter_compact hQ_env
    let L : List ι := hIfin.toFinset.toList
    let Ls : List (Euc 2 → M) := L.flatMap fun i =>
      [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i), swarmW04EGMinus (A.G i)]
    have hLs_sm : ∀ j : Fin Ls.length, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ls.get j) := fun j => by
      have hmem : Ls.get j ∈ Ls := List.get_mem _ _
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h <;> rw [h]
      · exact swarmW03_contMDiff_discCoreMap4D _
      · exact swarmW04E_contMDiff_GPlus _
      · exact swarmW04E_contMDiff_GMinus _
    have hLs_mem : ∀ i ∈ I_idx, ∀ f ∈ [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i),
        swarmW04EGMinus (A.G i)], ∃ j : Fin Ls.length, Ls.get j = f := fun i hi f hf =>
      List.mem_iff_get.mp (List.mem_flatMap.mpr
        ⟨i, Finset.mem_toList.mpr (hIfin.mem_toFinset.mpr hi), hf⟩)
    -- Finite curve probes: all Whitney arcs `D.sideArc l side` whose `N l` meets `Q_env`
    let J_arc : Set D.κ := {l | (N l ∩ Q_env).Nonempty}
    have hJfin : J_arc.Finite := hNlf.finite_nonempty_inter_compact hQ_env
    let L_arc : List (D.κ × Bool) := hJfin.toFinset.toList.flatMap fun l => [(l, true), (l, false)]
    let curve_arc : Fin L_arc.length → Euc 1 → M := fun j t =>
      let ls := L_arc.get j
      discCoreMap4D (A.F (pairArcIndex A D.pair ls))
        (D.stripMap ls.1 ls.2 (WithLp.toLp 2 ![t 0, D.stripY ls.1 ls.2]))
    have hcurve_sm : ∀ j : Fin L_arc.length, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve_arc j) :=
      fun j => swarmW04HBand_arcCurve_contMDiff D (L_arc.get j).1 (L_arc.get j).2
    have hLarc_mem : ∀ l ∈ J_arc, ∀ side : Bool, ∃ j : Fin L_arc.length, L_arc.get j = (l, side) := by
      intro l hl side
      refine List.mem_iff_get.mp (List.mem_flatMap.mpr ⟨l, Finset.mem_toList.mpr (hJfin.mem_toFinset.mpr hl), ?_⟩)
      cases side <;> simp
    -- Step 1: oriented collar chart shrunk to clean collar radius `ρ`
    obtain ⟨b, ρ₀, Φ, hρ₀0, hρ₀lt, hsm₀, hinj₀, hbij₀, hsub₀, hF₀, hG₀⟩ :=
      D.exists_oriented_controlled_collar_on_disc_strips_A4 k (hIN k)
    obtain ⟨c₀, ρ₁, hc₀0, hc₀le, hρ₁0, hρ₁le, hFc₀, hGc₀, himg₀, hclean₀⟩ :=
      swarmW04B_exists_cleanCollar D k hρ₀0 hρ₀lt hsm₀.continuousOn hinj₀ hsub₀
        (((hNavoid k).mono_left interior_subset).mono_right Set.subset_union_left) hF₀ hG₀
    let ρ : ℝ := min ρ₁ (min (D.stripRadius k) c₀)
    have hρ0 : 0 < ρ := lt_min hρ₁0 (lt_min (D.stripRadius_pos k) hc₀0)
    have hρ_ρ₁ : ρ ≤ ρ₁ := min_le_left _ _
    have hρ_sr : ρ ≤ D.stripRadius k := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_c₀ : ρ ≤ c₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hρ_ρ₀ : ρ ≤ ρ₀ := hρ_ρ₁.trans hρ₁le
    have hρlt : ρ < 1 / 4 := lt_of_le_of_lt hρ_ρ₀ hρ₀lt
    have hsub_th := Metric.thickening_mono hρ_ρ₀ parabLensBdry4D
    have hsm := hsm₀.mono hsub_th
    have hinj := hinj₀.mono hsub_th
    have hbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := fun z hz => hbij₀ z (hsub_th hz)
    have hsubN : Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) :=
      (Set.image_mono hsub_th).trans hsub₀
    have hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) :=
      fun s t hs ht => hF₀ s t (by linarith) (by linarith)
    have hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) :=
      fun t s hs ht => hG₀ t s (by linarith) (by linarith)
    let c : ℝ := ρ / 16
    let ρ_cl : ℝ := ρ / 16
    have hc0 : 0 < c := by positivity
    have hcle : c ≤ ρ / 16 := le_rfl
    have hc_c₀ : c ≤ c₀ := by dsimp [c]; linarith
    have hρcl0 : 0 < ρ_cl := by positivity
    have hρcl_le : ρ_cl ≤ ρ := by dsimp [ρ_cl]; linarith
    have hclean_ρ : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
      intro z hz
      rw [hclean₀ z (Metric.thickening_mono hρ_ρ₁ _ hz),
        swarmW06C_mem_modelObstacle_iff_sheets hc₀0 (Metric.thickening_mono hρ_c₀ _ hz)]
    have hclean_cl_sheets : ∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG :=
      fun z hz => hclean_ρ z (Metric.thickening_mono hρcl_le _ hz)
    have hclean_cl : ∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c := by
      intro z hz
      rw [hclean_cl_sheets z hz, swarmW06C_mem_modelObstacle_iff_sheets hc0 hz]
    have hQ_clear : ∀ p ∈ parabLensInt2D,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ parabLensBdry4D →
        Φ (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q_fg := by
      intro p hp hz hmem
      rcases hmem with hFmem | hGmem
      · have hobs : Φ (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ stage3WhitneyObstacle P A.F :=
          Or.inr hFmem
        rcases (hclean_ρ _ hz).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
        · have h1 : q 0 = p 0 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 1) hq
          have h2 : q 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 2) hq
          rw [h1] at h2; linarith [hp.2.1]
        · have h1 : q 1 = p 0 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 1) hq
          have h2 : 1 - q 1 ^ 2 = p 1 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 2) hq
          rw [h1] at h2; linarith [hp.2.2]
      · exact Set.disjoint_left.mp (hNavoid k) (interior_subset (hsubN ⟨_, hz, rfl⟩)) (Or.inr hGmem)
    -- Step 2: invoke `exists_framed_whitney_disc_on_collar_band_margin_4d` WITH curve probes!
    obtain ⟨W, τ, hτlo, hτhi, hlamε, hlamρ, hsurf, hpts, hcurve, hband, houter⟩ :=
      exists_framed_whitney_disc_on_collar_band_margin_4d P.continuous_r
        (fun t => chainControlRadius_le_self _ (by omega) t)
        (fun _ => le_rfl) (fun _ => le_rfl)
        P.isClosed_K_union_bdy (stage3_whitney_one_connected P δW hgeom)
        hρ0 hρlt hsm hinj hbij ((hNsmall k).mono (hsubN.trans interior_subset))
        (((hNavoid k).mono_right Set.subset_union_left).mono_left (hsubN.trans interior_subset))
        hQ_fg_closed hQ_clear hLs_sm (swarmW04E_cassonDP_finite A hIfin)
        (C := L_arc.length) (K_c := fun _ => Metric.closedBall (0 : Euc 1) (1 / 4))
        (curve := curve_arc) (fun _ => isCompact_closedBall _ _) hcurve_sm
    -- Carrier lies in `Q_env`
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening ρ parabLensBdry4D :=
      Metric.self_subset_thickening hρ0 _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening W.r_W parabLens4D :=
      Metric.self_subset_thickening W.hrW_pos _ hz1
    have hEqA : W.Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      W.eq_parabSheetF 0 0 (by norm_num; linarith [W.hrtop_pos])
        (by norm_num; linarith [W.hrtop_pos])
    have hanchor : (N k ∩ W.Ψ_W '' Metric.thickening W.r_W parabLens4D).Nonempty :=
      ⟨Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
        interior_subset (hsubN ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEqA⟩⟩
    have hXQ : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ Q_env :=
      swarmW04_subset_envelope hR hC W.small hanchor
    have hε0 : 0 < W.ε := W.hε_pos
    have hε1 : W.ε < 1 / 4 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
    have hInt_th : ∀ p ∈ parabLensInt2D, swarmW04LensLift p ∈ Metric.thickening W.r_W parabLens4D :=
      fun p hp => Metric.self_subset_thickening W.hrW_pos _
        ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩
    have hwQ_int : ∀ p ∈ parabLensInt2D, W.wCore p ∈ Q_env := fun p hp =>
      hXQ ⟨_, hInt_th p hp, rfl⟩
    have hIdx_int : ∀ i, ∀ p ∈ parabLensInt2D,
        W.wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I_idx :=
      fun i p hp hm => ⟨W.wCore p, hm, hwQ_int p hp⟩
    have hτ_sub_int : lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ ⊆ parabLensInt2D := by
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : u ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε, hτhi]) hu
      exact lensInnerMap_mem_intLens hε0 hε1 hu1
    have hinner_sub_τ : swarmW04InnerDisc W.ε ⊆ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ :=
      Set.image_mono (Metric.closedBall_subset_closedBall hτlo.le)
    have hFmem : ∀ i, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        discCoreMap4D (A.F i) u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing :=
      fun i u hu => Or.inl (by
        rw [discCoreMap4D_eq_core (A.F i) ⟨u, hu⟩]
        exact (A.F i).range_core_subset ⟨_, rfl⟩)
    have htr_τ : ∀ (i : ι) (f : Euc 2 → M), (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        f u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing) →
        (i ∈ I_idx → ∃ j : Fin Ls.length, Ls.get j = f) →
        ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
          ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore f p y := by
      intro i f hf hj p hp y hy
      by_cases hi : i ∈ I_idx
      · obtain ⟨j, hj⟩ := hj hi
        have h := hsurf j p hp y hy
        rw [hj] at h; exact h
      · intro hEq
        exact absurd (hIdx_int i p (hτ_sub_int hp) (hEq ▸ hf y hy)) hi
    have hwhole_F_tr : ∀ i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y.1 := by
      intro i p hp y
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · exact htr_τ i _ (hFmem i) (fun hi => hLs_mem i hi _ (by simp)) p hτ y.1 y.2
        · intro hEq
          exact False.elim (hband p hin hτ (Or.inl (mem_iUnion.mpr
            ⟨i, y, (hEq.trans (discCoreMap4D_eq_core (A.F i) y)).symm⟩)))
      · intro hEq
        have hEq' : W.wCore p = (A.F i).core y := hEq.trans (discCoreMap4D_eq_core (A.F i) y)
        have hct : W.wCore p = Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) :=
          W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th : collarTwistMap W.m W.lam_box (swarmW04LensLift p) ∈
            Metric.thickening ρ parabLensBdry4D :=
          houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hobs : Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
          rw [← hct, hEq']; exact Or.inr (mem_iUnion.mpr ⟨i, y, rfl⟩)
        rcases (hclean_ρ _ hct_th).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact False.elim ((collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
            hp.1 hp.2.1 hp.2.2).1 q hq.symm)
        · obtain ⟨j, hp0, hp1⟩ := (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
            hp.1 hp.2.1 hp.2.2).2.mp ⟨q, hq.symm⟩
          have hp_eq : p = WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
              1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box] := by
            ext l; fin_cases l
            · exact hp0
            · simpa [hp0] using hp1
          obtain ⟨-, -, -, htr_slot, huniq⟩ :=
            swarmW04G_outer_twist_slot D k W hρ0 hρlt hρ_sr hsm hbij hG hlamε hlamρ j
          obtain ⟨hi_eq, hy_eq⟩ := huniq i y (hp_eq ▸ hEq')
          rw [hi_eq, hy_eq, hp_eq]
          exact htr_slot (by rw [← hp_eq, ← hi_eq, ← hy_eq]; exact hEq)
    have hwhole_G_tr : ∀ i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u := by
      intro i s p hp u hu
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · rw [swarmW04E_sphereLocalCoreMap4D_eq]
          split_ifs
          · exact htr_τ i _ (fun v _ => Or.inr (swarmW04E_GPlus_mem _ v))
              (fun hi => hLs_mem i hi _ (by simp)) p hτ u hu
          · exact htr_τ i _ (fun v _ => Or.inr (swarmW04E_GMinus_mem _ v))
              (fun hi => hLs_mem i hi _ (by simp)) p hτ u hu
        · intro hEq
          exact False.elim (hband p hin hτ (Or.inr (mem_iUnion.mpr
            ⟨i, hEq ▸ swarmW04HBand_sphereLocalCore_mem (A.G i) s u⟩)))
      · intro hEq
        have hct : W.wCore p = Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) :=
          W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th : collarTwistMap W.m W.lam_box (swarmW04LensLift p) ∈
            Metric.thickening ρ parabLensBdry4D :=
          houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hNmem : W.wCore p ∈ N k := by
          rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
        exact False.elim (Set.disjoint_left.mp (hNavoid k) hNmem
          (Or.inr (mem_iUnion.mpr ⟨i, hEq ▸ swarmW04HBand_sphereLocalCore_mem (A.G i) s u⟩)))
    have hwhole_avoid_dp : ∀ p ∈ parabLensInt2D, ∀ a b' : SheetDom ι, a ≠ b' →
        sheetCore A.F A.G a = sheetCore A.F A.G b' → W.wCore p ≠ sheetCore A.F A.G a := by
      intro p hp a b' hab hEq hW
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · have hIdxS : ∀ s : SheetDom ι, W.wCore p = sheetCore A.F A.G s →
              swarmW04ESheetIdx s ∈ I_idx := by
            rintro (⟨i, x⟩ | ⟨i, u⟩) hs
            · exact hIdx_int i p hp (Or.inl (by rw [hs]; exact (A.F i).range_core_subset ⟨x, rfl⟩))
            · exact hIdx_int i p hp (Or.inr (by rw [hs]; exact (A.G i).range_core_subset ⟨u, rfl⟩))
          exact hpts p hτ ⟨a, b', hab, hIdxS a hW, hIdxS b' (hW.trans hEq), hW.symm,
            (hW.trans hEq).symm⟩
        · apply hband p hin hτ
          rcases a with ⟨i, x⟩ | ⟨i, u⟩
          · exact Or.inl (mem_iUnion.mpr ⟨i, x, hW.symm⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨i, u, hW.symm⟩)
      · have hct : W.wCore p = Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) :=
          W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th : collarTwistMap W.m W.lam_box (swarmW04LensLift p) ∈
            Metric.thickening ρ parabLensBdry4D :=
          houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hNmem : W.wCore p ∈ N k := by
          rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
        have hnotG : ∀ (i : ι) (u : SphereS2), W.wCore p ≠ (A.G i).core u := fun i u h =>
          Set.disjoint_left.mp (hNavoid k) hNmem (Or.inr (mem_iUnion.mpr ⟨i, u, h.symm⟩))
        rcases a with ⟨i, x⟩ | ⟨i, u⟩
        · rcases b' with ⟨i', x'⟩ | ⟨i', u'⟩
          · have hobs : Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
              rw [← hct, hW]; exact Or.inr (mem_iUnion.mpr ⟨i, x, rfl⟩)
            rcases (hclean_ρ _ hct_th).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
            · exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
                hp.1 hp.2.1 hp.2.2).1 q hq.symm
            · obtain ⟨j, hp0, hp1⟩ := (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
                hp.1 hp.2.1 hp.2.2).2.mp ⟨q, hq.symm⟩
              have hp_eq : p = WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
                  1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box] := by
                ext l; fin_cases l
                · exact hp0
                · simpa [hp0] using hp1
              obtain ⟨-, -, -, -, huniq⟩ :=
                swarmW04G_outer_twist_slot D k W hρ0 hρlt hρ_sr hsm hbij hG hlamε hlamρ j
              obtain ⟨hi1, hx1⟩ := huniq i x (hp_eq ▸ hW)
              obtain ⟨hi2, hx2⟩ := huniq i' x' (hp_eq ▸ (hW.trans hEq))
              exact hab (congrArg Sum.inl (Prod.ext (hi1.trans hi2.symm)
                (Subtype.ext (hx1.trans hx2.symm))))
          · exact hnotG i' u' (hW.trans hEq)
        · exact hnotG i u hW
    -- Whole-interior avoidance of EVERY Whitney boundary loop `D.image l`!
    have hwhole_avoid_arcs : ∀ l : D.κ, ∀ p ∈ parabLensInt2D, W.wCore p ∉ D.image l := by
      intro l p hp hmem
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · have hlJ : l ∈ J_arc := ⟨W.wCore p, interior_subset (hIN l hmem), hwQ_int p hp⟩
          rcases hmem with ⟨t, ht⟩ | ⟨t, ht⟩
          · obtain ⟨j, hj⟩ := hLarc_mem l hlJ true
            obtain ⟨s, hs_mem, hs_eq⟩ := swarmW04HBand_sideArc_mem_curve D l true t
            have hne := hcurve j p hτ s hs_mem
            dsimp only [curve_arc] at hne
            rw [hj] at hne
            exact hne (ht.symm.trans hs_eq)
          · obtain ⟨j, hj⟩ := hLarc_mem l hlJ false
            obtain ⟨s, hs_mem, hs_eq⟩ := swarmW04HBand_sideArc_mem_curve D l false t
            have hne := hcurve j p hτ s hs_mem
            dsimp only [curve_arc] at hne
            rw [hj] at hne
            exact hne (ht.symm.trans hs_eq)
        · apply hband p hin hτ
          rcases hmem with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact Or.inl (mem_iUnion.mpr ⟨(D.pair l).firstDisc, D.sideParam l true t, ht⟩)
          · exact Or.inl (mem_iUnion.mpr ⟨(D.pair l).secondDisc, D.sideParam l false t, ht⟩)
      · have hct : W.wCore p = Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) :=
          W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th : collarTwistMap W.m W.lam_box (swarmW04LensLift p) ∈
            Metric.thickening ρ parabLensBdry4D :=
          houter p (parabLensInt2D_subset_parabLens2D hp) hin
        by_cases hlk : l = k
        · subst hlk
          have hBdry : ∃ z ∈ parabLensBdry4D, W.wCore p = Φ z := by
            rcases hmem with ⟨t, ht⟩ | ⟨t, ht⟩
            · obtain ⟨z, hz, heq⟩ := swarmW04HBand_sideArc_eq_Φ D l b hρ0 hF hG true t
              exact ⟨z, hz, ht.symm.trans heq⟩
            · obtain ⟨z, hz, heq⟩ := swarmW04HBand_sideArc_eq_Φ D l b hρ0 hF hG false t
              exact ⟨z, hz, ht.symm.trans heq⟩
          obtain ⟨z, hz, hWz⟩ := hBdry
          have hz_th : z ∈ Metric.thickening ρ parabLensBdry4D :=
            Metric.self_subset_thickening hρ0 _ hz
          have heq_z : collarTwistMap W.m W.lam_box (swarmW04LensLift p) = z :=
            hinj hct_th hz_th (hct.symm.trans hWz)
          rcases hz.2.2.2 with hFpar | hGpar
          · have hqF : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
              ext i; fin_cases i
              · exact hz.1
              · rfl
              · exact hFpar
              · exact hz.2.1
            exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
              hp.1 hp.2.1 hp.2.2).1 (WithLp.toLp 2 ![z 1, 0]) (heq_z.trans hqF)
          · have hqG : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
              ext i; fin_cases i
              · exact hz.1
              · rfl
              · exact hGpar
              · exact hz.2.1
            obtain ⟨j, hp0, hp1⟩ := (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
              hp.1 hp.2.1 hp.2.2).2.mp ⟨WithLp.toLp 2 ![0, z 1], heq_z.trans hqG⟩
            have hp_eq : p = WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
                1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box] := by
              ext i; fin_cases i
              · exact hp0
              · simpa [hp0] using hp1
            obtain ⟨hslot, -⟩ := collarTwistMap_core_transverse_parabSheetG W.m W.hlam_pos W.hlam_lt j
            rw [hp_eq] at heq_z
            have h0 : (collarTwistMap W.m W.lam_box (swarmW04LensLift
                (WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
                  1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box]))) 0 =
                W.lam_box := by
              have h := congrArg (fun v : Euc4 => v 0) hslot
              simpa [swarmW04LensLift, parabSheetG] using h
            have h0z : z 0 = 0 := hz.1
            have h0' : (collarTwistMap W.m W.lam_box (swarmW04LensLift
                (WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
                  1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box]))) 0 = 0 := by
              rw [heq_z]; exact h0z
            linarith [W.hlam_pos]
        · have hNk : W.wCore p ∈ N k := by rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
          have hNl : W.wCore p ∈ N l := interior_subset (hIN l hmem)
          exact Set.disjoint_left.mp (hNpw (Ne.symm hlk)) hNk hNl
    -- Inner-disc transversality & finiteness fields for `SwarmW04EGPFamily`
    have hKA_sub : swarmW04InnerDisc W.ε ⊆
        swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := fun p hp =>
      hInt_th p (hτ_sub_int (hinner_sub_τ hp))
    have htrF_in : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y :=
      fun i p hp y hy => hwhole_F_tr i p (hτ_sub_int (hinner_sub_τ hp)) ⟨y, hy⟩
    have htrG_in : ∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u :=
      fun i s p hp u hu => hwhole_G_tr i s p (hτ_sub_int (hinner_sub_τ hp)) u hu
    have htrGP_in' : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGPlus (A.G i)) p y :=
      fun i p hp y hy => htr_τ i _ (fun u _ => Or.inr (swarmW04E_GPlus_mem _ u))
        (fun hi => hLs_mem i hi _ (by simp)) p (hinner_sub_τ hp) y hy
    have htrGM_in' : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGMinus (A.G i)) p y :=
      fun i p hp y hy => htr_τ i _ (fun u _ => Or.inr (swarmW04E_GMinus_mem _ u))
        (fun hi => hLs_mem i hi _ (by simp)) p (hinner_sub_τ hp) y hy
    have hfin_of : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
        (∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore f p y) →
        {pq : Euc 2 × Euc 2 | pq.1 ∈ swarmW04InnerDisc W.ε ∧
          pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W.wCore pq.1 = f pq.2}.Finite :=
      fun f hf htr =>
        finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
          (swarmW04_isCompact_innerDisc hε0)
          (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hKA_sub
          (swarmW04_wCore_contMDiffOn W)
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          hf.contMDiffOn (fun x hx y hy => htr x hx y hy)
    have hfinF_in : {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        (hfin_of _ (swarmW03_contMDiff_discCoreMap4D _) (htrF_in i)).image
          (fun pq : Euc 2 × Euc 2 => (pq.1, i, pq.2))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hy, hEq⟩
      have hi : i ∈ I_idx := hIdx_int i p (hτ_sub_int (hinner_sub_τ hp)) (hEq ▸ hFmem i y hy)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨(p, y), ⟨hp, hy, hEq⟩, rfl⟩⟩
    have hfinG_in : {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        ((hfin_of _ (swarmW04E_contMDiff_GPlus _) (htrGP_in' i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemispherePlus pq.2, sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2))).union
        ((hfin_of _ (swarmW04E_contMDiff_GMinus _) (htrGM_in' i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemisphereMinusOriented pq.2,
              sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2)))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hEq⟩
      have hi : i ∈ I_idx :=
        hIdx_int i p (hτ_sub_int (hinner_sub_τ hp)) (Or.inr (hEq ▸ (A.G i).range_core_subset ⟨y, rfl⟩))
      refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      have hcore := swarmW04E_core_eq_hemi (A.G i) y
      have hpar := sphereLocalParam4D_sphereLocalCoord4D y
      have hu := swarmW04E_sphereLocalCoord4D_norm_le y
      unfold sphereLocalParam4D at hpar
      by_cases hy2 : 0 ≤ (y : Euc 3) 2
      · rw [ite_eq_left hy2] at hcore hpar
        refine Or.inl ⟨(p, sphereLocalCoord4D y),
          ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]; exact Subtype.ext hpar
      · rw [ite_eq_right hy2] at hcore hpar
        refine Or.inr ⟨(p, sphereLocalCoord4D y),
          ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]; exact Subtype.ext hpar
    have havoid_in : ∀ p ∈ swarmW04InnerDisc W.ε, ∀ a b' : SheetDom ι, a ≠ b' →
        sheetCore A.F A.G a = sheetCore A.F A.G b' → W.wCore p ≠ sheetCore A.F A.G a :=
      fun p hp => hwhole_avoid_dp p (hτ_sub_int (hinner_sub_τ hp))
    exact ⟨b, ρ, Φ, W, c, ρ_cl, hρ0, hρlt, hsm, hinj, hbij, hsubN, hF, hG,
      hc0, hcle, hρcl0, hρcl_le,
      fun s t hs ht => hFc₀ s t (by linarith) (by linarith),
      fun s t hs ht => hGc₀ s t (by linarith) (by linarith),
      fun z hz => by
        obtain ⟨s, t, hs, ht, rfl | rfl⟩ := hz
        · exact himg₀ _ ⟨s, t, by linarith, by linarith, Or.inl rfl⟩
        · exact himg₀ _ ⟨s, t, by linarith, by linarith, Or.inr rfl⟩,
      hclean_cl, hclean_cl_sheets, htrF_in, hfinF_in, htrG_in, hfinG_in, havoid_in,
      hwhole_F_tr, hwhole_G_tr, hwhole_avoid_dp, ⟨I_idx, hIfin, hIdx_int⟩, hwhole_avoid_arcs⟩
  choose b ρ Φ W c ρ_cl hρ0 hρlt hsm hinj hbij hsubN hF hG hc0 hcle hρcl0 hρcl_le
    hFc hGc himg hclean hclean_sh htrF_in hfinF_in htrG_in hfinG_in havoid_in
    hwholeF hwholeG hwholeDP henv hwholeArc using hW_ex
  have hW_lf : LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := N) (W := fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D)
      hNlf (fun k => ?_) δW (fun k => (W k).small)
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (ρ k) parabLensBdry4D :=
      Metric.self_subset_thickening (hρ0 k) _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (W k).r_W parabLens4D :=
      Metric.self_subset_thickening (W k).hrW_pos _ hz1
    have hEq : (W k).Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      (W k).eq_parabSheetF 0 0 (by norm_num; linarith [(W k).hrtop_pos])
        (by norm_num; linarith [(W k).hrtop_pos])
    exact ⟨Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
      interior_subset (hsubN k ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEq⟩⟩
  exact ⟨{
    D := D, N := N, orient := b, ρ_c := ρ, Φ_col := Φ, W := W, c := c, ρ_cl := ρ_cl
    N_compact := hNcpt, image_sub := hIN, N_avoid := hNavoid, N_pw := hNpw
    N_lf := hNlf, N_small := hNsmall, ρ_c_pos := hρ0, ρ_c_lt := hρlt
    Φ_smooth := hsm, Φ_inj := hinj, Φ_bij := hbij, Φ_sub := hsubN
    Φ_F := hF, Φ_G := hG, W_lf := hW_lf, inner_transverse := htrF_in
    inner_finite := hfinF_in, c_pos := hc0, c_le := hcle, ρ_cl_pos := hρcl0
    ρ_cl_le := hρcl_le, model_F_core := hFc, model_G_core := hGc
    model_in_obstacle := himg, clean := hclean, G_transverse := htrG_in
    G_finite := hfinG_in, avoid_dp := havoid_in
    whole_F_tr := hwholeF, whole_G_tr := hwholeG, whole_avoid_dp := hwholeDP
    clean_sheets := hclean_sh, env_finite := henv, whole_avoid_arcs := hwholeArc }⟩

end BandWholeFamily

/-! ## Section 2: Unified Compact Collar Box, Separation Margins & Pre-Tubed Inner Discs `D₀` -/

section BandCollarSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact Euclidean collar box `{13/64 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` strictly inside `close2CollarDomain`,
simultaneously covering `outerCollarAnnulus` (`1/4 ≤ ‖u‖ ≤ 1`) AND the scaled inner band
`((1/2) • u, v)` for `13/32 ≤ ‖u‖ ≤ 1`. -/
def swarmW04HBandCollarCompact : Set Euc4 :=
  {z : Euc4 | (13 / 64 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

lemma isCompact_swarmW04HBandCollarCompact : IsCompact swarmW04HBandCollarCompact := by
  have hsub : swarmW04HBandCollarCompact ⊆ handleToEuc4 '' (Set.univ : Set StandardHandle) := by
    intro z hz
    refine ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), Set.mem_univ _, ?_⟩
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hcl : IsClosed swarmW04HBandCollarCompact :=
    (isClosed_le continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      ((isClosed_le (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isClosed_le (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
  have : CompactSpace StandardHandle := swarmW04E_compactSpace_handle
  exact (isCompact_univ.image isEmbedding_handleToEuc4.continuous).of_isClosed_subset hcl hsub

lemma swarmW04HBandCollarCompact_subset_domain :
    swarmW04HBandCollarCompact ⊆ close2CollarDomain := fun _ hz =>
  ⟨by linarith only [hz.1], by linarith only [hz.2.1], by linarith only [hz.2.2]⟩

lemma outerCollarAnnulus_mem_bandCollarCompact (p : outerCollarAnnulus) :
    handleToEuc4 p.1 ∈ swarmW04HBandCollarCompact := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
  · have hp : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
    linarith only [hp]
  · exact norm_le_one_of_closedD2 p.1.1
  · exact norm_le_one_of_closedD2 p.1.2

lemma halfHandle_mem_bandCollarCompact {p : StandardHandle} (hp : (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)) ∈ swarmW04HBandCollarCompact := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hp]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_le_one_of_closedD2 p.1]
  · exact norm_le_one_of_closedD2 p.2

/-- Closed strip rectangle in `stripMap⁻¹` coordinates around the Whitney arc `(k, side)` of
half-width `δ > 0`. -/
def swarmW04HBandStripBox {δ_geom δ : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)
    (k : D.κ) (side : Bool) (δ_b : ℝ) : Set (Euc 2) :=
  {w : Euc 2 | |w 0| ≤ 1 / 4 + δ_b ∧ |w 1 - D.stripY k side| ≤ δ_b}

omit [SecondCountableTopology M] in
private lemma swarmW04HBand_bij_comp_euc4 {Φ : Euc4 → M} {g : Euc4 → Euc4} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V)
    (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    (hΦ_bij : ∀ y ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hg_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ g z))
    {z : Euc4} (hz : z ∈ U) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ g) z) ∘ (Φ ∘ g)) z) :=
  swarmW04D_bij_comp (hΦ.contMDiffAt (hV.mem_nhds (hmap hz))) (hΦ_bij _ (hmap hz))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (hg_bij z hz)

omit [SecondCountableTopology M] in
private lemma swarmW04HBand_tr_transport (orient : SmoothOrientation4D M) {δW : ControlRadius}
    {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col)
    {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {β : Euc 2 → M} {z y : Euc 2} (hz : ‖z‖ ≤ 1)
    (hEq : W.wCore (swarmW04GCoreParam r_e z) = β y)
    (htr : IsManifoldTransverseAt 4 W.wCore β (swarmW04GCoreParam r_e z) y) :
    manifoldTransverseSign4D orient (fun v => W.wCore (swarmW04GCoreParam r_e v)) β z y ≠ 0 := by
  obtain ⟨hd, hb⟩ := swarmW04G_bijective_fderiv_coreParam hr hr4 z
  have hint := swarmW04G_coreParam_mem_intLens hr hr4 hz
  have hlens : swarmW04LensLift (swarmW04GCoreParam r_e z) ∈ Metric.thickening W.r_W parabLens4D :=
    Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
  have hfun : (fun v => W.wCore (swarmW04GCoreParam r_e v)) = W.wCore ∘ swarmW04GCoreParam r_e := rfl
  rw [hfun, manifoldTransverseSign4D_comp_diffeo_left orient
    (h := swarmW04GCoreParam r_e) (x := z)
    (swarmW04E_wCore_chart_diff W hlens) hd (det_ne_zero_of_bijective_euc2 hb)]
  refine mul_ne_zero ?_ ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr htr)
  split_ifs <;> norm_num

/-- Every `F'`-hit set `{w : ClosedD2 | ∃ p ∈ parabLensInt2D, (F.W l).wCore p = (A.F i).core w}`
is finite (independently of `r_e`): splits `parabLensInt2D` into the compact inner region
`parabLens2D \ thickening ρ_s parabLensBdry2D` (handled by `finite_manifold_transverse_intersections`)
and the outer collar region `thickening ρ_s parabLensBdry2D` (where `ρ_s ≤ min ρ'_top W.r_top`
and `W.Ψ_W = Φ_col l ∘ topTwistDiffeo W.m`, which avoids all `F'` cores on `parabLensInt2D`). -/
lemma swarmW04HBand_finite_intLens_hits {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04HBandWholeFamily A) (l : F.D.κ) (i : ι) :
    {w : ClosedD2 | ∃ p ∈ parabLensInt2D, (F.W l).wCore p = (A.F i).core w}.Finite := by
  classical
  let W := F.W l
  have hρlim0 : 0 < min (F.ρ_cl l) (1 / 8) := lt_min (F.ρ_cl_pos l) (by norm_num)
  have hρlim_lt : min (F.ρ_cl l) (1 / 8) < 1 / 4 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ρ'_top, hρ'_pos, -, htw_maps, htw_inv, -⟩ :=
    topTwistDiffeo_inv_on_thickening W.m hρlim0 hρlim_lt
  let ρ_s : ℝ := min ρ'_top W.r_top
  have hρs_pos : 0 < ρ_s := lt_min hρ'_pos W.hrtop_pos
  let K_in : Set (Euc 2) := parabLens2D \ Metric.thickening ρ_s parabLensBdry2D
  have hKin_cpt : IsCompact K_in := isCompact_parabLens2D.diff Metric.isOpen_thickening
  have hKin_sub_int : K_in ⊆ parabLensInt2D := by
    intro p ⟨hp, hnot⟩
    have hnb : p ∉ parabLensBdry2D := fun hb => hnot (Metric.self_subset_thickening hρs_pos _ hb)
    have hlt1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun h1 => by
      have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
      have hp1 : p 1 = 0 := by linarith [hp.2.1, hp.2.2]
      exact hnb ⟨hp.1, Or.inl (by linarith)⟩
    have hlo : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 fun h => hnb ⟨hp.1, Or.inl h.symm⟩
    have hhi : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 fun h => hnb ⟨hp.1, Or.inr h⟩
    exact ⟨hlt1, hlo, hhi⟩
  have hKin_th : K_in ⊆ swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := fun p hp =>
    Metric.self_subset_thickening W.hrW_pos _
      ⟨rfl, rfl, (hKin_sub_int hp).1.le, (hKin_sub_int hp).2.1.le, (hKin_sub_int hp).2.2.le⟩
  have hfin_in : {pq : Euc 2 × Euc 2 | pq.1 ∈ K_in ∧ pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
      W.wCore pq.1 = discCoreMap4D (A.F i) pq.2}.Finite :=
    finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
      hKin_cpt (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hKin_th
      (swarmW04_wCore_contMDiffOn W) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
      (swarmW03_contMDiff_discCoreMap4D (A.F i)).contMDiffOn
      (fun p hp y hy => F.whole_F_tr l i p (hKin_sub_int hp) ⟨y, hy⟩)
  refine ((hfin_in.image Prod.snd).preimage Subtype.val_injective.injOn).subset ?_
  rintro w ⟨p, hp, hEq⟩
  have hpK : p ∈ K_in := by
    refine ⟨parabLensInt2D_subset_parabLens2D hp, fun hth => ?_⟩
    obtain ⟨q, hq, hd⟩ := Metric.mem_thickening_iff.mp hth
    have hlift_th : swarmW04LensLift p ∈ Metric.thickening ρ_s parabLensBdry4D := by
      refine Metric.mem_thickening_iff.mpr ⟨swarmW04LensLift q, ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
      have hdist_eq : dist (swarmW04LensLift p) (swarmW04LensLift q) = dist p q := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖swarmW04LensLift p - swarmW04LensLift q‖ ^ 2 = ‖p - q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [swarmW04LensLift, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (swarmW04LensLift p - swarmW04LensLift q), norm_nonneg (p - q)]
      rwa [hdist_eq]
    have hW_eq : W.wCore p = F.Φ_col l (topTwistDiffeo W.m (swarmW04LensLift p)) :=
      W.eq_topTwist_near_bdry _ (Metric.thickening_mono (min_le_right _ _) _ hlift_th)
    have htw_cl : topTwistDiffeo W.m (swarmW04LensLift p) ∈
        Metric.thickening (F.ρ_cl l) parabLensBdry4D :=
      Metric.thickening_mono (min_le_left _ _) _
        (htw_maps ⟨_, Metric.thickening_mono (min_le_left _ _) _ hlift_th, rfl⟩)
    have hobs : F.Φ_col l (topTwistDiffeo W.m (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
      rw [← hW_eq, hEq]; exact Or.inr (mem_iUnion.mpr ⟨i, w, rfl⟩)
    have hsh := (swarmW04G_topTwistDiffeo_mem_sheets_iff W.m
      (htw_inv _ (Metric.thickening_mono (min_le_left _ _) _ hlift_th))).mp
      ((F.clean_sheets l _ htw_cl).mp hobs)
    rcases hsh with ⟨qF, hqF⟩ | ⟨qG, hqG⟩
    · have h1 : qF 0 = p 0 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun v : Euc4 => v 1) hqF
      have h2 : qF 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun v : Euc4 => v 2) hqF
      rw [h1] at h2; linarith [hp.2.1]
    · have h1 : qG 1 = p 0 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun v : Euc4 => v 1) hqG
      have h2 : 1 - qG 1 ^ 2 = p 1 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun v : Euc4 => v 2) hqG
      rw [h1] at h2; linarith [hp.2.2]
  exact ⟨(p, w.1), ⟨hpK, w.2, hEq.trans (discCoreMap4D_eq_core (A.F i) w).symm⟩, rfl⟩

/-- Complete band-collar setup for a whole-interior arc-avoiding Whitney family `F`, with arbitrary
positive upper cap `r_cap` on `r_e k`. Packages `r_e`, `collarExt`, `outerCollar`, `toCollarData`,
tightened strip-box margins `δ_box`, and the pre-tubed inner discs `D₀ k` with all pre-tubing
clearances. -/
structure SwarmW04HBandCollarSetup {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04HBandWholeFamily A) where
  r_e : F.D.κ → ℝ
  collarExt : F.D.κ → Euc4 → M
  b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F)
  b_W_K : F.D.κ → FramedDiskBoundary M K
  outerCollar : ∀ k, OuterWhitneyCollar4D (b_W k) (b_W_K k)
  hr_e_pos : ∀ k, 0 < r_e k
  hr_e_le : ∀ k, r_e k ≤ 1 / 4
  hr_e_ρ : ∀ k, r_e k < F.ρ_c k / 4
  hr_e_margin : ∀ k (side : Bool), r_e k < F.D.stripMargin k side / 2
  hce_def : ∀ k z, collarExt k z = F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed (r_e k) z))
  hce_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (collarExt k) close2CollarDomain
  hce_bij : ∀ k, ∀ z ∈ close2CollarDomain,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z)
  hce_inj : ∀ k, Set.InjOn (collarExt k) close2CollarDomain
  hce_subN : ∀ k, collarExt k '' close2CollarDomain ⊆ interior (F.N k)
  hce_obs : ∀ k, ∀ z ∈ close2CollarDomain,
    collarExt k z ∈ stage3WhitneyObstacle P A.F ↔
      close2CollarEmbed (r_e k) z ∈ Set.range parabSheetF ∪ Set.range parabSheetG
  hce_eq : ∀ k (p : outerCollarAnnulus), collarExt k (handleToEuc4 p.1) = (outerCollar k).collarMap p
  hpair : ∀ k (s : Bool), (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
    (outerCollar k).collarMap '' outerCollarClosedHalf
  hr_e_top : ∀ k, r_e k ≤ (F.W k).r_top
  hce_eq_W : ∀ k, ∀ z ∈ close2CollarDomain, collarExt k z = (F.W k).Ψ_W (close2CollarEmbed (r_e k) z)
  -- Pre-tubed inner discs `D₀ k` on `b₀ k` (same map as `b_W k`, obstacle `K`):
  b₀ : F.D.κ → FramedDiskBoundary M K
  b₀_map_eq : ∀ k p, (b₀ k).map p = (b_W k).map p
  D₀ : ∀ k, CInfFramedDisc (b₀ k)
  D₀_ext_eq : ∀ k z, (D₀ k).extMap z = (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) z)
  D₀_range_W : ∀ k, Set.range (D₀ k).framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D
  D₀_disj_bdy : ∀ k, Disjoint (Set.range (D₀ k).framing) (⋃ i, Set.range (P.boundary i).map)
  D₀_GP0 : ∀ k, SwarmW04EDiscGP0 A (D₀ k)
  -- Exact collar match & obstacle/band clearances on `{13/32 ≤ ‖u‖ ≤ 1}`:
  D₀_collar_match : ∀ k (p : StandardHandle), (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p = collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)))
  D₀_ext_collar_match : ∀ k (u v : Euc 2), (3 / 8 : ℝ) < ‖u‖ → ‖u‖ < 17 / 16 → ‖v‖ < 17 / 16 →
    (D₀ k).extMap (euc2ProdToEuc4 (u, v)) = collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • u, v))
  D₀_dp_central : ∀ k (z₁ z₂ : ClosedD2), z₁ ≠ z₂ → (D₀ k).core z₁ = (D₀ k).core z₂ →
    ‖(z₁ : Euc 2)‖ < 13 / 32 ∧ ‖(z₂ : Euc 2)‖ < 13 / 32
  D₀_hitF_central : ∀ k (z : ClosedD2) (i : ι) (w : ClosedD2),
    (D₀ k).core z = (A.F i).core w → ‖(z : Euc 2)‖ < 13 / 32
  D₀_hitG_central : ∀ k (z : ClosedD2) (i : ι) (u : SphereS2),
    (D₀ k).core z = (A.G i).core u → ‖(z : Euc 2)‖ < 13 / 32
  D₀_own_clear : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 13 / 32 →
    (D₀ k).core x ∉ collarExt k '' swarmW04HBandCollarCompact
  D₀_foreign_clear : ∀ k l, k ≠ l → ∀ (x : ClosedD2),
    (D₀ k).core x ∉ collarExt l '' swarmW04HBandCollarCompact
  -- Tightened strip boxes `Box(k, side)` containing all collar preimages on `A.F i`,
  -- strictly avoiding all `F'`-hits of `D₀ l` and `A.dualPreimage i`:
  δ_box : F.D.κ → Bool → ℝ
  δ_box_pos : ∀ k side, 0 < δ_box k side
  δ_box_lt_margin : ∀ k side, δ_box k side < F.D.stripMargin k side / 2
  collar_core_in_box : ∀ (i : ι) (u : ClosedD2) (k : F.D.κ),
    (A.F i).core u ∈ collarExt k '' swarmW04HBandCollarCompact →
      ∃ side : Bool, pairArcIndex A F.D.pair (k, side) = i ∧
        (F.D.stripMap k side).symm u.1 ∈ swarmW04HBandStripBox F.D k side (δ_box k side)
  D₀_avoid_box : ∀ (k l : F.D.κ) (side : Bool) (z : ClosedD2) (u : ClosedD2),
    (F.D.stripMap l side).symm u.1 ∈ swarmW04HBandStripBox F.D l side (δ_box l side) →
      (D₀ k).core z ≠ (A.F (pairArcIndex A F.D.pair (l, side))).core u
  dual_avoid_box : ∀ (l : F.D.κ) (side : Bool),
    (F.D.stripMap l side).symm (A.dualPreimage (pairArcIndex A F.D.pair (l, side)) : Euc 2) ∉
      swarmW04HBandStripBox F.D l side (δ_box l side)

/-- Direct zero-transport view of `SwarmW04HBandCollarSetup` as `04H_ThinF`'s `SwarmW04HCollarData A`
(preserving `.D`, `.N`, `.b_W`, `.outerCollar`, `.collarExt`, `.r_e` definitionally!). -/
def SwarmW04HBandCollarSetup.toCollarData {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) :
    SwarmW04HCollarData A :=
  SwarmW04HCollarData.ofWholeFamily F.toSwarmW04GWholeFamily
    B.r_e B.collarExt B.b_W B.b_W_K B.outerCollar
    B.hr_e_pos B.hr_e_le B.hr_e_ρ B.hr_e_margin B.hce_def B.hce_sm B.hce_bij B.hce_inj
    B.hce_subN B.hce_obs B.hce_eq B.hpair

private lemma swarmW04HBand_parabLensBdry4D_image_subset {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04HBandWholeFamily A) (k : F.D.κ) :
    F.Φ_col k '' parabLensBdry4D ⊆ F.D.image k := by
  rintro _ ⟨z, ⟨hz0, hz3, hz1, hpar⟩, rfl⟩
  let t : unitInterval := ⟨(z 1 + 1) / 2, by
    have ⟨hlo, hhi⟩ := abs_le.mp hz1
    constructor <;> linarith⟩
  have hsv : -1 + 2 * (t : ℝ) = z 1 := by dsimp only [t]; ring
  rcases hpar with hFpar | hGpar
  · left
    refine ⟨t, ?_⟩
    have hz_eq : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
      ext i; fin_cases i
      · exact hz0
      · rfl
      · exact hFpar
      · exact hz3
    rw [hz_eq, F.Φ_F k (z 1) 0 (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
    unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
      stage3StripBaseLift
    have hz4 : (WithLp.toLp 2 ![z 1, (0 : ℝ), 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![z 1, (0 : ℝ)], 0) := by
      ext j; fin_cases j <;> rfl
    rw [hz4]
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hbase : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)])) =
        (F.D.sideParam k true t : Euc 2) := by
      change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
        (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)]))) =
        F.D.stripMap k true (stripLine (F.D.stripY k true) t)
      congr 1; cases F.orient k <;>
        (ext j; fin_cases j <;> simp [flipEuc2, stage3ArcAffine, stripLine, t]; ring)
    have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)])), 0) =
        handleToEuc4 (F.D.sideParam k true t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [hbase]; rfl
    rw [harg, (A.F (F.D.pair k).firstDisc).extMap_eq]
    rfl
  · right
    refine ⟨t, ?_⟩
    have hz_eq : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
      ext i; fin_cases i
      · exact hz0
      · rfl
      · exact hGpar
      · exact hz3
    rw [hz_eq, F.Φ_G k 0 (z 1) (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
    unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
    have hz4 : (WithLp.toLp 2 ![(0 : ℝ), z 1, 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), z 1], 0) := by
      ext j; fin_cases j <;> rfl
    rw [hz4]
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hbase : F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), z 1]) =
        (F.D.sideParam k false t : Euc 2) := by
      change F.D.stripMap k false (stage3ArcAffine (F.D.stripY k false) true (WithLp.toLp 2 ![(0 : ℝ), z 1])) =
        F.D.stripMap k false (stripLine (F.D.stripY k false) t)
      congr 1; ext j; fin_cases j <;> simp [stage3ArcAffine, stripLine, t]; ring
    have harg : euc2ProdToEuc4 (F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), z 1]), 0) =
        handleToEuc4 (F.D.sideParam k false t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [hbase]; rfl
    rw [harg, (A.F (F.D.pair k).secondDisc).extMap_eq]
    rfl

private lemma swarmW04HBand_topTwistDiffeo_fixes_bdry (m : ℤ) {z : Euc4} (hz : z ∈ parabLensBdry4D) :
    topTwistDiffeo m z = z := by
  rcases hz.2.2.2 with hF | hG
  · have hEq : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
      ext i; fin_cases i
      · exact hz.1
      · rfl
      · exact hF
      · exact hz.2.1
    rw [hEq, topTwistDiffeo_fixes_parabSheetF]
  · have hEq : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
      ext i; fin_cases i
      · exact hz.1
      · rfl
      · exact hG
      · exact hz.2.1
    rw [hEq, topTwistDiffeo_fixes_parabSheetG]

private lemma swarmW04HBand_exists_boxMargin {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04HBandWholeFamily A) (k : F.D.κ) (side : Bool) :
    ∃ δ_b : ℝ, 0 < δ_b ∧ δ_b < F.D.stripMargin k side / 2 ∧
      (∀ (l : F.D.κ) (p : Euc 2), p ∈ parabLensInt2D → ∀ u : ClosedD2,
        (F.D.stripMap k side).symm u.1 ∈ swarmW04HBandStripBox F.D k side δ_b →
        (F.W l).wCore p ≠ (A.F (pairArcIndex A F.D.pair (k, side))).core u) ∧
      (F.D.stripMap k side).symm (A.dualPreimage (pairArcIndex A F.D.pair (k, side)) : Euc 2) ∉
        swarmW04HBandStripBox F.D k side δ_b := by
  classical
  let i : ι := pairArcIndex A F.D.pair (k, side)
  let L_disc : Set F.D.κ :=
    {l | ((F.W l).Ψ_W '' Metric.thickening (F.W l).r_W parabLens4D ∩ Set.range (A.F i).framing).Nonempty}
  have hLfin : L_disc.Finite :=
    F.W_lf.finite_nonempty_inter_compact (swarmW04E_isCompact_range_disc (A.F i))
  let Hits : Set ClosedD2 :=
    ⋃ l ∈ L_disc, {w : ClosedD2 | ∃ p ∈ parabLensInt2D, (F.W l).wCore p = (A.F i).core w}
  have hHits_fin : Hits.Finite :=
    hLfin.biUnion fun l _ => swarmW04HBand_finite_intLens_hits F l i
  let P_bad : Set (Euc 2) :=
    (F.D.stripMap k side).symm '' ((Subtype.val '' Hits) ∪ {(A.dualPreimage i : Euc 2)})
  have hPbad_fin : P_bad.Finite :=
    ((hHits_fin.image _).union (Set.finite_singleton _)).image _
  let Seg : Set (Euc 2) := (fun t : unitInterval => stripLine (F.D.stripY k side) t) '' Set.univ
  have hSeg_cpt : IsCompact Seg := by
    refine isCompact_univ.image ?_
    unfold stripLine
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const.add (continuous_subtype_val.div_const 2)
    · exact continuous_const
  have hSeg_sub : Seg ⊆ P_badᶜ := by
    rintro _ ⟨t, -, rfl⟩ ⟨v, hv, hEq⟩
    have hv_eq : F.D.stripMap k side (stripLine (F.D.stripY k side) t) = v := by
      dsimp only at hEq; rw [← hEq]; exact (F.D.stripMap k side).apply_symm_apply v
    rcases hv with ⟨u, hu, rfl⟩ | hdual
    · obtain ⟨l, -, p, hp, hW⟩ := mem_iUnion₂.mp hu
      have hu_eq : u = F.D.sideParam k side t := Subtype.ext hv_eq.symm
      rw [hu_eq] at hW
      have himg : (F.W l).wCore p ∈ F.D.image k := by
        rw [hW]; cases side
        · exact Or.inr ⟨t, rfl⟩
        · exact Or.inl ⟨t, rfl⟩
      exact F.whole_avoid_arcs l k p hp himg
    · rw [Set.mem_singleton_iff] at hdual
      exact F.D.sideParam_avoid_dual k side t (Subtype.ext (hv_eq.trans hdual))
  obtain ⟨η, hη0, hηsub⟩ :=
    hSeg_cpt.exists_thickening_subset_open hPbad_fin.isClosed.isOpen_compl hSeg_sub
  let δ_b : ℝ := min (η / 2) (F.D.stripMargin k side / 4)
  have hδb0 : 0 < δ_b := lt_min (by positivity) (by linarith [F.D.stripMargin_pos k side])
  have hδb_lt : δ_b < F.D.stripMargin k side / 2 := by
    have hle : δ_b ≤ F.D.stripMargin k side / 4 := min_le_right _ _
    linarith [F.D.stripMargin_pos k side]
  have hBox_sub : swarmW04HBandStripBox F.D k side δ_b ⊆ Metric.thickening η Seg := by
    intro w ⟨hw0, hw1⟩
    let x0 : ℝ := max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) (w 0))
    have hx0_lo : -(1 / 4 : ℝ) ≤ x0 := le_max_left _ _
    have hx0_hi : x0 ≤ 1 / 4 := max_le (by norm_num) (min_le_left _ _)
    let t : unitInterval := ⟨2 * (x0 + 1 / 4), ⟨by linarith, by linarith⟩⟩
    have hqt : stripLine (F.D.stripY k side) t = WithLp.toLp 2 ![x0, F.D.stripY k side] := by
      ext j; fin_cases j
      · change -(1 / 4 : ℝ) + (2 * (x0 + 1 / 4)) / 2 = x0; ring
      · rfl
    have hdx : |w 0 - x0| ≤ δ_b := by
      have ⟨hlo, hhi⟩ := abs_le.mp hw0
      dsimp only [x0]
      rcases le_total (w 0) (1 / 4 : ℝ) with h1 | h1
      · rw [min_eq_right h1]
        rcases le_total (-(1 / 4 : ℝ)) (w 0) with h2 | h2
        · rw [max_eq_right h2, sub_self, abs_zero]; exact hδb0.le
        · rw [max_eq_left h2, abs_le]; constructor <;> linarith
      · rw [min_eq_left h1, max_eq_right (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4), abs_le]
        constructor <;> linarith
    refine Metric.mem_thickening_iff.mpr ⟨stripLine (F.D.stripY k side) t, ⟨t, trivial, rfl⟩, ?_⟩
    rw [hqt, dist_eq_norm]
    have hsq : ‖w - WithLp.toLp 2 ![x0, F.D.stripY k side]‖ ^ 2 ≤ 2 * δ_b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h1 : |w 0 - x0| ^ 2 ≤ δ_b ^ 2 := by nlinarith [abs_nonneg (w 0 - x0), hdx]
      have h2 : |w 1 - F.D.stripY k side| ^ 2 ≤ δ_b ^ 2 := by
        nlinarith [abs_nonneg (w 1 - F.D.stripY k side), hw1]
      rw [sq_abs] at h1 h2; linarith
    have hδb_η : δ_b ≤ η / 2 := min_le_left _ _
    nlinarith [norm_nonneg (w - WithLp.toLp 2 ![x0, F.D.stripY k side]), hη0, hδb0]
  refine ⟨δ_b, hδb0, hδb_lt, ?_, ?_⟩
  · intro l p hp u hu hEq
    have hlL : l ∈ L_disc :=
      ⟨(F.W l).wCore p,
        ⟨swarmW04LensLift p, Metric.self_subset_thickening (F.W l).hrW_pos _
          ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩, rfl⟩,
        hEq ▸ (A.F i).range_core_subset ⟨u, rfl⟩⟩
    exact hηsub (hBox_sub hu) ⟨u.1, Or.inl ⟨u, mem_iUnion₂.mpr ⟨l, hlL, p, hp, hEq⟩, rfl⟩, rfl⟩
  · intro hmem
    exact hηsub (hBox_sub hmem) ⟨(A.dualPreimage i : Euc 2), Or.inr rfl, rfl⟩

set_option maxHeartbeats 1200000 in
private lemma swarmW04HBand_exists_pairCollarAndD0 {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04HBandWholeFamily A) (r_cap : F.D.κ → ℝ) (hr_cap : ∀ k, 0 < r_cap k)
    (δ_box : F.D.κ → Bool → ℝ) (hδbox_pos : ∀ k side, 0 < δ_box k side)
    (k : F.D.κ) :
    ∃ (r_e : ℝ) (collarExt : Euc4 → M)
      (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (b_W_K : FramedDiskBoundary M K)
      (outerCollar : OuterWhitneyCollar4D b_W b_W_K)
      (b₀ : FramedDiskBoundary M K) (D₀ : CInfFramedDisc b₀),
      0 < r_e ∧ r_e ≤ r_cap k ∧ r_e ≤ 1 / 4 ∧ r_e < F.ρ_c k / 4 ∧
      (∀ side : Bool, r_e < F.D.stripMargin k side / 2) ∧
      (∀ side : Bool, r_e < δ_box k side) ∧
      r_e ≤ (F.W k).r_top ∧
      (∀ z, collarExt z = F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed r_e z))) ∧
      (∀ z ∈ close2CollarDomain, collarExt z = (F.W k).Ψ_W (close2CollarEmbed r_e z)) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain ∧
      (∀ z ∈ close2CollarDomain,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt z) ∘ collarExt) z)) ∧
      Set.InjOn collarExt close2CollarDomain ∧
      collarExt '' close2CollarDomain ⊆ interior (F.N k) ∧
      (∀ z ∈ close2CollarDomain,
        collarExt z ∈ stage3WhitneyObstacle P A.F ↔
          close2CollarEmbed r_e z ∈ Set.range parabSheetF ∪ Set.range parabSheetG) ∧
      (∀ p : outerCollarAnnulus, collarExt (handleToEuc4 p.1) = outerCollar.collarMap p) ∧
      (∀ s : Bool, (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
        outerCollar.collarMap '' outerCollarClosedHalf) ∧
      (∀ p, b₀.map p = b_W.map p) ∧
      (∀ z, D₀.extMap z = (F.W k).Ψ_W (swarmW04GHandleMap r_e z)) ∧
      Set.range D₀.framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∧
      Disjoint (Set.range D₀.framing) (⋃ i, Set.range (P.boundary i).map) ∧
      SwarmW04EDiscGP0 A D₀ ∧
      (∀ (p : StandardHandle), (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D₀.framing p = collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)))) ∧
      (∀ (u v : Euc 2), (3 / 8 : ℝ) < ‖u‖ → ‖u‖ < 17 / 16 → ‖v‖ < 17 / 16 →
        D₀.extMap (euc2ProdToEuc4 (u, v)) = collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • u, v))) ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
        ‖(z₁ : Euc 2)‖ < 13 / 32 ∧ ‖(z₂ : Euc 2)‖ < 13 / 32) ∧
      (∀ (z : ClosedD2) (i : ι) (w : ClosedD2), D₀.core z = (A.F i).core w → ‖(z : Euc 2)‖ < 13 / 32) ∧
      (∀ (z : ClosedD2) (i : ι) (u : SphereS2), D₀.core z = (A.G i).core u → ‖(z : Euc 2)‖ < 13 / 32) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 13 / 32 → D₀.core x ∉ collarExt '' swarmW04HBandCollarCompact) ∧
      (∀ l : F.D.κ, l ≠ k → ∀ p ∈ parabLens2D, (F.W l).wCore p ∉ collarExt '' swarmW04HBandCollarCompact) := by
    classical
    have hcD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcS2 : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcAtt : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
    have hcCol : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    let Φ := F.Φ_col k
    let W := F.W k
    have hρlim0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
    have hρlim_lt : min (F.ρ_cl k) (1 / 8) < 1 / 4 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, htw_inv, htw_inj⟩ :=
      topTwistDiffeo_inv_on_thickening W.m hρlim0 hρlim_lt
    have hρ'_lt4 : ρ'_top < 1 / 4 := lt_of_le_of_lt (hρ'_le.trans (min_le_right _ _)) (by norm_num)
    have htw_sub_cl : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
        (Metric.thickening (F.ρ_cl k) parabLensBdry4D) := fun y hy =>
      Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨y, hy, rfl⟩)
    have htw_sub_ρc : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
        (Metric.thickening (F.ρ_c k) parabLensBdry4D) := fun y hy =>
      Metric.thickening_mono (F.ρ_cl_le k) _ (htw_sub_cl hy)
    have hΦtw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ topTwistDiffeo W.m)
        (Metric.thickening ρ'_top parabLensBdry4D) :=
      (F.Φ_smooth k).comp (topTwistDiffeo_contDiffOn W.m hρ'_lt4).contMDiffOn htw_sub_ρc
    have hΦtw_inj : Set.InjOn (Φ ∘ topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D) :=
      fun z₁ hz₁ z₂ hz₂ hEq =>
        htw_inj hz₁ hz₂ (F.Φ_inj k (htw_sub_ρc hz₁) (htw_sub_ρc hz₂) hEq)
    have hΦtw_bij : ∀ y ∈ Metric.thickening ρ'_top parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ topTwistDiffeo W.m) y) ∘
          (Φ ∘ topTwistDiffeo W.m)) y) := fun y hy =>
      swarmW04HBand_bij_comp_euc4 Metric.isOpen_thickening Metric.isOpen_thickening
        (F.Φ_smooth k) (topTwistDiffeo_contDiffOn W.m hρ'_lt4) htw_sub_ρc (F.Φ_bij k)
        (fun w hw => topTwistDiffeo_bijective_fderiv W.m hρ'_lt4 hw) hy
    -- Margin 1: `δ_dp`
    obtain ⟨δ_dp, hδ_dp_pos, hδ_dp⟩ := swarmW04G_exists_dp_margin W
    -- Margin 2: `δ_own` separating `W.wCore '' K_in` from `Φ ∘ topTwistDiffeo W.m '' thickening δ_own`
    let ρ_0 : ℝ := min ρ'_top W.r_top
    have hρ0_pos : 0 < ρ_0 := lt_min hρ'_pos W.hrtop_pos
    let K_in : Set (Euc 2) := parabLens2D \ Metric.thickening (ρ_0 / 2) parabLensBdry2D
    have hKin_cpt : IsCompact K_in := isCompact_parabLens2D.diff Metric.isOpen_thickening
    have hKin_sub_int : K_in ⊆ parabLensInt2D := by
      intro p ⟨hp, hnot⟩
      have hnb : p ∉ parabLensBdry2D := fun hb => hnot (Metric.self_subset_thickening (by positivity) _ hb)
      have hlt1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun h1 => by
        have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
        have hp1 : p 1 = 0 := by linarith [hp.2.1, hp.2.2]
        exact hnb ⟨hp.1, Or.inl (by linarith)⟩
      exact ⟨hlt1, lt_of_le_of_ne hp.2.1 fun h => hnb ⟨hp.1, Or.inl h.symm⟩,
        lt_of_le_of_ne hp.2.2 fun h => hnb ⟨hp.1, Or.inr h⟩⟩
    have hKin_img_cpt : IsCompact (W.wCore '' K_in) := by
      refine hKin_cpt.image_of_continuousOn ((swarmW04_wCore_contMDiffOn W).continuousOn.mono fun p hp => ?_)
      exact Metric.self_subset_thickening W.hrW_pos _
        ⟨rfl, rfl, (hKin_sub_int hp).1.le, (hKin_sub_int hp).2.1.le, (hKin_sub_int hp).2.2.le⟩
    have hUown_open : IsOpen (Metric.thickening ρ'_top parabLensBdry4D ∩
        (Φ ∘ topTwistDiffeo W.m) ⁻¹' (W.wCore '' K_in)ᶜ) :=
      hΦtw_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKin_img_cpt.isClosed.isOpen_compl
    have hBdry_sub_own : parabLensBdry4D ⊆ Metric.thickening ρ'_top parabLensBdry4D ∩
        (Φ ∘ topTwistDiffeo W.m) ⁻¹' (W.wCore '' K_in)ᶜ := by
      intro z hz
      refine ⟨Metric.self_subset_thickening hρ'_pos _ hz, ?_⟩
      rintro ⟨p, hpK, hEq⟩
      change W.wCore p = Φ (topTwistDiffeo W.m z) at hEq
      rw [swarmW04HBand_topTwistDiffeo_fixes_bdry W.m hz] at hEq
      exact F.whole_avoid_arcs k k p (hKin_sub_int hpK)
        (swarmW04HBand_parabLensBdry4D_image_subset F k ⟨z, hz, hEq.symm⟩)
    obtain ⟨δ_own, hδ_own_pos, hδ_own_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open hUown_open hBdry_sub_own
    -- Margin 3: `δ_for` separating foreign cores `(F.W l).wCore '' parabLens2D` (`l ≠ k`) from collar
    let L_for : Set F.D.κ :=
      {l | l ≠ k ∧ ((F.W l).Ψ_W '' Metric.thickening (F.W l).r_W parabLens4D ∩ F.N k).Nonempty}
    have hLfor_fin : L_for.Finite :=
      (F.W_lf.finite_nonempty_inter_compact (F.N_compact k)).subset fun _ h => h.2
    let K_for : Set M := ⋃ l ∈ L_for, (F.W l).wCore '' parabLens2D
    have hKfor_cpt : IsCompact K_for := hLfor_fin.isCompact_biUnion fun l _ =>
      isCompact_parabLens2D.image_of_continuousOn
        ((swarmW04_wCore_contMDiffOn (F.W l)).continuousOn.mono fun p hp =>
          Metric.self_subset_thickening (F.W l).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
    have hUfor_open : IsOpen (Metric.thickening ρ'_top parabLensBdry4D ∩
        (Φ ∘ topTwistDiffeo W.m) ⁻¹' K_forᶜ) :=
      hΦtw_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKfor_cpt.isClosed.isOpen_compl
    have hBdry_sub_for : parabLensBdry4D ⊆ Metric.thickening ρ'_top parabLensBdry4D ∩
        (Φ ∘ topTwistDiffeo W.m) ⁻¹' K_forᶜ := by
      intro z hz
      refine ⟨Metric.self_subset_thickening hρ'_pos _ hz, ?_⟩
      intro hmem
      obtain ⟨l, ⟨hlk, -⟩, p, hp, hEq⟩ := mem_iUnion₂.mp hmem
      change (F.W l).wCore p = Φ (topTwistDiffeo W.m z) at hEq
      rw [swarmW04HBand_topTwistDiffeo_fixes_bdry W.m hz] at hEq
      by_cases hpI : p ∈ parabLensInt2D
      · exact F.whole_avoid_arcs l k p hpI
          (swarmW04HBand_parabLensBdry4D_image_subset F k ⟨z, hz, hEq.symm⟩)
      · have hpB : p ∈ parabLensBdry2D := by
          refine ⟨hp.1, ?_⟩
          by_contra hnot; push Not at hnot
          have h1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun h => by
            have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
            exact hnot.1 (by linarith [hp.2.1, hp.2.2])
          exact hpI ⟨h1, lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hp.2.2 hnot.2⟩
        have hlift_b : swarmW04LensLift p ∈ parabLensBdry4D := ⟨rfl, rfl, hpB.1, hpB.2⟩
        have hWl_eq : (F.W l).wCore p = F.Φ_col l (swarmW04LensLift p) := by
          change (F.W l).Ψ_W (swarmW04LensLift p) = _
          rw [(F.W l).eq_topTwist_near_bdry _ (Metric.self_subset_thickening (F.W l).hrtop_pos _ hlift_b),
            swarmW04HBand_topTwistDiffeo_fixes_bdry (F.W l).m hlift_b]
        have hNl : (F.W l).wCore p ∈ F.N l := by
          rw [hWl_eq]
          exact interior_subset (F.Φ_sub l ⟨_, Metric.self_subset_thickening (F.ρ_c_pos l) _ hlift_b, rfl⟩)
        have hNk : (F.W l).wCore p ∈ F.N k := by
          rw [hEq]
          exact interior_subset (F.Φ_sub k ⟨_, Metric.self_subset_thickening (F.ρ_c_pos k) _ hz, rfl⟩)
        exact Set.disjoint_left.mp (F.N_pw hlk) hNl hNk
    obtain ⟨δ_for, hδ_for_pos, hδ_for_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open hUfor_open hBdry_sub_for
    -- Choose `r_e` below ALL bounds!
    let r_e : ℝ :=
      min (min (r_cap k) (min (δ_dp / 2) (min (ρ_0 / 2) (min δ_own δ_for))))
        (min (min (δ_box k true / 2) (δ_box k false / 2))
          (min (F.ρ_c k / 8) (min (F.D.stripMargin k true / 4)
            (min (F.D.stripMargin k false / 4) (min (ρ'_top / 2) (min (W.r_top / 2) (1 / 4)))))))
    have hr_e0 : 0 < r_e :=
      lt_min (lt_min (hr_cap k) (lt_min (by positivity) (lt_min (by positivity) (lt_min hδ_own_pos hδ_for_pos))))
        (lt_min (lt_min (by linarith [hδbox_pos k true]) (by linarith [hδbox_pos k false]))
          (lt_min (by linarith [F.ρ_c_pos k])
            (lt_min (by linarith [F.D.stripMargin_pos k true])
              (lt_min (by linarith [F.D.stripMargin_pos k false])
                (lt_min (by positivity) (lt_min (by linarith [W.hrtop_pos]) (by norm_num)))))))
    have hr_cap_le : r_e ≤ r_cap k := (min_le_left _ _).trans (min_le_left _ _)
    have hr_dp_le : r_e ≤ δ_dp / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_ρ0_le : r_e ≤ ρ_0 / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_own_le : r_e ≤ δ_own :=
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hr_for_le : r_e ≤ δ_for :=
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hr_box_lt : ∀ side : Bool, r_e < δ_box k side := fun side => by
      cases side
      · have hle : r_e ≤ δ_box k false / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith [hδbox_pos k false]
      · have hle : r_e ≤ δ_box k true / 2 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        linarith [hδbox_pos k true]
    have hr_ρc : r_e < F.ρ_c k / 4 := by
      have hle : r_e ≤ F.ρ_c k / 8 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [F.ρ_c_pos k]
    have hr_margin : ∀ side : Bool, r_e < F.D.stripMargin k side / 2 := fun side => by
      cases side
      · have hle : r_e ≤ F.D.stripMargin k false / 4 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
        linarith [F.D.stripMargin_pos k false]
      · have hle : r_e ≤ F.D.stripMargin k true / 4 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith [F.D.stripMargin_pos k true]
    have hr_ρ' : r_e ≤ ρ'_top := by
      have hle : r_e ≤ ρ'_top / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      linarith
    have hr_top : r_e ≤ W.r_top := by
      have hle : r_e ≤ W.r_top / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
      linarith [W.hrtop_pos]
    have hr_e4 : r_e ≤ 1 / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    have hr_e_W : r_e ≤ W.r_W := hr_top.trans W.hrtop_le
    -- Build `collarExt`, `b_W`, `b_W_K`, `outerCollar`
    let collarExt : Euc4 → M := fun z => Φ (topTwistDiffeo W.m (close2CollarEmbed r_e z))
    have hce_th : Set.MapsTo (close2CollarEmbed r_e) close2CollarDomain
        (Metric.thickening ρ'_top parabLensBdry4D) := fun z hz =>
      Metric.thickening_mono hr_ρ' _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz)
    have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain :=
      hΦtw_sm.comp (contDiff_close2CollarEmbed hr_e0 hr_e4).contMDiff.contMDiffOn hce_th
    have hce_bij : ∀ z ∈ close2CollarDomain,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt z) ∘ collarExt) z) := fun z hz =>
      swarmW04HBand_bij_comp_euc4 isOpen_close2CollarDomain Metric.isOpen_thickening
        hΦtw_sm (contDiff_close2CollarEmbed hr_e0 hr_e4).contDiffOn hce_th hΦtw_bij
        (fun w _ => bijective_fderiv_close2CollarEmbed hr_e0 hr_e4 w) hz
    have hce_inj : Set.InjOn collarExt close2CollarDomain := fun z₁ hz₁ z₂ hz₂ hEq =>
      injective_close2CollarEmbed hr_e0 hr_e4 (hΦtw_inj (hce_th hz₁) (hce_th hz₂) hEq)
    have hce_sub_N : collarExt '' close2CollarDomain ⊆ interior (F.N k) := by
      rintro _ ⟨z, hz, rfl⟩
      exact F.Φ_sub k ⟨topTwistDiffeo W.m (close2CollarEmbed r_e z), htw_sub_ρc (hce_th hz), rfl⟩
    have hce_eq_W : ∀ z ∈ close2CollarDomain, collarExt z = W.Ψ_W (close2CollarEmbed r_e z) :=
      fun z hz =>
        (W.eq_topTwist_near_bdry (close2CollarEmbed r_e z)
          (Metric.thickening_mono hr_top _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz))).symm
    have hce_obs_iff : ∀ z ∈ close2CollarDomain,
        collarExt z ∈ stage3WhitneyObstacle P A.F ↔
          close2CollarEmbed r_e z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := fun z hz => by
      change Φ (topTwistDiffeo W.m (close2CollarEmbed r_e z)) ∈ stage3WhitneyObstacle P A.F ↔ _
      rw [F.clean_sheets k _ (htw_sub_cl (hce_th hz)),
        swarmW04G_topTwistDiffeo_mem_sheets_iff W.m (htw_inv _ (hce_th hz))]
    have hAtt_sub_dom : ∀ p : attachingRegion,
        handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
      refine ⟨?_, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_handleToEuc4]
        change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num
      · rw [euc4ToEuc2Prod_handleToEuc4]
        change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num
      · rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.1.2]
    have hAtt_full_sub_dom : ∀ p : attachingRegion, handleToEuc4 p.1 ∈ close2CollarDomain := fun p =>
      outerCollarAnnulus_mem_close2CollarDomain ⟨p.1, by
        change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
    let b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F) := {
      map := fun p => collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion =>
            collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
                mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
          refine hce_sm.continuousOn.comp_continuous ?_ hAtt_sub_dom
          have h1 : Continuous (fun p : attachingRegion => (1 / 2 : ℝ) • (p.1.1 : Euc 2)) :=
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)
          have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
          exact continuous_euc2ProdToEuc4.comp (h1.prodMk h2)
        refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
        have h1 := hce_inj (hAtt_sub_dom p₁) (hAtt_sub_dom p₂) hEq
        have h2 := isEmbedding_handleToEuc4.injective h1
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
            (congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2)
        · exact (Prod.mk.inj h2).2
      disjoint_obstacle := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hmem
        rw [hce_obs_iff _ (hAtt_sub_dom p)] at hmem
        refine close2CollarEmbed_inner_disj_sheets hr_e0 hr_e4 ?_ hmem
        rw [euc4ToEuc2Prod_handleToEuc4]
        change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num
    }
    let b_W_K : FramedDiskBoundary M K := {
      map := fun p => collarExt (handleToEuc4 p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => collarExt (handleToEuc4 p.1)) :=
          hce_sm.continuousOn.comp_continuous
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hAtt_full_sub_dom
        refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
        exact Subtype.ext (isEmbedding_handleToEuc4.injective
          (hce_inj (hAtt_full_sub_dom p₁) (hAtt_full_sub_dom p₂) hEq))
      disjoint_obstacle :=
        ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
          (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, hAtt_full_sub_dom p, rfl⟩))
    }
    obtain ⟨e_col, _, _, he_col_tgt, he_col_symm, _⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain hce_sm hce_inj hce_bij
    let outerCollar : OuterWhitneyCollar4D b_W b_W_K := {
      hK_sub := Set.subset_union_left.trans Set.subset_union_left
      collarMap := fun p => collarExt (handleToEuc4 p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) :=
          hce_sm.continuousOn.comp_continuous
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
            outerCollarAnnulus_mem_close2CollarDomain
        refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
        exact Subtype.ext (isEmbedding_handleToEuc4.injective
          (hce_inj (outerCollarAnnulus_mem_close2CollarDomain p₁)
            (outerCollarAnnulus_mem_close2CollarDomain p₂) hEq))
      isOpen_collarInt := by
        let U_int : Set Euc4 :=
          {x : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 ∧
            ‖(euc4ToEuc2Prod x).2‖ < 1}
        have hU_open : IsOpen U_int :=
          (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
            ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
              (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
        have hU_sub : U_int ⊆ close2CollarDomain := fun x ⟨h1, h2, h3⟩ =>
          ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
        have hImg_eq : (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) ''
            {p : outerCollarAnnulus | (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧
              ‖(p.1.1 : Euc 2)‖ < 1 ∧ ‖(p.1.2 : Euc 2)‖ < 1} = e_col.symm '' U_int := by
          ext y; constructor
          · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
            have hp_mem : handleToEuc4 p.1 ∈ U_int := by
              change 1 / 4 < _ ∧ _ ∧ _; rw [euc4ToEuc2Prod_handleToEuc4]; exact ⟨h1, h2, h3⟩
            exact ⟨handleToEuc4 p.1, hp_mem, he_col_symm _ (hU_sub hp_mem)⟩
          · rintro ⟨x, hx, rfl⟩
            let p : outerCollarAnnulus :=
              ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hx.2.1.le⟩,
                ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr hx.2.2.le⟩), hx.1.le⟩
            have hpx : handleToEuc4 p.1 = x := euc2ProdToEuc4_euc4ToEuc2Prod x
            refine ⟨p, ⟨hx.1, hx.2.1, hx.2.2⟩, ?_⟩
            dsimp only; rw [hpx, he_col_symm x (hU_sub hx)]
        rw [hImg_eq]
        exact (e_col.symm.isOpen_image_iff_of_subset_source (by simpa [he_col_tgt] using hU_sub)).mpr hU_open
      seam_eq := fun _ => rfl
      outer_eq := fun _ => rfl
      disjoint_K :=
        ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
          (by rintro _ ⟨p, rfl⟩
              exact interior_subset (hce_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
    }
    have hCol_sub_N : Set.range outerCollar.collarMap ⊆ F.N k := by
      rintro _ ⟨p, rfl⟩
      exact interior_subset (hce_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
    have hPair_col : ∀ s : Bool,
        (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
          outerCollar.collarMap '' outerCollarClosedHalf := by
      intro s
      let pt : Euc4 := if s then fingerPosPt else fingerNegPt
      have hpt_dom : pt ∈ twistedWhitneyCollarDomain := by
        cases s
        · exact twistedWhitneyModel_doublePoints.2
        · exact twistedWhitneyModel_doublePoints.1
      let h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm pt)
      have h12 : (1 / 2 : ℝ) < ‖(h.1 : Euc 2)‖ := by
        have h1 : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖ := hpt_dom.2
        change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖)⁻¹ •
          (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
        exact (lt_div_iff₀ (by positivity)).2 (by linarith)
      let p : outerCollarAnnulus := ⟨h, by change (1 / 4 : ℝ) ≤ ‖(h.1 : Euc 2)‖; linarith only [h12]⟩
      refine ⟨p, h12.le, ?_⟩
      change Φ (topTwistDiffeo W.m (close2CollarEmbed r_e (handleToEuc4 h))) = _
      have hdp : close2CollarEmbed r_e (handleToEuc4 h) = mkEuc4 0 (if s then 1 else -1) 0 0 := by
        cases s
        · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).2
        · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).1
      rw [hdp, topTwistDiffeo_eq_self_of_abs_ge W.m (by cases s <;> norm_num)]
      let sval : ℝ := if s then 1 else -1
      have hpt : mkEuc4 0 sval 0 0 = parabSheetF (WithLp.toLp 2 ![sval, 0]) := by
        ext i; fin_cases i <;> cases s <;> simp [sval, parabSheetF]
      change Φ (mkEuc4 0 sval 0 0) = _
      dsimp only [Φ]
      rw [hpt, F.Φ_F k sval 0 (by cases s <;> norm_num [sval] <;> linarith [F.ρ_c_pos k])
        (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
      have hbase_eq : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
          ((F.D.sideParam k true (endParam s) : ClosedD2) : Euc 2) := by
        change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
          (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)]))) =
          F.D.stripMap k true (stripLine (F.D.stripY k true) (endParam s))
        congr 1; cases F.orient k <;> cases s <;> ext j <;> fin_cases j <;>
          simp [sval, stripLine, endParam, stage3ArcAffine, flipEuc2] <;> norm_num
      have hz : (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0] : Euc4) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![sval, (0 : ℝ)], 0) := by ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
        stage3StripBaseLift
      rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0) =
          handleToEuc4 (F.D.sideParam k true (endParam s), ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [hbase_eq]; rfl
      rw [harg, (A.F (F.D.pair k).firstDisc).extMap_eq, F.D.sideParam_end k true s]; rfl
    -- Build pre-tubed inner disc `D₀` on `b₀`
    let b₀ : FramedDiskBoundary M K :=
      ⟨b_W.map, b_W.isEmbedding,
        b_W.disjoint_obstacle.mono_right (Set.subset_union_left.trans Set.subset_union_left)⟩
    let ext : Euc4 → M := W.Ψ_W ∘ swarmW04GHandleMap r_e
    have hmem_W : ∀ z : Euc4, swarmW04GHandleMap r_e z ∈ Metric.thickening W.r_W parabLens4D :=
      fun z => Metric.thickening_mono hr_e_W _ (swarmW04G_handleMap_mem_thickening hr_e0 hr_e4 z)
    have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext := fun z =>
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
        (swarmW04G_contDiff_handleMap hr_e0 hr_e4).contMDiff.contMDiffAt
    have hext_bij : ∀ z ∈ swarmW04GHandleOmega,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ext z) ∘ ext) z) := fun z hz => by
      obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij hr_e0 hr_e4 hz
      exact swarmW04D_bij_comp
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
        (W.bij_fderiv_Ψ _ (hmem_W z)) hd hb
    have hrange_W : Set.range (fun p : StandardHandle => ext (handleToEuc4 p)) ⊆
        W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
      rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W _, rfl⟩
    have hdisj_K : Disjoint (Set.range (fun p : StandardHandle => ext (handleToEuc4 p))) K :=
      (W.disj_K.mono_right Set.subset_union_left).mono_left hrange_W
    have hdisj_bdy : Disjoint (Set.range (fun p : StandardHandle => ext (handleToEuc4 p)))
        (⋃ l, Set.range (P.boundary l).map) :=
      (W.disj_K.mono_right Set.subset_union_right).mono_left hrange_W
    have hExt_col_match : ∀ u v : Euc 2, (3 / 8 : ℝ) < ‖u‖ → ‖u‖ < 17 / 16 → ‖v‖ < 17 / 16 →
        ext (euc2ProdToEuc4 (u, v)) = collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • u, v)) := by
      intro u v hu_lo hu_hi hv_hi
      have hΩ : euc2ProdToEuc4 (u, v) ∈ swarmW04GHandleOmega := by
        refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu_hi; exact hv_hi
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • u, v) ∈ close2CollarDomain := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · linarith
      change W.Ψ_W (swarmW04GHandleMap r_e (euc2ProdToEuc4 (u, v))) = _
      rw [swarmW04G_handleMap_eq_lin hΩ]
      unfold swarmW04GHandleMapLin
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ← hce_eq_W _ hdom]
    have hagrees : ∀ p : attachingRegion, ext (handleToEuc4 p.1) = b₀.map p := fun p => by
      have hn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      exact hExt_col_match p.1.1 p.1.2 (by linarith) (by linarith) (by linarith [norm_le_one_of_closedD2 p.1.2])
    have hloc : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p,
        Set.InjOn (fun q : StandardHandle => ext (handleToEuc4 q)) U := fun p => by
      obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
        swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij
        swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
      exact ⟨handleToEuc4 ⁻¹' V,
        isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
        fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
    let D₀ : CInfFramedDisc b₀ := {
      framing := ⟨fun p => ext (handleToEuc4 p), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := hagrees
      disjoint_K := hdisj_K
      locally_injective := hloc
      extMap := ext
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl
    }
    have hD₀_core : ∀ x : ClosedD2, D₀.core x = W.wCore (swarmW04GCoreParam r_e x) := fun x => by
      change W.Ψ_W (swarmW04GHandleMap r_e (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
      rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]; rfl
    have hD₀_col_match : ∀ p : StandardHandle, (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D₀.framing p = collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) :=
      fun p hp => hExt_col_match p.1 p.2 (by linarith) (by linarith [norm_le_one_of_closedD2 p.1])
        (by linarith [norm_le_one_of_closedD2 p.2])
    -- Strict central localization `< 13/32` of double points, `F'`-hits, and `G'`-hits!
    have hD₀_dp_central : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
        ‖(z₁ : Euc 2)‖ < 13 / 32 ∧ ‖(z₂ : Euc 2)‖ < 13 / 32 := by
      have hside : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ → ‖(z₁ : Euc 2)‖ < 13 / 32 := by
        intro z₁ z₂ hne heq
        by_contra hge; push Not at hge
        rw [hD₀_core, hD₀_core] at heq
        have hne' : swarmW04GCoreParam r_e z₁.1 ≠ swarmW04GCoreParam r_e z₂.1 :=
          fun h => hne (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h))
        have h1_lens := parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z₁))
        have h2_lens := parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z₂))
        have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • (z₁ : Euc 2)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening hr_e0 hr_e4 (norm_close2RadU_quarter_ge h12)
        have hth : swarmW04GCoreParam r_e z₁.1 ∈ Metric.thickening δ_dp parabLensBdry2D :=
          Metric.thickening_mono (by linarith) _ (Metric.mem_thickening_iff.mpr ⟨q, hq, hd⟩)
        exact hδ_dp _ hth h1_lens _ h2_lens hne' heq
      intro z₁ z₂ hne heq
      exact ⟨hside z₁ z₂ hne heq, hside z₂ z₁ hne.symm heq.symm⟩
    have hD₀_hitF_central : ∀ (z : ClosedD2) (i : ι) (w : ClosedD2),
        D₀.core z = (A.F i).core w → ‖(z : Euc 2)‖ < 13 / 32 := by
      intro z i w hEq
      by_contra hge; push Not at hge
      have hcol := hD₀_col_match (z, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • (z : Euc 2), 0) ∈ close2CollarDomain :=
        swarmW04HBandCollarCompact_subset_domain
          (halfHandle_mem_bandCollarCompact (p := (z, ⟨0, mem_closedBall_self zero_le_one⟩)) hge)
      have hobs : collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • (z : Euc 2), 0)) ∈
          stage3WhitneyObstacle P A.F := by
        rw [← hcol]; change D₀.core z ∈ _; rw [hEq]; exact Or.inr (mem_iUnion.mpr ⟨i, w, rfl⟩)
      refine close2CollarEmbed_inner_disj_sheets hr_e0 hr_e4 ?_ ((hce_obs_iff _ hdom).mp hobs)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 z]
    have hD₀_hitG_central : ∀ (z : ClosedD2) (i : ι) (u : SphereS2),
        D₀.core z = (A.G i).core u → ‖(z : Euc 2)‖ < 13 / 32 := by
      intro z i u hEq
      by_contra hge; push Not at hge
      have hcol := hD₀_col_match (z, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • (z : Euc 2), 0) ∈ close2CollarDomain :=
        swarmW04HBandCollarCompact_subset_domain
          (halfHandle_mem_bandCollarCompact (p := (z, ⟨0, mem_closedBall_self zero_le_one⟩)) hge)
      have hNk : D₀.core z ∈ F.N k := by
        change D₀.framing (z, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ F.N k
        rw [hcol]; exact interior_subset (hce_sub_N ⟨_, hdom, rfl⟩)
      exact Set.disjoint_left.mp (F.N_avoid k) hNk (Or.inr (mem_iUnion.mpr ⟨i, u, hEq.symm⟩))
    -- Own clearance on `{‖x‖ < 13/32}` against `collarExt '' swarmW04HBandCollarCompact`
    have hD₀_own_clear : ∀ x : ClosedD2, ‖(x : Euc 2)‖ < 13 / 32 →
        D₀.core x ∉ collarExt '' swarmW04HBandCollarCompact := by
      intro x hx ⟨z, hzC, hzEq⟩
      set p : Euc 2 := swarmW04GCoreParam r_e x.1
      have hpI : p ∈ parabLensInt2D := swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 x)
      have hz_th_re : close2CollarEmbed r_e z ∈ Metric.thickening r_e parabLensBdry4D :=
        close2CollarEmbed_mem_thickening hr_e0 hr_e4 (swarmW04HBandCollarCompact_subset_domain hzC)
      by_cases hpK : p ∈ K_in
      · have hnot := (hδ_own_sub (Metric.thickening_mono hr_own_le _ hz_th_re)).2
        exact hnot ⟨p, hpK, (hD₀_core x).symm.trans hzEq.symm⟩
      · have hpTh : p ∈ Metric.thickening (ρ_0 / 2) parabLensBdry2D := by
          by_contra hnot; exact hpK ⟨parabLensInt2D_subset_parabLens2D hpI, hnot⟩
        obtain ⟨q, hq, hd⟩ := Metric.mem_thickening_iff.mp hpTh
        have hlift_th : swarmW04LensLift p ∈ Metric.thickening ρ_0 parabLensBdry4D := by
          refine Metric.mem_thickening_iff.mpr ⟨swarmW04LensLift q, ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
          have hdist_eq : dist (swarmW04LensLift p) (swarmW04LensLift q) = dist p q := by
            rw [dist_eq_norm, dist_eq_norm]
            have hsq : ‖swarmW04LensLift p - swarmW04LensLift q‖ ^ 2 = ‖p - q‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [swarmW04LensLift, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (swarmW04LensLift p - swarmW04LensLift q), norm_nonneg (p - q)]
          rw [hdist_eq]; linarith
        have hW_eq : D₀.core x = Φ (topTwistDiffeo W.m (swarmW04LensLift p)) := by
          rw [hD₀_core x]
          exact W.eq_topTwist_near_bdry _ (Metric.thickening_mono (min_le_right _ _) _ hlift_th)
        have hlift_eq : swarmW04LensLift p = close2CollarEmbed r_e z :=
          hΦtw_inj (Metric.thickening_mono (min_le_left _ _) _ hlift_th)
            (Metric.thickening_mono hr_ρ' _ hz_th_re) (hW_eq.symm.trans hzEq.symm)
        have hcore_embed : swarmW04LensLift p =
            close2CollarEmbed r_e (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) := by
          have h1 := swarmW04G_handleMap_core (r_e := r_e) (norm_le_one_of_closedD2 x)
          have h2 := swarmW04G_handleMap_eq_lin (r_e := r_e)
            (show euc2ProdToEuc4 (x.1, 0) ∈ swarmW04GHandleOmega by
              refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              · linarith [norm_le_one_of_closedD2 x]
              · norm_num)
          rw [← h1, h2]; unfold swarmW04GHandleMapLin; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hz_eq : euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0) = z :=
          injective_close2CollarEmbed hr_e0 hr_e4 (hcore_embed.symm.trans hlift_eq)
        have hnorm_z : ‖(euc4ToEuc2Prod z).1‖ < 13 / 64 := by
          rw [← hz_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith
        linarith [hzC.1]
    -- Foreign clearance for all `l ≠ k` and all `p ∈ parabLens2D`
    have hFor_clear : ∀ l : F.D.κ, l ≠ k → ∀ p ∈ parabLens2D,
        (F.W l).wCore p ∉ collarExt '' swarmW04HBandCollarCompact := by
      intro l hlk p hp ⟨z, hzC, hzEq⟩
      have hz_th_re : close2CollarEmbed r_e z ∈ Metric.thickening r_e parabLensBdry4D :=
        close2CollarEmbed_mem_thickening hr_e0 hr_e4 (swarmW04HBandCollarCompact_subset_domain hzC)
      have hNl_meet : ((F.W l).Ψ_W '' Metric.thickening (F.W l).r_W parabLens4D ∩ F.N k).Nonempty := by
        refine ⟨(F.W l).wCore p,
          ⟨swarmW04LensLift p, Metric.self_subset_thickening (F.W l).hrW_pos _
            ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩, ?_⟩
        rw [← hzEq]
        exact interior_subset (hce_sub_N ⟨z, swarmW04HBandCollarCompact_subset_domain hzC, rfl⟩)
      have hnot := (hδ_for_sub (Metric.thickening_mono hr_for_le _ hz_th_re)).2
      exact hnot (mem_iUnion₂.mpr ⟨l, ⟨hlk, hNl_meet⟩, p, hp, hzEq.symm⟩)
    -- Verify `SwarmW04EDiscGP0 A D₀` (same 11 fields as `04G`)
    obtain ⟨I_env, hI_env_fin, hI_env⟩ := F.env_finite k
    have hD₀_b_avoid_F : ∀ (q : attachingRegion) (l : ι) (w : ClosedD2), b₀.map q ≠ (A.F l).core w :=
      fun q l w h => Set.disjoint_left.mp b_W.disjoint_obstacle ⟨q, rfl⟩
        (Or.inr (mem_iUnion.mpr ⟨l, w, h.symm⟩))
    have hD₀_b_avoid_G : ∀ (q : attachingRegion) (l : ι) (u : SphereS2), b₀.map q ≠ (A.G l).core u :=
      fun q l u h => Set.disjoint_left.mp (F.N_avoid k)
        (hCol_sub_N ⟨_, outerCollar.seam_eq q⟩) (Or.inr (mem_iUnion.mpr ⟨l, u, h.symm⟩))
    have hD₀_germ : ∀ z : ClosedD2, (z : Euc 2) ∈ OpenD2 →
        discCoreMap4D D₀ =ᶠ[𝓝 (z : Euc 2)] (fun v => W.wCore (swarmW04GCoreParam r_e v)) := fun z hz => by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
      rw [discCoreMap4D_eq_core D₀ ⟨v, Metric.ball_subset_closedBall hv⟩]
      exact hD₀_core ⟨v, Metric.ball_subset_closedBall hv⟩
    have hK_core_cpt : IsCompact (swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) 1) :=
      (isCompact_closedBall _ _).image (swarmW04G_contDiff_coreParam hr_e0 hr_e4).continuous
    have hK_core_sub : swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) 1 ⊆
        swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := by
      rintro _ ⟨u, hu, rfl⟩
      have hint := swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (mem_closedBall_zero_iff.mp hu)
      exact Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
    have hfin_core : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
        (∀ p ∈ parabLensInt2D, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore f p y) →
        {pq : ClosedD2 × ClosedD2 | D₀.core pq.1 = f pq.2.1}.Finite := by
      intro f hf htr
      have hfin2 : {pq : Euc 2 × Euc 2 |
          pq.1 ∈ swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) 1 ∧
          pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W.wCore pq.1 = f pq.2}.Finite :=
        finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
          hK_core_cpt (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hK_core_sub
          (swarmW04_wCore_contMDiffOn W) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          hf.contMDiffOn (fun x hx y hy => by
            obtain ⟨u, hu, rfl⟩ := hx
            exact htr _ (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (mem_closedBall_zero_iff.mp hu)) y hy)
      refine Set.Finite.of_finite_image
        (f := fun pq : ClosedD2 × ClosedD2 => (swarmW04GCoreParam r_e pq.1.1, pq.2.1))
        (hfin2.subset ?_) ?_
      · rintro _ ⟨pq, hpq, rfl⟩
        refine ⟨⟨pq.1.1, pq.1.2, rfl⟩, pq.2.2, ?_⟩
        have hpq' : D₀.core pq.1 = f pq.2.1 := hpq
        rwa [hD₀_core] at hpq'
      · intro pq _ pq' _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h.1)) (Subtype.ext h.2)
    have hGP0 : SwarmW04EDiscGP0 A D₀ := by
      refine
        { bij := fun p => hext_bij _ (swarmW04G_handleToEuc4_mem_omega p)
          dp_fin := ?_
          dp_open := fun z₁ z₂ hne heq => by
            obtain ⟨h1, h2⟩ := hD₀_dp_central z₁ z₂ hne heq
            exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
          bdy_avoid := fun z hz => Set.disjoint_left.mp hdisj_bdy (D₀.range_core_subset ⟨z, rfl⟩) hz
          b_avoid_F := hD₀_b_avoid_F
          b_avoid_G := hD₀_b_avoid_G
          hitF_fin := ?_
          hitF_tr := ?_
          hitG_fin := ?_
          hitG_tr := ?_
          avoid_dp := fun z a b' hab hEq => by
            rw [hD₀_core]
            exact F.whole_avoid_dp k _
              (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z)) a b' hab hEq }
      · refine Set.Finite.of_finite_image
          (f := fun pq : ClosedD2 × ClosedD2 => (swarmW04GCoreParam r_e pq.1.1, swarmW04GCoreParam r_e pq.2.1))
          (W.core_finite_dp.subset ?_) ?_
        · rintro _ ⟨pq, ⟨hne, heq⟩, rfl⟩
          rw [hD₀_core, hD₀_core] at heq
          exact ⟨parabLensInt2D_subset_parabLens2D
              (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 pq.1)),
            parabLensInt2D_subset_parabLens2D
              (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 pq.2)),
            fun h => hne (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h)), heq⟩
        · intro pq _ pq' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h.1))
            (Subtype.ext (swarmW04G_injective_coreParam hr_e0 hr_e4 h.2))
      · refine (hI_env_fin.biUnion fun l _ =>
          (hfin_core (discCoreMap4D (A.F l)) (swarmW03_contMDiff_discCoreMap4D _)
            (fun p hp y hy => F.whole_F_tr k l p hp ⟨y, hy⟩)).image
            (fun pq : ClosedD2 × ClosedD2 => (pq.1, l, pq.2))).subset ?_
        rintro ⟨z, l, w⟩ hEq
        have hEq' : D₀.core z = (A.F l).core w := hEq
        have hl : l ∈ I_env := hI_env l _
          (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z))
          (Or.inl (by rw [← hD₀_core, hEq']; exact (A.F l).range_core_subset ⟨w, rfl⟩))
        refine mem_iUnion₂.mpr ⟨l, hl, ⟨(z, w), ?_, rfl⟩⟩
        change D₀.core z = discCoreMap4D (A.F l) w.1; rw [discCoreMap4D_eq_core]; exact hEq'
      · intro z l w hzw
        have hz : (z : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith [hD₀_hitF_central z l w hzw])
        rw [swarmW04E_sign_congr_nhds P.orient (hD₀_germ z hz)]
        have hEq : W.wCore (swarmW04GCoreParam r_e z.1) = discCoreMap4D (A.F l) w.1 := by
          rw [discCoreMap4D_eq_core, ← hD₀_core, hzw]
        exact swarmW04HBand_tr_transport P.orient W hr_e0 hr_e4 (norm_le_one_of_closedD2 z) hEq
          (F.whole_F_tr k l _ (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z)) w)
      · intro l
        have hGPlus_tr : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
            IsManifoldTransverseAt 4 W.wCore (swarmW04EGPlus (A.G l)) p u := by
          intro p hp u hu
          have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
          rw [swarmW04E_sphereLocalCoreMap4D_eq] at h; simpa using h
        have hGMinus_tr : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
            IsManifoldTransverseAt 4 W.wCore (swarmW04EGMinus (A.G l)) p u := by
          intro p hp u hu
          have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
          rw [swarmW04E_sphereLocalCoreMap4D_eq] at h
          have hneg : ¬ (0 : ℝ) ≤ (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3) 2 := by
            change ¬ (0 : ℝ) ≤ -1; norm_num
          rw [ite_eq_right hneg] at h; exact h
        refine (((hfin_core _ (swarmW04E_contMDiff_GPlus _) hGPlus_tr).image
          (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemispherePlus pq.2.1,
            sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)))).union
          ((hfin_core _ (swarmW04E_contMDiff_GMinus _) hGMinus_tr).image
          (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemisphereMinusOriented pq.2.1,
            sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2))))).subset ?_
        rintro ⟨z, u⟩ hEq
        have hEq' : D₀.core z = (A.G l).core u := hEq
        have hcore := swarmW04E_core_eq_hemi (A.G l) u
        have hpar := sphereLocalParam4D_sphereLocalCoord4D u
        have hu := swarmW04E_sphereLocalCoord4D_norm_le u
        unfold sphereLocalParam4D at hpar
        by_cases hu2 : 0 ≤ (u : Euc 3) 2
        · rw [ite_eq_left hu2] at hcore hpar
          exact Or.inl ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩),
            hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
        · rw [ite_eq_right hu2] at hcore hpar
          exact Or.inr ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩),
            hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
      · intro z l u hzu
        have hz : (z : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith [hD₀_hitG_central z l u hzu])
        rw [swarmW04E_sign_congr_nhds P.orient (hD₀_germ z hz)]
        have hEq : W.wCore (swarmW04GCoreParam r_e z.1) =
            sphereLocalCoreMap4D (A.G l) u (sphereLocalCoord4D u) := by
          rw [swarmW04E_sphereLocalCoreMap4D_coord, ← hD₀_core, hzu]
        exact swarmW04HBand_tr_transport P.orient W hr_e0 hr_e4 (norm_le_one_of_closedD2 z) hEq
          (F.whole_G_tr k l u _ (swarmW04G_coreParam_mem_intLens hr_e0 hr_e4 (norm_le_one_of_closedD2 z)) _
            (mem_closedBall_zero_iff.mpr (swarmW04E_sphereLocalCoord4D_norm_le u)))
    exact ⟨r_e, collarExt, b_W, b_W_K, outerCollar, b₀, D₀,
      hr_e0, hr_cap_le, hr_e4, hr_ρc, hr_margin, hr_box_lt, hr_top,
      fun _ => rfl, hce_eq_W, hce_sm, hce_bij, hce_inj, hce_sub_N, hce_obs_iff,
      fun _ => rfl, hPair_col, fun _ => rfl, fun _ => rfl, hrange_W, hdisj_bdy, hGP0,
      hD₀_col_match, hExt_col_match, hD₀_dp_central, hD₀_hitF_central, hD₀_hitG_central,
      hD₀_own_clear, hFor_clear⟩

private lemma swarmW04HBand_collar_core_in_box {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04HBandWholeFamily A)
    {r_e : F.D.κ → ℝ} {collarExt : F.D.κ → Euc4 → M}
    {b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F)}
    {b_W_K : F.D.κ → FramedDiskBoundary M K}
    {outerCollar : ∀ k, OuterWhitneyCollar4D (b_W k) (b_W_K k)}
    (hr0 : ∀ k, 0 < r_e k) (hr4 : ∀ k, r_e k ≤ 1 / 4) (hrρ : ∀ k, r_e k < F.ρ_c k / 4)
    (hrm : ∀ k side, r_e k < F.D.stripMargin k side / 2)
    (hce_def : ∀ k z, collarExt k z = F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed (r_e k) z)))
    (hce_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (collarExt k) close2CollarDomain)
    (hce_bij : ∀ k, ∀ z ∈ close2CollarDomain,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z))
    (hce_inj : ∀ k, Set.InjOn (collarExt k) close2CollarDomain)
    (hce_subN : ∀ k, collarExt k '' close2CollarDomain ⊆ interior (F.N k))
    (hce_obs : ∀ k, ∀ z ∈ close2CollarDomain,
      collarExt k z ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed (r_e k) z ∈ Set.range parabSheetF ∪ Set.range parabSheetG)
    (hce_eq : ∀ k (p : outerCollarAnnulus), collarExt k (handleToEuc4 p.1) = (outerCollar k).collarMap p)
    (hpair : ∀ k (s : Bool), (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
      (outerCollar k).collarMap '' outerCollarClosedHalf)
    {δ_box : F.D.κ → Bool → ℝ} (hδbox_pos : ∀ k side, 0 < δ_box k side)
    (hδbox_lt : ∀ k side, δ_box k side < F.D.stripMargin k side / 2)
    (hrbox : ∀ k side, r_e k < δ_box k side)
    (i : ι) (u : ClosedD2) (k : F.D.κ)
    (hmem : (A.F i).core u ∈ collarExt k '' swarmW04HBandCollarCompact) :
    ∃ side : Bool, pairArcIndex A F.D.pair (k, side) = i ∧
      (F.D.stripMap k side).symm u.1 ∈ swarmW04HBandStripBox F.D k side (δ_box k side) := by
    let col : SwarmW04HCollarData A :=
      SwarmW04HCollarData.ofWholeFamily F.toSwarmW04GWholeFamily
        r_e collarExt b_W b_W_K outerCollar
        hr0 hr4 hrρ hrm hce_def hce_sm hce_bij hce_inj hce_subN hce_obs hce_eq hpair
    rcases hmem with ⟨x, hxC, hxEq⟩
    have hx_dom : x ∈ close2CollarDomain := swarmW04HBandCollarCompact_subset_domain hxC
    have hobs : collarExt k x ∈ stage3WhitneyObstacle P A.F := by
      rw [hxEq]; exact Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩)
    have hsh := (hce_obs k x hx_dom).mp hobs
    have hth := close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) hx_dom
    obtain ⟨hy0, hy1, hy3⟩ := swarmW04H_thickening_parabLensBdry4D_coord_bounds hth
    have hresolve : ∀ (b' : Bool) (w : Euc 2) (u' : ClosedD2),
        u'.1 = swarmW04HStripDiffeo col k b' w →
        |w 0| ≤ 1 / 4 + δ_box k b' → |w 1| ≤ δ_box k b' →
        (A.F i).core u = (A.F (pairArcIndex A F.D.pair (k, b'))).core u' →
        ∃ side : Bool, pairArcIndex A F.D.pair (k, side) = i ∧
          (F.D.stripMap k side).symm u.1 ∈ swarmW04HBandStripBox F.D k side (δ_box k side) := by
      intro b' w u' hu' hw0 hw1 hcore_eq
      have hw1_lt : |w 1| < F.D.stripMargin k b' / 2 := lt_of_le_of_lt hw1 (hδbox_lt k b')
      set j := pairArcIndex A F.D.pair (k, b')
      have hstrip : u'.1 = F.D.stripMap k b' (mkEuc2 (w 0) (F.D.stripY k b' + w 1)) :=
        hu'.trans (swarmW04HStripDiffeo_apply col k b' w)
      by_cases hEq_iu : (i, u) = (j, u')
      · refine ⟨b', (Prod.mk.inj hEq_iu).1.symm, ?_⟩
        rw [(Prod.mk.inj hEq_iu).2, hstrip, (F.D.stripMap k b').symm_apply_apply]
        refine ⟨?_, ?_⟩
        · simpa [mkEuc2] using hw0
        · simpa [mkEuc2] using hw1
      · obtain ⟨l, s, hcas⟩ := F.D.covers i j u u' hEq_iu hcore_eq
        have hloc : ∀ (b₁ : Bool), (F.D.pair l).endpoint b₁ s = (j, u') → (l, b₁) = (k, b') := fun b₁ hpt => by
          have hidx : pairArcIndex A F.D.pair (l, b₁) = j := by
            have := congrArg Prod.fst hpt; cases b₁ <;> exact this
          have hu_end : u'.1 = F.D.stripMap l b₁ (WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), F.D.stripY l b₁]) := by
            have h2 := congrArg Prod.snd hpt
            rw [← congrArg Subtype.val h2]
            cases s; exact (F.D.stripLo l b₁).symm; exact (F.D.stripHi l b₁).symm
          rw [hstrip] at hu_end
          rw [F.D.stripMap_same k l b' b₁ hidx.symm] at hu_end
          have hy := congrArg (fun q : Euc 2 => q 1) ((F.D.stripMap l b₁).injective hu_end)
          change F.D.stripY k b' + w 1 = F.D.stripY l b₁ at hy
          by_contra hne'
          have hsep := F.D.stripSep k l b' b₁ (Ne.symm hne') hidx.symm
          have hdiff : |F.D.stripY k b' - F.D.stripY l b₁| = |w 1| := by
            rw [show F.D.stripY k b' - F.D.stripY l b₁ = -(w 1) by linarith only [hy], abs_neg]
          linarith only [hsep, hdiff, hw1_lt, F.D.stripMargin_pos k b']
        have hend_in : ∀ (b₁ : Bool),
            (F.D.stripMap k b₁).symm (((F.D.pair k).endpoint b₁ s).2 : Euc 2) ∈
              swarmW04HBandStripBox F.D k b₁ (δ_box k b₁) := fun b₁ => by
          have hu_end : (((F.D.pair k).endpoint b₁ s).2 : Euc 2) =
              F.D.stripMap k b₁ (WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), F.D.stripY k b₁]) := by
            cases s; exact (F.D.stripLo k b₁).symm; exact (F.D.stripHi k b₁).symm
          rw [hu_end, (F.D.stripMap k b₁).symm_apply_apply]
          refine ⟨?_, ?_⟩
          · change |if s then (1 / 4 : ℝ) else -(1 / 4)| ≤ 1 / 4 + δ_box k b₁
            cases s <;> norm_num <;> linarith [hδbox_pos k b₁]
          · change |F.D.stripY k b₁ - F.D.stripY k b₁| ≤ δ_box k b₁
            rw [sub_self, abs_zero]; exact (hδbox_pos k b₁).le
        rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hl := hloc false h2
          have hlk : l = k := (Prod.mk.inj hl).1
          subst hlk
          refine ⟨true, (Prod.mk.inj h1).1, ?_⟩
          rw [show u = ((F.D.pair l).endpoint true s).2 from (Prod.mk.inj h1).2.symm]
          exact hend_in true
        · have hl := hloc true h1
          have hlk : l = k := (Prod.mk.inj hl).1
          subst hlk
          refine ⟨false, (Prod.mk.inj h2).1, ?_⟩
          rw [show u = ((F.D.pair l).endpoint false s).2 from (Prod.mk.inj h2).2.symm]
          exact hend_in false
    rcases hsh with ⟨qF, hqF⟩ | ⟨qG, hqG⟩
    · set s := close2CollarEmbed (r_e k) x 1
      set t := close2CollarEmbed (r_e k) x 3
      have hqF1 : qF 0 = s := by have := congrArg (fun p : Euc4 => p 1) hqF; simpa [s, parabSheetF] using this
      have hqF3 : qF 1 = t := by have := congrArg (fun p : Euc4 => p 3) hqF; simpa [t, parabSheetF] using this
      have hce_eq' : close2CollarEmbed (r_e k) x = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        rw [← hqF]; congr 1; ext j; fin_cases j <;> simp [hqF1, hqF3]
      let w : Euc 2 := mkEuc2 (s / 4) (if F.orient k then -t else t)
      have hw0 : |w 0| ≤ 1 / 4 + δ_box k true := by
        change |s / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hy1, hrbox k true, hδbox_pos k true]
      have hw1 : |w 1| ≤ δ_box k true := by
        change |if F.orient k then -t else t| ≤ _
        have : |if F.orient k then -t else t| = |t| := by cases F.orient k <;> simp
        rw [this]; linarith only [hy3, hrbox k true]
      have hbox_mem : swarmW04HStripDiffeo col k true w ∈ swarmW04HStripOpenBox col k true :=
        ⟨w, ⟨by change |w 0| < 1 / 4 + F.D.stripMargin k true / 2; linarith only [hw0, hδbox_lt k true],
             by change |w 1| < F.D.stripMargin k true / 2; linarith only [hw1, hδbox_lt k true]⟩, rfl⟩
      let u' : ClosedD2 := ⟨swarmW04HStripDiffeo col k true w,
        ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 col k true hbox_mem)⟩
      have hcol_u' : collarExt k x = (A.F (pairArcIndex A F.D.pair (k, true))).core u' := by
        rw [hce_def k x, hce_eq', topTwistDiffeo_fixes_parabSheetF]
        have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
        have hw1_fl : (if F.orient k then -w 1 else w 1) = t := by
          change (if F.orient k then -(if F.orient k then -t else t)
            else (if F.orient k then -t else t)) = t
          cases F.orient k <;> simp
        have hEq := swarmW04H_strip_sheet_eq col k true (w := w)
          (by change |4 * w 0| ≤ 1 + F.ρ_c k / 4; rw [h4w0]; linarith only [hy1, hrρ k])
          (by
            change |w 1| < F.ρ_c k / 4
            have : |w 1| = |t| := by change |if F.orient k then -t else t| = |t|; cases F.orient k <;> simp
            rw [this]; linarith only [hy3, hrρ k])
        simp only [↓reduceIte] at hEq
        change F.Φ_col k (parabSheetF (WithLp.toLp 2 ![4 * w 0, if F.orient k then -w 1 else w 1])) =
          (A.F (pairArcIndex A F.D.pair (k, true))).extMap (handleToEuc4 (u', ⟨0, mem_closedBall_self zero_le_one⟩)) at hEq
        rw [h4w0, hw1_fl] at hEq
        exact hEq.trans ((A.F (pairArcIndex A F.D.pair (k, true))).extMap_eq
          (u', ⟨0, mem_closedBall_self zero_le_one⟩))
      exact hresolve true w u' rfl hw0 hw1 (hxEq.symm.trans hcol_u')
    · set t := close2CollarEmbed (r_e k) x 0
      set s := close2CollarEmbed (r_e k) x 1
      have hqG0 : qG 0 = t := by have := congrArg (fun p : Euc4 => p 0) hqG; simpa [t, parabSheetG] using this
      have hqG1 : qG 1 = s := by have := congrArg (fun p : Euc4 => p 1) hqG; simpa [s, parabSheetG] using this
      have hce_eq' : close2CollarEmbed (r_e k) x = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        rw [← hqG]; congr 1; ext j; fin_cases j <;> simp [hqG0, hqG1]
      let w : Euc 2 := mkEuc2 (s / 4) t
      have hw0 : |w 0| ≤ 1 / 4 + δ_box k false := by
        change |s / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hy1, hrbox k false, hδbox_pos k false]
      have hw1 : |w 1| ≤ δ_box k false := by
        change |t| ≤ _; linarith only [hy0, hrbox k false]
      have hbox_mem : swarmW04HStripDiffeo col k false w ∈ swarmW04HStripOpenBox col k false :=
        ⟨w, ⟨by change |w 0| < 1 / 4 + F.D.stripMargin k false / 2; linarith only [hw0, hδbox_lt k false],
             by change |w 1| < F.D.stripMargin k false / 2; linarith only [hw1, hδbox_lt k false]⟩, rfl⟩
      let u' : ClosedD2 := ⟨swarmW04HStripDiffeo col k false w,
        ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 col k false hbox_mem)⟩
      have hcol_u' : collarExt k x = (A.F (pairArcIndex A F.D.pair (k, false))).core u' := by
        rw [hce_def k x, hce_eq', topTwistDiffeo_fixes_parabSheetG]
        have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
        have hw1_eq : w 1 = t := rfl
        have hEq := swarmW04H_strip_sheet_eq col k false (w := w)
          (by change |4 * w 0| ≤ 1 + F.ρ_c k / 4; rw [h4w0]; linarith only [hy1, hrρ k])
          (by change |w 1| < F.ρ_c k / 4; rw [hw1_eq]; linarith only [hy0, hrρ k])
        simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        change F.Φ_col k (parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])) =
          (A.F (pairArcIndex A F.D.pair (k, false))).extMap (handleToEuc4 (u', ⟨0, mem_closedBall_self zero_le_one⟩)) at hEq
        rw [h4w0, hw1_eq] at hEq
        exact hEq.trans ((A.F (pairArcIndex A F.D.pair (k, false))).extMap_eq
          (u', ⟨0, mem_closedBall_self zero_le_one⟩))
      exact hresolve false w u' rfl hw0 hw1 (hxEq.symm.trans hcol_u')

/-- **Unconditional builder of `SwarmW04HBandCollarSetup F`** with arbitrary positive per-pair cap
`r_cap : F.D.κ → ℝ` on `r_e k`. -/
theorem swarmW04H_exists_bandCollarSetup {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04HBandWholeFamily A) (r_cap : F.D.κ → ℝ) (hr_cap : ∀ k, 0 < r_cap k) :
    ∃ B : SwarmW04HBandCollarSetup F, ∀ k, B.r_e k ≤ r_cap k := by
  classical
  choose δ_box hδbox_pos hδbox_lt hδbox_W hδbox_dual using
    fun k side => swarmW04HBand_exists_boxMargin F k side
  choose r_e collarExt b_W b_W_K outerCollar b₀ D₀
    hr0 hrcap hr4 hrρ hrm hrbox hrtop hce_def hce_eqW hce_sm hce_bij hce_inj hce_subN hce_obs
    hce_eq hpair hb0_eq hD0_ext hD0_rng hD0_bdy hD0_GP0 hD0_col hD0_extcol hD0_dp hD0_hF hD0_hG
    hD0_own hFor_cl using
    fun k => swarmW04HBand_exists_pairCollarAndD0 F r_cap hr_cap δ_box hδbox_pos k
  refine ⟨{
    r_e := r_e, collarExt := collarExt, b_W := b_W, b_W_K := b_W_K, outerCollar := outerCollar
    hr_e_pos := hr0, hr_e_le := hr4, hr_e_ρ := hrρ, hr_e_margin := hrm
    hce_def := hce_def, hce_sm := hce_sm, hce_bij := hce_bij, hce_inj := hce_inj
    hce_subN := hce_subN, hce_obs := hce_obs, hce_eq := hce_eq, hpair := hpair
    hr_e_top := hrtop, hce_eq_W := hce_eqW
    b₀ := b₀, b₀_map_eq := hb0_eq, D₀ := D₀, D₀_ext_eq := hD0_ext
    D₀_range_W := hD0_rng, D₀_disj_bdy := hD0_bdy, D₀_GP0 := hD0_GP0
    D₀_collar_match := hD0_col, D₀_ext_collar_match := hD0_extcol
    D₀_dp_central := hD0_dp, D₀_hitF_central := hD0_hF, D₀_hitG_central := hD0_hG
    D₀_own_clear := hD0_own
    D₀_foreign_clear := fun k l hkl x => by
      have hc : (D₀ k).core x = (F.W k).wCore (swarmW04GCoreParam (r_e k) x.1) := by
        change (D₀ k).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [← (D₀ k).extMap_eq, hD0_ext k]
        change (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) (euc2ProdToEuc4 (x.1, 0))) = _
        rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]; rfl
      rw [hc]
      exact hFor_cl l k hkl _
        (parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 x)))
    δ_box := δ_box, δ_box_pos := hδbox_pos, δ_box_lt_margin := hδbox_lt
    collar_core_in_box := fun i u k hmem =>
      swarmW04HBand_collar_core_in_box F hr0 hr4 hrρ hrm hce_def hce_sm hce_bij hce_inj
        hce_subN hce_obs hce_eq hpair hδbox_pos hδbox_lt hrbox i u k hmem
    D₀_avoid_box := fun k l side z u hu => by
      have hc : (D₀ k).core z = (F.W k).wCore (swarmW04GCoreParam (r_e k) z.1) := by
        change (D₀ k).framing (z, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [← (D₀ k).extMap_eq, hD0_ext k]
        change (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) (euc2ProdToEuc4 (z.1, 0))) = _
        rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 z)]; rfl
      rw [hc]
      exact hδbox_W l side k _ (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z)) u hu
    dual_avoid_box := hδbox_dual }, hrcap⟩

end BandCollarSetup

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04H_exists_bandWholeFamily
#print axioms Poincare4DModern.Core.swarmW04HBand_finite_intLens_hits
#print axioms Poincare4DModern.Core.swarmW04H_exists_bandCollarSetup
