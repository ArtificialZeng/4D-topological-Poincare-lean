import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney03_CornerChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04 — A4 Whitney discs in general position with respect to `F'`

`SwarmW02WhitneyDiscObligation` (Module 02) asks for Whitney discs whose **whole framing** avoids
`stage3WhitneyObstacle P F'`. A4's compiled family `exists_stage3_disc_framedWhitney_family_A4`
gives Whitney discs avoiding only `K ∪ ⋃ boundary`. The standard route from A4 to the obligation is:

1. put each Whitney disc in general position with respect to the `F'` cores (finitely many
   transverse intersection points);
2. tube every such point into a parallel push-off of the geometric dual `G'_i`;
3. convert the lens-parametrised disc and its collar into `CInfFramedDisc` and
   `OuterWhitneyCollar4D`, and check the bookkeeping fields.

This module compiles **step 1 on the inner Whitney disc**, and the **collar bookkeeping part of
step 3**. It does not compile step 2, the collar-region part of step 1, or the reparametrisation of
step 3. So it does **not** discharge `SwarmW02WhitneyDiscObligation`.

Exported results:
- `swarmW04_exists_A4_family_F_generic`. A4's whole Whitney family at the piece radii, with the same
  pairing, neighbourhoods, collars and strip identities as `exists_stage3_disc_framedWhitney_family_A4`.
  In addition, for every Whitney index `k` and **every** disc `i`:
  - the inner Whitney disc `lensInnerMap ε '' closedBall 0 (1 - ε²/4)` is transverse to the core of
    `A.F i`;
  - the set of intersection triples `(p, i, y)` is finite.
- Proof idea. A Whitney carrier is control-small and meets the compact neighbourhood `N k`, so it lies
  in the compact sublevel set `{x | r x ≤ R_k}` (`swarmW04_subset_envelope`; `r` is proper). Only
  finitely many `F'` framings meet that set (`FG_lf`), and their cores are passed to A4's per-index
  builder as the transversality list `surf`. Every other disc misses the carrier, so for it
  transversality holds vacuously.
- `swarmW04_collar_bookkeeping`: if each outer collar lies in its A4 neighbourhood `N k`, then the four
  collar fields `outerCollar_small`, `outerCollar_lf`, `outerCollar_pw`, `outerCollar_avoid_bdy` of
  `SwarmW02WhitneyDiscData` hold. `swarmW04_loopRadius_le_piece` gives the radius comparison.

Remaining for `SwarmW02WhitneyDiscObligation` (none of this is compiled here):
- general position in the collar region of the lens. A4's neighbourhoods `N k` avoid `G'` but not
  the other `F'` sheets, and A4's boundary twist adds `|m|` points on the second sheet;
- tubing each of the finitely many points into a `G'_i` push-off. This needs pipe data along arcs
  in `F'_i` (`SmoothPipeTubingData`) and a normal form of the disc near each point;
- reparametrising the lens disc as a `CInfFramedDisc` on `StandardHandle`, with its outer collar.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: the lens core lift and the inner Whitney disc -/

section LensLift

/-- The lens core embedding `p ↦ (0, p₀, p₁, 0)`. -/
def swarmW04LensLift (p : Euc 2) : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]

lemma swarmW04_contDiff_lensLift : ContDiff ℝ ∞ swarmW04LensLift := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun i : Fin 4 => ![(0 : ℝ), p 0, p 1, 0] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ (fun _ : Euc 2 => (0 : ℝ))
      exact contDiff_const
    · show ContDiff ℝ ∞ (fun p : Euc 2 => p 0)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · show ContDiff ℝ ∞ (fun p : Euc 2 => p 1)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · show ContDiff ℝ ∞ (fun _ : Euc 2 => (0 : ℝ))
      exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- The inner Whitney disc of a lens, on which A4's builder gives transversality. -/
def swarmW04InnerDisc (ε : ℝ) : Set (Euc 2) :=
  lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 - ε ^ 2 / 4)

lemma swarmW04_inner_mem_lens {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) {p : Euc 2}
    (hp : p ∈ swarmW04InnerDisc ε) : swarmW04LensLift p ∈ parabLens4D := by
  obtain ⟨u, hu, rfl⟩ := hp
  have hu1 : u ∈ Metric.closedBall (0 : Euc 2) 1 :=
    Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg ε]) hu
  have h := lensInnerMap_mem_intLens hε0 hε1 hu1
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [swarmW04LensLift]
  · simp [swarmW04LensLift]
  · simp only [swarmW04LensLift]
    simpa using h0.le
  · simp only [swarmW04LensLift]
    simpa using h1.le
  · simp only [swarmW04LensLift]
    simpa using h2.le

lemma swarmW04_isCompact_innerDisc {ε : ℝ} (hε0 : 0 < ε) :
    IsCompact (swarmW04InnerDisc ε) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn
    ((lensInnerMap_contDiffOn hε0).continuousOn.mono ?_)
  intro u hu
  have hu1 : ‖u‖ ≤ 1 - ε ^ 2 / 4 := mem_closedBall_zero_iff.mp hu
  have h0 : |u 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)
  have hε2 : 0 < ε ^ 2 := by positivity
  have habs : |u 0| ≤ 1 := by linarith
  change u 0 ^ 2 < 1 + ε ^ 2
  have : u 0 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (u 0)]
  linarith

section Smooth

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The lens core of a framed Whitney disc is smooth on the open preimage of its thickening. -/
lemma swarmW04_wCore_contMDiffOn {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M}
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col) :
    ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore
      (swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D) :=
  W.contMDiffOn_Ψ.comp swarmW04_contDiff_lensLift.contMDiff.contMDiffOn (fun _ hp => hp)

end Smooth

end LensLift

/-! ## Section 2: a control-small set anchored in a compact set lies in a compact envelope -/

section Envelope

variable {M : Type*}

/-- If `σ ≤ C` on `{t ≤ R}`, `r ≤ R` on `N`, and `X` is `σ`-control-small and meets `N`, then
`X ⊆ {x | r x ≤ R + C}`. -/
lemma swarmW04_subset_envelope {r : M → HalfLine} {σ : ControlRadius} {N X : Set M} {R C : ℝ}
    (hR : ∀ y ∈ N, (r y).1 ≤ R) (hC : ∀ t : HalfLine, t.1 ≤ R → σ t ≤ C)
    (hX : HasControlDiameter r σ X) (hanchor : (N ∩ X).Nonempty) :
    X ⊆ {x | (r x).1 ≤ R + C} := by
  obtain ⟨y, hyN, hyX⟩ := hanchor
  intro x hx
  have hd : dist (r y) (r x) < σ (r y) := hX y hyX x hx
  have hσ : σ (r y) ≤ C := hC _ (hR y hyN)
  have habs : |(r y).1 - (r x).1| < C := by
    have h := lt_of_lt_of_le hd hσ
    simpa [Subtype.dist_eq, Real.dist_eq] using h
  change (r x).1 ≤ R + C
  linarith [(abs_lt.mp habs).1, hR y hyN]

end Envelope

/-! ## Section 3: A4's Whitney family, in general position with respect to every `F'` core -/

section Family

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Radius comparison: A4's control neighbourhoods are small at the Stage 3 piece radius. -/
lemma swarmW04_loopRadius_le_piece (η_fill : ControlRadius) (t : HalfLine) :
    stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)) t ≤
      stage4PieceRadius_A3 η_fill t :=
  (stage3WhitneyLoopRadius_le_self _ t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (p1aFineStage3Radius_le_outer _ t |>.trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((chainControlRadius_le_self _ (by omega) t).trans
            (chainControlRadius_le_self _ (by omega) t)))))

/-- Radius comparison: A4's Whitney carriers are small at the Stage 3 piece radius. -/
lemma swarmW04_discWhitneyRadius_le_piece (η_fill : ControlRadius) (t : HalfLine) :
    p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill) t ≤
      stage4PieceRadius_A3 η_fill t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    (p1aFineStage3Radius_le_outer _ t |>.trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          (chainControlRadius_le_self _ (by omega) t))))

/-- **A4's Whitney family at the piece radii, in general position with respect to every `F'`
core on the inner Whitney discs.** The first block of conclusions is exactly that of
`exists_stage3_disc_framedWhitney_family_A4` (plus the control smallness of `N k`). The last two
conclusions are new:
- transversality of every inner Whitney disc to the core of every `A.F i`;
- finiteness of all intersection triples `(p, i, y)` with `p` in the inner disc. -/
theorem swarmW04_exists_A4_family_F_generic
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (D : Stage3DiscWhitneyArcs_A4 A) (N : D.κ → Set M)
      (b : D.κ → Bool) (ρ_c : D.κ → ℝ) (Φ_col : D.κ → Euc4 → M)
      (W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
        (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
        (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k)),
      (∀ k, IsCompact (N k)) ∧
      (∀ k, D.image k ⊆ interior (N k)) ∧
      (∀ k, Disjoint (N k) ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core)) ∧
      Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, HasControlDiameter r
        (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)))
        (N k)) ∧
      (∀ k, 0 < ρ_c k ∧ ρ_c k < 1 / 4) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col k)
        (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, Set.InjOn (Φ_col k) (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, ∀ z ∈ Metric.thickening (ρ_c k) parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col k z) ∘ Φ_col k) z)) ∧
      (∀ k, Φ_col k '' Metric.thickening (ρ_c k) parabLensBdry4D ⊆ interior (N k)) ∧
      (∀ (k : D.κ) (s t : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k (b k) (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ (k : D.κ) (t s : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) ∧
      (∀ k i, ∀ p ∈ swarmW04InnerDisc (W k).ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 (W k).wCore (discCoreMap4D (A.F i)) p y) ∧
      (∀ k, {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc (W k).ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        (W k).wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite) := by
  classical
  let δW := p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)
  obtain ⟨D⟩ := exists_stage3_disc_whitney_arcs_A4 A
  obtain ⟨N, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall⟩ :=
    D.exists_control_neighborhoods_A4 δW (fun _ => le_rfl)
  have hgeom : ∀ t, p1aPieceInputRadius η_fill t ≤ stage3WhitneyLoopRadius δW t :=
    fun t => p1aPreparedGeometricRadius_le_discLoop (stage4PieceRadius_A3 η_fill) t
  -- The anchor point on the first collar sheet.
  have hz0 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLensBdry4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF], Or.inl ?_⟩
    simp [parabSheetF]
  have hz1 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLens4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF],
      by simp [parabSheetF], by simp [parabSheetF]⟩
  have hW_ex : ∀ k : D.κ, ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ),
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
      (∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y) ∧
      {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite := fun k => by
    -- The compact envelope of every `δW`-small set anchored in `N k`.
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ N k, (r y).1 ≤ R := by
      obtain ⟨R, hR⟩ := ((hNcpt k).image (continuous_subtype_val.comp P.continuous_r)).bddAbove
      exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic δW R
    let Q : Set M := {x | (r x).1 ≤ R + C}
    have hQ : IsCompact Q := isCompact_preimage_halfLine_Iic P.continuous_r P.proper_r _
    -- The finitely many discs whose framing meets the envelope.
    let I : Set ι := {i | (Set.range (A.F i).framing ∩ Q).Nonempty}
    have hIfin : I.Finite :=
      (A.FG_lf.finite_nonempty_inter_compact hQ).subset fun i ⟨x, hx1, hx2⟩ => ⟨x, Or.inl hx1, hx2⟩
    let L : List ι := hIfin.toFinset.toList
    have hL : ∀ i ∈ I, ∃ j : Fin L.length, L.get j = i := fun i hi =>
      List.mem_iff_get.mp (Finset.mem_toList.mpr (hIfin.mem_toFinset.mpr hi))
    obtain ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG, hsurf, -, -⟩ :=
      D.exists_oriented_framedWhitneyDisc_on_disc_strips_A4 k δW hgeom (hIN k) (hNsmall k)
        ((hNavoid k).mono_right Set.subset_union_left)
        (B := L.length) (surf := fun j => discCoreMap4D (A.F (L.get j)))
        (fun j => swarmW03_contMDiff_discCoreMap4D _)
        (P_pts := ∅) Set.finite_empty
        (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
    -- The Whitney carrier lies in the envelope.
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening ρ parabLensBdry4D :=
      Metric.self_subset_thickening hρ0 _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening W.r_W parabLens4D :=
      Metric.self_subset_thickening W.hrW_pos _ hz1
    have hEqA : W.Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      W.eq_parabSheetF 0 0 (by norm_num; linarith [W.hrtop_pos])
        (by norm_num; linarith [W.hrtop_pos])
    have hanchor : (N k ∩ W.Ψ_W '' Metric.thickening W.r_W parabLens4D).Nonempty :=
      ⟨Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
        interior_subset (hsub ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEqA⟩⟩
    have hXQ : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ Q :=
      swarmW04_subset_envelope hR hC W.small hanchor
    have hε0 : 0 < W.ε := W.hε_pos
    have hε1 : W.ε < 1 / 4 :=
      lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
    have hKA_sub : swarmW04InnerDisc W.ε ⊆
        swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := fun p hp =>
      Metric.self_subset_thickening W.hrW_pos _ (swarmW04_inner_mem_lens hε0 hε1 hp)
    have hwQ : ∀ p ∈ swarmW04InnerDisc W.ε, W.wCore p ∈ Q := fun p hp =>
      hXQ ⟨_, hKA_sub hp, rfl⟩
    -- Discs off the list miss the inner Whitney disc.
    have hoff : ∀ i, i ∉ I → ∀ p ∈ swarmW04InnerDisc W.ε,
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, W.wCore p ≠ discCoreMap4D (A.F i) y := by
      intro i hi p hp y hy hEq
      apply hi
      refine ⟨W.wCore p, ?_, hwQ p hp⟩
      rw [hEq, discCoreMap4D_eq_core (A.F i) ⟨y, hy⟩]
      exact (A.F i).range_core_subset ⟨_, rfl⟩
    have htr : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y := by
      intro i p hp y hy
      by_cases hi : i ∈ I
      · obtain ⟨j, hj⟩ := hL i hi
        have h : IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F (L.get j))) p y :=
          hsurf j p hp y hy
        rw [hj] at h
        exact h
      · intro hEq
        exact absurd hEq (hoff i hi p hp y hy)
    -- Finitely many intersection triples.
    have hS : ∀ i, {pq : Euc 2 × Euc 2 | pq.1 ∈ swarmW04InnerDisc W.ε ∧
        pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore pq.1 = discCoreMap4D (A.F i) pq.2}.Finite := fun i =>
      finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
        (swarmW04_isCompact_innerDisc hε0)
        (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hKA_sub
        (swarmW04_wCore_contMDiffOn W)
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
        (fun x hx y hy => htr i x hx y hy)
    have hfin : {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        (hS i).image (fun pq : Euc 2 × Euc 2 => (pq.1, i, pq.2))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hy, hEq⟩
      have hi : i ∈ I := by
        by_contra hi
        exact hoff i hi p hp y hy hEq
      exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨(p, y), ⟨hp, hy, hEq⟩, rfl⟩⟩
    exact ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG, htr, hfin⟩
  choose b ρ Φ W hρ0 hρ1 hsm hinj hbij hsub hF hG htr hfin using hW_ex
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
      interior_subset (hsub k ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEq⟩⟩
  exact ⟨D, N, b, ρ, Φ, W, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall,
    fun k => ⟨hρ0 k, hρ1 k⟩, hsm, hinj, hbij, hsub, hF, hG, hW_lf, htr, hfin⟩

end Family

/-! ## Section 4: collar bookkeeping from the A4 neighbourhoods -/

section Bookkeeping

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Suppose every outer collar lies in its own A4 control neighbourhood `N k`. Then the collar
fields `outerCollar_small`, `outerCollar_lf`, `outerCollar_pw` and `outerCollar_avoid_bdy` of
`SwarmW02WhitneyDiscData` hold. The neighbourhoods are pairwise disjoint, locally finite, `σ`-small
with `σ ≤ δ_3`, and miss `K ∪ ⋃ boundary`. -/
theorem swarmW04_collar_bookkeeping {κ : Type} {σ δ_3 : ControlRadius} {N : κ → Set M}
    (hNsmall : ∀ k, HasControlDiameter r σ (N k)) (hσ : ∀ t, σ t ≤ δ_3 t)
    (hNlf : LocallyFinite N) (hNpw : Pairwise (Disjoint on N))
    (hNavoid : ∀ k, Disjoint (N k) (K ∪ ⋃ i, Set.range (P.boundary i).map))
    {c : κ → outerCollarAnnulus → M} (hc : ∀ k, Set.range (c k) ⊆ N k) :
    (∀ k, HasControlDiameter r δ_3 (Set.range (c k))) ∧
      LocallyFinite (fun k => Set.range (c k)) ∧
      Pairwise (fun k l => Disjoint (Set.range (c k)) (Set.range (c l))) ∧
      (∀ k i, Disjoint (Set.range (c k)) (Set.range (P.boundary i).map)) :=
  ⟨fun k => hasControlDiameter_mono_radius hσ ((hNsmall k).mono (hc k)),
    hNlf.subset hc,
    fun k l hkl => (hNpw hkl).mono (hc k) (hc l),
    fun k i => ((hNavoid k).mono_left (hc k)).mono_right
      (Set.subset_union_right.trans' (Set.subset_iUnion (fun j => Set.range (P.boundary j).map) i))⟩

end Bookkeeping

#print axioms swarmW04_contDiff_lensLift
#print axioms swarmW04_inner_mem_lens
#print axioms swarmW04_isCompact_innerDisc
#print axioms swarmW04_wCore_contMDiffOn
#print axioms swarmW04_subset_envelope
#print axioms swarmW04_loopRadius_le_piece
#print axioms swarmW04_discWhitneyRadius_le_piece
#print axioms swarmW04_exists_A4_family_F_generic
#print axioms swarmW04_collar_bookkeeping

end Poincare4DModern.Core
