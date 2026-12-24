import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E5_TubeDataBuilder4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E6 — A4 Whitney family with the extra general-position probes

Module 04 called A4's per-pair builder `exists_oriented_framedWhitneyDisc_on_disc_strips_A4` with
the `F'` cores as transversality probes and NO point probes (`P_pts := ∅`). The general-position
bundle `SwarmW04EDiscGP` of Module 04E5 also needs:
- transversality of the Whitney disc to the dual spheres `G'` and finiteness of those hits;
- avoidance of every double point of the Casson family `A.F ∪ A.G`.

The builder supports both (arguments `surf` and `P_pts`). This module calls it with
- `surf` = for every index whose `F'`/`G'` thickening meets the compact envelope of the pair: the
  `F'` core and the two hemisphere maps of the `G'` core (`swarmW04EGPlus`, `swarmW04EGMinus`; the
  local maps `sphereLocalCoreMap4D G y` are exactly these two, `swarmW04E_sphereLocalCoreMap4D_eq`);
- `P_pts` = the Casson double points with both sheet indices in that finite set (finite:
  `swarmW04E_cassonDP_finite`).

Output: `SwarmW04EGPFamily A`, which extends Module 04B's `SwarmW04BCleanFamily A` (same clean collars)
with `G_transverse`, `G_finite` and `avoid_dp` on the inner Whitney disc
(`swarmW04E_exists_GPFamily`, unconditional).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Hemispheres

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Upper hemisphere core map of a framed sphere. -/
def swarmW04EGPlus (G : CInfFramedSphere M K) (u : Euc 2) : M :=
  G.extMap (sphereS2HemispherePlus u, (0 : Euc 2))

/-- Lower (oriented) hemisphere core map of a framed sphere. -/
def swarmW04EGMinus (G : CInfFramedSphere M K) (u : Euc 2) : M :=
  G.extMap (sphereS2HemisphereMinusOriented u, (0 : Euc 2))

lemma swarmW04E_sphereLocalCoreMap4D_eq (G : CInfFramedSphere M K) (y : SphereS2) :
    sphereLocalCoreMap4D G y = if 0 ≤ y.1 2 then swarmW04EGPlus G else swarmW04EGMinus G := by
  funext u
  unfold sphereLocalCoreMap4D sphereLocalParam4D swarmW04EGPlus swarmW04EGMinus
  split_ifs <;> rfl

lemma swarmW04E_contMDiff_GPlus (G : CInfFramedSphere M K) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (swarmW04EGPlus G) :=
  G.contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff

lemma swarmW04E_contMDiff_GMinus (G : CInfFramedSphere M K) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (swarmW04EGMinus G) :=
  G.contMDiff_extMap.comp (contDiff_sphereS2HemisphereMinusOriented.prodMk contDiff_const).contMDiff

lemma swarmW04E_GPlus_mem (G : CInfFramedSphere M K) (u : Euc 2) :
    swarmW04EGPlus G u ∈ Set.range G.framing :=
  ⟨(⟨_, sphereS2HemispherePlus_mem_sphere u⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
    (G.extMap_eq ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

lemma swarmW04E_GMinus_mem (G : CInfFramedSphere M K) (u : Euc 2) :
    swarmW04EGMinus G u ∈ Set.range G.framing :=
  ⟨(⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
    (G.extMap_eq ⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩
      ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

/-- The core of a sphere at `y` is the hemisphere map at the local coordinate of `y`. -/
lemma swarmW04E_core_eq_hemi (G : CInfFramedSphere M K) (y : SphereS2) :
    G.core y = (if 0 ≤ y.1 2 then swarmW04EGPlus G else swarmW04EGMinus G) (sphereLocalCoord4D y) := by
  rw [← swarmW04E_sphereLocalCoreMap4D_eq, swarmW04E_sphereLocalCoreMap4D_coord]

/-- Stereographic local coordinates of sphere points lie in the closed unit disc. -/
lemma swarmW04E_sphereLocalCoord4D_norm_le (y : SphereS2) : ‖sphereLocalCoord4D y‖ ≤ 1 := by
  have hy : ‖(y : Euc 3)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hsum : (y : Euc 3) 0 ^ 2 + (y : Euc 3) 1 ^ 2 + (y : Euc 3) 2 ^ 2 = 1 := by
    have h2 : ‖(y : Euc 3)‖ ^ 2 = 1 := by rw [hy]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h2
  have h2le : (y : Euc 3) 2 ≤ 1 := by nlinarith [sq_nonneg ((y : Euc 3) 0), sq_nonneg ((y : Euc 3) 1)]
  have h2ge : -1 ≤ (y : Euc 3) 2 := by nlinarith [sq_nonneg ((y : Euc 3) 0), sq_nonneg ((y : Euc 3) 1)]
  unfold sphereLocalCoord4D
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  split_ifs with h
  · simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hd : 0 < 1 + (y : Euc 3) 2 := by linarith
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
    nlinarith
  · simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_sq]
    push Not at h
    have hd : 0 < 1 - (y : Euc 3) 2 := by linarith
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
    nlinarith

end Hemispheres

section CassonDP

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}

/-- Index of a Casson sheet. -/
def swarmW04ESheetIdx {ι : Type} : SheetDom ι → ι
  | Sum.inl (i, _) => i
  | Sum.inr (i, _) => i

/-- The Casson double points whose two sheets have indices in `I`. -/
def swarmW04ECassonDP {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) (I : Set ι) : Set M :=
  {m | ∃ a b : SheetDom ι, a ≠ b ∧ swarmW04ESheetIdx a ∈ I ∧ swarmW04ESheetIdx b ∈ I ∧
    sheetCore A.F A.G a = m ∧ sheetCore A.F A.G b = m}

/-- **Finitely many Casson double points over a finite index set.** -/
theorem swarmW04E_cassonDP_finite {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {I : Set ι} (hI : I.Finite) :
    (swarmW04ECassonDP A I).Finite := by
  classical
  -- disc–disc
  have hFF : ∀ i j, {m : M | ∃ x y : ClosedD2, (i, x) ≠ (j, y) ∧ (A.F i).core x = m ∧
      (A.F j).core y = m}.Finite := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine ((A.FF_self_balanced i).1.image fun ww => (A.F i).core ww.1).subset ?_
      rintro m ⟨x, y, hne, hx, hy⟩
      exact ⟨(x, y), ⟨fun h => hne (congrArg (Prod.mk i) h), hx.trans hy.symm⟩, hx⟩
    · refine ((A.FF_ne_balanced i j hij).1.image fun ww => (A.F i).core ww.1).subset ?_
      rintro m ⟨x, y, -, hx, hy⟩
      exact ⟨(x, y), hx.trans hy.symm, hx⟩
  -- disc–sphere
  have hFG : ∀ i j, {m : M | ∃ (x : ClosedD2) (u : SphereS2), (A.F i).core x = m ∧
      (A.G j).core u = m}.Finite := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine Set.Subsingleton.finite ?_
      rintro m ⟨x, u, hx, hu⟩ m' ⟨x', u', hx', hu'⟩
      obtain ⟨h1, -⟩ := A.diag_unique i x x' u u' (hx.trans hu.symm) (hx'.trans hu'.symm)
      rw [← hx, ← hx', h1]
    · refine Set.finite_empty.subset ?_
      rintro m ⟨x, u, hx, hu⟩
      exact Set.disjoint_left.mp (A.off_diag i j hij) ⟨x, hx⟩ ⟨u, hu⟩
  -- sphere–sphere
  have hGG : ∀ i j, {m : M | ∃ u v : SphereS2, (i, u) ≠ (j, v) ∧ (A.G i).core u = m ∧
      (A.G j).core v = m}.Finite := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine ((A.GG_self_balanced i).1.image fun ww => (A.G i).core ww.1).subset ?_
      rintro m ⟨x, y, hne, hx, hy⟩
      exact ⟨(x, y), ⟨fun h => hne (congrArg (Prod.mk i) h), hx.trans hy.symm⟩, hx⟩
    · refine ((A.GG_ne_balanced i j hij).1.image fun ww => (A.G i).core ww.1).subset ?_
      rintro m ⟨x, y, -, hx, hy⟩
      exact ⟨(x, y), hx.trans hy.symm, hx⟩
  refine (hI.biUnion fun i _ => hI.biUnion fun j _ =>
    ((hFF i j).union (hFG i j)).union ((hFG j i).union (hGG i j))).subset ?_
  rintro m ⟨a, b, hab, ha, hb, hma, hmb⟩
  refine mem_iUnion₂.mpr ⟨swarmW04ESheetIdx a, ha, mem_iUnion₂.mpr ⟨swarmW04ESheetIdx b, hb, ?_⟩⟩
  rcases a with ⟨i, x⟩ | ⟨i, u⟩ <;> rcases b with ⟨j, y⟩ | ⟨j, v⟩
  · exact Or.inl (Or.inl ⟨x, y, fun h => hab (congrArg Sum.inl h), hma, hmb⟩)
  · exact Or.inl (Or.inr ⟨x, v, hma, hmb⟩)
  · exact Or.inr (Or.inl ⟨y, u, hmb, hma⟩)
  · exact Or.inr (Or.inr ⟨u, v, fun h => hab (congrArg Sum.inr h), hma, hmb⟩)

end CassonDP

section GPFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **A4's Whitney family with clean collars and the extra general-position probes.** -/
structure SwarmW04EGPFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    extends SwarmW04BCleanFamily A where
  G_transverse : ∀ k i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc (W k).ε,
    ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      IsManifoldTransverseAt 4 (W k).wCore (sphereLocalCoreMap4D (A.G i) s) p u
  G_finite : ∀ k, {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc (W k).ε ∧
    (W k).wCore q.1 = (A.G q.2.1).core q.2.2}.Finite
  avoid_dp : ∀ k, ∀ p ∈ swarmW04InnerDisc (W k).ε, ∀ a b : SheetDom ι, a ≠ b →
    sheetCore A.F A.G a = sheetCore A.F A.G b → (W k).wCore p ≠ sheetCore A.F A.G a

set_option maxHeartbeats 800000 in
/-- **Existence of the general-position A4 family** for every Casson datum at the piece radii
(unconditional). -/
theorem swarmW04E_exists_GPFamily {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW04EGPFamily A) := by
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
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite ∧
      (∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite ∧
      (∀ p ∈ swarmW04InnerDisc W.ε, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a) := fun k => by
    -- the compact envelope of every `δW`-small set anchored in `N k`
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ N k, (r y).1 ≤ R := by
      obtain ⟨R, hR⟩ := ((hNcpt k).image (continuous_subtype_val.comp P.continuous_r)).bddAbove
      exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic δW R
    let Q : Set M := {x | (r x).1 ≤ R + C}
    have hQ : IsCompact Q := isCompact_preimage_halfLine_Iic P.continuous_r P.proper_r _
    -- the finitely many indices whose disc or dual thickening meets the envelope
    let I : Set ι := {i | ((Set.range (A.F i).framing ∪ Set.range (A.G i).framing) ∩ Q).Nonempty}
    have hIfin : I.Finite := A.FG_lf.finite_nonempty_inter_compact hQ
    let L : List ι := hIfin.toFinset.toList
    let Ls : List (Euc 2 → M) := L.flatMap fun i =>
      [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i), swarmW04EGMinus (A.G i)]
    have hLs_sm : ∀ j : Fin Ls.length,
        ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ls.get j) := fun j => by
      have hmem : Ls.get j ∈ Ls := List.get_mem _ _
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h <;> rw [h]
      · exact swarmW03_contMDiff_discCoreMap4D _
      · exact swarmW04E_contMDiff_GPlus _
      · exact swarmW04E_contMDiff_GMinus _
    have hLs_mem : ∀ i ∈ I, ∀ f ∈ [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i),
        swarmW04EGMinus (A.G i)], ∃ j : Fin Ls.length, Ls.get j = f := fun i hi f hf =>
      List.mem_iff_get.mp (List.mem_flatMap.mpr
        ⟨i, Finset.mem_toList.mpr (hIfin.mem_toFinset.mpr hi), hf⟩)
    obtain ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG, hsurf, hpts, -⟩ :=
      D.exists_oriented_framedWhitneyDisc_on_disc_strips_A4 k δW hgeom (hIN k) (hNsmall k)
        ((hNavoid k).mono_right Set.subset_union_left)
        (B := Ls.length) (surf := Ls.get) hLs_sm
        (P_pts := swarmW04ECassonDP A I) (swarmW04E_cassonDP_finite A hIfin)
        (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
    -- the Whitney carrier lies in the envelope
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
    -- a point of the inner disc on an `F'`/`G'` thickening forces the index into `I`
    have hIdx : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε,
        W.wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I :=
      fun i p hp hm => ⟨W.wCore p, hm, hwQ p hp⟩
    have htr_of : ∀ (i : ι) (f : Euc 2 → M), (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        f u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing) →
        (i ∈ I → ∃ j : Fin Ls.length, Ls.get j = f) →
        ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore f p y := by
      intro i f hf hj p hp y hy
      by_cases hi : i ∈ I
      · obtain ⟨j, hj⟩ := hj hi
        have h := hsurf j p hp y hy
        rw [hj] at h
        exact h
      · intro hEq
        exact absurd (hIdx i p hp (hEq ▸ hf y hy)) hi
    have hFmem : ∀ i, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        discCoreMap4D (A.F i) u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing :=
      fun i u hu => Or.inl (by
        rw [discCoreMap4D_eq_core (A.F i) ⟨u, hu⟩]
        exact (A.F i).range_core_subset ⟨_, rfl⟩)
    have htrF : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y := fun i =>
      htr_of i _ (hFmem i) fun hi => hLs_mem i hi _ (by simp)
    have htrGP : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGPlus (A.G i)) p y := fun i =>
      htr_of i _ (fun u _ => Or.inr (swarmW04E_GPlus_mem _ u)) fun hi => hLs_mem i hi _ (by simp)
    have htrGM : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGMinus (A.G i)) p y := fun i =>
      htr_of i _ (fun u _ => Or.inr (swarmW04E_GMinus_mem _ u)) fun hi => hLs_mem i hi _ (by simp)
    have htrG : ∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u := by
      intro i s p hp u hu
      rw [swarmW04E_sphereLocalCoreMap4D_eq]
      split_ifs
      · exact htrGP i p hp u hu
      · exact htrGM i p hp u hu
    -- finiteness from transversality on compact sets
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
    have hfinF : {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        (hfin_of _ (swarmW03_contMDiff_discCoreMap4D _) (htrF i)).image
          (fun pq : Euc 2 × Euc 2 => (pq.1, i, pq.2))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hy, hEq⟩
      have hi : i ∈ I := hIdx i p hp (hEq ▸ hFmem i y hy)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨(p, y), ⟨hp, hy, hEq⟩, rfl⟩⟩
    have hfinG : {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        ((hfin_of _ (swarmW04E_contMDiff_GPlus _) (htrGP i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemispherePlus pq.2, sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2))).union
        ((hfin_of _ (swarmW04E_contMDiff_GMinus _) (htrGM i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemisphereMinusOriented pq.2,
              sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2)))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hEq⟩
      have hi : i ∈ I := hIdx i p hp (Or.inr (hEq ▸ (A.G i).range_core_subset ⟨y, rfl⟩))
      refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      have hcore := swarmW04E_core_eq_hemi (A.G i) y
      have hpar := sphereLocalParam4D_sphereLocalCoord4D y
      have hu := swarmW04E_sphereLocalCoord4D_norm_le y
      unfold sphereLocalParam4D at hpar
      by_cases hy2 : 0 ≤ (y : Euc 3) 2
      · rw [ite_eq_left hy2] at hcore hpar
        refine Or.inl ⟨(p, sphereLocalCoord4D y),
          ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact Subtype.ext hpar
      · rw [ite_eq_right hy2] at hcore hpar
        refine Or.inr ⟨(p, sphereLocalCoord4D y),
          ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        exact Subtype.ext hpar
    have havoid : ∀ p ∈ swarmW04InnerDisc W.ε, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a := by
      intro p hp a b hab hEq hW
      have hIdxS : ∀ c : SheetDom ι, W.wCore p = sheetCore A.F A.G c →
          swarmW04ESheetIdx c ∈ I := by
        rintro (⟨i, x⟩ | ⟨i, u⟩) hc
        · exact hIdx i p hp (Or.inl (by rw [hc]; exact (A.F i).range_core_subset ⟨x, rfl⟩))
        · exact hIdx i p hp (Or.inr (by rw [hc]; exact (A.G i).range_core_subset ⟨u, rfl⟩))
      exact hpts p hp ⟨a, b, hab, hIdxS a hW, hIdxS b (hW.trans hEq), hW.symm,
        (hW.trans hEq).symm⟩
    exact ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG, htrF, hfinF, htrG, hfinG, havoid⟩
  choose b ρ Φ W hρ0 hρ1 hsm hinj hbij hsub hF hG htr hfin htrG hfinG havoid using hW_ex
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
  have hcl : ∀ k : D.κ, ∃ c ρ' : ℝ, 0 < c ∧ c ≤ ρ k / 16 ∧ 0 < ρ' ∧ ρ' ≤ ρ k ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ k (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (A.F (D.pair k).firstDisc).core) ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ k (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ Set.range (A.F (D.pair k).secondDisc).core) ∧
      (∀ z ∈ swarmW04BModelObstacle c, Φ k z ∈ stage3WhitneyObstacle P A.F) ∧
      ∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
        (Φ k z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c) := fun k =>
    swarmW04B_exists_cleanCollar D k (hρ0 k) (hρ1 k) (hsm k).continuousOn (hinj k) (hsub k)
      (((hNavoid k).mono_left interior_subset).mono_right Set.subset_union_left) (hF k) (hG k)
  choose c ρ' hc0 hcle hρ'0 hρ'le hFc hGc himg hclean using hcl
  exact ⟨{ D := D, N := N, orient := b, ρ_c := ρ, Φ_col := Φ, W := W, c := c, ρ_cl := ρ'
           N_compact := hNcpt, image_sub := hIN, N_avoid := hNavoid, N_pw := hNpw,
           N_lf := hNlf, N_small := hNsmall, ρ_c_pos := hρ0,
           ρ_c_lt := hρ1, Φ_smooth := hsm, Φ_inj := hinj, Φ_bij := hbij,
           Φ_sub := hsub, Φ_F := hF, Φ_G := hG, W_lf := hW_lf, inner_transverse := htr,
           inner_finite := hfin, c_pos := hc0, c_le := hcle, ρ_cl_pos := hρ'0,
           ρ_cl_le := hρ'le, model_F_core := hFc, model_G_core := hGc,
           model_in_obstacle := himg, clean := hclean,
           G_transverse := htrG, G_finite := hfinG, avoid_dp := havoid }⟩

end GPFamily

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04E_sphereLocalCoreMap4D_eq
#print axioms Poincare4DModern.Core.swarmW04E_sphereLocalCoord4D_norm_le
#print axioms Poincare4DModern.Core.swarmW04E_cassonDP_finite
#print axioms Poincare4DModern.Core.swarmW04E_exists_GPFamily
