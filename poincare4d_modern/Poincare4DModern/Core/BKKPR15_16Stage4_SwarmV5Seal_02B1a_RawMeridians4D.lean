import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_01A_SlipShieldAndEnv4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_01B_SlipMeridians4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CapsAndClause64D

/-!
# Swarm V5 Seal — Module 02B1a: Unified Raw Meridians & Strip-Ellipse Covers (`SwarmV5RawMerData`)

Packages the unified raw meridian family indexed by `(k, sideB, isSym) : B.S3.S.κ × Bool × Bool`:
- `isSym = false`: canonical corner meridians `(B.S3.pkg.lift k).meridian{A,B}`,
- `isSym = true`: symmetric-contraction slip meridians `swarmV5SlipMer sideB`,

together with:
- finite target-disc fibers `hFib_fin`, countable `B.S3.S.κ`,
- strip-ellipse covers `E_disc i` covering all `outerCollar` hits on `F' i`,
- unique transverse hits `y_hit a` on `F'` off `swarmW07SheetDP` and off every `E_disc`,
- global pairwise disjointness `hRaw_disj_all` across ALL `(k, sideB, isSym)`.
-/

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Filter Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section RawMeridians

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Fold a finite positive lower bound over a `Fintype`. -/
lemma swarmV5_finset_fold_min_pos {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  have hgen : ∀ s : Finset α,
      0 < s.fold min ε₀ f ∧ s.fold min ε₀ f ≤ ε₀ ∧ ∀ i ∈ s, s.fold min ε₀ f ≤ f i := by
    intro s
    refine Finset.induction_on s (by simp [hε₀]) fun a s ha ⟨hpos, hle0, hles⟩ => ?_
    rw [Finset.fold_insert ha]
    refine ⟨lt_min (hf a) hpos, (min_le_right _ _).trans hle0, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hles i his)
  obtain ⟨h1, h2, h3⟩ := hgen Finset.univ
  exact ⟨Finset.univ.fold min ε₀ f, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩

/-- Reindex a locally finite family along a finite-fiber map. -/
lemma swarmV5_locallyFinite_reindex {X α β : Type*} [TopologicalSpace X]
    {U : β → Set X} (hU : LocallyFinite U) {f : α → β} (hfib : ∀ b, {a : α | f a = b}.Finite) :
    LocallyFinite (fun a : α => U (f a)) := fun x => by
  obtain ⟨V, hV, hfin⟩ := hU x
  refine ⟨V, hV, (hfin.biUnion fun b _ => hfib b).subset fun a ha => Set.mem_iUnion₂.mpr ⟨f a, ha, rfl⟩⟩

private lemma swarmV5_cast_D_apply_raw
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {α : Type*} (F : ∀ D : Stage3DiscWhitneyArcs_A4 A, D.κ → α)
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (x : D₁.κ) :
    F D₁ x = F D₂ (hD ▸ x) := by
  subst hD; rfl

/-- Target disc index `i : ι` hit by meridian `(k, sideB, isSym)` (`true` = B hitting `firstDisc`,
`false` = A hitting `secondDisc`). -/
def swarmV5TargetDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (kbs : B.S3.S.κ × Bool × Bool) : ι :=
  if kbs.2.1 then (B.S3.S.whitneyPair kbs.1).firstDisc else (B.S3.S.whitneyPair kbs.1).secondDisc

/-- Unified raw meridian boundary for `(k, sideB, isSym)`. -/
def swarmV5RawMerBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (kbs : B.S3.S.κ × Bool × Bool) :
    FramedDiskBoundary M K :=
  if kbs.2.2 then
    swarmV5SlipMerBdy kbs.2.1 (B.slipChart kbs.1).chart (B.slipChart kbs.1).scale_four
  else if kbs.2.1 then
    preparedWeakenBoundary
      ((B.S3.pkg.lift kbs.1).model.toThickened.basisB ((0 : Fin 1).cast (B.S3.pkg.lift kbs.1).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S)
  else
    preparedWeakenBoundary
      ((B.S3.pkg.lift kbs.1).model.toThickened.basisA ((0 : Fin 1).cast (B.S3.pkg.lift kbs.1).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S)

/-- Unified raw meridian disc for `(k, sideB, isSym)`. -/
def swarmV5RawMerDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (kbs : B.S3.S.κ × Bool × Bool) :
    CInfFramedDisc (swarmV5RawMerBdy B kbs) :=
  match kbs with
  | (k, b, true) => swarmV5SlipMer b (B.slipChart k).chart (B.slipChart k).scale_four
  | (k, true, false) => (B.S3.pkg.lift k).meridianB
  | (k, false, false) => (B.S3.pkg.lift k).meridianA

lemma swarmV5TargetDisc_eq_pairArcIndex
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (kbs : B.S3.S.κ × Bool × Bool) :
    swarmV5TargetDisc B kbs = pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ kbs.1, kbs.2.1) := by
  have hcast : pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ kbs.1, kbs.2.1) =
      pairArcIndex A B.B0.B11.F.D.pair (swarmV5ToF B kbs.1, kbs.2.1) :=
    swarmV5_cast_D_apply_raw (fun D x => pairArcIndex A D.pair (x, kbs.2.1)) B.B0.hcol_D (B.hκ_eq ▸ kbs.1)
  rw [hcast]; rcases kbs with ⟨k, _ | _, _⟩
  · simpa [swarmV5TargetDisc, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint, swarmV5ToF] using B.hpair_snd k
  · simpa [swarmV5TargetDisc, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint, swarmV5ToF] using B.hpair_fst k

lemma swarmV5RawMerDisc_subset_slipImgBall
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (kbs : B.S3.S.κ × Bool × Bool) :
    Set.range (swarmV5RawMerDisc B kbs).framing ⊆ (B.slipChart kbs.1).chart.imgBall := by
  rcases kbs with ⟨k, b, s⟩
  have hcor_sub : (B.S3.pkg.CC.chart k).chart.imgBall ⊆ (B.slipChart k).chart.imgBall := by
    rw [B.hcorner_chart_eq k, B.hslip_chart_eq k]
    exact B.B0.corner_imgBall_sub_slip (swarmV5ToF B k)
  cases s
  · cases b
    · exact (B.S3.pkg.rawMeridianFraming_subset_imgBall k false).trans hcor_sub
    · exact (B.S3.pkg.rawMeridianFraming_subset_imgBall k true).trans hcor_sub
  · rintro _ ⟨p, rfl⟩
    obtain ⟨z, hz, hzeq⟩ := swarmV5SlipMer_mem_shield b (B.slipChart k).chart (B.slipChart k).scale_four p
    have h4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hz.1
    exact hzeq ▸ (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le ⟨z, h4, rfl⟩

/-- Packaged unified raw meridian data and strip-ellipse covers for `B`. -/
structure SwarmV5RawMerData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) where
  hκ_cnt : Countable B.S3.S.κ
  N_disc : ι → ℕ
  E_disc : ∀ i : ι, Fin (N_disc i) → EmbeddedDisc2D
  hE_sub : ∀ i r_idx, (E_disc i r_idx).disc ⊆ OpenD2
  hE_pw : ∀ i, Pairwise fun r₁ r₂ => Disjoint (E_disc i r₁).disc (E_disc i r₂).disc
  hE_rect : ∀ i r_idx, ∃ k' side, pairArcIndex A B.B0.col.D.pair (k', side) = i ∧
    (E_disc i r_idx).disc ⊆ swarmW04HStripDiffeo B.B0.col k' side ''
      {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side}
  hE_cov : ∀ i (u : ClosedD2),
    (B.S3.S.F' i).core u ∈ (⋃ l : B.S3.S.κ, Set.range (B.S3.S.outerCollar l).collarMap) →
    ∃ r_idx, u.1 ∈ (E_disc i r_idx).disc
  hFib_fin : ∀ i : ι, {a : B.S3.S.κ × Bool × Bool | swarmV5TargetDisc B a = i}.Finite
  y_hit : B.S3.S.κ × Bool × Bool → ClosedD2
  hy_eq : ∀ a, (swarmV5RawMerDisc B a).core ⟨0, mem_closedBall_self zero_le_one⟩ =
    (B.S3.S.F' (swarmV5TargetDisc B a)).core (y_hit a)
  hy_tr : ∀ a, IsManifoldTransverseAt 4 (discCoreMap4D (swarmV5RawMerDisc B a))
    (discCoreMap4D (B.S3.S.F' (swarmV5TargetDisc B a))) 0 (y_hit a).1
  hy_open : ∀ a, (y_hit a).1 ∈ OpenD2
  hy_notDP : ∀ a, (y_hit a).1 ∉ swarmW07SheetDP B.S3.S (swarmV5TargetDisc B a)
  hy_notE : ∀ a (r_idx : Fin (N_disc (swarmV5TargetDisc B a))), (y_hit a).1 ∉ (E_disc _ r_idx).disc
  hy_off0 : ∀ a (p : StandardHandle), (p.1 : Euc 2) ≠ 0 →
    (swarmV5RawMerDisc B a).framing p ∉ stage3WhitneyObstacle P B.S3.S.F'
  hy_uniq : ∀ a (j : ι) (x y : ClosedD2), (swarmV5RawMerDisc B a).core x = (B.S3.S.F' j).core y →
    j = swarmV5TargetDisc B a ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit a
  hy_inj : ∀ a, Function.Injective (swarmV5RawMerDisc B a).framing
  hy_bij : ∀ a (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((swarmV5RawMerDisc B a).extMap (handleToEuc4 p)) ∘
      (swarmV5RawMerDisc B a).extMap) (handleToEuc4 p))
  hy_pw : ∀ a₁ a₂, swarmV5TargetDisc B a₁ = swarmV5TargetDisc B a₂ → a₁ ≠ a₂ →
    (y_hit a₁).1 ≠ (y_hit a₂).1
  hRaw_disj_all : ∀ a₁ a₂ (p q : StandardHandle), (a₁, p) ≠ (a₂, q) →
    (swarmV5RawMerDisc B a₁).framing p ≠ (swarmV5RawMerDisc B a₂).framing q

set_option maxHeartbeats 1200000 in
/-- Unconditional construction of `SwarmV5RawMerData B`. -/
theorem swarmV5_exists_rawMerData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) :
    Nonempty (SwarmV5RawMerData B) := by
  classical
  let S := B.S3.S
  let pkg := B.S3.pkg
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hκ_cnt : Countable S.κ :=
    swarmW09B_countable_of_locallyFinite_nonempty S.whitney_lf fun l =>
      ⟨(S.whitney l).core ⟨0, mem_closedBall_self zero_le_one⟩,
        (S.whitney l).range_core_subset ⟨_, rfl⟩⟩
  have hFib_fin : ∀ i : ι, {a : S.κ × Bool × Bool | swarmV5TargetDisc B a = i}.Finite := fun i => by
    have h1 := swarmW04H_finite_arcs_on_disc B.B0.col i
    let f : (B.B0.col.D.κ × Bool) × Bool → S.κ × Bool × Bool :=
      fun p => (B.hκ_eq.symm ▸ p.1.1, p.1.2, p.2)
    have hsub : {a : S.κ × Bool × Bool | swarmV5TargetDisc B a = i} ⊆
        f '' ({a | pairArcIndex A B.B0.col.D.pair a = i} ×ˢ (Set.univ : Set Bool)) := by
      rintro ⟨k, b, s⟩ hk
      refine ⟨((B.hκ_eq ▸ k, b), s), ⟨(swarmV5TargetDisc_eq_pairArcIndex B (k, b, s)).symm.trans hk, trivial⟩, ?_⟩
      dsimp only [f]
      have hcast_back : ∀ {α β : Type} (h : α = β) (x : α), h.symm ▸ (h ▸ x) = x := fun h x => by cases h; rfl
      rw [hcast_back B.hκ_eq k]
    exact ((h1.prod Set.finite_univ).image f).subset hsub
  have hE_ex : ∀ i : ι, ∃ (N : ℕ) (E : Fin N → EmbeddedDisc2D),
      (∀ r_idx, (E r_idx).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint (E r₁).disc (E r₂).disc) ∧
      (∀ r_idx, ∃ k' side, pairArcIndex A B.B0.col.D.pair (k', side) = i ∧
        (E r_idx).disc ⊆ swarmW04HStripDiffeo B.B0.col k' side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side}) ∧
      (∀ u : ClosedD2, (S.F' i).core u ∈ (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) →
        ∃ r_idx, u.1 ∈ (E r_idx).disc) := fun i => by
    obtain ⟨N, E, hsub, hpw, hrect, hcov⟩ :=
      swarmW10_stripEllipses_of_collarData B.B0.col B.B0.δ_s
        B.B0.hδ_s_pos B.B0.hδ_s_lt B.B0.hδ_s_r1 B.B0.hδ_s_r2 i
    refine ⟨N, E, hsub, hpw, hrect, fun u hu => hcov u ?_⟩
    rw [← B.hF'_core_eq i]
    obtain ⟨l, hl⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨B.hκ_eq ▸ l, by rwa [← B.hcol_eq l]⟩
  choose N_disc E_disc hE_sub hE_pw hE_rect hE_cov using hE_ex
  have hHit_ex : ∀ a : S.κ × Bool × Bool, ∃ y_hit : ClosedD2,
      (swarmV5RawMerDisc B a).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (S.F' (swarmV5TargetDisc B a)).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (swarmV5RawMerDisc B a))
        (discCoreMap4D (S.F' (swarmV5TargetDisc B a))) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP S (swarmV5TargetDisc B a) ∧
      (∀ r_idx : Fin (N_disc (swarmV5TargetDisc B a)), y_hit.1 ∉ (E_disc _ r_idx).disc) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
        (swarmV5RawMerDisc B a).framing p ∉ stage3WhitneyObstacle P S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), (swarmV5RawMerDisc B a).core x = (S.F' j).core y →
        j = swarmV5TargetDisc B a ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) ∧
      Function.Injective (swarmV5RawMerDisc B a).framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmV5RawMerDisc B a).extMap (handleToEuc4 p)) ∘
          (swarmV5RawMerDisc B a).extMap) (handleToEuc4 p))) := by
    rintro ⟨k, b, s⟩
    cases s
    · have hL_eq : pkg.lift k = pkg.CC.cliffordModel k := pkg.lift_eq_canonical k
      cases b
      · obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianA_unique_sheet_hit pkg.CC k
        have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
            (pkg.CC.cliffordModel k).meridianA.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs =>
          hp ((swarmModelMeridianA_framing_mem_planes_iff p).mp
            (pkg.CC.clean k _ (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)) hobs))
        have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
          by_contra hne
          exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
        subst hx0
        have hy_open : y_hit.1 ∈ OpenD2 := by
          by_contra hnot
          exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
            (hhit ▸ (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
              (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianA_in_ball2
                ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)))
            (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
        have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).secondDisc := by
          rintro ⟨_, l, v, hne, hEq⟩
          obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
          exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
        have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
            L = pkg.CC.cliffordModel k →
            L.meridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).secondDisc).core y_hit ∧
            IsManifoldTransverseAt 4 (discCoreMap4D L.meridianA) (discCoreMap4D (S.F' (S.whitneyPair k).secondDisc)) 0 y_hit.1 ∧
            (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianA.framing p ∉ stage3WhitneyObstacle P S.F') ∧
            (∀ l u v, L.meridianA.core u = (S.F' l).core v →
              l = (S.whitneyPair k).secondDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
            (∀ p : StandardHandle, Function.Bijective
              (fderiv ℝ (chartAt Euc4 (L.meridianA.extMap (handleToEuc4 p)) ∘ L.meridianA.extMap) (handleToEuc4 p))) := by
          rintro L rfl
          exact ⟨hhit, htr, hoff, huniq, swarmLift_meridianA_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
            (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)⟩
        obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) hL_eq
        refine ⟨y_hit, h1, h2, hy_open, hy_notDP, fun r_idx hmem => ?_, h6, h7, pkg.meridianA_framing_injective k, h9⟩
        obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).secondDisc r_idx
        exact swarmV5_corMer_stripBox_clear B k false (by simpa using h1) k' side hidx (hrect hmem)
      · obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianB_unique_sheet_hit pkg.CC k
        have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
            (pkg.CC.cliffordModel k).meridianB.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs =>
          hp ((swarmModelMeridianB_framing_mem_planes_iff p).mp
            (pkg.CC.clean k _ (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) hobs))
        have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
          by_contra hne
          exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
        subst hx0
        have hy_open : y_hit.1 ∈ OpenD2 := by
          by_contra hnot
          exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
            (hhit ▸ (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
              (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianB_in_ball2
                ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)))
            (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
        have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).firstDisc := by
          rintro ⟨_, l, v, hne, hEq⟩
          obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
          exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
        have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
            L = pkg.CC.cliffordModel k →
            L.meridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).firstDisc).core y_hit ∧
            IsManifoldTransverseAt 4 (discCoreMap4D L.meridianB) (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc)) 0 y_hit.1 ∧
            (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianB.framing p ∉ stage3WhitneyObstacle P S.F') ∧
            (∀ l u v, L.meridianB.core u = (S.F' l).core v →
              l = (S.whitneyPair k).firstDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
            (∀ p : StandardHandle, Function.Bijective
              (fderiv ℝ (chartAt Euc4 (L.meridianB.extMap (handleToEuc4 p)) ∘ L.meridianB.extMap) (handleToEuc4 p))) := by
          rintro L rfl
          exact ⟨hhit, htr, hoff, huniq, swarmLift_meridianB_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
            (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)⟩
        obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) hL_eq
        refine ⟨y_hit, h1, h2, hy_open, hy_notDP, fun r_idx hmem => ?_, h6, h7, pkg.meridianB_framing_injective k, h9⟩
        obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).firstDisc r_idx
        exact swarmV5_corMer_stripBox_clear B k true (by simpa using h1) k' side hidx (hrect hmem)
    · obtain ⟨y_hit, h1, h2, hy_open, hy_notDP, hy_strip⟩ := swarmV5SlipMer_unique_hit B k b
      have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
          (swarmV5SlipMer b (B.slipChart k).chart (B.slipChart k).scale_four).framing p ∉ stage3WhitneyObstacle P S.F' :=
        swarmV5SlipMer_off_zero_clear B k b
      have huniq : ∀ (j : ι) (x y : ClosedD2),
          (swarmV5SlipMer b (B.slipChart k).chart (B.slipChart k).scale_four).core x = (S.F' j).core y →
          j = (if b then (S.whitneyPair k).firstDisc else (S.whitneyPair k).secondDisc) ∧
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit := by
        intro j x y hEq
        have hx0 : x = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
          by_contra hne
          exact hoff (x, ⟨0, mem_closedBall_self zero_le_one⟩) hne (hEq ▸ Or.inr (mem_iUnion.mpr ⟨j, y, rfl⟩)))
        subst hx0
        have hEq2 : (S.F' j).core y = (S.F' _).core y_hit := hEq.symm.trans h1
        by_contra hne
        have hne_pair : (j, y) ≠ (if b then (S.whitneyPair k).firstDisc else (S.whitneyPair k).secondDisc, y_hit) :=
          fun h => hne ⟨congrArg Prod.fst h, rfl, congrArg Prod.snd h⟩
        exact hy_notDP ⟨y_hit.2, j, y, fun h => hne_pair (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2), hEq2.symm⟩
      refine ⟨y_hit, h1, h2, hy_open, hy_notDP, fun r_idx hmem => ?_, hoff, huniq,
        swarmV5SlipMer_inj b (B.slipChart k).chart (B.slipChart k).scale_four,
        swarmV5SlipMer_bij b (B.slipChart k).chart (B.slipChart k).scale_four⟩
      obtain ⟨k', side, hidx, hrect⟩ := hE_rect _ r_idx
      exact hy_strip k' side hidx (hrect hmem)
  choose y_hit hy_eq hy_tr hy_open hy_notDP hy_notE hy_off0 hy_uniq hy_inj hy_bij using hHit_ex
  have hRaw_disj_all : ∀ a₁ a₂ (p q : StandardHandle), (a₁, p) ≠ (a₂, q) →
      (swarmV5RawMerDisc B a₁).framing p ≠ (swarmV5RawMerDisc B a₂).framing q := by
    rintro ⟨k₁, b₁, s₁⟩ ⟨k₂, b₂, s₂⟩ p q hne hEq
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hs : s₁ = s₂
      · subst hs
        by_cases hb : b₁ = b₂
        · subst hb; exact hne (congrArg (Prod.mk (k₁, b₁, s₁)) (hy_inj (k₁, b₁, s₁) hEq))
        · cases s₁
          · cases b₁ <;> cases b₂
            · exact hb rfl
            · exact Set.disjoint_left.mp (pkg.lift k₁).meridians_disjoint ⟨p, rfl⟩ ⟨q, hEq.symm⟩
            · exact Set.disjoint_left.mp (pkg.lift k₁).meridians_disjoint.symm ⟨p, rfl⟩ ⟨q, hEq.symm⟩
            · exact hb rfl
          · have hmem4 : ∀ (side : Bool) (w : StandardHandle),
                (if side then symFlatMeridianB swarmV5SymEtaM w else symFlatMeridianA swarmV5SymEtaM w) ∈
                  Metric.closedBall (0 : Euc4) 4 := fun side w => by
              cases side
              · exact (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))
                  (swarmV5_symFlatMeridianA_mem_shield w).1
              · exact (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))
                  (swarmV5_symFlatMeridianB_mem_shield w).1
            have hfr_eq : ∀ (side : Bool) (w : StandardHandle),
                (swarmV5RawMerDisc B (k₁, side, true)).framing w =
                  (B.slipChart k₁).chart.scaledEmbed
                    (if side then symFlatMeridianB swarmV5SymEtaM w else symFlatMeridianA swarmV5SymEtaM w) := by
              intro side w; cases side <;> rfl
            rw [hfr_eq b₁ p, hfr_eq b₂ q] at hEq
            have hzEq := (B.slipChart k₁).chart.scaledEmbed_injOn (B.slipChart k₁).scale_four.le
              (hmem4 b₁ p) (hmem4 b₂ q) hEq
            have h0A : ∀ w : StandardHandle, -(1 / 8 : ℝ) ≤ (symFlatMeridianA swarmV5SymEtaM w) 0 := fun w => by
              have hco : |w.1.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 w.1)
              have hv : (symFlatMeridianA swarmV5SymEtaM w) 0 = (1 / 8 : ℝ) * w.1.1 0 := by simp [symFlatMeridianA]
              rw [hv]; linarith [(abs_le.mp hco).1]
            have h0B : ∀ w : StandardHandle, (symFlatMeridianB swarmV5SymEtaM w) 0 ≤ -(15 / 16 : ℝ) := fun w => by
              have hco : |w.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.2.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 w.2)
              have hv : (symFlatMeridianB swarmV5SymEtaM w) 0 = -1 + (1 / 16 : ℝ) * w.2.1 0 := by
                simp [symFlatMeridianB, swarmV5SymEtaM]
              rw [hv]; linarith [(abs_le.mp hco).2]
            cases b₁ <;> cases b₂
            · exact hb rfl
            · have h0 := congrArg (fun v : Euc4 => v 0) hzEq; simp only [Bool.false_eq_true, ↓reduceIte] at h0; linarith [h0A p, h0B q]
            · have h0 := congrArg (fun v : Euc4 => v 0) hzEq; simp only [Bool.false_eq_true, ↓reduceIte] at h0; linarith [h0B p, h0A q]
            · exact hb rfl
      · have hcor_vs_sh : ∀ (bc bs : Bool) (pc ps : StandardHandle),
            (swarmV5RawMerDisc B (k₁, bc, false)).framing pc ≠ (swarmV5RawMerDisc B (k₁, bs, true)).framing ps := by
          intro bc bs pc ps hE
          have h2 : (swarmV5RawMerDisc B (k₁, bc, false)).framing pc ∈
              (pkg.CC.chart k₁).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 := by
            cases bc
            · exact (pkg.lift k₁).meridianA_in_ball2 ⟨pc, rfl⟩
            · exact (pkg.lift k₁).meridianB_in_ball2 ⟨pc, rfl⟩
          obtain ⟨u1, hu1, h1⟩ := h2
          obtain ⟨z2, hz2, h2s⟩ := swarmV5SlipMer_mem_shield bs (B.slipChart k₁).chart (B.slipChart k₁).scale_four ps
          have h1_4 : (1 / 14 : ℝ) • u1 ∈ Metric.closedBall (0 : Euc4) 4 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [mem_ball_zero_iff.mp hu1]
          have h2_4 : z2 ∈ Metric.closedBall (0 : Euc4) 4 :=
            (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hz2.1
          have h1' : (B.slipChart k₁).chart.scaledEmbed ((1 / 14 : ℝ) • u1) =
              (swarmV5RawMerDisc B (k₁, bc, false)).framing pc := by
            rw [← B.hcor_in_slip_small k₁ u1]; exact h1
          have hzeq := (B.slipChart k₁).chart.scaledEmbed_injOn (B.slipChart k₁).scale_four.le h1_4 h2_4
            (h1'.trans (hE.trans h2s.symm))
          have hlt : ‖(1 / 14 : ℝ) • u1‖ < 1 / 4 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_ball_zero_iff.mp hu1]
          have hge : (1 / 4 : ℝ) ≤ ‖z2‖ := swarmV5_symShield_norm_ge_quarter hz2
          rw [hzeq] at hlt; linarith
        cases s₁ <;> cases s₂
        · exact hs rfl
        · exact hcor_vs_sh b₁ b₂ p q hEq
        · exact hcor_vs_sh b₂ b₁ q p hEq.symm
        · exact hs rfl
    · exact Set.disjoint_left.mp (B.hslip_pw hk)
        (swarmV5RawMerDisc_subset_slipImgBall B (k₁, b₁, s₁) ⟨p, rfl⟩)
        (hEq ▸ swarmV5RawMerDisc_subset_slipImgBall B (k₂, b₂, s₂) ⟨q, rfl⟩)
  have hy_pw : ∀ a₁ a₂, swarmV5TargetDisc B a₁ = swarmV5TargetDisc B a₂ → a₁ ≠ a₂ →
      (y_hit a₁).1 ≠ (y_hit a₂).1 := fun a₁ a₂ hi hne hEq =>
    hRaw_disj_all a₁ a₂ (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      (fun h => hne (congrArg Prod.fst h))
      (by change (swarmV5RawMerDisc B a₁).core _ = (swarmV5RawMerDisc B a₂).core _
          rw [hy_eq a₁, hy_eq a₂, ← hi, Subtype.ext hEq])
  exact ⟨⟨hκ_cnt, N_disc, E_disc, hE_sub, hE_pw, hE_rect, hE_cov, hFib_fin,
    y_hit, hy_eq, hy_tr, hy_open, hy_notDP, hy_notE, hy_off0, hy_uniq, hy_inj, hy_bij, hy_pw, hRaw_disj_all⟩⟩

end RawMeridians

end Poincare4DModern.Core
