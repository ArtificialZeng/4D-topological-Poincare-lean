import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03A1_ThinMonoAndDpChart4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03A2: Global Transverse Double-Point 4-Boxes
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03A2_GlobalDpBoxes4D`)

Unconditionally constructs `Sub24NeckDpBoxData Qv hLift r_ext D_ext Z_base` (locally finite,
pairwise-disjoint transverse 4-boxes `dpBox p R` around all Whitney double points with exact
Euclidean-ball preimages on every Whitney core `W_m.core`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section GlobalDpBoxes

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Neck_euc2Prod_norm_fst (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, 0)‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, mkEuc4]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, 0)), norm_nonneg u]

private lemma sub24Neck_euc2Prod_norm_snd (v : Euc 2) :
    ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, mkEuc4]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]

/-- Packaged global locally finite family of transverse double-point 4-boxes `dpBox p R`
(`R ∈ (0, 3 * r_p p]`) around all Whitney double points `p ∈ Sub24NeckDpSet Qv`. -/
structure Sub24NeckDpBoxData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (r_ext : Qv.Q.S.κ → ℝ) (D_ext : Qv.Q.S.κ → EmbeddedDisc2D)
    (Z_base : Set M) : Type where
  k₁ : Sub24NeckDpSet Qv → Qv.Q.S.κ
  l₁ : Sub24NeckDpSet Qv → Qv.Q.S.κ
  x₁ : Sub24NeckDpSet Qv → ClosedD2
  y₁ : Sub24NeckDpSet Qv → ClosedD2
  hne : ∀ p, (k₁ p, x₁ p) ≠ (l₁ p, y₁ p)
  hcore₁ : ∀ p, (Qv.Q.S.whitney (k₁ p)).core (x₁ p) = p.1
  hcore₂ : ∀ p, (Qv.Q.S.whitney (l₁ p)).core (y₁ p) = p.1
  hno_third : ∀ p m (u : ClosedD2), (Qv.Q.S.whitney m).core u = p.1 →
    (m, u) = (k₁ p, x₁ p) ∨ (m, u) = (l₁ p, y₁ p)
  Ψ : Sub24NeckDpSet Qv → Euc4 → M
  R_dom : Sub24NeckDpSet Qv → ℝ
  r_p : Sub24NeckDpSet Qv → ℝ
  hRdom_pos : ∀ p, 0 < R_dom p
  hrp_pos : ∀ p, 0 < r_p p
  h6rp_lt : ∀ p, 6 * r_p p < R_dom p
  hΨ_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ p) (Metric.ball (0 : Euc4) (R_dom p))
  hΨ_inj : ∀ p, Set.InjOn (Ψ p) (Metric.ball (0 : Euc4) (R_dom p))
  hΨ_bij : ∀ p, ∀ z ∈ Metric.ball (0 : Euc4) (R_dom p),
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ p z) ∘ Ψ p) z)
  hΨ_sheet₁ : ∀ p (u : Euc 2), ‖u‖ < R_dom p →
    Ψ p (euc2ProdToEuc4 (u, 0)) = discCoreMap4D (Qv.Q.S.whitney (k₁ p)) ((x₁ p).1 + u)
  hΨ_sheet₂ : ∀ p (v : Euc 2), ‖v‖ < R_dom p →
    Ψ p (euc2ProdToEuc4 (0, v)) = discCoreMap4D (Qv.Q.S.whitney (l₁ p)) ((y₁ p).1 + v)
  hΨ_0 : ∀ p, Ψ p 0 = p.1
  hBox_pw : Pairwise fun p q : Sub24NeckDpSet Qv =>
    Disjoint (sub24NeckProdBox (Ψ p) (3 * r_p p)) (sub24NeckProdBox (Ψ q) (3 * r_p q))
  hBox_lf : LocallyFinite fun p : Sub24NeckDpSet Qv => sub24NeckProdBox (Ψ p) (3 * r_p p)
  hBox_small : ∀ p, HasControlDiameter r η (sub24NeckProdBox (Ψ p) (3 * r_p p))
  hBox_disj_Z : ∀ p, Disjoint (sub24NeckProdBox (Ψ p) (3 * r_p p)) Z_base
  hBox_disj_baseObs : ∀ p, Disjoint (sub24NeckProdBox (Ψ p) (3 * r_p p))
    (s24cBaseObs Qv (s24cParTorusShellUnion Qv))
  hBox_disj_collar : ∀ p k, Disjoint (sub24NeckProdBox (Ψ p) (3 * r_p p))
    (Set.range (Qv.Q.S.outerCollar k).collarMap)
  hBox_disj_extBody : ∀ p k, Disjoint (sub24NeckProdBox (Ψ p) (3 * r_p p))
    ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      (Metric.closedBall (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z ≤ r_ext k ^ 2}))
  hBox_disj_foreignWhit : ∀ p m, m ≠ k₁ p → m ≠ l₁ p →
    Disjoint (sub24NeckProdBox (Ψ p) (3 * r_p p)) (Set.range (Qv.Q.S.whitney m).core)
  hBox_preimage : ∀ p m (u : ClosedD2) {R : ℝ}, 0 < R → R ≤ 3 * r_p p →
    ((Qv.Q.S.whitney m).core u ∈ sub24NeckProdBox (Ψ p) R ↔
      (m = k₁ p ∧ ‖u.1 - (x₁ p).1‖ ≤ R) ∨ (m = l₁ p ∧ ‖u.1 - (y₁ p).1‖ ≤ R))
  hBall_half : ∀ p,
    Metric.closedBall (x₁ p).1 (3 * r_p p) ⊆ Metric.ball (0 : Euc 2) (1 / 2) ∧
    Metric.closedBall (y₁ p).1 (3 * r_p p) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hBall_disj_extDisc : ∀ p,
    Disjoint (Metric.closedBall (x₁ p).1 (3 * r_p p)) (D_ext (k₁ p)).disc ∧
    Disjoint (Metric.closedBall (y₁ p).1 (3 * r_p p)) (D_ext (l₁ p)).disc
  hBall_self_disj : ∀ p, k₁ p = l₁ p →
    Disjoint (Metric.closedBall (x₁ p).1 (3 * r_p p)) (Metric.closedBall (y₁ p).1 (3 * r_p p))

/-- Closed 4-box of radius `R` around double point `p`. -/
def Sub24NeckDpBoxData.dpBox
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (p : Sub24NeckDpSet Qv) (R : ℝ) : Set M :=
  sub24NeckProdBox (dp.Ψ p) R

lemma Sub24NeckDpBoxData.isCompact_dpBox
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (p : Sub24NeckDpSet Qv) {R : ℝ} (hRle : R ≤ 3 * dp.r_p p) :
    IsCompact (dp.dpBox p R) := by
  have hsub : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) R ×ˢ Metric.closedBall (0 : Euc 2) R) ⊆
      Metric.ball (0 : Euc4) (dp.R_dom p) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [mem_ball_zero_iff]
    have h1 := sub24Neck_euc2Prod_norm_le_add u v
    have h2 : ‖u‖ ≤ R := mem_closedBall_zero_iff.mp hu
    have h3 : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp hv
    linarith [dp.h6rp_lt p]
  exact (((isCompact_closedBall (0 : Euc 2) R).prod (isCompact_closedBall (0 : Euc 2) R)).image
    euc2ProdToEuc4CLM.continuous).image_of_continuousOn ((dp.hΨ_cd p).continuousOn.mono hsub)

lemma Sub24NeckDpBoxData.dpBox_mono
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (p : Sub24NeckDpSet Qv) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    dp.dpBox p R₁ ⊆ dp.dpBox p R₂ :=
  Set.image_mono (Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall h)
    (Metric.closedBall_subset_closedBall h)))

private structure Sub24NeckDpBoxOne
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (r_ext : Qv.Q.S.κ → ℝ) (D_ext : Qv.Q.S.κ → EmbeddedDisc2D)
    (Z_base : Set M) (p : Sub24NeckDpSet Qv) : Type where
  k₁ : Qv.Q.S.κ
  l₁ : Qv.Q.S.κ
  x₁ : ClosedD2
  y₁ : ClosedD2
  R_dom : ℝ
  r_p : ℝ
  Ψ : Euc4 → M
  hne : (k₁, x₁) ≠ (l₁, y₁)
  hcore₁ : (Qv.Q.S.whitney k₁).core x₁ = p.1
  hcore₂ : (Qv.Q.S.whitney l₁).core y₁ = p.1
  hno3 : ∀ m (u : ClosedD2), (Qv.Q.S.whitney m).core u = p.1 → (m, u) = (k₁, x₁) ∨ (m, u) = (l₁, y₁)
  hRdom0 : 0 < R_dom
  hrp0 : 0 < r_p
  h6rp_lt : 6 * r_p < R_dom
  hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.ball (0 : Euc4) R_dom)
  hΨ_inj : Set.InjOn Ψ (Metric.ball (0 : Euc4) R_dom)
  hΨ_bij : ∀ z ∈ Metric.ball (0 : Euc4) R_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z)
  hΨ_s1 : ∀ u : Euc 2, ‖u‖ < R_dom → Ψ (euc2ProdToEuc4 (u, 0)) = discCoreMap4D (Qv.Q.S.whitney k₁) (x₁.1 + u)
  hΨ_s2 : ∀ v : Euc 2, ‖v‖ < R_dom → Ψ (euc2ProdToEuc4 (0, v)) = discCoreMap4D (Qv.Q.S.whitney l₁) (y₁.1 + v)
  hΨ0 : Ψ 0 = p.1
  hSep : ∀ q : Sub24NeckDpSet Qv, q ≠ p → sub24NeckProdBox Ψ (3 * r_p) ⊆ Metric.ball p.1 (dist p.1 q.1 / 3)
  hRdist : ∀ y ∈ sub24NeckProdBox Ψ (3 * r_p),
    dist (r p.1) (r y) < min 1 (η (r p.1) / 4) ∧ η (r p.1) / 2 < η (r y)
  hDisjZ : Disjoint (sub24NeckProdBox Ψ (3 * r_p)) Z_base
  hDisjObs : Disjoint (sub24NeckProdBox Ψ (3 * r_p)) (s24cBaseObs Qv (s24cParTorusShellUnion Qv))
  hDisjCol : Disjoint (sub24NeckProdBox Ψ (3 * r_p)) (⋃ k, Set.range (Qv.Q.S.outerCollar k).collarMap)
  hDisjExt : Disjoint (sub24NeckProdBox Ψ (3 * r_p)) (⋃ k, (Qv.Q.cornerChart k).chart.scaledEmbed ''
    (Metric.closedBall (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z ≤ r_ext k ^ 2}))
  hDisjFor : ∀ m, m ≠ k₁ → m ≠ l₁ → Disjoint (sub24NeckProdBox Ψ (3 * r_p)) (Set.range (Qv.Q.S.whitney m).core)
  hPre : ∀ m (u : ClosedD2) {R : ℝ}, 0 < R → R ≤ 3 * r_p →
    ((Qv.Q.S.whitney m).core u ∈ sub24NeckProdBox Ψ R ↔
      (m = k₁ ∧ ‖u.1 - x₁.1‖ ≤ R) ∨ (m = l₁ ∧ ‖u.1 - y₁.1‖ ≤ R))
  hHalfX : Metric.closedBall x₁.1 (3 * r_p) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hHalfY : Metric.closedBall y₁.1 (3 * r_p) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hDisjDX : Disjoint (Metric.closedBall x₁.1 (3 * r_p)) (D_ext k₁).disc
  hDisjDY : Disjoint (Metric.closedBall y₁.1 (3 * r_p)) (D_ext l₁).disc
  hSelfDisj : k₁ = l₁ → Disjoint (Metric.closedBall x₁.1 (3 * r_p)) (Metric.closedBall y₁.1 (3 * r_p))

set_option maxHeartbeats 800000 in
/-- **Unconditional Existence of Global Transverse Double-Point 4-Boxes (`sub24Neck_exists_dpBoxes`)**. -/
theorem sub24Neck_exists_dpBoxes
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D}
    (hr0 : ∀ l, 0 < r_ext l) (hrle : ∀ l, r_ext l ≤ 9 / 64) (hrgt : ∀ l, cliffR0 < r_ext l)
    (hParam : ∀ l, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney l) ((D_ext l).φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt (r_ext l) u))
    (hOwn : ∀ l, ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext l ^ 2 →
      (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z → x.1 ∈ (D_ext l).disc)
    (hFor : ∀ l m : Qv.Q.S.κ, m ≠ l → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
      cliffRhoSq z ≤ r_ext l ^ 2 →
      (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z)
    {Z_base : Set M} (hZb_cl : IsClosed Z_base)
    (hZb_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_base) :
    Nonempty (Sub24NeckDpBoxData Qv r_ext D_ext Z_base) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hColU_cl : IsClosed (⋃ k : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar k).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun k =>
      (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed
  have hExtU_cl : IsClosed (⋃ k : Qv.Q.S.κ, (Qv.Q.cornerChart k).chart.scaledEmbed ''
      (Metric.closedBall (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z ≤ r_ext k ^ 2})) := by
    refine (hFull.cornerChart_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro _ ⟨z, ⟨hz2, _⟩, rfl⟩
      exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
        ⟨z, Metric.closedBall_subset_closedBall (by norm_num) hz2, rfl⟩
    · have hcpt : IsCompact (Metric.closedBall (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z ≤ r_ext k ^ 2}) :=
        (isCompact_closedBall (0 : Euc4) 2).inter_right (isClosed_le continuous_cliffRhoSq continuous_const)
      exact (hcpt.image_of_continuousOn (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn
        (Qv.Q.cornerChart k).scale_four.le).mono fun z hz =>
          Metric.closedBall_subset_closedBall (by norm_num) hz.1)).isClosed
  have hBaseObs_cl : IsClosed (s24cBaseObs Qv (s24cParTorusShellUnion Qv)) :=
    s24cBaseObs_isClosed Qv hLift hFull (s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf)
  have hDpLF := sub24Neck_dpSet_lf_points Qv
  have hDisc_cl : ∀ k, IsClosed (D_ext k).disc := fun k =>
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      ((D_ext k).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
  have hOne (p : Sub24NeckDpSet Qv) : Nonempty (Sub24NeckDpBoxOne Qv r_ext D_ext Z_base p) := by
    rcases Set.mem_iUnion.mp p.2 with ⟨k₁, x₁, ⟨l₁, y₁, hne, hHit⟩, hp₁⟩
    have hp₂ : (Qv.Q.S.whitney l₁).core y₁ = p.1 := hHit.symm.trans hp₁
    have hno3 : ∀ m (u : ClosedD2), (Qv.Q.S.whitney m).core u = p.1 →
        (m, u) = (k₁, x₁) ∨ (m, u) = (l₁, y₁) := fun m u hmu => by
      by_contra hnot; push Not at hnot
      exact Qv.crossGeneric_v4.2 k₁ l₁ m x₁ y₁ u hne hnot.1.symm hnot.2.symm hHit (hp₁.trans hmu.symm)
    have hcdW : ∀ m, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney m)) := fun m =>
      (Qv.Q.S.whitney m).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hTr : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney k₁))
        (discCoreMap4D (Qv.Q.S.whitney l₁)) x₁.1 y₁.1 := by
      have h := Qv.crossGeneric_v4.1 k₁ l₁ x₁ y₁ hne
      simpa [discCoreMap4D_eq_core] using h
    obtain ⟨R_dom, Ψ, hRdom0, hΨ_cd, hΨ_inj, hΨ_bij, hΨ_s1, hΨ_s2, hΨ0⟩ :=
      sub24Neck_exists_transverse_dp_chart (hcdW k₁) (hcdW l₁)
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hHit) hTr
    rw [discCoreMap4D_eq_core, hp₁] at hΨ0
    have hOthers_cl : IsClosed (⋃ q : Sub24NeckDpSet Qv, ⋃ (_ : q ≠ p), ({q.1} : Set M)) := by
      refine (hDpLF.subset fun q => ?_).isClosed_iUnion fun q => ?_
      · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, rfl⟩; rfl
      · by_cases hqp : q = p
        · simp [hqp]
        · simp [hqp]
    have hp_not_other : p.1 ∉ ⋃ q : Sub24NeckDpSet Qv, ⋃ (_ : q ≠ p), ({q.1} : Set M) := by
      rintro hmem; rcases Set.mem_iUnion.mp hmem with ⟨q, hq⟩
      rcases Set.mem_iUnion.mp hq with ⟨hqp, hpq⟩
      exact hqp (Subtype.ext (Set.mem_singleton_iff.mp hpq).symm)
    obtain ⟨d_sep, hdsep0, hdsep⟩ := Metric.isOpen_iff.mp hOthers_cl.isOpen_compl p.1 hp_not_other
    have hForW_cl : IsClosed (⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k₁ ∧ m ≠ l₁), Set.range (Qv.Q.S.whitney m).core) := by
      refine (Qv.Q.S.whitney_lf.subset fun m => ?_).isClosed_iUnion fun m => ?_
      · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact (Qv.Q.S.whitney m).range_core_subset hy'
      · exact isClosed_iUnion_of_finite fun _ => (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed
    have hp_not_forW : p.1 ∉ ⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k₁ ∧ m ≠ l₁), Set.range (Qv.Q.S.whitney m).core := by
      intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨⟨hmk, hml⟩, u, hu⟩
      rcases hno3 m u hu with h | h
      · exact hmk (congrArg Prod.fst h)
      · exact hml (congrArg Prod.fst h)
    have hp_not_ext : p.1 ∉ ⋃ k, (Qv.Q.cornerChart k).chart.scaledEmbed ''
        (Metric.closedBall (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z ≤ r_ext k ^ 2}) := by
      intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨k, z, ⟨hz2, hrho⟩, hzEq⟩
      exact sub24Neck_no_dp_in_extDisc k (hr0 k) (hrle k) (hParam k) (hOwn k) (hFor k)
        hne hHit hz2 hrho (hp₁.trans hzEq.symm)
    have hx₁_half : ‖(x₁ : Euc 2)‖ < 1 / 2 := Qv.badCentral k₁ x₁ ⟨l₁, y₁, hne, hHit⟩
    have hy₁_half : ‖(y₁ : Euc 2)‖ < 1 / 2 := Qv.badCentral l₁ y₁ ⟨k₁, x₁, hne.symm, hHit.symm⟩
    have hx₁_notD : x₁.1 ∉ (D_ext k₁).disc := by
      rintro ⟨u, hu, hux⟩
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hqp := sub24NeckQuarterPt_props (hr0 k₁) (hrle k₁) (hu1.trans (by norm_num))
      have hEq : (Qv.Q.S.whitney k₁).core x₁ = (Qv.Q.cornerChart k₁).chart.scaledEmbed (sub24NeckQuarterPt (r_ext k₁) u) := by
        rw [← discCoreMap4D_eq_core, ← hux]; exact hParam k₁ u hu
      have hu1sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      exact sub24Neck_no_dp_in_extDisc k₁ (hr0 k₁) (hrle k₁) (hParam k₁) (hOwn k₁) (hFor k₁)
        hne hHit (Metric.ball_subset_closedBall hqp.2.1)
        (by rw [hqp.2.2]; nlinarith [sq_nonneg (r_ext k₁)]) hEq
    have hy₁_notD : y₁.1 ∉ (D_ext l₁).disc := by
      rintro ⟨u, hu, huy⟩
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hqp := sub24NeckQuarterPt_props (hr0 l₁) (hrle l₁) (hu1.trans (by norm_num))
      have hEq : (Qv.Q.S.whitney l₁).core y₁ = (Qv.Q.cornerChart l₁).chart.scaledEmbed (sub24NeckQuarterPt (r_ext l₁) u) := by
        rw [← discCoreMap4D_eq_core, ← huy]; exact hParam l₁ u hu
      have hu1sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      exact sub24Neck_no_dp_in_extDisc l₁ (hr0 l₁) (hrle l₁) (hParam l₁) (hOwn l₁) (hFor l₁)
        hne.symm hHit.symm (Metric.ball_subset_closedBall hqp.2.1)
        (by rw [hqp.2.2]; nlinarith [sq_nonneg (r_ext l₁)]) hEq
    obtain ⟨dxD, hdxD0, hdxD⟩ := Metric.isOpen_iff.mp (hDisc_cl k₁).isOpen_compl x₁.1 hx₁_notD
    obtain ⟨dyD, hdyD0, hdyD⟩ := Metric.isOpen_iff.mp (hDisc_cl l₁).isOpen_compl y₁.1 hy₁_notD
    let δ_self : ℝ := if h : k₁ = l₁ then ‖x₁.1 - y₁.1‖ / 3 else 1
    have hδself0 : 0 < δ_self := by
      dsimp only [δ_self]; split_ifs with h
      · have hxy : x₁.1 ≠ y₁.1 := fun hxy => hne (Prod.ext h (Subtype.ext hxy))
        exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (by norm_num)
      · exact one_pos
    let ρ_loc : ℝ := min (R_dom / 2) (min δ_self (min ((1 / 2 - ‖x₁.1‖) / 2)
      (min ((1 / 2 - ‖y₁.1‖) / 2) (min (dxD / 2) (dyD / 2)))))
    have hρloc0 : 0 < ρ_loc := lt_min (half_pos hRdom0) (lt_min hδself0 (lt_min (by linarith)
      (lt_min (by linarith) (lt_min (half_pos hdxD0) (half_pos hdyD0)))))
    let K_far₁ : Set M := (Qv.Q.S.whitney k₁).core ''
      {u : ClosedD2 | ρ_loc ≤ ‖u.1 - x₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - y₁.1‖)}
    let K_far₂ : Set M := (Qv.Q.S.whitney l₁).core ''
      {u : ClosedD2 | ρ_loc ≤ ‖u.1 - y₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - x₁.1‖)}
    have hKfar₁_cl : IsClosed K_far₁ := by
      have hcl : IsClosed {u : ClosedD2 | ρ_loc ≤ ‖u.1 - x₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - y₁.1‖)} := by
        by_cases h : k₁ = l₁
        · have hEq : {u : ClosedD2 | ρ_loc ≤ ‖u.1 - x₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - y₁.1‖)} =
              {u : ClosedD2 | ρ_loc ≤ ‖u.1 - x₁.1‖} ∩ {u : ClosedD2 | ρ_loc ≤ ‖u.1 - y₁.1‖} := by
            ext u; simp [h]
          rw [hEq]
          exact (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
            (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm))
        · have hEq : {u : ClosedD2 | ρ_loc ≤ ‖u.1 - x₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - y₁.1‖)} =
              {u : ClosedD2 | ρ_loc ≤ ‖u.1 - x₁.1‖} := by
            ext u; simp [h]
          rw [hEq]
          exact isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
      exact (hcl.isCompact.image (Qv.Q.S.whitney k₁).core.continuous).isClosed
    have hKfar₂_cl : IsClosed K_far₂ := by
      have hcl : IsClosed {u : ClosedD2 | ρ_loc ≤ ‖u.1 - y₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - x₁.1‖)} := by
        by_cases h : k₁ = l₁
        · have hEq : {u : ClosedD2 | ρ_loc ≤ ‖u.1 - y₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - x₁.1‖)} =
              {u : ClosedD2 | ρ_loc ≤ ‖u.1 - y₁.1‖} ∩ {u : ClosedD2 | ρ_loc ≤ ‖u.1 - x₁.1‖} := by
            ext u; simp [h]
          rw [hEq]
          exact (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
            (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm))
        · have hEq : {u : ClosedD2 | ρ_loc ≤ ‖u.1 - y₁.1‖ ∧ (k₁ = l₁ → ρ_loc ≤ ‖u.1 - x₁.1‖)} =
              {u : ClosedD2 | ρ_loc ≤ ‖u.1 - y₁.1‖} := by
            ext u; simp [h]
          rw [hEq]
          exact isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
      exact (hcl.isCompact.image (Qv.Q.S.whitney l₁).core.continuous).isClosed
    have hp_not_far₁ : p.1 ∉ K_far₁ := by
      rintro ⟨u, ⟨hu1, hu2⟩, huEq⟩
      rcases hno3 k₁ u huEq with h | h
      · have hux : u = x₁ := congrArg Prod.snd h
        rw [hux, sub_self, norm_zero] at hu1; linarith
      · have hkl : k₁ = l₁ := congrArg Prod.fst h
        have huy : u = y₁ := by subst hkl; exact congrArg Prod.snd h
        have := hu2 hkl; rw [huy, sub_self, norm_zero] at this; linarith
    have hp_not_far₂ : p.1 ∉ K_far₂ := by
      rintro ⟨u, ⟨hu1, hu2⟩, huEq⟩
      rcases hno3 l₁ u huEq with h | h
      · have hkl : k₁ = l₁ := (congrArg Prod.fst h).symm
        have hux : u = x₁ := by subst hkl; exact congrArg Prod.snd h
        have := hu2 hkl; rw [hux, sub_self, norm_zero] at this; linarith
      · have huy : u = y₁ := congrArg Prod.snd h
        rw [huy, sub_self, norm_zero] at hu1; linarith
    let η_cut : ℝ := min 1 (η (r p.1) / 4)
    have hηcut0 : 0 < η_cut := lt_min one_pos (div_pos ((η).pos _) (by norm_num))
    let U_good : Set M :=
      Metric.ball p.1 (d_sep / 3) ∩
      {y : M | dist (r p.1) (r y) < η_cut ∧ η (r p.1) / 2 < η (r y)} ∩
      Z_baseᶜ ∩
      (s24cBaseObs Qv (s24cParTorusShellUnion Qv))ᶜ ∩
      (⋃ k, Set.range (Qv.Q.S.outerCollar k).collarMap)ᶜ ∩
      (⋃ k, (Qv.Q.cornerChart k).chart.scaledEmbed ''
        (Metric.closedBall (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z ≤ r_ext k ^ 2}))ᶜ ∩
      (⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k₁ ∧ m ≠ l₁), Set.range (Qv.Q.S.whitney m).core)ᶜ ∩
      K_far₁ᶜ ∩ K_far₂ᶜ
    have hUgood_open : IsOpen U_good :=
      (((((((Metric.isOpen_ball.inter ((isOpen_lt (continuous_const.dist P.continuous_r) continuous_const).inter
        (isOpen_lt continuous_const (η.continuous_toFun.comp P.continuous_r)))).inter
        hZb_cl.isOpen_compl).inter hBaseObs_cl.isOpen_compl).inter hColU_cl.isOpen_compl).inter
        hExtU_cl.isOpen_compl).inter hForW_cl.isOpen_compl).inter hKfar₁_cl.isOpen_compl).inter
        hKfar₂_cl.isOpen_compl
    have hp_Ugood : p.1 ∈ U_good := by
      refine ⟨⟨⟨⟨⟨⟨⟨⟨Metric.mem_ball_self (by linarith),
        ⟨by simp [hηcut0], half_lt_self ((η).pos _)⟩⟩,
        Set.disjoint_left.mp (hZb_whit k₁) ⟨x₁, hp₁⟩⟩,
        sub24Neck_dp_avoids_baseObs Qv hLift hr0 hrle hrgt hParam hOwn hFor p⟩,
        fun h => let ⟨k, hk⟩ := Set.mem_iUnion.mp h; sub24Neck_dp_avoids_outerCollar Qv p k hk⟩,
        hp_not_ext⟩, hp_not_forW⟩, hp_not_far₁⟩, hp_not_far₂⟩
    have hΨ_cont0 : ContinuousAt Ψ 0 :=
      (hΨ_cd.continuousOn).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hRdom0))
    obtain ⟨δ_Ψ, hδΨ0, hδΨ⟩ := Metric.eventually_nhds_iff.mp
      (hΨ_cont0.preimage_mem_nhds (hUgood_open.mem_nhds (hΨ0.symm ▸ hp_Ugood)))
    let r_p : ℝ := min (R_dom / 8) (min (ρ_loc / 4) (δ_Ψ / 8))
    have hrp0 : 0 < r_p := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have h6rp_lt : 6 * r_p < R_dom := by
      have : r_p ≤ R_dom / 8 := min_le_left _ _; linarith
    have h3rp_lt_ρloc : 3 * r_p < ρ_loc := by
      have : r_p ≤ ρ_loc / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
    have hBox_sub_U : ∀ z ∈ euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) (3 * r_p) ×ˢ
        Metric.closedBall (0 : Euc 2) (3 * r_p)), Ψ z ∈ U_good := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      apply hδΨ
      rw [dist_zero_right]
      have hle6 : ‖euc2ProdToEuc4 (u, v)‖ ≤ 6 * r_p := by
        have := sub24Neck_euc2Prod_norm_le_add u v
        have h1 : ‖u‖ ≤ 3 * r_p := mem_closedBall_zero_iff.mp hu
        have h2 : ‖v‖ ≤ 3 * r_p := mem_closedBall_zero_iff.mp hv
        linarith
      have hrp_d : r_p ≤ δ_Ψ / 8 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    refine ⟨⟨k₁, l₁, x₁, y₁, R_dom, r_p, Ψ, hne, hp₁, hp₂, hno3, hRdom0, hrp0, h6rp_lt,
      hΨ_cd, hΨ_inj, hΨ_bij, hΨ_s1, hΨ_s2, hΨ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro q hqp _ ⟨z, hz, rfl⟩
      have hd_le : d_sep ≤ dist p.1 q.1 := by
        by_contra hlt; push Not at hlt
        exact hdsep (by rw [Metric.mem_ball, dist_comm]; exact hlt) (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqp, rfl⟩⟩)
      exact Metric.ball_subset_ball (by linarith) (hBox_sub_U z hz).1.1.1.1.1.1.1.1
    · rintro y ⟨z, hz, rfl⟩; exact (hBox_sub_U z hz).1.1.1.1.1.1.1.2
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact (hBox_sub_U z hz).1.1.1.1.1.1.2
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact (hBox_sub_U z hz).1.1.1.1.1.2
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact (hBox_sub_U z hz).1.1.1.1.2
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact (hBox_sub_U z hz).1.1.1.2
    · intro m hmk hml; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hm
      exact (hBox_sub_U z hz).1.1.2 (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨⟨hmk, hml⟩, hm⟩⟩)
    · intro m u R hR0 hRle
      have hbox_sub : ∀ {w₁ w₂ : Euc 2}, ‖w₁‖ ≤ R → ‖w₂‖ ≤ R → euc2ProdToEuc4 (w₁, w₂) ∈ Metric.ball (0 : Euc4) R_dom := by
        intro w₁ w₂ hw₁ hw₂
        rw [mem_ball_zero_iff]
        linarith [sub24Neck_euc2Prod_norm_le_add w₁ w₂]
      constructor
      · rintro ⟨_, ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩, hEq⟩
        have hzw_sub : euc2ProdToEuc4 (w₁, w₂) ∈ euc2ProdToEuc4 ''
            (Metric.closedBall (0 : Euc 2) (3 * r_p) ×ˢ Metric.closedBall (0 : Euc 2) (3 * r_p)) :=
          ⟨(w₁, w₂), ⟨Metric.closedBall_subset_closedBall hRle hw₁,
            Metric.closedBall_subset_closedBall hRle hw₂⟩, rfl⟩
        have hU := hBox_sub_U _ hzw_sub
        have hml : m = k₁ ∨ m = l₁ := by
          by_contra hnot; push Not at hnot
          exact hU.1.1.2 (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hnot, u, hEq.symm⟩⟩)
        rcases hml with rfl | rfl
        · by_cases hlt1 : ‖u.1 - x₁.1‖ < ρ_loc
          · have hltR : ‖u.1 - x₁.1‖ < R_dom := hlt1.trans_le ((min_le_left _ _).trans (by linarith))
            have hW_eq : Ψ (euc2ProdToEuc4 (u.1 - x₁.1, 0)) = (Qv.Q.S.whitney m).core u := by
              rw [hΨ_s1 _ hltR, add_sub_cancel, discCoreMap4D_eq_core]
            have hz1_in : euc2ProdToEuc4 (u.1 - x₁.1, 0) ∈ Metric.ball (0 : Euc4) R_dom := by
              rw [mem_ball_zero_iff, sub24Neck_euc2Prod_norm_fst]; exact hltR
            have hzEq := hΨ_inj hz1_in (hbox_sub (mem_closedBall_zero_iff.mp hw₁)
              (mem_closedBall_zero_iff.mp hw₂)) (hW_eq.trans hEq.symm)
            have hw1Eq : u.1 - x₁.1 = w₁ := by
              have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
            exact Or.inl ⟨rfl, hw1Eq ▸ mem_closedBall_zero_iff.mp hw₁⟩
          · push Not at hlt1
            have hkl : m = l₁ ∧ ‖u.1 - y₁.1‖ < ρ_loc := by
              by_contra hnot
              refine hU.1.2 ⟨u, ⟨hlt1, fun h => ?_⟩, hEq.symm⟩
              by_contra hlt2; push Not at hlt2; exact hnot ⟨h, hlt2⟩
            rcases hkl with ⟨rfl, hlt2⟩
            have hltR : ‖u.1 - y₁.1‖ < R_dom := hlt2.trans_le ((min_le_left _ _).trans (by linarith))
            have hW_eq : Ψ (euc2ProdToEuc4 (0, u.1 - y₁.1)) = (Qv.Q.S.whitney m).core u := by
              rw [hΨ_s2 _ hltR, add_sub_cancel, discCoreMap4D_eq_core]
            have hz2_in : euc2ProdToEuc4 (0, u.1 - y₁.1) ∈ Metric.ball (0 : Euc4) R_dom := by
              rw [mem_ball_zero_iff, sub24Neck_euc2Prod_norm_snd]; exact hltR
            have hzEq := hΨ_inj hz2_in (hbox_sub (mem_closedBall_zero_iff.mp hw₁)
              (mem_closedBall_zero_iff.mp hw₂)) (hW_eq.trans hEq.symm)
            have hw2Eq : u.1 - y₁.1 = w₂ := by
              have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
            exact Or.inr ⟨rfl, hw2Eq ▸ mem_closedBall_zero_iff.mp hw₂⟩
        · by_cases hlt2 : ‖u.1 - y₁.1‖ < ρ_loc
          · have hltR : ‖u.1 - y₁.1‖ < R_dom := hlt2.trans_le ((min_le_left _ _).trans (by linarith))
            have hW_eq : Ψ (euc2ProdToEuc4 (0, u.1 - y₁.1)) = (Qv.Q.S.whitney m).core u := by
              rw [hΨ_s2 _ hltR, add_sub_cancel, discCoreMap4D_eq_core]
            have hz2_in : euc2ProdToEuc4 (0, u.1 - y₁.1) ∈ Metric.ball (0 : Euc4) R_dom := by
              rw [mem_ball_zero_iff, sub24Neck_euc2Prod_norm_snd]; exact hltR
            have hzEq := hΨ_inj hz2_in (hbox_sub (mem_closedBall_zero_iff.mp hw₁)
              (mem_closedBall_zero_iff.mp hw₂)) (hW_eq.trans hEq.symm)
            have hw2Eq : u.1 - y₁.1 = w₂ := by
              have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
            exact Or.inr ⟨rfl, hw2Eq ▸ mem_closedBall_zero_iff.mp hw₂⟩
          · push Not at hlt2
            have hkl : k₁ = m ∧ ‖u.1 - x₁.1‖ < ρ_loc := by
              by_contra hnot
              refine hU.2 ⟨u, ⟨hlt2, fun h => ?_⟩, hEq.symm⟩
              by_contra hlt1; push Not at hlt1; exact hnot ⟨h, hlt1⟩
            rcases hkl with ⟨rfl, hlt1⟩
            have hltR : ‖u.1 - x₁.1‖ < R_dom := hlt1.trans_le ((min_le_left _ _).trans (by linarith))
            have hW_eq : Ψ (euc2ProdToEuc4 (u.1 - x₁.1, 0)) = (Qv.Q.S.whitney k₁).core u := by
              rw [hΨ_s1 _ hltR, add_sub_cancel, discCoreMap4D_eq_core]
            have hz1_in : euc2ProdToEuc4 (u.1 - x₁.1, 0) ∈ Metric.ball (0 : Euc4) R_dom := by
              rw [mem_ball_zero_iff, sub24Neck_euc2Prod_norm_fst]; exact hltR
            have hzEq := hΨ_inj hz1_in (hbox_sub (mem_closedBall_zero_iff.mp hw₁)
              (mem_closedBall_zero_iff.mp hw₂)) (hW_eq.trans hEq.symm)
            have hw1Eq : u.1 - x₁.1 = w₁ := by
              have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
            exact Or.inl ⟨rfl, hw1Eq ▸ mem_closedBall_zero_iff.mp hw₁⟩
      · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩)
        · refine ⟨euc2ProdToEuc4 (u.1 - x₁.1, 0),
            ⟨(u.1 - x₁.1, 0), ⟨mem_closedBall_zero_iff.mpr hle, mem_closedBall_self hR0.le⟩, rfl⟩, ?_⟩
          rw [hΨ_s1 _ (by linarith), add_sub_cancel, discCoreMap4D_eq_core]
        · refine ⟨euc2ProdToEuc4 (0, u.1 - y₁.1),
            ⟨(0, u.1 - y₁.1), ⟨mem_closedBall_self hR0.le, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, ?_⟩
          rw [hΨ_s2 _ (by linarith), add_sub_cancel, discCoreMap4D_eq_core]
    · intro u hu; rw [mem_ball_zero_iff]
      have h1 : ‖u - x₁.1‖ ≤ 3 * r_p := by rwa [← dist_eq_norm]
      have h2 : ρ_loc ≤ (1 / 2 - ‖x₁.1‖) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have htri : ‖u‖ ≤ ‖u - x₁.1‖ + ‖x₁.1‖ := by simpa [sub_add_cancel] using norm_add_le (u - x₁.1) x₁.1
      linarith
    · intro u hu; rw [mem_ball_zero_iff]
      have h1 : ‖u - y₁.1‖ ≤ 3 * r_p := by rwa [← dist_eq_norm]
      have h2 : ρ_loc ≤ (1 / 2 - ‖y₁.1‖) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have htri : ‖u‖ ≤ ‖u - y₁.1‖ + ‖y₁.1‖ := by simpa [sub_add_cancel] using norm_add_le (u - y₁.1) y₁.1
      linarith
    · rw [Set.disjoint_left]; intro u hu
      have h2 : ρ_loc ≤ dxD / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      exact hdxD (by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hu])
    · rw [Set.disjoint_left]; intro u hu
      have h2 : ρ_loc ≤ dyD / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      exact hdyD (by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hu])
    · intro hkl; rw [Set.disjoint_left]; intro u hu1 hu2
      have h2 : ρ_loc ≤ δ_self := (min_le_right _ _).trans (min_le_left _ _)
      have hδeq : δ_self = ‖x₁.1 - y₁.1‖ / 3 := by simp [δ_self, hkl]
      have htri : ‖x₁.1 - y₁.1‖ ≤ dist u x₁.1 + dist u y₁.1 := by
        rw [← dist_eq_norm]; exact dist_triangle_left x₁.1 y₁.1 u
      linarith [Metric.mem_closedBall.mp hu1, Metric.mem_closedBall.mp hu2]
  let d : (p : Sub24NeckDpSet Qv) → Sub24NeckDpBoxOne Qv r_ext D_ext Z_base p :=
    fun p => Classical.choice (hOne p)
  have hPw : Pairwise fun p q : Sub24NeckDpSet Qv =>
      Disjoint (sub24NeckProdBox ((d p).Ψ) (3 * (d p).r_p)) (sub24NeckProdBox ((d q).Ψ) (3 * (d q).r_p)) := by
    intro p q hpq
    rw [Set.disjoint_left]; intro y hyp hyq
    have h1 : dist y p.1 < dist p.1 q.1 / 3 := Metric.mem_ball.mp ((d p).hSep q hpq.symm hyp)
    have h2 : dist y q.1 < dist q.1 p.1 / 3 := Metric.mem_ball.mp ((d q).hSep p hpq hyq)
    rw [dist_comm q.1 p.1] at h2
    have htri := dist_triangle_left p.1 q.1 y
    linarith [dist_nonneg (x := p.1) (y := q.1)]
  have hLF : LocallyFinite fun p : Sub24NeckDpSet Qv => sub24NeckProdBox ((d p).Ψ) (3 * (d p).r_p) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hDpLF fun R =>
      ⟨R + 1, fun p x hx hrx => ⟨p.1, rfl, ?_⟩⟩
    have hd : dist (r p.1) (r x) < 1 := ((d p).hRdist x hx).1.trans_le (min_le_left _ _)
    have hab : |(r p.1).1 - (r x).1| < 1 := by rwa [Subtype.dist_eq, Real.dist_eq] at hd
    linarith [(abs_lt.mp hab).2]
  have hSmall : ∀ p, HasControlDiameter r η (sub24NeckProdBox ((d p).Ψ) (3 * (d p).r_p)) := by
    intro p a ha b hb
    have hda : dist (r p.1) (r a) < η (r p.1) / 4 := ((d p).hRdist a ha).1.trans_le (min_le_right _ _)
    have hdb : dist (r p.1) (r b) < η (r p.1) / 4 := ((d p).hRdist b hb).1.trans_le (min_le_right _ _)
    have hηa : η (r p.1) / 2 < η (r a) := ((d p).hRdist a ha).2
    have htri := dist_triangle_left (r a) (r b) (r p.1)
    linarith
  exact ⟨{
    k₁ := fun p => (d p).k₁, l₁ := fun p => (d p).l₁
    x₁ := fun p => (d p).x₁, y₁ := fun p => (d p).y₁
    hne := fun p => (d p).hne, hcore₁ := fun p => (d p).hcore₁, hcore₂ := fun p => (d p).hcore₂
    hno_third := fun p => (d p).hno3, Ψ := fun p => (d p).Ψ
    R_dom := fun p => (d p).R_dom, r_p := fun p => (d p).r_p
    hRdom_pos := fun p => (d p).hRdom0, hrp_pos := fun p => (d p).hrp0
    h6rp_lt := fun p => (d p).h6rp_lt, hΨ_cd := fun p => (d p).hΨ_cd
    hΨ_inj := fun p => (d p).hΨ_inj, hΨ_bij := fun p => (d p).hΨ_bij
    hΨ_sheet₁ := fun p => (d p).hΨ_s1, hΨ_sheet₂ := fun p => (d p).hΨ_s2
    hΨ_0 := fun p => (d p).hΨ0, hBox_pw := hPw, hBox_lf := hLF, hBox_small := hSmall
    hBox_disj_Z := fun p => (d p).hDisjZ, hBox_disj_baseObs := fun p => (d p).hDisjObs
    hBox_disj_collar := fun p k => (d p).hDisjCol.mono_right (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) k)
    hBox_disj_extBody := fun p k => (d p).hDisjExt.mono_right (Set.subset_iUnion (fun m =>
      (Qv.Q.cornerChart m).chart.scaledEmbed '' (Metric.closedBall (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z ≤ r_ext m ^ 2})) k)
    hBox_disj_foreignWhit := fun p => (d p).hDisjFor, hBox_preimage := fun p => (d p).hPre
    hBall_half := fun p => ⟨(d p).hHalfX, (d p).hHalfY⟩
    hBall_disj_extDisc := fun p => ⟨(d p).hDisjDX, (d p).hDisjDY⟩
    hBall_self_disj := fun p => (d p).hSelfDisj
  }⟩

end GlobalDpBoxes

#print axioms sub24Neck_exists_dpBoxes

end Poincare4DModern.Core
