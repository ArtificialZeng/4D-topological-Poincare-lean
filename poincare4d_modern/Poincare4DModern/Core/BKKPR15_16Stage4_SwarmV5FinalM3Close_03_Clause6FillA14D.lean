import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Close_02_TransversalityA14D

/-!
# AGY #72 — Frontier #2 M3 Closer Part 03: Clause-6 Pair Fillings on Amendment A1 (`SwarmV5FinalM3Close_03_Clause6FillA14D`)

Proves **M3.4** (`SwarmV5FinalM3DistinctPairFill` and `SwarmV5FinalM3SelfPairFill`, fields #29–30
of `SwarmV5TubedCapsPackage m2.S3'`) for `t28 := swarmV5FinalM3Close_build_thinned28_A1 S` via a
single unified disjoint-block involution (`swarmV5FinalM3Close_unified_pair_fill`):
- **Block `(none, none)` (`O × O`, Type-UU)**: literal `Classical.choose` involutions and filling
  discs from `fb.U.distinct_pair_fill` / `fb.U.self_pair_fill`, untouched because every dodge ball
  avoids `swarmV5FinalUSegSet fb k b` (`W'_avoid_U_segs`).
- **Block `(some h, none)` (`I(h) × O`, Type-SU)**: `S.su_pair` (using `m2.sym_pair_fill_U` +
  Claude-gated `swarmV5FinalM3_upgrade_sym_disc_fill` + 2D pushed-segment dodging `dodge.ψ`).
- **Block `(none, some h')` (`O × I(h')`, Type-US)**: coordinate swap of Type-SU via
  `manifoldTransverseSign4D_swap` and `swarmV5FinalM3_swap_whitneySegLoop_disc`.
- **Block `(some h, some h')` (`I(h) × I(h')`, Type-SS, distinct + parallel-copy + self)**:
  `S.ss_pair` (using `m2.sym_pair_fill_sym` + Claude-gated `swarmV5FinalM3_upgrade_sym_sym_fill`).

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Clause6Helpers

private lemma swarmV5FinalM3Close_decide_pos_mul_flip {σ a b : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hflip : decide (0 < b) = !(decide (0 < a))) :
    decide (0 < σ * b) = !(decide (0 < σ * a)) := by
  rcases hσ with rfl | rfl
  · simpa using hflip
  · have hna : ¬ 0 < -a ↔ 0 < a := by omega
    have hnb : ¬ 0 < -b ↔ 0 < b := by omega
    by_cases hpa : 0 < a <;> by_cases hpb : 0 < b <;> simp_all [show (-1 : ℤ) * a = -a by ring,
      show (-1 : ℤ) * b = -b by ring]

private lemma swarmV5FinalM3Close_pm_one_mul {σ₁ σ₂ : ℤ}
    (h1 : σ₁ = 1 ∨ σ₁ = -1) (h2 : σ₂ = 1 ∨ σ₂ = -1) :
    σ₁ * σ₂ = 1 ∨ σ₁ * σ₂ = -1 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private lemma swarmV5FinalM3Close_involution_of_blocks {α β : Type*}
    (tag : α → β) (R : α → α → Prop)
    (hblock : ∀ t : β, ∃ inv : {a : α // tag a = t} → {a : α // tag a = t},
      Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, R a.1 (inv a).1) :
    ∃ inv : α → α, Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, R a (inv a) := by
  classical
  choose finv hfi hfn hfr using hblock
  let inv : α → α := fun a => (finv (tag a) ⟨a, rfl⟩).1
  refine ⟨inv, fun a => ?_, fun a he => ?_, fun a => hfr (tag a) ⟨a, rfl⟩⟩
  · have ht : tag (inv a) = tag a := (finv (tag a) ⟨a, rfl⟩).2
    have htr : ∀ (t₁ t₂ : β) (ht : t₁ = t₂) (x : {a : α // tag a = t₁}),
        (finv t₁ x).1 = (finv t₂ ⟨x.1, x.2.trans ht⟩).1 := by rintro t _ rfl x; rfl
    calc inv (inv a) = (finv (tag (inv a)) ⟨inv a, rfl⟩).1 := rfl
      _ = (finv (tag a) (finv (tag a) ⟨a, rfl⟩)).1 := htr _ _ ht ⟨inv a, rfl⟩
      _ = a := congrArg Subtype.val (hfi (tag a) ⟨a, rfl⟩)
  · exact hfn (tag a) ⟨a, rfl⟩ (Subtype.ext he)

end Clause6Helpers

section Clause6FillA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
  {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
  {m2 : SwarmV5FinalM2_A1 fb pre}

private def zoneTag (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    Option (swarmV5FinalM3HitsOnU_A1 m2 k b) := by
  classical
  exact if h : ∃ hi, S.isInner k b hi x then some h.choose else none

private lemma zoneTag_eq_some_iff (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} {h : swarmV5FinalM3HitsOnU_A1 m2 k b} :
    zoneTag S k b x = some h ↔ S.isInner k b h x := by
  classical
  unfold zoneTag; split_ifs with hex
  · constructor
    · intro he; have := Option.some.inj he; subst this; exact hex.choose_spec
    · intro hi; exact congrArg some (S.inner_unique hex.choose_spec hi)
  · constructor
    · intro he; cases he
    · intro hi; exact (hex ⟨h, hi⟩).elim

private lemma zoneTag_eq_none_of_outer (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} (ho : S.isOuter k b x) :
    zoneTag S k b x = none := by
  classical
  unfold zoneTag; split_ifs with hex
  · exact (S.inner_not_outer hex.choose_spec ho).elim
  · rfl

private abbrev HitPair (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool) : Type :=
  {p : ClosedD2 × ClosedD2 | (k, b, p.1) ≠ (l, b', p.2) ∧
    (S.cap k b).D_cap.core p.1 = (S.cap l b').D_cap.core p.2}

private def HitRel (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (p q : HitPair S k l b b') : Prop :=
  decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (S.cap k b).D_cap) (discCoreMap4D (S.cap l b').D_cap) q.1.1.1 q.1.2.1) =
    !(decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (S.cap k b).D_cap) (discCoreMap4D (S.cap l b').D_cap) p.1.1.1 p.1.2.1)) ∧
  ∃ D : C(ClosedD2, M),
    (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
      whitneySegLoop (S.cap k b).D_cap.core (S.cap l b').D_cap.core
        p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
    Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
    HasControlDiameter r η_fill (Set.range D)

private lemma outer_of_zoneTag_none_left (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : HitPair S k l b b')
    (ht : zoneTag S k b p.1.1 = none) : S.isOuter k b p.1.1 := by
  rcases S.zone_trichotomy k b p.1.1 with ho | ⟨h, htu⟩ | ⟨h, hi⟩
  · exact ho
  · exact (swarmV5FinalM3Close_no_tube_inter S p.2.1 htu p.2.2).elim
  · rw [(zoneTag_eq_some_iff S).mpr hi] at ht; cases ht

private lemma outer_of_zoneTag_none_right (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : HitPair S k l b b')
    (ht : zoneTag S l b' p.1.2 = none) : S.isOuter l b' p.1.2 := by
  rcases S.zone_trichotomy l b' p.1.2 with ho | ⟨h, htu⟩ | ⟨h, hi⟩
  · exact ho
  · exact (swarmV5FinalM3Close_no_tube_inter S p.2.1.symm htu p.2.2.symm).elim
  · rw [(zoneTag_eq_some_iff S).mpr hi] at ht; cases ht

private lemma farOuter_of_mem_USegSet (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} {z : ClosedD2} (hz : z ∈ swarmV5FinalUSegSet fb k b) :
    S.isFarOuter k b z := fun h => by
  by_contra hle; push Not at hle
  exact S.dodge_avoid_USeg k b h z (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle)) hz

private lemma inner_seg_formula (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    {k : fb.B.S3.S.κ} {b : Bool} (h : swarmV5FinalM3HitsOnU_A1 m2 k b)
    {x₁ x₂ : ClosedD2} (h1 : S.isInner k b h x₁) (h2 : S.isInner k b h x₂)
    (t : Set.Icc (0 : ℝ) 1) :
    (S.cap k b).D_cap.core (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
      (m2.sym h.1.1).sphere.parallelPushoff (S.plan.vOff h.1.1 (swarmV5FinalM3HitUToW'_A1 h))
        (swarmW12SphereFlipHomeo (S.plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h)) ((S.cap k b).flip_b h)
          (swarmW10StereoAtInv (S.plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h))
            ((1 - t.1) • ((S.cap k b).c_cap h • (x₁.1 - S.ctr k b h)) +
             t.1 • ((S.cap k b).c_cap h • (x₂.1 - S.ctr k b h))))) := by
  have hmem : (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2).1 ∈
      Metric.ball (S.ctr k b h) (1 / 2 * (S.cap k b).ρ_exc h) :=
    convex_ball (S.ctr k b h) (1 / 2 * (S.cap k b).ρ_exc h)
      (by simpa [Metric.mem_ball, dist_eq_norm] using h1)
      (by simpa [Metric.mem_ball, dist_eq_norm] using h2)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)
  rw [(S.cap k b).core_inner h _ (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hmem).le)]
  congr 2; congr 1
  change (S.cap k b).c_cap h • (((1 - t.1) • x₁.1 + t.1 • x₂.1) - S.ctr k b h) = _
  module

set_option maxHeartbeats 400000 in
/-- **Block `(none, none)` (`O × O`, Type-UU)**: literal reuse of `fb.U`'s Clause-6 filling discs. -/
private lemma block_OO (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool) :
    ∃ inv : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (none, none)} →
        {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (none, none)},
      Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, HitRel S k l b b' a.1 (inv a).1 := by
  let sgn_eq : ∀ (x y : ClosedD2) (hfx : S.isFarOuter k b x) (hfy : S.isFarOuter l b' y)
      (hxl : ‖x.1‖ < 1 / 2) (hyl : ‖y.1‖ < 1 / 2),
      manifoldTransverseSign4D P.orient
          (discCoreMap4D (S.cap k b).D_cap) (discCoreMap4D (S.cap l b').D_cap) x.1 y.1 =
        manifoldTransverseSign4D P.orient
          (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
          (if b' then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l))
          x.1 y.1 := fun x y hfx hfy hxl hyl => by
    rw [swarmV5FinalM3_sign_congr_nhds P.orient
      (S.farOuter_coreMap_ev hfx (by linarith)) (S.farOuter_coreMap_ev hfy (by linarith)),
      swarmV5FinalUDisc_discCoreMap, swarmV5FinalUDisc_discCoreMap]
  by_cases hkb : (k, b) = (l, b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
    let inv₀ := Classical.choose (fb.U.self_pair_fill k b)
    have hsp := Classical.choose_spec (fb.U.self_pair_fill k b)
    have hsp1 : Function.Involutive inv₀ := hsp.1
    have hsp2 : ∀ q, inv₀ q ≠ q := hsp.2.1
    have hsp3 := hsp.2.2.1
    have hsp4 := hsp.2.2.2
    let SU := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}
    have hmk_p : ∀ q : SU,
        ∃ x : {p : HitPair S k k b b // (zoneTag S k b p.1.1, zoneTag S k b p.1.2) = (none, none)},
          x.1.1 = q.1 := fun q => by
      have hne : (k, b, q.1.1) ≠ (k, b, q.1.2) := fun h => q.2.1 (Prod.mk.inj (Prod.mk.inj h).2).2
      have hf1 : S.isFarOuter k b q.1.1 :=
        farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hne q.2.2)
      have hf2 : S.isFarOuter k b q.1.2 :=
        farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hne.symm q.2.2.symm)
      exact ⟨⟨⟨q.1, hne, by rw [S.farOuter_core_eq hf1, S.farOuter_core_eq hf2]; exact q.2.2⟩,
        Prod.ext (zoneTag_eq_none_of_outer S fun h => (S.farOuter_exc_gt hf1 h).le)
                 (zoneTag_eq_none_of_outer S fun h => (S.farOuter_exc_gt hf2 h).le)⟩, rfl⟩
    let eb : {p : HitPair S k k b b // (zoneTag S k b p.1.1, zoneTag S k b p.1.2) = (none, none)} ≃ SU :=
      { toFun := fun a =>
          have h1 := outer_of_zoneTag_none_left S a.1 (congrArg Prod.fst a.2)
          have h2 := outer_of_zoneTag_none_right S a.1 (congrArg Prod.snd a.2)
          ⟨a.1.1, fun h => a.1.2.1 (by rw [h]), (swarmV5FinalM3Close_outer_outer_far S a.1.2.1 h1 h2 a.1.2.2).2.2.2.2⟩
        invFun := fun q => (hmk_p q).choose
        left_inv := fun a => Subtype.ext (Subtype.ext (hmk_p _).choose_spec)
        right_inv := fun q => Subtype.ext (hmk_p q).choose_spec }
    have heb_symm_val : ∀ q : SU, (eb.symm q).1.1 = q.1 := fun q => (hmk_p q).choose_spec
    refine ⟨fun a => eb.symm (inv₀ (eb a)),
      fun a => by dsimp only; rw [eb.apply_symm_apply, hsp1 (eb a), eb.symm_apply_apply],
      fun a he => hsp2 (eb a) (by have h1 := congrArg eb he; rwa [eb.apply_symm_apply] at h1),
      fun a => ?_⟩
    let q := eb a
    have hq_val : a.1.1 = q.1 := rfl
    have hiq_val : (eb.symm (inv₀ (eb a))).1.1 = (inv₀ q).1 := heb_symm_val (inv₀ (eb a))
    have hq1 : (k, b, q.1.1) ≠ (k, b, q.1.2) := fun h => q.2.1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have hq2 : (k, b, (inv₀ q).1.1) ≠ (k, b, (inv₀ q).1.2) := fun h => (inv₀ q).2.1 (Prod.mk.inj (Prod.mk.inj h).2).2
    obtain ⟨hl1, hr1⟩ := swarmV5FinalM3_U_inter_lt_half fb hq1 q.2.2
    obtain ⟨hl2, hr2⟩ := swarmV5FinalM3_U_inter_lt_half fb hq2 (inv₀ q).2.2
    have hf1 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq1 q.2.2)
    have hf2 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq1.symm q.2.2.symm)
    have hf3 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq2 (inv₀ q).2.2)
    have hf4 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq2.symm (inv₀ q).2.2.symm)
    refine ⟨?_, ?_⟩
    · dsimp only [HitRel]
      rw [congrArg Prod.fst hiq_val, congrArg Prod.snd hiq_val, hq_val]
      rw [sgn_eq _ _ hf3 hf4 hl2 hr2, sgn_eq _ _ hf1 hf2 hl1 hr1]; exact hsp3 q
    · obtain ⟨D, hDb, hDav, hDsm⟩ := hsp4 q
      refine ⟨D, fun z => (hDb z).trans ?_, hDav, hDsm⟩
      unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
      rw [congrArg Prod.fst hiq_val, congrArg Prod.snd hiq_val]
      by_cases hz : (0 : ℝ) ≤ z.1 1 <;> simp only [hz, ↓reduceIte]
      · exact (S.farOuter_core_eq (farOuter_of_mem_USegSet S (Or.inr
          (Set.mem_iUnion.mpr ⟨q, Or.inl ⟨swarmV5FinalBdyParam z, rfl⟩⟩)))).symm
      · exact (S.farOuter_core_eq (farOuter_of_mem_USegSet S (Or.inr
          (Set.mem_iUnion.mpr ⟨q, Or.inr ⟨swarmV5FinalBdyParam z, rfl⟩⟩)))).symm
  · let inv₀ := Classical.choose (fb.U.distinct_pair_fill k l b b' hkb)
    have hsp := Classical.choose_spec (fb.U.distinct_pair_fill k l b b' hkb)
    have hsp1 : Function.Involutive inv₀ := hsp.1
    have hsp2 : ∀ q, inv₀ q ≠ q := hsp.2.1
    have hsp3 := hsp.2.2.1
    have hsp4 := hsp.2.2.2
    let SU := {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}
    have hmk_p : ∀ q : SU,
        ∃ x : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (none, none)},
          x.1.1 = q.1 := fun q => by
      have hne : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      have hf1 : S.isFarOuter k b q.1.1 :=
        farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hne q.2)
      have hf2 : S.isFarOuter l b' q.1.2 :=
        farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hne.symm q.2.symm)
      exact ⟨⟨⟨q.1, hne, by rw [S.farOuter_core_eq hf1, S.farOuter_core_eq hf2]; exact q.2⟩,
        Prod.ext (zoneTag_eq_none_of_outer S fun h => (S.farOuter_exc_gt hf1 h).le)
                 (zoneTag_eq_none_of_outer S fun h => (S.farOuter_exc_gt hf2 h).le)⟩, rfl⟩
    let eb : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (none, none)} ≃ SU :=
      { toFun := fun a =>
          have h1 := outer_of_zoneTag_none_left S a.1 (congrArg Prod.fst a.2)
          have h2 := outer_of_zoneTag_none_right S a.1 (congrArg Prod.snd a.2)
          ⟨a.1.1, (swarmV5FinalM3Close_outer_outer_far S a.1.2.1 h1 h2 a.1.2.2).2.2.2.2⟩
        invFun := fun q => (hmk_p q).choose
        left_inv := fun a => Subtype.ext (Subtype.ext (hmk_p _).choose_spec)
        right_inv := fun q => Subtype.ext (hmk_p q).choose_spec }
    have heb_symm_val : ∀ q : SU, (eb.symm q).1.1 = q.1 := fun q => (hmk_p q).choose_spec
    refine ⟨fun a => eb.symm (inv₀ (eb a)),
      fun a => by dsimp only; rw [eb.apply_symm_apply, hsp1 (eb a), eb.symm_apply_apply],
      fun a he => hsp2 (eb a) (by have h1 := congrArg eb he; rwa [eb.apply_symm_apply] at h1),
      fun a => ?_⟩
    let q := eb a
    have hq_val : a.1.1 = q.1 := rfl
    have hiq_val : (eb.symm (inv₀ (eb a))).1.1 = (inv₀ q).1 := heb_symm_val (inv₀ (eb a))
    have hq1 : (k, b, q.1.1) ≠ (l, b', q.1.2) := fun h => hkb (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    have hq2 : (k, b, (inv₀ q).1.1) ≠ (l, b', (inv₀ q).1.2) := fun h => hkb (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    obtain ⟨hl1, hr1⟩ := swarmV5FinalM3_U_inter_lt_half fb hq1 q.2
    obtain ⟨hl2, hr2⟩ := swarmV5FinalM3_U_inter_lt_half fb hq2 (inv₀ q).2
    have hf1 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq1 q.2)
    have hf2 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq1.symm q.2.symm)
    have hf3 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq2 (inv₀ q).2)
    have hf4 := farOuter_of_mem_USegSet S (swarmV5FinalM3_U_dp_mem_segSet fb hq2.symm (inv₀ q).2.symm)
    refine ⟨?_, ?_⟩
    · dsimp only [HitRel]
      rw [congrArg Prod.fst hiq_val, congrArg Prod.snd hiq_val, hq_val]
      rw [sgn_eq _ _ hf3 hf4 hl2 hr2, sgn_eq _ _ hf1 hf2 hl1 hr1]; exact hsp3 q
    · obtain ⟨D, hDb, hDav, hDsm⟩ := hsp4 q
      refine ⟨D, fun z => (hDb z).trans ?_, hDav, hDsm⟩
      unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
      by_cases hz : (0 : ℝ) ≤ z.1 1 <;> simp only [hz, ↓reduceIte]
      · rw [congrArg Prod.fst hiq_val]
        exact (S.farOuter_core_eq (farOuter_of_mem_USegSet S (Or.inl (Or.inl
          (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hkb,
            Set.mem_iUnion.mpr ⟨q, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩))))).symm
      · rw [congrArg Prod.snd hiq_val]
        exact (S.farOuter_core_eq (farOuter_of_mem_USegSet S (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hkb,
            Set.mem_iUnion.mpr ⟨q, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩))))).symm

/-- **Block `(some h, none)` (`I(h) × O`, Type-SU)**: uniform for both distinct and self caps! -/
private lemma block_IO (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) :
    ∃ inv : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (some h, none)} →
        {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (some h, none)},
      Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, HitRel S k l b b' a.1 (inv a).1 := by
  let hW := swarmV5FinalM3HitUToW'_A1 h
  let m := h.1.1
  let v := S.plan.vOff m hW
  let u_g := S.plan.u_g m hW
  let fl := (S.cap k b).flip_b h
  let c := (S.cap k b).c_cap h
  let G := (m2.sym m).sphere
  obtain ⟨inv_su, hinv_i, hinv_n, hinv_pr, hinv_sgn, hinv_seg, hinv_fill⟩ := S.su_pair m l b' hW
  let Sv := {q : SphereS2 × ClosedD2 | G.parallelPushoff v q.1 = swarmV5FinalUCore fb l b' q.2}
  let liftX : ∀ q : Sv, ClosedD2 := fun q => (S.innerSphere_lift k b h (hinv_pr q).1).choose
  have hlift_in : ∀ q : Sv, S.isInner k b h (liftX q) :=
    fun q => (S.innerSphere_lift k b h (hinv_pr q).1).choose_spec.1
  have hlift_pt : ∀ q : Sv, S.innerSpherePt k b h (liftX q) = q.1.1 :=
    fun q => (S.innerSphere_lift k b h (hinv_pr q).1).choose_spec.2
  let eb : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (some h, none)} ≃ Sv :=
    { toFun := fun a =>
        have hi := (zoneTag_eq_some_iff S).mp (congrArg Prod.fst a.2)
        have ho := outer_of_zoneTag_none_right S a.1 (congrArg Prod.snd a.2)
        ⟨(S.innerSpherePt k b h a.1.1.1, a.1.1.2),
          (swarmV5FinalM3Close_inner_outer_far S hi ho a.1.2.2).2.2⟩
      invFun := fun q =>
        have hi := hlift_in q
        have hfy : S.isFarOuter l b' q.1.2 := (hinv_pr q).2.1
        have ho : S.isOuter l b' q.1.2 := fun h' => (S.farOuter_exc_gt hfy h').le
        have hne : (k, b, liftX q) ≠ (l, b', q.1.2) := fun he => by
          obtain ⟨rfl, hb⟩ := Prod.mk.inj he; obtain ⟨rfl, hxy⟩ := Prod.mk.inj hb
          exact S.inner_not_outer hi (hxy ▸ ho)
        ⟨⟨(liftX q, q.1.2), hne, by
          rw [(S.cap k b).core_inner h _ hi.le, S.farOuter_core_eq hfy]; change G.parallelPushoff v (S.innerSpherePt k b h (liftX q)) = _
          rw [hlift_pt q]; exact q.2⟩,
          Prod.ext ((zoneTag_eq_some_iff S).mpr hi) (zoneTag_eq_none_of_outer S ho)⟩
      left_inv := fun a => Subtype.ext (Subtype.ext (Prod.ext (S.innerSpherePt_inj k b h (hlift_pt _)) rfl))
      right_inv := fun q => Subtype.ext (Prod.ext (hlift_pt q) rfl) }
  refine ⟨fun a => eb.symm (inv_su (eb a)),
    fun a => by simp [hinv_i (eb a)],
    fun a he => hinv_n (eb a) (eb.symm.injective (by simpa using he)),
    fun a => ?_⟩
  set q := eb a
  have ha_x : a.1.1.1 = liftX q := (congrArg (fun t => t.1.1.1) (eb.left_inv a)).symm
  have ha_y : a.1.1.2 = q.1.2 := rfl
  have hsgn_f : ∀ r : Sv,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S.cap k b).D_cap) (discCoreMap4D (S.cap l b').D_cap) (liftX r).1 r.1.2.1 =
      swarmV5FinalM3CloseInnerSign P.orient u_g fl *
        manifoldTransverseSign4D P.orient
          (fun ξ => G.extMap (sphereLocalParam4D r.1.1 ξ, v.1))
          (discCoreMap4D (swarmV5FinalUDisc fb l b')) (sphereLocalCoord4D r.1.1) r.1.2.1 := fun r => by
    rw [swarmV5FinalM3_sign_congr_nhds P.orient Filter.EventuallyEq.rfl
          (S.farOuter_coreMap_ev (hinv_pr r).2.1 (by linarith [(hinv_pr r).2.2.1])),
        swarmV5FinalM3Close_inner_cap_sign_left P.orient u_g fl G v.1 ((S.cap k b).c_pos h)
          (S.ctr k b h) _ _ _ _ ((S.cap k b).coreMap_inner_ev h (liftX r) (hlift_in r))]
    change _ * manifoldTransverseSign4D P.orient
      (fun ξ => G.extMap (sphereLocalParam4D (S.innerSpherePt k b h (liftX r)) ξ, v.1)) _
      (sphereLocalCoord4D (S.innerSpherePt k b h (liftX r))) _ = _
    rw [hlift_pt r]
  refine ⟨?_, ?_⟩
  · change decide (0 < manifoldTransverseSign4D P.orient _ _ (liftX (inv_su q)).1 (inv_su q).1.2.1) = _
    rw [ha_x, ha_y, hsgn_f (inv_su q), hsgn_f q]
    exact swarmV5FinalM3Close_decide_pos_mul_flip (swarmV5FinalM3CloseInnerSign_eq_pm_one _ _ _)
      (hinv_pr q).2.2.2 (hinv_pr (inv_su q)).2.2.2 (hinv_sgn q)
  · exact hinv_fill q fl (S.cap k b).D_cap.core (S.cap l b').D_cap.core
      a.1.1.1 (liftX (inv_su q)) (c • (a.1.1.1.1 - S.ctr k b h)) (c • ((liftX (inv_su q)).1 - S.ctr k b h))
      a.1.2.2 (eb.symm (inv_su q)).1.2.2 rfl (hlift_pt (inv_su q))
      (inner_seg_formula S h ((zoneTag_eq_some_iff S).mp (congrArg Prod.fst a.2)) (hlift_in (inv_su q)))
      (fun t => (S.cap l b').core_outer _ fun h' => (hinv_seg q h' t).le)

/-- **Block `(none, some h')` (`O × I(h')`, Type-US)**: swap reduction to `block_IO`. -/
private lemma block_OI (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (h' : swarmV5FinalM3HitsOnU_A1 m2 l b') :
    ∃ inv : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (none, some h')} →
        {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (none, some h')},
      Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, HitRel S k l b b' a.1 (inv a).1 := by
  obtain ⟨inv', hi', hn', hr'⟩ := block_IO S l k b' b h'
  let sw : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (none, some h')} ≃
      {p : HitPair S l k b' b // (zoneTag S l b' p.1.1, zoneTag S k b p.1.2) = (some h', none)} :=
    { toFun := fun a => ⟨⟨a.1.1.swap, a.1.2.1.symm, a.1.2.2.symm⟩,
        Prod.ext (congrArg Prod.snd a.2) (congrArg Prod.fst a.2)⟩
      invFun := fun a => ⟨⟨a.1.1.swap, a.1.2.1.symm, a.1.2.2.symm⟩,
        Prod.ext (congrArg Prod.snd a.2) (congrArg Prod.fst a.2)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  refine ⟨fun a => sw.symm (inv' (sw a)),
    fun a => by simp [hi' (sw a)],
    fun a he => hn' (sw a) (sw.symm.injective (by simpa using he)),
    fun a => ?_⟩
  obtain ⟨hsgn, D, hDb, hDav, hDsm⟩ := hr' (sw a)
  have heq1 : discCoreMap4D (S.cap k b).D_cap a.1.1.1.1 = discCoreMap4D (S.cap l b').D_cap a.1.1.2.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact a.1.2.2
  have heq2 : discCoreMap4D (S.cap k b).D_cap (inv' (sw a)).1.1.2.1 =
      discCoreMap4D (S.cap l b').D_cap (inv' (sw a)).1.1.1.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (inv' (sw a)).1.2.2.symm
  obtain ⟨D', hD'b, hD'sub⟩ := swarmV5FinalM3_swap_whitneySegLoop_disc D hDb
  refine ⟨?_, D', hD'b, hDav.mono_left hD'sub, hDsm.mono hD'sub⟩
  change decide (0 < manifoldTransverseSign4D P.orient _ _ (inv' (sw a)).1.1.2.1 (inv' (sw a)).1.1.1.1) = _
  rw [← manifoldTransverseSign4D_swap P.orient heq2, ← manifoldTransverseSign4D_swap P.orient heq1]
  exact hsgn

/-- **Block `(some h, some h')` (`I(h) × I(h')`, Type-SS)**: uniform for distinct, parallel-copy, and self! -/
private lemma block_II (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool)
    (h : swarmV5FinalM3HitsOnU_A1 m2 k b) (h' : swarmV5FinalM3HitsOnU_A1 m2 l b') :
    ∃ inv : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (some h, some h')} →
        {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (some h, some h')},
      Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, HitRel S k l b b' a.1 (inv a).1 := by
  let hW₁ := swarmV5FinalM3HitUToW'_A1 h; let hW₂ := swarmV5FinalM3HitUToW'_A1 h'
  let m₁ := h.1.1; let m₂ := h'.1.1
  let v₁ := S.plan.vOff m₁ hW₁; let v₂ := S.plan.vOff m₂ hW₂
  let u₁ := S.plan.u_g m₁ hW₁; let u₂ := S.plan.u_g m₂ hW₂
  let fl₁ := (S.cap k b).flip_b h; let fl₂ := (S.cap l b').flip_b h'
  let c₁ := (S.cap k b).c_cap h; let c₂ := (S.cap l b').c_cap h'
  let G₁ := (m2.sym m₁).sphere; let G₂ := (m2.sym m₂).sphere
  obtain ⟨inv_ss, hinv_i, hinv_n, hinv_pr, hinv_sgn, hinv_fill⟩ := S.ss_pair m₁ m₂ hW₁ hW₂
  let Sv := {q : SphereS2 × SphereS2 |
    ((⟨m₁, hW₁⟩ : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m), q.1) ≠ (⟨m₂, hW₂⟩, q.2) ∧
    G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2}
  let liftX : ∀ q : Sv, ClosedD2 := fun q => (S.innerSphere_lift k b h (hinv_pr q).1).choose
  let liftY : ∀ q : Sv, ClosedD2 := fun q => (S.innerSphere_lift l b' h' (hinv_pr q).2.1).choose
  have hX_in : ∀ q, S.isInner k b h (liftX q) := fun q => (S.innerSphere_lift k b h (hinv_pr q).1).choose_spec.1
  have hX_pt : ∀ q, S.innerSpherePt k b h (liftX q) = q.1.1 := fun q => (S.innerSphere_lift k b h (hinv_pr q).1).choose_spec.2
  have hY_in : ∀ q, S.isInner l b' h' (liftY q) := fun q => (S.innerSphere_lift l b' h' (hinv_pr q).2.1).choose_spec.1
  have hY_pt : ∀ q, S.innerSpherePt l b' h' (liftY q) = q.1.2 := fun q => (S.innerSphere_lift l b' h' (hinv_pr q).2.1).choose_spec.2
  let eb : {p : HitPair S k l b b' // (zoneTag S k b p.1.1, zoneTag S l b' p.1.2) = (some h, some h')} ≃ Sv :=
    { toFun := fun a =>
        have hi₁ := (zoneTag_eq_some_iff S).mp (congrArg Prod.fst a.2)
        have hi₂ := (zoneTag_eq_some_iff S).mp (congrArg Prod.snd a.2)
        ⟨(S.innerSpherePt k b h a.1.1.1, S.innerSpherePt l b' h' a.1.1.2), by
          intro he
          by_cases hs : (⟨(k, b), h⟩ : Σ p : fb.B.S3.S.κ × Bool, swarmV5FinalM3HitsOnU_A1 m2 p.1 p.2) = ⟨(l, b'), h'⟩
          · cases hs; exact a.1.2.1 (by congr 1; congr 1; exact S.innerSpherePt_inj k b h (Prod.mk.inj he).2)
          · exact S.hit_sigma_ne hs (Prod.mk.inj he).1,
          by rw [← (S.cap k b).core_inner h _ hi₁.le, ← (S.cap l b').core_inner h' _ hi₂.le]; exact a.1.2.2⟩
      invFun := fun q =>
        have hi₁ := hX_in q; have hi₂ := hY_in q
        have hne : (k, b, liftX q) ≠ (l, b', liftY q) := fun he => by
          obtain ⟨rfl, hb⟩ := Prod.mk.inj he; obtain ⟨rfl, hxy⟩ := Prod.mk.inj hb
          have hhh : h = h' := S.inner_unique hi₁ (hxy ▸ hi₂)
          subst hhh
          have hqq : q.1.1 = q.1.2 := (hX_pt q).symm.trans ((congrArg (S.innerSpherePt k b h) hxy).trans (hY_pt q))
          exact q.2.1 (Prod.ext rfl hqq)
        ⟨⟨(liftX q, liftY q), hne, by
          rw [(S.cap k b).core_inner h _ hi₁.le, (S.cap l b').core_inner h' _ hi₂.le]
          change G₁.parallelPushoff v₁ (S.innerSpherePt k b h (liftX q)) =
                 G₂.parallelPushoff v₂ (S.innerSpherePt l b' h' (liftY q))
          rw [hX_pt q, hY_pt q]; exact q.2.2⟩,
          Prod.ext ((zoneTag_eq_some_iff S).mpr hi₁) ((zoneTag_eq_some_iff S).mpr hi₂)⟩
      left_inv := fun a => Subtype.ext (Subtype.ext (Prod.ext
        (S.innerSpherePt_inj k b h (hX_pt _)) (S.innerSpherePt_inj l b' h' (hY_pt _))))
      right_inv := fun q => Subtype.ext (Prod.ext (hX_pt q) (hY_pt q)) }
  refine ⟨fun a => eb.symm (inv_ss (eb a)),
    fun a => by simp [hinv_i (eb a)],
    fun a he => hinv_n (eb a) (eb.symm.injective (by simpa using he)),
    fun a => ?_⟩
  set q := eb a
  have ha_x : a.1.1.1 = liftX q := (congrArg (fun t => t.1.1.1) (eb.left_inv a)).symm
  have ha_y : a.1.1.2 = liftY q := (congrArg (fun t => t.1.1.2) (eb.left_inv a)).symm
  have hsgn_f : ∀ r : Sv,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S.cap k b).D_cap) (discCoreMap4D (S.cap l b').D_cap) (liftX r).1 (liftY r).1 =
      (swarmV5FinalM3CloseInnerSign P.orient u₁ fl₁ * swarmV5FinalM3CloseInnerSign P.orient u₂ fl₂) *
        manifoldTransverseSign4D P.orient
          (fun ξ => G₁.extMap (sphereLocalParam4D r.1.1 ξ, v₁.1))
          (fun ξ => G₂.extMap (sphereLocalParam4D r.1.2 ξ, v₂.1))
          (sphereLocalCoord4D r.1.1) (sphereLocalCoord4D r.1.2) := fun r => by
    have hEqM : discCoreMap4D (S.cap k b).D_cap (liftX r).1 = discCoreMap4D (S.cap l b').D_cap (liftY r).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (eb.symm r).1.2.2
    rw [swarmV5FinalM3Close_inner_cap_sign_both P.orient u₁ u₂ fl₁ fl₂ G₁ G₂ v₁.1 v₂.1
          ((S.cap k b).c_pos h) ((S.cap l b').c_pos h') (S.ctr k b h) (S.ctr l b' h') _ _ _ _ hEqM
          ((S.cap k b).coreMap_inner_ev h (liftX r) (hX_in r))
          ((S.cap l b').coreMap_inner_ev h' (liftY r) (hY_in r))]
    change _ * manifoldTransverseSign4D P.orient
      (fun ξ => G₁.extMap (sphereLocalParam4D (S.innerSpherePt k b h (liftX r)) ξ, v₁.1))
      (fun ξ => G₂.extMap (sphereLocalParam4D (S.innerSpherePt l b' h' (liftY r)) ξ, v₂.1))
      (sphereLocalCoord4D (S.innerSpherePt k b h (liftX r)))
      (sphereLocalCoord4D (S.innerSpherePt l b' h' (liftY r))) = _
    rw [hX_pt r, hY_pt r]
  refine ⟨?_, ?_⟩
  · change decide (0 < manifoldTransverseSign4D P.orient _ _ (liftX (inv_ss q)).1 (liftY (inv_ss q)).1) = _
    rw [ha_x, ha_y, hsgn_f (inv_ss q), hsgn_f q]
    exact swarmV5FinalM3Close_decide_pos_mul_flip
      (swarmV5FinalM3Close_pm_one_mul (swarmV5FinalM3CloseInnerSign_eq_pm_one _ _ _)
        (swarmV5FinalM3CloseInnerSign_eq_pm_one _ _ _))
      (hinv_pr q).2.2 (hinv_pr (inv_ss q)).2.2 (hinv_sgn q)
  · exact hinv_fill q fl₁ fl₂ (S.cap k b).D_cap.core (S.cap l b').D_cap.core
      a.1.1.1 (liftX (inv_ss q)) a.1.1.2 (liftY (inv_ss q))
      (c₁ • (a.1.1.1.1 - S.ctr k b h)) (c₁ • ((liftX (inv_ss q)).1 - S.ctr k b h))
      (c₂ • (a.1.1.2.1 - S.ctr l b' h')) (c₂ • ((liftY (inv_ss q)).1 - S.ctr l b' h'))
      a.1.2.2 (eb.symm (inv_ss q)).1.2.2 rfl (hX_pt (inv_ss q)) rfl (hY_pt (inv_ss q))
      (inner_seg_formula S h ((zoneTag_eq_some_iff S).mp (congrArg Prod.fst a.2)) (hX_in (inv_ss q)))
      (inner_seg_formula S h' ((zoneTag_eq_some_iff S).mp (congrArg Prod.snd a.2)) (hY_in (inv_ss q)))

/-- **Unified Clause-6 Filling Theorem** covering BOTH `(k, b) ≠ (l, b')` and `(k, b) = (l, b')`. -/
private theorem swarmV5FinalM3Close_unified_pair_fill (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2)
    (k l : fb.B.S3.S.κ) (b b' : Bool) :
    ∃ inv : HitPair S k l b b' → HitPair S k l b b',
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧ ∀ p, HitRel S k l b b' p (inv p) :=
  swarmV5FinalM3Close_involution_of_blocks
    (fun p : HitPair S k l b b' => (zoneTag S k b p.1.1, zoneTag S l b' p.1.2))
    (HitRel S k l b b')
    (fun t => match t with
      | (none, none) => block_OO S k l b b'
      | (some h, none) => block_IO S k l b b' h
      | (none, some h') => block_OI S k l b b' h'
      | (some h, some h') => block_II S k l b b' h h')

/-- **M3.4 Field #29 (`distinct_pair_fill`)** for `swarmV5FinalM3Close_build_thinned28_A1 S`. -/
theorem swarmV5FinalM3Close_distinct_pair_fill (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2) :
    SwarmV5FinalM3DistinctPairFill fb
      (swarmV5FinalM3Close_build_thinned28_A1 S).D_capA
      (swarmV5FinalM3Close_build_thinned28_A1 S).D_capB := by
  have go : ∀ k l (b b' : Bool) (hkb : (k, b) ≠ (l, b')),
      let f := (S.cap k b).D_cap.core
      let g := (S.cap l b').D_cap.core
      let fMap := discCoreMap4D (S.cap k b).D_cap
      let gMap := discCoreMap4D (S.cap l b').D_cap
      ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
    intro k l b b' hkb
    obtain ⟨inv, hi, hn, hr⟩ := swarmV5FinalM3Close_unified_pair_fill S k l b b'
    let eqD : {p : ClosedD2 × ClosedD2 | (S.cap k b).D_cap.core p.1 = (S.cap l b').D_cap.core p.2} ≃
        HitPair S k l b b' :=
      Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => ⟨fun he => hkb (Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).1), h⟩,
         And.right⟩
    exact ⟨fun p => eqD.symm (inv (eqD p)),
      fun p => by dsimp only; rw [eqD.apply_symm_apply, hi (eqD p), eqD.symm_apply_apply],
      fun p he => hn (eqD p) (by have h1 := congrArg eqD he; rwa [eqD.apply_symm_apply] at h1),
      fun p => (hr (eqD p)).1, fun p => (hr (eqD p)).2⟩
  intro k l b b' hkb
  cases b <;> cases b' <;> exact go k l _ _ hkb

/-- **M3.4 Field #30 (`self_pair_fill`)** for `swarmV5FinalM3Close_build_thinned28_A1 S`. -/
theorem swarmV5FinalM3Close_self_pair_fill (S : SwarmV5FinalM3CloseSetup_A1 fb pre m2) :
    SwarmV5FinalM3SelfPairFill fb
      (swarmV5FinalM3Close_build_thinned28_A1 S).D_capA
      (swarmV5FinalM3Close_build_thinned28_A1 S).D_capB := by
  have go : ∀ k (b : Bool),
      let f := (S.cap k b).D_cap.core
      let fMap := discCoreMap4D (S.cap k b).D_cap
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2}, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
    intro k b
    obtain ⟨inv, hi, hn, hr⟩ := swarmV5FinalM3Close_unified_pair_fill S k k b b
    let eqS : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.cap k b).D_cap.core p.1 = (S.cap k b).D_cap.core p.2} ≃
        HitPair S k k b b :=
      Equiv.subtypeEquivRight fun _ =>
        ⟨fun ⟨hne, h⟩ => ⟨fun he => hne (Prod.mk.inj (Prod.mk.inj he).2).2, h⟩,
         fun ⟨hne, h⟩ => ⟨fun he => hne (by rw [he]), h⟩⟩
    exact ⟨fun p => eqS.symm (inv (eqS p)),
      fun p => by dsimp only; rw [eqS.apply_symm_apply, hi (eqS p), eqS.symm_apply_apply],
      fun p he => hn (eqS p) (by have h1 := congrArg eqS he; rwa [eqS.apply_symm_apply] at h1),
      fun p => (hr (eqS p)).1, fun p => (hr (eqS p)).2⟩
  intro k b
  cases b <;> exact go k _

end Clause6FillA1

#print axioms swarmV5FinalM3Close_distinct_pair_fill
#print axioms swarmV5FinalM3Close_self_pair_fill

end Poincare4DModern.Core
