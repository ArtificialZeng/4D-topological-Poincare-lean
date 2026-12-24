import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c1_SymStabilityHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 2C0c2) — Pairwise Sym-U and Sym-Sym Involution Builders

Modular builder proving `swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill`:
given ANY `fb : SwarmV5FinalBase η_fill P A` and `pre : SwarmV5FinalM1Pre fb`, produces a uniform
positive family `ε_stab : fb.B.S3.S.κ → ℝ` (`0 < ε_stab k ≤ min (1 / 64) (pre.ηM_sym k / 2)`) such
that ANY `ε` (`0 < ε k ≤ ε_stab k`) and ANY `SwarmV5FinalSymSphereFamily ... ε` satisfies
`SwarmW13Part2CSymStabilityOutput fb pre ε symFam.sph` (all 4 transversality & ribbon-filling
fields unconditionally for `sphereLocalCoreMap4D`, and literally for `swarmV5SphereCoreAt` under
1-point `SwarmW13Part2CNorthPoleClear fb pre`).

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section FamilyEpsStability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma swarmW13_part2C_fold_min {α : Type*} (s : Finset α) (c : ℝ) (f : α → ℝ)
    (hc : 0 < c) (hf : ∀ a, 0 < f a) :
    0 < s.fold min c f ∧ s.fold min c f ≤ c ∧ ∀ a ∈ s, s.fold min c f ≤ f a := by
  classical
  refine Finset.induction_on s ⟨hc, le_rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_
  intro a s _ ⟨hp, hle, hmem⟩
  rw [Finset.fold_insert_idem]
  exact ⟨lt_min (hf a) hp, (min_le_right _ _).trans hle, fun b hb => by
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hmem b hbs)⟩

private lemma part2C_flip_bool_sign {a : ℤ} (ha : a ≠ 0) :
    decide (0 < -a) = !decide (0 < a) ∧ decide (0 < a) = !decide (0 < -a) := by
  by_cases h : 0 < a <;> simp [h] <;> omega

lemma swarmW13_part2C_hitS_caps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {ε : fb.B.S3.S.κ → ℝ} (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1 / 64)
    (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε)
    {k l : fb.B.S3.S.κ} {q₁ q₂ : SphereS2} (hne : (k, q₁) ≠ (l, q₂))
    (hEq : (symFam.sph k).sphere.core q₁ = (symFam.sph l).sphere.core q₂) :
    (pre.closedEnvelope l ∩ pre.closedEnvelope k).Nonempty ∧
    (pre.closedEnvelope k ∩ pre.closedEnvelope l).Nonempty ∧
    ∃ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2) (σ₁ σ₂ : Bool),
      ‖(u₁ : Euc 2)‖ ≤ Real.sqrt (1 / 2) ∧ ‖(u₂ : Euc 2)‖ ≤ Real.sqrt (1 / 2) ∧
      q₁ = swarmW13_part2C_capPt s₁ u₁ σ₁ ∧ q₂ = swarmW13_part2C_capPt s₂ u₂ σ₂ := by
  have hmemk := symFam.framing_sub_env k ((symFam.sph k).sphere.range_core_subset ⟨q₁, rfl⟩)
  have hmeml := symFam.framing_sub_env l ((symFam.sph l).sphere.range_core_subset ⟨q₂, rfl⟩)
  have hnm1 : (pre.closedEnvelope l ∩ pre.closedEnvelope k).Nonempty := ⟨_, hEq ▸ hmeml, hmemk⟩
  have hnm2 : (pre.closedEnvelope k ∩ pre.closedEnvelope l).Nonempty := ⟨_, hmemk, hEq ▸ hmeml⟩
  have hnot1 : ¬ (1 / 128 < symRadSqB q₁.1 ∧ 1 / 128 < symRadSqA q₁.1) := fun ⟨hB1, hA1⟩ => by
    by_cases hkl : k = l
    · subst hkl
      by_cases hm2 : 1 / 128 < symRadSqB q₂.1 ∧ 1 / 128 < symRadSqA q₂.1
      · change (symFam.sph k).sphere.framing (q₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (symFam.sph k).sphere.framing (q₂, ⟨0, mem_closedBall_self zero_le_one⟩) at hEq
        rw [(symFam.sph k).model_agree q₁ _ hB1 hA1, (symFam.sph k).model_agree q₂ _ hm2.1 hm2.2,
          symModel_zero, symModel_zero] at hEq
        have hz_eq := (pre.C_par k).scaledEmbed_injOn (pre.hR_par k).le
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (symCore_mem_ball2 (hε0 k) ((hε1 k).trans (by norm_num)) q₁)))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (symCore_mem_ball2 (hε0 k) ((hε1 k).trans (by norm_num)) q₂))) hEq
        exact hne (congrArg (k, ·) (symCore_injective (hε0 k) hz_eq))
      · have hcap2 : symRadSqB q₂.1 ≤ 1 / 128 ∨ symRadSqA q₂.1 ≤ 1 / 128 := by
          by_cases h : symRadSqB q₂.1 ≤ 1 / 128
          · exact Or.inl h
          · exact Or.inr (le_of_not_gt fun ha => hm2 ⟨lt_of_not_ge h, ha⟩)
        exact symFam.model_disj_own_caps k q₁ q₂ ⟨0, mem_closedBall_self zero_le_one⟩
          ⟨0, mem_closedBall_self zero_le_one⟩ hB1 hA1 hcap2 hEq
    · exact symFam.model_disj_other_sym k l hkl q₁ ⟨0, mem_closedBall_self zero_le_one⟩ hB1 hA1
        ⟨(q₂, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
  have hnot2 : ¬ (1 / 128 < symRadSqB q₂.1 ∧ 1 / 128 < symRadSqA q₂.1) := fun ⟨hB2, hA2⟩ => by
    by_cases hkl : k = l
    · subst hkl
      have hcap1 : symRadSqB q₁.1 ≤ 1 / 128 ∨ symRadSqA q₁.1 ≤ 1 / 128 := by
        by_cases h : symRadSqB q₁.1 ≤ 1 / 128
        · exact Or.inl h
        · exact Or.inr (le_of_not_gt fun ha => hnot1 ⟨lt_of_not_ge h, ha⟩)
      exact symFam.model_disj_own_caps k q₂ q₁ ⟨0, mem_closedBall_self zero_le_one⟩
        ⟨0, mem_closedBall_self zero_le_one⟩ hB2 hA2 hcap1 hEq.symm
    · exact symFam.model_disj_other_sym l k (Ne.symm hkl) q₂ ⟨0, mem_closedBall_self zero_le_one⟩
        hB2 hA2 ⟨(q₁, ⟨0, mem_closedBall_self zero_le_one⟩), hEq⟩
  obtain ⟨s₁, u₁, σ₁, hu₁, rfl⟩ := swarmW13_part2C_capPt_decomp128 hnot1
  obtain ⟨s₂, u₂, σ₂, hu₂, rfl⟩ := swarmW13_part2C_capPt_decomp128 hnot2
  exact ⟨hnm1, hnm2, s₁, s₂, u₁, u₂, σ₁, σ₂, hu₁, hu₂, rfl, rfl⟩

structure SwarmW13Part2CSymUBox
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (k l : fb.B.S3.S.κ) (s b : Bool) {εk : ℝ}
    (hε0 : 0 < εk) (hεM : εk ≤ pre.ηM_sym k / 2) where
  fin : {p : ClosedD2 × ClosedD2 |
    (swarmW13_part2C_Mdisc pre k s).core p.1 = (swarmW13_part2C_Udisc fb l b).core p.2}.Finite
  rB : {p : ClosedD2 × ClosedD2 |
    (swarmW13_part2C_Mdisc pre k s).core p.1 = (swarmW13_part2C_Udisc fb l b).core p.2} → ℝ
  uU : Bool → {p : ClosedD2 × ClosedD2 |
    (swarmW13_part2C_Mdisc pre k s).core p.1 = (swarmW13_part2C_Udisc fb l b).core p.2} → ClosedD2
  xU : Bool → {p : ClosedD2 × ClosedD2 |
    (swarmW13_part2C_Mdisc pre k s).core p.1 = (swarmW13_part2C_Udisc fb l b).core p.2} → ClosedD2
  rad : ∀ p₀, ‖p₀.1.1.1‖ + rB p₀ < Real.sqrt (1 / 2)
  zeroClear : ∀ p₀, p₀.1.1.1 ≠ 0 → (0 : Euc 2) ∉ Metric.closedBall p₀.1.1.1 (rB p₀)
  pw : ∀ p₁ p₂, p₁ ≠ p₂ →
    Disjoint (Metric.closedBall p₁.1.1.1 (rB p₁) ×ˢ Metric.closedBall p₁.1.2.1 (rB p₁))
      (Metric.closedBall p₂.1.1.1 (rB p₂) ×ˢ Metric.closedBall p₂.1.2.1 (rB p₂))
  sgnNe : ∀ (p₀ : {p : ClosedD2 × ClosedD2 |
    (swarmW13_part2C_Mdisc pre k s).core p.1 = (swarmW13_part2C_Udisc fb l b).core p.2}),
    manifoldTransverseSign4D P.orient
    (discCoreMap4D (swarmW13_part2C_Mdisc pre k s))
    (discCoreMap4D (swarmW13_part2C_Udisc fb l b)) p₀.1.1.1 p₀.1.2.1 ≠ 0
  inU : ∀ σ p₀, (uU σ p₀).1 ∈ Metric.ball p₀.1.1.1 (rB p₀)
  inX : ∀ σ p₀, (xU σ p₀).1 ∈ Metric.ball p₀.1.2.1 (rB p₀)
  eqPt : ∀ σ p₀, (swarmW13_part2C_Mdisc pre k s).framing
      (uU σ p₀, symSheetOffset hε0 (pre.hηM_pos k) hεM σ) =
    (swarmW13_part2C_Udisc fb l b).framing (xU σ p₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  sgnEq : ∀ σ p₀, manifoldTransverseSign4D P.orient
      (fun x => (swarmW13_part2C_Mdisc pre k s).extMap
        (euc2ProdToEuc4 (x, (symSheetOffset hε0 (pre.hηM_pos k) hεM σ).1)))
      (discCoreMap4D (swarmW13_part2C_Udisc fb l b)) (uU σ p₀).1 (xU σ p₀).1 =
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (swarmW13_part2C_Mdisc pre k s))
      (discCoreMap4D (swarmW13_part2C_Udisc fb l b)) p₀.1.1.1 p₀.1.2.1
  capture : ∀ σ (u x : ClosedD2), ‖(u : Euc 2)‖ ≤ Real.sqrt (1 / 2) →
    (swarmW13_part2C_Mdisc pre k s).framing
      (u, symSheetOffset hε0 (pre.hηM_pos k) hεM σ) =
    (swarmW13_part2C_Udisc fb l b).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) →
    ∃ p₀, u = uU σ p₀ ∧ x = xU σ p₀
  fib : ∀ p₀, ∃ H : SwarmW09BSegHomotopy M
      ((swarmW13_part2C_Mdisc pre k s).framing.comp
        ((closedD2SegPath (uU true p₀) (uU false p₀)).prodMk
          (closedD2SegPath (symSheetOffset hε0 (pre.hηM_pos k) hεM true)
                           (symSheetOffset hε0 (pre.hηM_pos k) hεM false))))
      ((swarmW13_part2C_Udisc fb l b).framing.comp
        ((closedD2SegPath (xU true p₀) (xU false p₀)).prodMk
          (ContinuousMap.const _ ⟨0, mem_closedBall_self zero_le_one⟩))),
      Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
        (Set.range H.toContinuousMap)

lemma swarmW13_part2C_buildU_pair
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    {ε : fb.B.S3.S.κ → ℝ} (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1 / 64)
    (hεM : ∀ k, ε k ≤ pre.ηM_sym k / 2)
    (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε)
    (k l : fb.B.S3.S.κ) (b : Bool)
    (box : ∀ s : Bool, SwarmW13Part2CSymUBox fb pre k l s b (hε0 k) (hεM k)) :
    let f : C(SphereS2, M) := (symFam.sph k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M :=
      if b then discCoreMap4D (fb.U.meridianB_tubed l)
      else discCoreMap4D (fb.U.meridianA_tubed l)
    (∀ u : SphereS2, ∀ x : ClosedD2,
      IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (symFam.sph k).sphere u) gMap 0 x.1) ∧
    {p : SphereS2 × ClosedD2 | f p.1 = g p.2}.Finite ∧
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} →
        {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (symFam.sph k).sphere (inv p).1.1) gMap
          (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (symFam.sph k).sphere p.1.1) gMap
          (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
      (SwarmW13Part2CNorthPoleClear fb pre → ∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (symFam.sph k).sphere (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  classical
  intro f g gMap
  have hrM_lt1 : Real.sqrt (1 / 2) < 1 := by
    have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hgM : gMap = discCoreMap4D (swarmW13_part2C_Udisc fb l b) := by cases b <;> rfl
  let S_c (s : Bool) := {p : ClosedD2 × ClosedD2 |
    (swarmW13_part2C_Mdisc pre k s).core p.1 = (swarmW13_part2C_Udisc fb l b).core p.2}
  have hu_lt : ∀ s σ (p₀ : S_c s), ‖((box s).uU σ p₀ : Euc 2)‖ < 1 := fun s σ p₀ => by
    have htri := norm_add_le (((box s).uU σ p₀).1 - p₀.1.1.1) p₀.1.1.1
    simp only [sub_add_cancel] at htri
    have hd : ‖((box s).uU σ p₀).1 - p₀.1.1.1‖ < (box s).rB p₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using (box s).inU σ p₀
    linarith [(box s).rad p₀]
  let mkHit (s σ : Bool) (p₀ : S_c s) : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} :=
    ⟨(swarmW13_part2C_capPt s ((box s).uU σ p₀) σ, (box s).xU σ p₀), by
      change (symFam.sph k).sphere.core _ = swarmV5FinalUCore fb l b _
      rw [swarmW13_part2C_capPt_core_eq (hε0 k) (pre.hηM_pos k) (hεM k) (symFam.sph k)]
      have he := (box s).eqPt σ p₀; cases s <;> cases b <;> exact he⟩
  have hsurj : ∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      ∃ (s σ : Bool) (p₀ : S_c s), p = mkHit s σ p₀ := fun p => by
    have hnotMod : ¬ (1 / 128 < symRadSqB p.1.1.1 ∧ 1 / 128 < symRadSqA p.1.1.1) := fun ⟨hB, hA⟩ =>
      symFam.model_disj_U k l b p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩ hB hA (by
        change f p.1.1 ∈ _; rw [p.2]
        cases b
        · exact (fb.U.meridianA_tubed l).range_core_subset ⟨p.1.2, rfl⟩
        · exact (fb.U.meridianB_tubed l).range_core_subset ⟨p.1.2, rfl⟩)
    obtain ⟨s, u, σ, hu_le, hq⟩ := swarmW13_part2C_capPt_decomp128 hnotMod
    have hfe : (swarmW13_part2C_Mdisc pre k s).framing
          (u, symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ) =
        (swarmW13_part2C_Udisc fb l b).framing (p.1.2, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      have hp := p.2; change (symFam.sph k).sphere.core p.1.1 = _ at hp
      rw [hq, swarmW13_part2C_capPt_core_eq (hε0 k) (pre.hηM_pos k) (hεM k) (symFam.sph k)] at hp
      cases s <;> cases b <;> exact hp
    obtain ⟨p₀, hu_eq, hx_eq⟩ := (box s).capture σ u p.1.2 hu_le hfe
    rw [hu_eq] at hq
    exact ⟨s, σ, p₀, Subtype.ext (Prod.ext hq hx_eq)⟩
  have hinj : ∀ {s₁ s₂ σ₁ σ₂} {p₁ : S_c s₁} {p₂ : S_c s₂},
      mkHit s₁ σ₁ p₁ = mkHit s₂ σ₂ p₂ → s₁ = s₂ ∧ σ₁ = σ₂ ∧ HEq p₁ p₂ := by
    intro s₁ s₂ σ₁ σ₂ p₁ p₂ hEq
    obtain ⟨rfl, hu, rfl⟩ := swarmW13_part2C_capPt_inj (congrArg (fun z => z.1.1) hEq)
    have hx : (box s₁).xU σ₁ p₁ = (box s₁).xU σ₁ p₂ := congrArg (fun z => z.1.2) hEq
    refine ⟨rfl, rfl, ?_⟩; by_contra hne
    have h1u : ((box s₁).uU σ₁ p₁).1 ∈ Metric.closedBall p₁.1.1.1 ((box s₁).rB p₁) :=
      Metric.ball_subset_closedBall ((box s₁).inU σ₁ p₁)
    have h1x : ((box s₁).xU σ₁ p₁).1 ∈ Metric.closedBall p₁.1.2.1 ((box s₁).rB p₁) :=
      Metric.ball_subset_closedBall ((box s₁).inX σ₁ p₁)
    have h2u : ((box s₁).uU σ₁ p₁).1 ∈ Metric.closedBall p₂.1.1.1 ((box s₁).rB p₂) := by
      have := Metric.ball_subset_closedBall ((box s₁).inU σ₁ p₂); rwa [← hu] at this
    have h2x : ((box s₁).xU σ₁ p₁).1 ∈ Metric.closedBall p₂.1.2.1 ((box s₁).rB p₂) := by
      have := Metric.ball_subset_closedBall ((box s₁).inX σ₁ p₂); rwa [← hx] at this
    have hm1 : (((box s₁).uU σ₁ p₁).1, ((box s₁).xU σ₁ p₁).1) ∈
        Metric.closedBall p₁.1.1.1 ((box s₁).rB p₁) ×ˢ Metric.closedBall p₁.1.2.1 ((box s₁).rB p₁) :=
      Set.mk_mem_prod h1u h1x
    have hm2 : (((box s₁).uU σ₁ p₁).1, ((box s₁).xU σ₁ p₁).1) ∈
        Metric.closedBall p₂.1.1.1 ((box s₁).rB p₂) ×ˢ Metric.closedBall p₂.1.2.1 ((box s₁).rB p₂) :=
      Set.mk_mem_prod h2u h2x
    exact Set.disjoint_left.mp ((box s₁).pw p₁ p₂ fun he => hne (heq_of_eq he)) hm1 hm2
  let : ∀ s, Finite (S_c s) := fun s => (box s).fin.to_subtype
  have hfin : {p : SphereS2 × ClosedD2 | f p.1 = g p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_surjective
      (fun t : Σ s : Bool, Bool × S_c s => mkHit t.1 t.2.1 t.2.2)
      fun p => by obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; exact ⟨⟨s, σ, p₀⟩, rfl⟩)
  have htr : ∀ (q : SphereS2) (x : ClosedD2),
      IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (symFam.sph k).sphere q) gMap 0 x.1 := fun q x hEq => by
    have hcEq : f q = g x := by
      rw [← swarmW13_part2C_sphereRefl_eq_core, hEq]; cases b <;> exact discCoreMap4D_eq_core _ x
    obtain ⟨s, σ, p₀, hp⟩ := hsurj ⟨(q, x), hcEq⟩
    have hq : q = swarmW13_part2C_capPt s ((box s).uU σ p₀) σ := congrArg (fun z => z.1.1) hp
    have hx : x = (box s).xU σ p₀ := congrArg (fun z => z.1.2) hp
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp ?_ hEq
    rw [hq, hx, swarmW13_part2C_cap_refl_sgn pre k (hε0 k) (hεM k) (symFam.sph k) s _ (hu_lt s σ p₀),
        hgM, (box s).sgnEq σ p₀]
    exact mul_ne_zero (by split_ifs <;> decide) ((box s).sgnNe p₀)
  have hsurj0 := hsurj
  choose sOf σOf pOf hOf using hsurj0
  let inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2} :=
    fun p => mkHit (sOf p) (!(σOf p)) (pOf p)
  have hmk_congr : ∀ {s₁ s₂ σ₁ σ₂} {p₁ : S_c s₁} {p₂ : S_c s₂},
      s₁ = s₂ → σ₁ = σ₂ → HEq p₁ p₂ → mkHit s₁ (!σ₁) p₁ = mkHit s₂ (!σ₂) p₂ := by
    rintro _ _ _ _ _ _ rfl rfl hp; cases eq_of_heq hp; rfl
  have hinv_mk : ∀ s σ p₀, inv (mkHit s σ p₀) = mkHit s (!σ) p₀ := fun s σ p₀ => by
    obtain ⟨hs, hσ, hp⟩ := hinj (hOf (mkHit s σ p₀)).symm
    exact hmk_congr hs hσ hp
  refine ⟨htr, hfin, inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p
    exact (congrArg inv (hinv_mk s σ p₀)).trans ((hinv_mk s (!σ) p₀).trans (by rw [Bool.not_not]))
  · intro p hEq; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; rw [hinv_mk] at hEq
    exact Bool.not_ne_self _ (hinj hEq).2.1
  · intro p; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; rw [hinv_mk]
    dsimp only [mkHit]
    rw [swarmW13_part2C_cap_loc_sgn pre k (hε0 k) (hεM k) (symFam.sph k) s _ (hu_lt s (!σ) p₀),
        swarmW13_part2C_cap_loc_sgn pre k (hε0 k) (hεM k) (symFam.sph k) s _ (hu_lt s σ p₀),
        hgM, (box s).sgnEq (!σ) p₀, (box s).sgnEq σ p₀]
    have hfl := part2C_flip_bool_sign ((box s).sgnNe p₀)
    cases s <;> cases σ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
    · exact hfl.1
    · exact hfl.2
    · exact hfl.2
    · exact hfl.1
  · intro hnp p; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; rw [hinv_mk]
    dsimp only [mkHit]
    rw [swarmW13_part2C_cap_refl_sgn pre k (hε0 k) (hεM k) (symFam.sph k) s _ (hu_lt s (!σ) p₀),
        swarmW13_part2C_cap_refl_sgn pre k (hε0 k) (hεM k) (symFam.sph k) s _ (hu_lt s σ p₀),
        hgM, (box s).sgnEq (!σ) p₀, (box s).sgnEq σ p₀]
    have hfl := part2C_flip_bool_sign ((box s).sgnNe p₀)
    cases s
    · cases σ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
      · exact hfl.2
      · exact hfl.1
    · have hp0_ne : p₀.1.1.1 ≠ 0 := fun h0 =>
        hnp.1 k l b p₀.1.2 (by
          have he : p₀.1.1 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext h0
          cases b <;> exact (congrArg (pre.MB_par k).core he).symm.trans p₀.2)
      have hno0 := (box true).zeroClear p₀ hp0_ne
      have hnp1 : (symCapBPoint ((box true).uU σ p₀) σ).1 ≠ northPoleS2.1 := fun h =>
        hno0 (((swarmW13_part2C_symCapB_eq_northPole_iff _ _).mp h).1 ▸
          Metric.ball_subset_closedBall ((box true).inU σ p₀))
      have hnp2 : (symCapBPoint ((box true).uU (!σ) p₀) (!σ)).1 ≠ northPoleS2.1 := fun h =>
        hno0 (((swarmW13_part2C_symCapB_eq_northPole_iff _ _).mp h).1 ▸
          Metric.ball_subset_closedBall ((box true).inU (!σ) p₀))
      simp only [↓reduceIte, hnp1, hnp2]
      cases σ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
      · exact hfl.1
      · exact hfl.2
  · intro p; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; rw [hinv_mk]
    obtain ⟨H_fib, hHf_obs, hHf_sm⟩ := (box s).fib p₀
    have hg_eq : (swarmW13_part2C_Udisc fb l b).framing.comp
        ((closedD2SegPath ((box s).xU true p₀) ((box s).xU false p₀)).prodMk
          (ContinuousMap.const _ ⟨0, mem_closedBall_self zero_le_one⟩)) =
        g.comp (closedD2SegPath ((box s).xU true p₀) ((box s).xU false p₀)) :=
      ContinuousMap.ext fun _ => by cases b <;> rfl
    let H_fib' := swarmW13_part2C_segHomotopy_cast H_fib rfl hg_eq
    obtain ⟨γS, H, h0, h1, hne, hHobs, hHsm⟩ :=
      swarmW13_part2C_cap_fill_both fb pre k (hε0 k) (hε1 k) (hεM k) (symFam.sph k) s
        ((box s).uU true p₀) ((box s).uU false p₀) H_fib'
        (by rwa [swarmW13_part2C_segHomotopy_cast_range])
        (by rwa [swarmW13_part2C_segHomotopy_cast_range])
    cases σ
    · let Hrev := swarmW13_part2C_homotopyRevT H
      let D := swarmW13_part2C_segHomotopy_to_disc Hrev
      refine ⟨swarmW13_part2C_pathRev γS, D.1,
        (swarmW13_part2C_pathRev_zero γS).trans h1, (swarmW13_part2C_pathRev_one γS).trans h0,
        fun _ => hne _, fun z => ?_,
        hHobs.mono_left (D.2.2.trans (swarmW13_part2C_homotopyRevT_range H)),
        hHsm.mono (D.2.2.trans (swarmW13_part2C_homotopyRevT_range H))⟩
      rw [D.2.1 z]; split_ifs
      · rfl
      · exact congrArg g (congrFun (congrArg DFunLike.coe
          (swarmW13_part2C_pathRev_closedD2Seg ((box s).xU true p₀) ((box s).xU false p₀))) _)
    · let D := swarmW13_part2C_segHomotopy_to_disc H
      exact ⟨γS, D.1, h0, h1, hne, D.2.1, hHobs.mono_left D.2.2, hHsm.mono D.2.2⟩

structure SwarmW13Part2CSymSPairBox
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (k l : fb.B.S3.S.κ) (s₁ s₂ : Bool) {εk εl : ℝ}
    (hεk0 : 0 < εk) (hεkM : εk ≤ pre.ηM_sym k / 2)
    (hεl0 : 0 < εl) (hεlM : εl ≤ pre.ηM_sym l / 2) where
  Idx : Type
  rB : Idx → ℝ
  pC : Idx → ClosedD2 × ClosedD2
  u1 : Bool → Bool → Idx → ClosedD2
  u2 : Bool → Bool → Idx → ClosedD2
  rad : ∀ i, ‖(pC i).1.1‖ + rB i < Real.sqrt (1 / 2) ∧ ‖(pC i).2.1‖ + rB i < Real.sqrt (1 / 2)
  selfDisj : ∀ i, (k, s₁) = (l, s₂) → (pC i).1 ≠ (pC i).2 ∧
    Disjoint (Metric.closedBall (pC i).1.1 (rB i)) (Metric.closedBall (pC i).2.1 (rB i))
  zeroClear : ∀ i, ((pC i).1.1 ≠ 0 → (0 : Euc 2) ∉ Metric.closedBall (pC i).1.1 (rB i)) ∧
    ((pC i).2.1 ≠ 0 → (0 : Euc 2) ∉ Metric.closedBall (pC i).2.1 (rB i))
  coreEq : ∀ i, (swarmW13_part2C_Mdisc pre k s₁).core (pC i).1 =
    (swarmW13_part2C_Mdisc pre l s₂).core (pC i).2
  sgnNe : ∀ i, manifoldTransverseSign4D P.orient
    (discCoreMap4D (swarmW13_part2C_Mdisc pre k s₁))
    (discCoreMap4D (swarmW13_part2C_Mdisc pre l s₂)) (pC i).1.1 (pC i).2.1 ≠ 0
  pw : ∀ i j, i ≠ j →
    Disjoint (Metric.closedBall (pC i).1.1 (rB i) ×ˢ Metric.closedBall (pC i).2.1 (rB i))
      (Metric.closedBall (pC j).1.1 (rB j) ×ˢ Metric.closedBall (pC j).2.1 (rB j))
  in1 : ∀ σ₁ σ₂ i, (u1 σ₁ σ₂ i).1 ∈ Metric.ball (pC i).1.1 (rB i)
  in2 : ∀ σ₁ σ₂ i, (u2 σ₁ σ₂ i).1 ∈ Metric.ball (pC i).2.1 (rB i)
  eqPt : ∀ σ₁ σ₂ i,
    (swarmW13_part2C_Mdisc pre k s₁).framing (u1 σ₁ σ₂ i, symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁) =
    (swarmW13_part2C_Mdisc pre l s₂).framing (u2 σ₁ σ₂ i, symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂)
  sgnEq : ∀ σ₁ σ₂ i,
    manifoldTransverseSign4D P.orient
      (fun x => (swarmW13_part2C_Mdisc pre k s₁).extMap
        (euc2ProdToEuc4 (x, (symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁).1)))
      (fun y => (swarmW13_part2C_Mdisc pre l s₂).extMap
        (euc2ProdToEuc4 (y, (symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂).1)))
      (u1 σ₁ σ₂ i).1 (u2 σ₁ σ₂ i).1 =
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (swarmW13_part2C_Mdisc pre k s₁))
      (discCoreMap4D (swarmW13_part2C_Mdisc pre l s₂)) (pC i).1.1 (pC i).2.1
  capture : ∀ σ₁ σ₂ v₁ v₂, ‖v₁.1‖ ≤ Real.sqrt (1 / 2) → ‖v₂.1‖ ≤ Real.sqrt (1 / 2) →
    (k, s₁, v₁, σ₁) ≠ (l, s₂, v₂, σ₂) →
    (swarmW13_part2C_Mdisc pre k s₁).framing (v₁, symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁) =
    (swarmW13_part2C_Mdisc pre l s₂).framing (v₂, symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂) →
    ∃ i, v₁ = u1 σ₁ σ₂ i ∧ v₂ = u2 σ₁ σ₂ i
  fib : ∀ σ₂ i, ∃ H : SwarmW09BSegHomotopy M
      ((swarmW13_part2C_Mdisc pre k s₁).framing.comp
        ((closedD2SegPath (u1 true σ₂ i) (u1 false σ₂ i)).prodMk
          (closedD2SegPath (symSheetOffset hεk0 (pre.hηM_pos k) hεkM true)
                           (symSheetOffset hεk0 (pre.hηM_pos k) hεkM false))))
      ((swarmW13_part2C_Mdisc pre l s₂).framing.comp
        ((closedD2SegPath (u2 true σ₂ i) (u2 false σ₂ i)).prodMk
          (ContinuousMap.const _ (symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂)))),
      Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
        (Set.range H.toContinuousMap)

private lemma part2C_hsgn_both
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    {k l : fb.B.S3.S.κ} {s₁ s₂ : Bool} {εk εl : ℝ}
    (hεk0 : 0 < εk) (hεkM : εk ≤ pre.ηM_sym k / 2)
    (hεl0 : 0 < εl) (hεlM : εl ≤ pre.ηM_sym l / 2)
    (Sk : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) εk (pre.ηM_sym k))
    (Sl : SwarmW13SymContractionSphere (pre.C_par l) (pre.MA_par l) (pre.MB_par l) εl (pre.ηM_sym l))
    {u₁ u₂ : ClosedD2} (hu1 : ‖u₁.1‖ < 1) (hu2 : ‖u₂.1‖ < 1) (σ₁ σ₂ : Bool)
    (heq : (swarmW13_part2C_Mdisc pre k s₁).framing (u₁, symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁) =
           (swarmW13_part2C_Mdisc pre l s₂).framing (u₂, symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂)) :
    (manifoldTransverseSign4D P.orient
        (swarmV5SphereCoreAt Sk.sphere (swarmW13_part2C_capPt s₁ u₁ σ₁))
        (swarmV5SphereCoreAt Sl.sphere (swarmW13_part2C_capPt s₂ u₂ σ₂)) 0 0 =
      (if s₁ then (if (symCapBPoint u₁ σ₁).1 = northPoleS2.1 then (1 : ℤ) else if σ₁ then -1 else 1)
       else (if σ₁ then 1 else -1)) *
      ((if s₂ then (if (symCapBPoint u₂ σ₂).1 = northPoleS2.1 then (1 : ℤ) else if σ₂ then -1 else 1)
        else (if σ₂ then 1 else -1)) *
       manifoldTransverseSign4D P.orient
         (fun x => (swarmW13_part2C_Mdisc pre k s₁).extMap
           (euc2ProdToEuc4 (x, (symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁).1)))
         (fun y => (swarmW13_part2C_Mdisc pre l s₂).extMap
           (euc2ProdToEuc4 (y, (symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂).1))) u₁.1 u₂.1)) ∧
    (manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D Sk.sphere (swarmW13_part2C_capPt s₁ u₁ σ₁))
        (sphereLocalCoreMap4D Sl.sphere (swarmW13_part2C_capPt s₂ u₂ σ₂))
        (sphereLocalCoord4D (swarmW13_part2C_capPt s₁ u₁ σ₁))
        (sphereLocalCoord4D (swarmW13_part2C_capPt s₂ u₂ σ₂)) =
      (if s₁ then (if σ₁ then (1 : ℤ) else -1) else (if σ₁ then -1 else 1)) *
      ((if s₂ then (if σ₂ then (1 : ℤ) else -1) else (if σ₂ then -1 else 1)) *
       manifoldTransverseSign4D P.orient
         (fun x => (swarmW13_part2C_Mdisc pre k s₁).extMap
           (euc2ProdToEuc4 (x, (symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁).1)))
         (fun y => (swarmW13_part2C_Mdisc pre l s₂).extMap
           (euc2ProdToEuc4 (y, (symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂).1))) u₁.1 u₂.1)) := by
  have hEqM : (swarmW13_part2C_Mdisc pre k s₁).extMap
      (euc2ProdToEuc4 (u₁.1, (symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁).1)) =
      (swarmW13_part2C_Mdisc pre l s₂).extMap
      (euc2ProdToEuc4 (u₂.1, (symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂).1)) :=
    ((swarmW13_part2C_Mdisc pre k s₁).extMap_eq (u₁, _)).trans
      (heq.trans ((swarmW13_part2C_Mdisc pre l s₂).extMap_eq (u₂, _)).symm)
  have hcap : (swarmW13_part2C_Mdisc pre k s₁).extMap
      (euc2ProdToEuc4 (u₁.1, (symSheetOffset hεk0 (pre.hηM_pos k) hεkM σ₁).1)) =
      Sl.sphere.core (swarmW13_part2C_capPt s₂ u₂ σ₂) :=
    ((swarmW13_part2C_Mdisc pre k s₁).extMap_eq (u₁, _)).trans
      ((by rw [swarmW13_part2C_capPt_core_eq hεl0 (pre.hηM_pos l) hεlM Sl]; cases s₂ <;> exact heq))
  refine ⟨?_, ?_⟩
  · rw [swarmW13_part2C_cap_refl_sgn pre k hεk0 hεkM Sk s₁ u₁ hu1 σ₁]
    congr 1
    rw [← swarmW13_part2C_sign_swap P.orient (hcap.trans (swarmW13_part2C_sphereRefl_eq_core _ _).symm),
        swarmW13_part2C_cap_refl_sgn pre l hεl0 hεlM Sl s₂ u₂ hu2 σ₂]
    congr 1; exact swarmW13_part2C_sign_swap P.orient hEqM
  · rw [swarmW13_part2C_cap_loc_sgn pre k hεk0 hεkM Sk s₁ u₁ hu1 σ₁]
    congr 1
    rw [← swarmW13_part2C_sign_swap P.orient (hcap.trans (swarmW13_part2C_sphereLoc_eq_core _ _).symm),
        swarmW13_part2C_cap_loc_sgn pre l hεl0 hεlM Sl s₂ u₂ hu2 σ₂]
    congr 1; exact swarmW13_part2C_sign_swap P.orient hEqM

lemma swarmW13_part2C_buildS_pair
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    {ε : fb.B.S3.S.κ → ℝ} (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1 / 64)
    (hεM : ∀ k, ε k ≤ pre.ηM_sym k / 2)
    (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε)
    (k l : fb.B.S3.S.κ)
    (box : ∀ s₁ s₂ : Bool, SwarmW13Part2CSymSPairBox fb pre k l s₁ s₂ (hε0 k) (hεM k) (hε0 l) (hεM l)) :
    let f : C(SphereS2, M) := (symFam.sph k).sphere.core
    let g : C(SphereS2, M) := (symFam.sph l).sphere.core
    (∀ u v : SphereS2, (k, u) ≠ (l, v) →
      IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (symFam.sph k).sphere u)
        (swarmV5SphereCoreAt (symFam.sph l).sphere v) 0 0) ∧
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (symFam.sph k).sphere (inv p).1.1)
          (sphereLocalCoreMap4D (symFam.sph l).sphere (inv p).1.2)
          (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (symFam.sph k).sphere p.1.1)
          (sphereLocalCoreMap4D (symFam.sph l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))) ∧
      (SwarmW13Part2CNorthPoleClear fb pre → ∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (symFam.sph k).sphere (inv p).1.1)
          (swarmV5SphereCoreAt (symFam.sph l).sphere (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1)
          (swarmV5SphereCoreAt (symFam.sph l).sphere p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z))
          else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  classical
  intro f g
  have hrM_lt1 : Real.sqrt (1 / 2) < 1 := by
    have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hu1_lt : ∀ s₁ s₂ σ₁ σ₂ i, ‖((box s₁ s₂).u1 σ₁ σ₂ i).1‖ < 1 := fun s₁ s₂ σ₁ σ₂ i => by
    have htri := norm_add_le (((box s₁ s₂).u1 σ₁ σ₂ i).1 - ((box s₁ s₂).pC i).1.1) ((box s₁ s₂).pC i).1.1
    simp only [sub_add_cancel] at htri
    have hd : ‖((box s₁ s₂).u1 σ₁ σ₂ i).1 - ((box s₁ s₂).pC i).1.1‖ < (box s₁ s₂).rB i := by
      simpa [Metric.mem_ball, dist_eq_norm] using (box s₁ s₂).in1 σ₁ σ₂ i
    linarith [((box s₁ s₂).rad i).1]
  have hu2_lt : ∀ s₁ s₂ σ₁ σ₂ i, ‖((box s₁ s₂).u2 σ₁ σ₂ i).1‖ < 1 := fun s₁ s₂ σ₁ σ₂ i => by
    have htri := norm_add_le (((box s₁ s₂).u2 σ₁ σ₂ i).1 - ((box s₁ s₂).pC i).2.1) ((box s₁ s₂).pC i).2.1
    simp only [sub_add_cancel] at htri
    have hd : ‖((box s₁ s₂).u2 σ₁ σ₂ i).1 - ((box s₁ s₂).pC i).2.1‖ < (box s₁ s₂).rB i := by
      simpa [Metric.mem_ball, dist_eq_norm] using (box s₁ s₂).in2 σ₁ σ₂ i
    linarith [((box s₁ s₂).rad i).2]
  let mkS (s₁ s₂ σ₁ σ₂ : Bool) (i : (box s₁ s₂).Idx) :
      {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} :=
    ⟨(swarmW13_part2C_capPt s₁ ((box s₁ s₂).u1 σ₁ σ₂ i) σ₁,
      swarmW13_part2C_capPt s₂ ((box s₁ s₂).u2 σ₁ σ₂ i) σ₂),
      ⟨fun h => by
        obtain ⟨rfl, hq⟩ := Prod.mk.inj h
        obtain ⟨rfl, hu, _⟩ := swarmW13_part2C_capPt_inj hq
        exact Set.disjoint_left.mp ((box s₁ s₁).selfDisj i rfl).2
          (Metric.ball_subset_closedBall ((box s₁ s₁).in1 σ₁ σ₂ i))
          (hu ▸ Metric.ball_subset_closedBall ((box s₁ s₁).in2 σ₁ σ₂ i)),
       by
        change (symFam.sph k).sphere.core _ = (symFam.sph l).sphere.core _
        rw [swarmW13_part2C_capPt_core_eq (hε0 k) (pre.hηM_pos k) (hεM k) (symFam.sph k),
            swarmW13_part2C_capPt_core_eq (hε0 l) (pre.hηM_pos l) (hεM l) (symFam.sph l)]
        have he := (box s₁ s₂).eqPt σ₁ σ₂ i; cases s₁ <;> cases s₂ <;> exact he⟩⟩
  have hsurj : ∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      ∃ s₁ s₂ σ₁ σ₂ i, p = mkS s₁ s₂ σ₁ σ₂ i := fun p => by
    obtain ⟨_, _, s₁, s₂, v₁, v₂, σ₁, σ₂, hv1, hv2, hq1, hq2⟩ :=
      swarmW13_part2C_hitS_caps hε0 hε1 symFam p.2.1 p.2.2
    have hfe : (swarmW13_part2C_Mdisc pre k s₁).framing (v₁, symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ₁) =
        (swarmW13_part2C_Mdisc pre l s₂).framing (v₂, symSheetOffset (hε0 l) (pre.hηM_pos l) (hεM l) σ₂) := by
      have hp := p.2.2; change (symFam.sph k).sphere.core _ = (symFam.sph l).sphere.core _ at hp
      rw [hq1, hq2, swarmW13_part2C_capPt_core_eq (hε0 k) (pre.hηM_pos k) (hεM k) (symFam.sph k),
          swarmW13_part2C_capPt_core_eq (hε0 l) (pre.hηM_pos l) (hεM l) (symFam.sph l)] at hp
      cases s₁ <;> cases s₂ <;> exact hp
    have hne4 : (k, s₁, v₁, σ₁) ≠ (l, s₂, v₂, σ₂) := fun h => p.2.1 (by
      rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, h''⟩
      rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩; rw [hq1, hq2])
    obtain ⟨i, rfl, rfl⟩ := (box s₁ s₂).capture σ₁ σ₂ v₁ v₂ hv1 hv2 hne4 hfe
    exact ⟨s₁, s₂, σ₁, σ₂, i, Subtype.ext (Prod.ext hq1 hq2)⟩
  have hinj : ∀ {s₁ s₂ t₁ t₂ σ₁ σ₂ τ₁ τ₂} {i : (box s₁ s₂).Idx} {j : (box t₁ t₂).Idx},
      mkS s₁ s₂ σ₁ σ₂ i = mkS t₁ t₂ τ₁ τ₂ j →
      s₁ = t₁ ∧ s₂ = t₂ ∧ σ₁ = τ₁ ∧ σ₂ = τ₂ ∧ HEq i j := by
    intro s₁ s₂ t₁ t₂ σ₁ σ₂ τ₁ τ₂ i j hEq
    obtain ⟨rfl, hu1, rfl⟩ := swarmW13_part2C_capPt_inj (congrArg (fun z => z.1.1) hEq)
    obtain ⟨rfl, hu2, rfl⟩ := swarmW13_part2C_capPt_inj (congrArg (fun z => z.1.2) hEq)
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩; by_contra hne
    have h1u : ((box s₁ s₂).u1 σ₁ σ₂ i).1 ∈ Metric.closedBall ((box s₁ s₂).pC i).1.1 ((box s₁ s₂).rB i) :=
      Metric.ball_subset_closedBall ((box s₁ s₂).in1 σ₁ σ₂ i)
    have h2u : ((box s₁ s₂).u2 σ₁ σ₂ i).1 ∈ Metric.closedBall ((box s₁ s₂).pC i).2.1 ((box s₁ s₂).rB i) :=
      Metric.ball_subset_closedBall ((box s₁ s₂).in2 σ₁ σ₂ i)
    have h1v : ((box s₁ s₂).u1 σ₁ σ₂ i).1 ∈ Metric.closedBall ((box s₁ s₂).pC j).1.1 ((box s₁ s₂).rB j) := by
      have := Metric.ball_subset_closedBall ((box s₁ s₂).in1 σ₁ σ₂ j); rwa [← hu1] at this
    have h2v : ((box s₁ s₂).u2 σ₁ σ₂ i).1 ∈ Metric.closedBall ((box s₁ s₂).pC j).2.1 ((box s₁ s₂).rB j) := by
      have := Metric.ball_subset_closedBall ((box s₁ s₂).in2 σ₁ σ₂ j); rwa [← hu2] at this
    have hm1 : (((box s₁ s₂).u1 σ₁ σ₂ i).1, ((box s₁ s₂).u2 σ₁ σ₂ i).1) ∈
        Metric.closedBall ((box s₁ s₂).pC i).1.1 ((box s₁ s₂).rB i) ×ˢ
        Metric.closedBall ((box s₁ s₂).pC i).2.1 ((box s₁ s₂).rB i) :=
      Set.mk_mem_prod h1u h2u
    have hm2 : (((box s₁ s₂).u1 σ₁ σ₂ i).1, ((box s₁ s₂).u2 σ₁ σ₂ i).1) ∈
        Metric.closedBall ((box s₁ s₂).pC j).1.1 ((box s₁ s₂).rB j) ×ˢ
        Metric.closedBall ((box s₁ s₂).pC j).2.1 ((box s₁ s₂).rB j) :=
      Set.mk_mem_prod h1v h2v
    exact Set.disjoint_left.mp ((box s₁ s₂).pw i j fun he => hne (heq_of_eq he)) hm1 hm2
  have hsgn_both := fun s₁ s₂ σ₁ σ₂ i =>
    part2C_hsgn_both pre (hε0 k) (hεM k) (hε0 l) (hεM l) (symFam.sph k) (symFam.sph l)
      (hu1_lt s₁ s₂ σ₁ σ₂ i) (hu2_lt s₁ s₂ σ₁ σ₂ i) σ₁ σ₂ ((box s₁ s₂).eqPt σ₁ σ₂ i)
  refine ⟨fun q₁ q₂ hne hEq => ?_, ?_⟩
  · have hcEq : f q₁ = g q₂ := by
      rwa [swarmW13_part2C_sphereRefl_eq_core, swarmW13_part2C_sphereRefl_eq_core] at hEq
    obtain ⟨s₁, s₂, σ₁, σ₂, i, hp⟩ := hsurj ⟨(q₁, q₂), hne, hcEq⟩
    have hq1 : q₁ = swarmW13_part2C_capPt s₁ ((box s₁ s₂).u1 σ₁ σ₂ i) σ₁ :=
      congrArg (fun z => z.1.1) hp
    have hq2 : q₂ = swarmW13_part2C_capPt s₂ ((box s₁ s₂).u2 σ₁ σ₂ i) σ₂ :=
      congrArg (fun z => z.1.2) hp
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp ?_ hEq
    rw [hq1, hq2, (hsgn_both s₁ s₂ σ₁ σ₂ i).1, (box s₁ s₂).sgnEq σ₁ σ₂ i]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ((box s₁ s₂).sgnNe i)) <;> (split_ifs <;> decide)
  · have hsurj0 := hsurj
    choose s1Of s2Of σ1Of σ2Of iOf hOf using hsurj0
    let inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} :=
      fun p => mkS (s1Of p) (s2Of p) (!(σ1Of p)) (σ2Of p) (iOf p)
    have hmkS_congr : ∀ {s₁ s₂ t₁ t₂ σ₁ σ₂ τ₁ τ₂} {i : (box s₁ s₂).Idx} {j : (box t₁ t₂).Idx},
        s₁ = t₁ → s₂ = t₂ → σ₁ = τ₁ → σ₂ = τ₂ → HEq i j →
        mkS s₁ s₂ (!σ₁) σ₂ i = mkS t₁ t₂ (!τ₁) τ₂ j := by
      rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl hi; cases eq_of_heq hi; rfl
    have hinv_mk : ∀ s₁ s₂ σ₁ σ₂ i, inv (mkS s₁ s₂ σ₁ σ₂ i) = mkS s₁ s₂ (!σ₁) σ₂ i :=
      fun s₁ s₂ σ₁ σ₂ i => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hinj (hOf (mkS s₁ s₂ σ₁ σ₂ i)).symm
        exact hmkS_congr h1 h2 h3 h4 h5
    refine ⟨inv, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p
      exact (congrArg inv (hinv_mk s₁ s₂ σ₁ σ₂ i)).trans
        ((hinv_mk s₁ s₂ (!σ₁) σ₂ i).trans (by rw [Bool.not_not]))
    · intro p hEq; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p; rw [hinv_mk] at hEq
      exact Bool.not_ne_self _ (hinj hEq).2.2.1
    · intro p; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p; rw [hinv_mk]
      dsimp only [mkS]
      rw [(hsgn_both s₁ s₂ (!σ₁) σ₂ i).2, (hsgn_both s₁ s₂ σ₁ σ₂ i).2,
          (box s₁ s₂).sgnEq (!σ₁) σ₂ i, (box s₁ s₂).sgnEq σ₁ σ₂ i]
      have hnz : (if s₂ then (if σ₂ then (1 : ℤ) else -1) else (if σ₂ then -1 else 1)) *
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (swarmW13_part2C_Mdisc pre k s₁))
            (discCoreMap4D (swarmW13_part2C_Mdisc pre l s₂))
            ((box s₁ s₂).pC i).1.1 ((box s₁ s₂).pC i).2.1 ≠ 0 :=
        mul_ne_zero (by split_ifs <;> decide) ((box s₁ s₂).sgnNe i)
      have hfl := part2C_flip_bool_sign hnz
      cases s₁ <;> cases σ₁ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
      · exact hfl.1
      · exact hfl.2
      · exact hfl.2
      · exact hfl.1
    · intro hnp p; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p; rw [hinv_mk]
      dsimp only [mkS]
      rw [(hsgn_both s₁ s₂ (!σ₁) σ₂ i).1, (hsgn_both s₁ s₂ σ₁ σ₂ i).1,
          (box s₁ s₂).sgnEq (!σ₁) σ₂ i, (box s₁ s₂).sgnEq σ₁ σ₂ i]
      let fac2 (τ : Bool) : ℤ :=
        if s₂ then (if (symCapBPoint ((box s₁ s₂).u2 τ σ₂ i) σ₂).1 = northPoleS2.1 then 1
                    else if σ₂ then -1 else 1)
        else (if σ₂ then 1 else -1)
      have h2_eq : fac2 (!σ₁) = fac2 σ₁ := by
        dsimp only [fac2]; cases s₂
        · rfl
        · have hp2_ne : ((box s₁ true).pC i).2.1 ≠ 0 := fun h0 => by
            have he : ((box s₁ true).pC i).2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext h0
            have hne3 : (l, true, ⟨0, mem_closedBall_self zero_le_one⟩) ≠
                (k, s₁, ((box s₁ true).pC i).1) := fun h => by
              rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, h''⟩
              exact ((box true true).selfDisj i rfl).1 (h''.symm.trans he.symm)
            exact hnp.2 l k s₁ ((box s₁ true).pC i).1 hne3 (by
              have hc := ((box s₁ true).coreEq i).symm; rw [he] at hc; cases s₁ <;> exact hc)
          have hno0 := ((box s₁ true).zeroClear i).2 hp2_ne
          have ha : (symCapBPoint ((box s₁ true).u2 (!σ₁) σ₂ i) σ₂).1 ≠ northPoleS2.1 := fun h =>
            hno0 (((swarmW13_part2C_symCapB_eq_northPole_iff _ _).mp h).1 ▸
              Metric.ball_subset_closedBall ((box s₁ true).in2 (!σ₁) σ₂ i))
          have hb : (symCapBPoint ((box s₁ true).u2 σ₁ σ₂ i) σ₂).1 ≠ northPoleS2.1 := fun h =>
            hno0 (((swarmW13_part2C_symCapB_eq_northPole_iff _ _).mp h).1 ▸
              Metric.ball_subset_closedBall ((box s₁ true).in2 σ₁ σ₂ i))
          simp only [↓reduceIte, ha, hb]
      change decide (0 < _ * (fac2 (!σ₁) * _)) = !decide (0 < _ * (fac2 σ₁ * _))
      rw [h2_eq]
      have hnz : fac2 σ₁ * manifoldTransverseSign4D P.orient
          (discCoreMap4D (swarmW13_part2C_Mdisc pre k s₁))
          (discCoreMap4D (swarmW13_part2C_Mdisc pre l s₂))
          ((box s₁ s₂).pC i).1.1 ((box s₁ s₂).pC i).2.1 ≠ 0 :=
        mul_ne_zero (by dsimp only [fac2]; split_ifs <;> decide) ((box s₁ s₂).sgnNe i)
      have hfl := part2C_flip_bool_sign hnz
      cases s₁
      · cases σ₁ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
        · exact hfl.2
        · exact hfl.1
      · have hp1_ne : ((box true s₂).pC i).1.1 ≠ 0 := fun h0 => by
          have he : ((box true s₂).pC i).1 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext h0
          have hne3 : (k, true, ⟨0, mem_closedBall_self zero_le_one⟩) ≠
              (l, s₂, ((box true s₂).pC i).2) := fun h => by
            rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, h''⟩
            exact ((box true true).selfDisj i rfl).1 (he.trans h'')
          exact hnp.2 k l s₂ ((box true s₂).pC i).2 hne3 (by
            have hc := (box true s₂).coreEq i; rw [he] at hc; cases s₂ <;> exact hc)
        have hno0 := ((box true s₂).zeroClear i).1 hp1_ne
        have ha : (symCapBPoint ((box true s₂).u1 (!σ₁) σ₂ i) (!σ₁)).1 ≠ northPoleS2.1 := fun h =>
          hno0 (((swarmW13_part2C_symCapB_eq_northPole_iff _ _).mp h).1 ▸
            Metric.ball_subset_closedBall ((box true s₂).in1 (!σ₁) σ₂ i))
        have hb : (symCapBPoint ((box true s₂).u1 σ₁ σ₂ i) σ₁).1 ≠ northPoleS2.1 := fun h =>
          hno0 (((swarmW13_part2C_symCapB_eq_northPole_iff _ _).mp h).1 ▸
            Metric.ball_subset_closedBall ((box true s₂).in1 σ₁ σ₂ i))
        simp only [↓reduceIte, ha, hb]
        cases σ₁ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
        · exact hfl.1
        · exact hfl.2
    · intro p; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p; rw [hinv_mk]
      let seg2 := closedD2SegPath ((box s₁ s₂).u2 true σ₂ i) ((box s₁ s₂).u2 false σ₂ i)
      let γ2_fwd : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
        ⟨fun t => swarmW13_part2C_capPt s₂ (seg2 t) σ₂, by
          cases s₂
          · exact (continuous_symCapAPoint σ₂).comp seg2.continuous
          · exact (continuous_symCapBPoint σ₂).comp seg2.continuous⟩
      have hγ2_ne : ∀ t, γ2_fwd t ≠ symHitPole := fun t => by
        change swarmW13_part2C_capPt s₂ (seg2 t) σ₂ ≠ symHitPole
        cases s₂
        · exact symCapAPoint_ne_hitPole (seg2 t) σ₂
        · exact symCapBPoint_ne_hitPole (seg2 t) σ₂
      have hγ2_eq : (swarmW13_part2C_Mdisc pre l s₂).framing.comp
          (seg2.prodMk (ContinuousMap.const _ (symSheetOffset (hε0 l) (pre.hηM_pos l) (hεM l) σ₂))) =
          g.comp γ2_fwd := ContinuousMap.ext fun _ => by
        change _ = (symFam.sph l).sphere.core (swarmW13_part2C_capPt s₂ _ σ₂)
        rw [swarmW13_part2C_capPt_core_eq (hε0 l) (pre.hηM_pos l) (hεM l) (symFam.sph l)]
        cases s₂ <;> rfl
      obtain ⟨H_fib, hHf_obs, hHf_sm⟩ := (box s₁ s₂).fib σ₂ i
      let H_fib' := swarmW13_part2C_segHomotopy_cast H_fib rfl hγ2_eq
      obtain ⟨γ1_fwd, H, h0, h1, hne1, hHobs, hHsm⟩ :=
        swarmW13_part2C_cap_fill_both fb pre k (hε0 k) (hε1 k) (hεM k) (symFam.sph k) s₁
          ((box s₁ s₂).u1 true σ₂ i) ((box s₁ s₂).u1 false σ₂ i) H_fib'
          (by rwa [swarmW13_part2C_segHomotopy_cast_range])
          (by rwa [swarmW13_part2C_segHomotopy_cast_range])
      have hγ2_0 : γ2_fwd swarmUnitI0 =
          swarmW13_part2C_capPt s₂ ((box s₁ s₂).u2 true σ₂ i) σ₂ := by
        change swarmW13_part2C_capPt s₂ (seg2 swarmUnitI0) σ₂ = _; rw [closedD2SegPath_zero]
      have hγ2_1 : γ2_fwd swarmUnitI1 =
          swarmW13_part2C_capPt s₂ ((box s₁ s₂).u2 false σ₂ i) σ₂ := by
        change swarmW13_part2C_capPt s₂ (seg2 swarmUnitI1) σ₂ = _; rw [closedD2SegPath_one]
      cases σ₁
      · let Hrev := swarmW13_part2C_homotopyRevT H
        let D := swarmW13_part2C_segHomotopy_to_disc Hrev
        exact ⟨swarmW13_part2C_pathRev γ1_fwd, swarmW13_part2C_pathRev γ2_fwd, D.1,
          (swarmW13_part2C_pathRev_zero _).trans h1, (swarmW13_part2C_pathRev_one _).trans h0,
          (swarmW13_part2C_pathRev_zero _).trans hγ2_1, (swarmW13_part2C_pathRev_one _).trans hγ2_0,
          fun _ => hne1 _, fun _ => hγ2_ne _, D.2.1,
          hHobs.mono_left (D.2.2.trans (swarmW13_part2C_homotopyRevT_range H)),
          hHsm.mono (D.2.2.trans (swarmW13_part2C_homotopyRevT_range H))⟩
      · let D := swarmW13_part2C_segHomotopy_to_disc H
        exact ⟨γ1_fwd, γ2_fwd, D.1, h0, h1, hγ2_0, hγ2_1, hne1, hγ2_ne, D.2.1,
          hHobs.mono_left D.2.2, hHsm.mono D.2.2⟩

end FamilyEpsStability

end Poincare4DModern.Core
