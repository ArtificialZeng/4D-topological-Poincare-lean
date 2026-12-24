import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_03_M2AdapterA14D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c2_SymPairBuilders4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04A_Stage2CrossGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #70 — Unconditional Amendment **A1** Small-`ε` Stability & Full M2_A1 Assembly (`SwarmV5FinalA1_04_SymStabilityAndM2Close4D`)

Upgrades `#48 v2`'s compiled `Part2C0c2` / `Part2C0c3` family small-`ε` stability engine directly
to **`SwarmV5FinalA1SymStabilityOutput`** (exact `sphereLocalCoreMap4D` at `sphereLocalCoord4D`
AND exact `swarmW12FineFillRadius η_fill` via `swarmV5FinalA1_cap_fill_both_fineFill` —
**COMPLETELY UNCONDITIONAL, ZERO `NorthPoleClear`!**), AND wires `#69`'s compiled Step 0
(`SwarmV5FinalM2_02_Step0CleanW4D`) + Stage 1 (`03B_Stage1Push4D`) + Stage 2
(`04A_Stage2CrossGeneric4D`) to close **all 37 fields of `SwarmV5FinalM2_A1`**!

## Flagship Theorems
- **`swarmV5FinalM2_A1_symStability_exists : SwarmV5FinalM2SymStabilityHyp_A1`** (**UNCONDITIONAL!**)
- **`swarmV5FinalM2_A1_of_pushedW : SwarmV5FinalM2PushedWHyp_A1 → SwarmV5FinalM2Hyp_A1`**
- **`swarmV5FinalM2_A1_of_m1ExtraClear`**: for any `(fb, pre)` with `SwarmV5FinalM1ExtraClear fb pre`,
  unconditionally produces `Nonempty (SwarmV5FinalM2_A1 fb pre)` (all 37 fields discharged!).
- **`swarmV5Final_m4_A1_of_m1ExtraClear_and_M3`**: composes M1ExtraClear + M3_A1 directly into
  literal `P1AWhitneyCompletionHyp_v5_canon`!

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section UncondSymStabilityA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma a1_flip_bool_sign {a : ℤ} (ha : a ≠ 0) :
    decide (0 < -a) = !decide (0 < a) ∧ decide (0 < a) = !decide (0 < -a) := by
  by_cases h : 0 < a <;> simp [h] <;> omega

private lemma a1_buildU_pair_fineFill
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
      if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
    (∀ u : SphereS2, ∀ x : ClosedD2,
      IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (symFam.sph k).sphere u) gMap 0 x.1) ∧
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (symFam.sph k).sphere (inv p).1.1) gMap
          (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (symFam.sph k).sphere p.1.1) gMap
          (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D)) := by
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
    have hm1 : (((box s₁).uU σ₁ p₁).1, ((box s₁).xU σ₁ p₁).1) ∈
        Metric.closedBall p₁.1.1.1 ((box s₁).rB p₁) ×ˢ Metric.closedBall p₁.1.2.1 ((box s₁).rB p₁) :=
      Set.mk_mem_prod (Metric.ball_subset_closedBall ((box s₁).inU σ₁ p₁))
        (Metric.ball_subset_closedBall ((box s₁).inX σ₁ p₁))
    have hm2 : (((box s₁).uU σ₁ p₁).1, ((box s₁).xU σ₁ p₁).1) ∈
        Metric.closedBall p₂.1.1.1 ((box s₁).rB p₂) ×ˢ Metric.closedBall p₂.1.2.1 ((box s₁).rB p₂) :=
      Set.mk_mem_prod (hu ▸ Metric.ball_subset_closedBall ((box s₁).inU σ₁ p₂))
        (hx ▸ Metric.ball_subset_closedBall ((box s₁).inX σ₁ p₂))
    exact Set.disjoint_left.mp ((box s₁).pw p₁ p₂ fun he => hne (heq_of_eq he)) hm1 hm2
  have htr := (swarmW13_part2C_buildU_pair fb pre hε0 hε1 hεM symFam k l b box).1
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
  refine ⟨htr, inv, ?_, ?_, ?_, ?_⟩
  · intro p; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p
    exact (congrArg inv (hinv_mk s σ p₀)).trans ((hinv_mk s (!σ) p₀).trans (by rw [Bool.not_not]))
  · intro p hEq; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; rw [hinv_mk] at hEq
    exact Bool.not_ne_self _ (hinj hEq).2.1
  · intro p; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; rw [hinv_mk]
    dsimp only [mkHit]
    rw [swarmW13_part2C_cap_loc_sgn pre k (hε0 k) (hεM k) (symFam.sph k) s _ (hu_lt s (!σ) p₀),
        swarmW13_part2C_cap_loc_sgn pre k (hε0 k) (hεM k) (symFam.sph k) s _ (hu_lt s σ p₀),
        hgM, (box s).sgnEq (!σ) p₀, (box s).sgnEq σ p₀]
    have hfl := a1_flip_bool_sign ((box s).sgnNe p₀)
    cases s <;> cases σ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
    · exact hfl.1
    · exact hfl.2
    · exact hfl.2
    · exact hfl.1
  · intro p; obtain ⟨s, σ, p₀, rfl⟩ := hsurj p; rw [hinv_mk]
    obtain ⟨H_fib, hHf_obs, hHf_sm⟩ := (box s).fib p₀
    have hg_eq : (swarmW13_part2C_Udisc fb l b).framing.comp
        ((closedD2SegPath ((box s).xU true p₀) ((box s).xU false p₀)).prodMk
          (ContinuousMap.const _ ⟨0, mem_closedBall_self zero_le_one⟩)) =
        g.comp (closedD2SegPath ((box s).xU true p₀) ((box s).xU false p₀)) :=
      ContinuousMap.ext fun _ => by cases b <;> rfl
    let H_fib' := swarmW13_part2C_segHomotopy_cast H_fib rfl hg_eq
    obtain ⟨γS, H, h0, h1, hne, hHobs, hHsm⟩ :=
      swarmV5FinalA1_cap_fill_both_fineFill fb pre k (hε0 k) (hε1 k) (hεM k) (symFam.sph k) s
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

private lemma a1_hsgn_loc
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
    manifoldTransverseSign4D P.orient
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
           (euc2ProdToEuc4 (y, (symSheetOffset hεl0 (pre.hηM_pos l) hεlM σ₂).1))) u₁.1 u₂.1) := by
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
      (by rw [swarmW13_part2C_capPt_core_eq hεl0 (pre.hηM_pos l) hεlM Sl]; cases s₂ <;> exact heq)
  rw [swarmW13_part2C_cap_loc_sgn pre k hεk0 hεkM Sk s₁ u₁ hu1 σ₁]
  congr 1
  rw [← swarmW13_part2C_sign_swap P.orient (hcap.trans (swarmW13_part2C_sphereLoc_eq_core _ _).symm),
      swarmW13_part2C_cap_loc_sgn pre l hεl0 hεlM Sl s₂ u₂ hu2 σ₂]
  congr 1; exact swarmW13_part2C_sign_swap P.orient hEqM

private lemma a1_buildS_pair_fineFill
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
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D)) := by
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
    have hm1 : (((box s₁ s₂).u1 σ₁ σ₂ i).1, ((box s₁ s₂).u2 σ₁ σ₂ i).1) ∈
        Metric.closedBall ((box s₁ s₂).pC i).1.1 ((box s₁ s₂).rB i) ×ˢ
        Metric.closedBall ((box s₁ s₂).pC i).2.1 ((box s₁ s₂).rB i) :=
      Set.mk_mem_prod (Metric.ball_subset_closedBall ((box s₁ s₂).in1 σ₁ σ₂ i))
        (Metric.ball_subset_closedBall ((box s₁ s₂).in2 σ₁ σ₂ i))
    have hm2 : (((box s₁ s₂).u1 σ₁ σ₂ i).1, ((box s₁ s₂).u2 σ₁ σ₂ i).1) ∈
        Metric.closedBall ((box s₁ s₂).pC j).1.1 ((box s₁ s₂).rB j) ×ˢ
        Metric.closedBall ((box s₁ s₂).pC j).2.1 ((box s₁ s₂).rB j) :=
      Set.mk_mem_prod (hu1 ▸ Metric.ball_subset_closedBall ((box s₁ s₂).in1 σ₁ σ₂ j))
        (hu2 ▸ Metric.ball_subset_closedBall ((box s₁ s₂).in2 σ₁ σ₂ j))
    exact Set.disjoint_left.mp ((box s₁ s₂).pw i j fun he => hne (heq_of_eq he)) hm1 hm2
  refine ⟨(swarmW13_part2C_buildS_pair fb pre hε0 hε1 hεM symFam k l box).1, ?_⟩
  have hsurj0 := hsurj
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
  refine ⟨inv, ?_, ?_, ?_, ?_⟩
  · intro p; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p
    exact (congrArg inv (hinv_mk s₁ s₂ σ₁ σ₂ i)).trans
      ((hinv_mk s₁ s₂ (!σ₁) σ₂ i).trans (by rw [Bool.not_not]))
  · intro p hEq; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p; rw [hinv_mk] at hEq
    exact Bool.not_ne_self _ (hinj hEq).2.2.1
  · intro p; obtain ⟨s₁, s₂, σ₁, σ₂, i, rfl⟩ := hsurj p; rw [hinv_mk]
    dsimp only [mkS]
    rw [a1_hsgn_loc pre (hε0 k) (hεM k) (hε0 l) (hεM l) (symFam.sph k) (symFam.sph l)
          (hu1_lt s₁ s₂ (!σ₁) σ₂ i) (hu2_lt s₁ s₂ (!σ₁) σ₂ i) (!σ₁) σ₂ ((box s₁ s₂).eqPt (!σ₁) σ₂ i),
        a1_hsgn_loc pre (hε0 k) (hεM k) (hε0 l) (hεM l) (symFam.sph k) (symFam.sph l)
          (hu1_lt s₁ s₂ σ₁ σ₂ i) (hu2_lt s₁ s₂ σ₁ σ₂ i) σ₁ σ₂ ((box s₁ s₂).eqPt σ₁ σ₂ i),
        (box s₁ s₂).sgnEq (!σ₁) σ₂ i, (box s₁ s₂).sgnEq σ₁ σ₂ i]
    have hnz : (if s₂ then (if σ₂ then (1 : ℤ) else -1) else (if σ₂ then -1 else 1)) *
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (swarmW13_part2C_Mdisc pre k s₁))
          (discCoreMap4D (swarmW13_part2C_Mdisc pre l s₂))
          ((box s₁ s₂).pC i).1.1 ((box s₁ s₂).pC i).2.1 ≠ 0 :=
      mul_ne_zero (by split_ifs <;> decide) ((box s₁ s₂).sgnNe i)
    have hfl := a1_flip_bool_sign hnz
    cases s₁ <;> cases σ₁ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, one_mul, neg_one_mul]
    · exact hfl.1
    · exact hfl.2
    · exact hfl.2
    · exact hfl.1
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
      swarmV5FinalA1_cap_fill_both_fineFill fb pre k (hε0 k) (hε1 k) (hεM k) (symFam.sph k) s₁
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

/-- **UNCONDITIONAL Family Small-`ε` Stability Engine for Amendment A1** (ZERO `NorthPoleClear`!):
For EVERY `(fb : SwarmV5FinalBase η_fill P A)` and EVERY `(pre : SwarmV5FinalM1Pre fb)`, produces
a uniform positive family `ε_stab : κ → ℝ` (`≤ min (1/64) (ηM_sym k / 2)`) such that ANY `ε` with
`0 < ε k ≤ ε_stab k` and ANY `SwarmV5FinalSymSphereFamily ... ε` satisfies
`SwarmV5FinalA1SymStabilityOutput fb pre ε symFam.sph` (`sym_transverse_U_caps`,
`sym_transverse_sym`, and both A1 Clause-6 fillers at `sphereLocalCoreMap4D` +
`swarmW12FineFillRadius η_fill`). -/
theorem swarmV5FinalM2_A1_exists_epsMax_stability
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) :
    ∃ ε_stab : fb.B.S3.S.κ → ℝ,
      (∀ k, 0 < ε_stab k ∧ ε_stab k ≤ min (1 / 64) (pre.ηM_sym k / 2)) ∧
      ∀ (ε : fb.B.S3.S.κ → ℝ), (∀ k, 0 < ε k) → (∀ k, ε k ≤ ε_stab k) →
        ∀ (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε),
        SwarmV5FinalA1SymStabilityOutput fb pre ε symFam.sph := by
  classical
  let κ := fb.B.S3.S.κ
  let Obs := fb.B.S3.pkg.bodyObstacle_v4
  have hObs_cl : IsClosed Obs := swarmW13_part2C_isClosed_bodyObs fb
  let η_loc : ControlRadius := chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)
  let rM : ℝ := Real.sqrt (1 / 2)
  have hrM_sq : rM ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hrM_lt1 : rM < 1 := by nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hM_bij : ∀ k s p, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW13_part2C_Mdisc pre k s).extMap (handleToEuc4 p)) ∘
        (swarmW13_part2C_Mdisc pre k s).extMap) (handleToEuc4 p)) := fun k s p => by
    cases s; exact pre.MA_par_bij k p; exact pre.MB_par_bij k p
  have hM_obs : ∀ k s (u : ClosedD2), (swarmW13_part2C_Mdisc pre k s).core u ∉ Obs := fun k s u hm =>
    Set.disjoint_left.mp (swarmW13_part2C_Mpar_disj_bodyObs fb pre k)
      (by cases s; exact Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩)
          exact Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩)) hm
  have hMU_tr : ∀ k l s b (u x : ClosedD2), IsManifoldTransverseAt 4
      (discCoreMap4D (swarmW13_part2C_Mdisc pre k s))
      (discCoreMap4D (swarmW13_part2C_Udisc fb l b)) u.1 x.1 := fun k l s b u x hEq => by
    have htr := pre.U_transverse_M_par l k b s x u
    have h0 := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq.symm).mpr
      (by cases b <;> cases s <;> exact htr)
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp ?_ hEq
    rw [swarmW13_part2C_sign_swap P.orient hEq.symm]; exact h0
  choose hMU_fin hMU_ex using fun (k l : κ) (s b : Bool) =>
    swarmW13_part2C_twoDisc_constOffset_stability_ne (η_loc := η_loc) P.orient P.continuous_r hObs_cl
      (swarmW13_part2C_Mdisc pre k s) (swarmW13_part2C_Udisc fb l b) (hM_bij k s) hrM_lt1.le le_rfl
      (fun u x hEq => by
        have hi := pre.U_M_par_hit_interior l k b s x u (by cases b <;> cases s <;> exact hEq.symm)
        exact ⟨by nlinarith [norm_nonneg u.1, Real.sqrt_nonneg (1 / 2 : ℝ)], hi.1.trans (by norm_num)⟩)
      (hMU_tr k l s b) (fun u _ _ => hM_obs k s u)
  choose rMU δMU _ hδMU_pos _ hMU_rad hMU_zero hMU_pw hMU_hits hMU_fib using hMU_ex
  choose _ hMMne_ex using fun (k l : κ) (s₁ s₂ : Bool) (hne : (k, s₁) ≠ (l, s₂)) =>
    swarmW13_part2C_twoDisc_constOffset_stability_ne (η_loc := η_loc) P.orient P.continuous_r hObs_cl
      (swarmW13_part2C_Mdisc pre k s₁) (swarmW13_part2C_Mdisc pre l s₂) (hM_bij k s₁) hrM_lt1.le hrM_lt1.le
      (fun u₁ u₂ hEq => by
        have hi := pre.M_par_hit_interior k l s₁ s₂ u₁ u₂
          (fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
          (by cases s₁ <;> cases s₂ <;> exact hEq)
        exact ⟨by nlinarith [norm_nonneg u₁.1, Real.sqrt_nonneg (1 / 2 : ℝ)],
               by nlinarith [norm_nonneg u₂.1, Real.sqrt_nonneg (1 / 2 : ℝ)]⟩)
      (fun u₁ u₂ => by
        have htr := pre.M_par_transverse k l s₁ s₂ u₁ u₂
          (fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
        cases s₁ <;> cases s₂ <;> exact htr)
      (fun u₁ _ _ => hM_obs k s₁ u₁)
  choose rMMne δMMne _ hδMMne_pos _ hMMne_rad hMMne_zero hMMne_pw hMMne_hits hMMne_fib using hMMne_ex
  choose _ hMMs_ex using fun (k : κ) (s : Bool) =>
    swarmW13_part2C_twoDisc_constOffset_stability_self (η_loc := η_loc) P.orient P.continuous_r hObs_cl
      (swarmW13_part2C_Mdisc pre k s) (hM_bij k s) hrM_lt1.le
      (fun u₁ u₂ hne hEq => by
        have hi := pre.M_par_hit_interior k k s s u₁ u₂ (fun h => hne (congrArg (fun z => z.2.2) h))
          (by cases s <;> exact hEq)
        exact ⟨by nlinarith [norm_nonneg u₁.1, Real.sqrt_nonneg (1 / 2 : ℝ)],
               by nlinarith [norm_nonneg u₂.1, Real.sqrt_nonneg (1 / 2 : ℝ)]⟩)
      (fun u₁ u₂ hne => by
        have htr := pre.M_par_transverse k k s s u₁ u₂ (fun h => hne (congrArg (fun z => z.2.2) h))
        cases s <;> exact htr)
      (fun u₁ _ _ _ => hM_obs k s u₁)
  choose rMMs δMMs _ hδMMs_pos _ hMMs_rad hMMs_disj hMMs_zero hMMs_pw hMMs_hits hMMs_fib using hMMs_ex
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union
      ((isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (Metric.closedBall_subset_ball (by norm_num))))
  let NearU (k : κ) : Set κ :=
    {l | (((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.U.meridianA_tubed l).framing ∪ Set.range (fb.U.meridianB_tubed l).framing) ∩
        pre.closedEnvelope k).Nonempty}
  have hNearU_fin : ∀ k, (NearU k).Finite := fun k =>
    fb.U.transverse_lf.finite_nonempty_inter_compact (hEnv_cpt k)
  let NearM (k : κ) : Set κ := {l | (pre.closedEnvelope l ∩ pre.closedEnvelope k).Nonempty}
  have hNearM_fin : ∀ k, (NearM k).Finite := fun k =>
    pre.env_lf.finite_nonempty_inter_compact (hEnv_cpt k)
  let δPair (k l : κ) : ℝ :=
    min
      (min (if h : (k, false) ≠ (l, false) then min (δMMne k l false false h) (δMMne l k false false h.symm) else 1)
           (if h : (k, false) ≠ (l, true) then min (δMMne k l false true h) (δMMne l k true false h.symm) else 1))
      (min (if h : (k, true) ≠ (l, false) then min (δMMne k l true false h) (δMMne l k false true h.symm) else 1)
           (if h : (k, true) ≠ (l, true) then min (δMMne k l true true h) (δMMne l k true true h.symm) else 1))
  have hδPair_pos : ∀ k l, 0 < δPair k l := fun k l => by
    dsimp only [δPair]
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
      (split_ifs with h; exact lt_min (hδMMne_pos ..) (hδMMne_pos ..); exact zero_lt_one)
  let δU (k l : κ) : ℝ :=
    min (min (δMU k l false false) (δMU k l false true)) (min (δMU k l true false) (δMU k l true true))
  have hδU_pos : ∀ k l, 0 < δU k l := fun k l =>
    lt_min (lt_min (hδMU_pos ..) (hδMU_pos ..)) (lt_min (hδMU_pos ..) (hδMU_pos ..))
  let δ_off (k : κ) : ℝ :=
    min (min (δMMs k false) (δMMs k true))
      (min ((hNearU_fin k).toFinset.fold min (1 : ℝ) (δU k))
           ((hNearM_fin k).toFinset.fold min (1 : ℝ) (δPair k)))
  have hδoff_pos : ∀ k, 0 < δ_off k := fun k =>
    lt_min (lt_min (hδMMs_pos k false) (hδMMs_pos k true))
      (lt_min (swarmW13_part2C_fold_min _ (1 : ℝ) (δU k) zero_lt_one (hδU_pos k)).1
             (swarmW13_part2C_fold_min _ (1 : ℝ) (δPair k) zero_lt_one (hδPair_pos k)).1)
  let ε_stab (k : κ) : ℝ := min (min (1 / 64) (pre.ηM_sym k / 2)) ((pre.ηM_sym k * δ_off k) / 2)
  refine ⟨ε_stab, fun k => ⟨lt_min (lt_min (by norm_num) (half_pos (pre.hηM_pos k)))
    (half_pos (mul_pos (pre.hηM_pos k) (hδoff_pos k))), min_le_left _ _⟩, ?_⟩
  intro ε hε0 hε_le symFam
  have hε1 : ∀ k, ε k ≤ 1 / 64 := fun k => (hε_le k).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεM : ∀ k, ε k ≤ pre.ηM_sym k / 2 := fun k => (hε_le k).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw_lt : ∀ k σ, ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δ_off k := fun k σ => by
    rw [swarmW13_part2C_symSheetOffset_norm, div_lt_iff₀ (pre.hηM_pos k)]
    have hle : ε k ≤ (pre.ηM_sym k * δ_off k) / 2 := (hε_le k).trans (min_le_right _ _)
    linarith [mul_pos (pre.hηM_pos k) (hδoff_pos k)]
  have hw_lt_s : ∀ k s σ, ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δMMs k s :=
    fun k s σ => (hw_lt k σ).trans_le ((min_le_left _ _).trans
      (by cases s; exact min_le_left _ _; exact min_le_right _ _))
  have hw_lt_U : ∀ k l s b σ, l ∈ NearU k →
      ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δMU k l s b := fun k l s b σ hl => by
    have h1 : δ_off k ≤ δU k l := (min_le_right _ _).trans ((min_le_left _ _).trans
      ((swarmW13_part2C_fold_min _ (1 : ℝ) (δU k) zero_lt_one (hδU_pos k)).2.2
        l ((hNearU_fin k).mem_toFinset.mpr hl)))
    have h2 : δU k l ≤ δMU k l s b := by
      cases s <;> cases b <;> dsimp only [δU]
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    exact (hw_lt k σ).trans_le (h1.trans h2)
  have hw_lt_M : ∀ k l s₁ s₂ (hne : (k, s₁) ≠ (l, s₂)) σ, l ∈ NearM k →
      ‖(symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ : Euc 2)‖ < δMMne k l s₁ s₂ hne :=
    fun k l s₁ s₂ hne σ hl => by
      have h1 : δ_off k ≤ δPair k l := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((swarmW13_part2C_fold_min _ (1 : ℝ) (δPair k) zero_lt_one (hδPair_pos k)).2.2
          l ((hNearM_fin k).mem_toFinset.mpr hl)))
      have h2 : δPair k l ≤ δMMne k l s₁ s₂ hne := by
        cases s₁ <;> cases s₂ <;> dsimp only [δPair]
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by split_ifs; exact min_le_left _ _)
        · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by split_ifs; exact min_le_left _ _)
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by split_ifs; exact min_le_left _ _)
        · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by split_ifs; exact min_le_left _ _)
      exact (hw_lt k σ).trans_le (h1.trans h2)
  have hw_lt_M' : ∀ k l s₁ s₂ (hne : (k, s₁) ≠ (l, s₂)) σ, k ∈ NearM l →
      ‖(symSheetOffset (hε0 l) (pre.hηM_pos l) (hεM l) σ : Euc 2)‖ < δMMne k l s₁ s₂ hne :=
    fun k l s₁ s₂ hne σ hk => by
      have h1 : δ_off l ≤ δPair l k := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((swarmW13_part2C_fold_min _ (1 : ℝ) (δPair l) zero_lt_one (hδPair_pos l)).2.2
          k ((hNearM_fin l).mem_toFinset.mpr hk)))
      have h2 : δPair l k ≤ δMMne k l s₁ s₂ hne := by
        cases s₁ <;> cases s₂ <;> dsimp only [δPair]
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
        · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
        · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by split_ifs with h'; exact min_le_right _ _; exact absurd hne.symm h')
      exact (hw_lt l σ).trans_le (h1.trans h2)
  have hzero_lt : ∀ {c : ℝ}, 0 < c → ‖((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) : Euc 2)‖ < c :=
    fun hc => by simpa using hc
  let mkUBox (k l : κ) (b : Bool) (hl : l ∈ NearU k) (s : Bool) :
      SwarmW13Part2CSymUBox fb pre k l s b (hε0 k) (hεM k) :=
    let ex := fun σ p₀ => (hMU_hits k l s b _ ⟨0, mem_closedBall_self zero_le_one⟩
      (hw_lt_U k l s b σ hl) (hzero_lt (hδMU_pos k l s b))).2 p₀
    { fin := hMU_fin k l s b, rB := rMU k l s b
      uU := fun σ p₀ => (ex σ p₀).choose, xU := fun σ p₀ => (ex σ p₀).choose_spec.choose
      rad := fun p₀ => (hMU_rad k l s b p₀).1, zeroClear := fun p₀ => (hMU_zero k l s b p₀).1
      pw := hMU_pw k l s b
      sgnNe := fun p₀ => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p₀.2)).mpr (hMU_tr k l s b p₀.1.1 p₀.1.2)
      inU := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.1
      inX := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.2.1
      eqPt := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.2.2.1
      sgnEq := fun σ p₀ => (ex σ p₀).choose_spec.choose_spec.2.2.2.1
      capture := fun σ u x hu hfe => by
        obtain ⟨p₀, h1, h2⟩ := (hMU_hits k l s b _ _ (hw_lt_U k l s b σ hl)
          (hzero_lt (hδMU_pos k l s b))).1 u x hu (norm_le_one_of_closedD2 x) hfe
        exact ⟨p₀, (ex σ p₀).choose_spec.choose_spec.2.2.2.2 u x
          (Metric.ball_subset_closedBall h1) (Metric.ball_subset_closedBall h2) hfe⟩
      fib := fun p₀ => hMU_fib k l s b p₀ _ _ _
        (hw_lt_U k l s b true hl) (hw_lt_U k l s b false hl) (hzero_lt (hδMU_pos k l s b))
        _ _ (closedD2SegPath _ _)
        (Metric.ball_subset_closedBall (ex true p₀).choose_spec.choose_spec.1)
        (Metric.ball_subset_closedBall (ex false p₀).choose_spec.choose_spec.1)
        (fun t => convex_closedBall _ _
          (Metric.ball_subset_closedBall (ex true p₀).choose_spec.choose_spec.2.1)
          (Metric.ball_subset_closedBall (ex false p₀).choose_spec.choose_spec.2.1)
          (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
        (by rw [closedD2SegPath_zero]; exact (ex true p₀).choose_spec.choose_spec.2.2.1)
        (by rw [closedD2SegPath_one]; exact (ex false p₀).choose_spec.choose_spec.2.2.1) }
  let mkSBox (k l : κ) (hnm : l ∈ NearM k) (hnm' : k ∈ NearM l) (s₁ s₂ : Bool) :
      SwarmW13Part2CSymSPairBox fb pre k l s₁ s₂ (hε0 k) (hεM k) (hε0 l) (hεM l) :=
    if hks : (k, s₁) = (l, s₂) then by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hks
      let ex := fun σ₁ σ₂ i => (hMMs_hits k s₁ _ _ (hw_lt_s k s₁ σ₁) (hw_lt_s k s₁ σ₂)).2 i
      exact {
        Idx := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (swarmW13_part2C_Mdisc pre k s₁).core p.1 = (swarmW13_part2C_Mdisc pre k s₁).core p.2}
        rB := rMMs k s₁, pC := Subtype.val
        u1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose, u2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose
        rad := hMMs_rad k s₁, selfDisj := fun i _ => ⟨i.2.1, hMMs_disj k s₁ i⟩
        zeroClear := hMMs_zero k s₁, coreEq := fun i => i.2.2
        sgnNe := fun i => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact i.2.2)).mpr (by
            have ht := pre.M_par_transverse k k s₁ s₁ i.1.1 i.1.2 (fun h => i.2.1 (congrArg (fun z => z.2.2) h))
            cases s₁ <;> exact ht)
        pw := hMMs_pw k s₁
        in1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.1
        in2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.1
        eqPt := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.1
        sgnEq := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.1
        capture := fun σ₁ σ₂ v₁ v₂ hv1 hv2 hne hfe => by
          have hpw : (v₁, symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ₁) ≠
              (v₂, symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) σ₂) := fun h => hne (by
            obtain ⟨rfl, hw⟩ := Prod.mk.inj h
            have h1 := congrArg (fun w : ClosedD2 => w.1 1) hw
            have hpos : 0 < ε k / pre.ηM_sym k := div_pos (hε0 k) (pre.hηM_pos k)
            have hσ : σ₁ = σ₂ := by cases σ₁ <;> cases σ₂ <;> simp [symSheetOffset] at h1 ⊢ <;> linarith
            subst hσ; rfl)
          obtain ⟨i, h1, h2⟩ := (hMMs_hits k s₁ _ _ (hw_lt_s k s₁ σ₁) (hw_lt_s k s₁ σ₂)).1 v₁ v₂ hv1 hv2 hpw hfe
          exact ⟨i, (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.2 v₁ v₂
            (Metric.ball_subset_closedBall h1) (Metric.ball_subset_closedBall h2) hfe⟩
        fib := fun σ₂ i => hMMs_fib k s₁ i _ _ _
          (hw_lt_s k s₁ true) (hw_lt_s k s₁ false) (hw_lt_s k s₁ σ₂)
          _ _ (closedD2SegPath _ _)
          (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.1)
          (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.1)
          (fun t => convex_closedBall _ _
            (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.2.1)
            (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.2.1)
            (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
          (by rw [closedD2SegPath_zero]; exact (ex true σ₂ i).choose_spec.choose_spec.2.2.1)
          (by rw [closedD2SegPath_one]; exact (ex false σ₂ i).choose_spec.choose_spec.2.2.1) }
    else
      let ex := fun σ₁ σ₂ i => (hMMne_hits k l s₁ s₂ hks _ _
        (hw_lt_M k l s₁ s₂ hks σ₁ hnm) (hw_lt_M' k l s₁ s₂ hks σ₂ hnm')).2 i
      { Idx := {p : ClosedD2 × ClosedD2 |
          (swarmW13_part2C_Mdisc pre k s₁).core p.1 = (swarmW13_part2C_Mdisc pre l s₂).core p.2}
        rB := rMMne k l s₁ s₂ hks, pC := Subtype.val
        u1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose, u2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose
        rad := hMMne_rad k l s₁ s₂ hks, selfDisj := fun _ h => absurd h hks
        zeroClear := hMMne_zero k l s₁ s₂ hks, coreEq := fun i => i.2
        sgnNe := fun i => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact i.2)).mpr (by
            have ht := pre.M_par_transverse k l s₁ s₂ i.1.1 i.1.2
              (fun h => hks (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
            cases s₁ <;> cases s₂ <;> exact ht)
        pw := hMMne_pw k l s₁ s₂ hks
        in1 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.1
        in2 := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.1
        eqPt := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.1
        sgnEq := fun σ₁ σ₂ i => (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.1
        capture := fun σ₁ σ₂ v₁ v₂ hv1 hv2 _ hfe => by
          obtain ⟨i, h1, h2⟩ := (hMMne_hits k l s₁ s₂ hks _ _
            (hw_lt_M k l s₁ s₂ hks σ₁ hnm) (hw_lt_M' k l s₁ s₂ hks σ₂ hnm')).1 v₁ v₂ hv1 hv2 hfe
          exact ⟨i, (ex σ₁ σ₂ i).choose_spec.choose_spec.2.2.2.2 v₁ v₂
            (Metric.ball_subset_closedBall h1) (Metric.ball_subset_closedBall h2) hfe⟩
        fib := fun σ₂ i => hMMne_fib k l s₁ s₂ hks i _ _ _
          (hw_lt_M k l s₁ s₂ hks true hnm) (hw_lt_M k l s₁ s₂ hks false hnm)
          (hw_lt_M' k l s₁ s₂ hks σ₂ hnm') _ _ (closedD2SegPath _ _)
          (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.1)
          (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.1)
          (fun t => convex_closedBall _ _
            (Metric.ball_subset_closedBall (ex true σ₂ i).choose_spec.choose_spec.2.1)
            (Metric.ball_subset_closedBall (ex false σ₂ i).choose_spec.choose_spec.2.1)
            (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
          (by rw [closedD2SegPath_zero]; exact (ex true σ₂ i).choose_spec.choose_spec.2.2.1)
          (by rw [closedD2SegPath_one]; exact (ex false σ₂ i).choose_spec.choose_spec.2.2.1) }
  have hFarU : ∀ k l b, l ∉ NearU k → ∀ q x,
      (symFam.sph k).sphere.core q ≠ swarmV5FinalUCore fb l b x := fun k l b hnl q x hEq =>
    hnl ⟨(symFam.sph k).sphere.core q,
      by rw [hEq]; cases b
         · exact Or.inl (Or.inr ((fb.U.meridianA_tubed l).range_core_subset ⟨x, rfl⟩))
         · exact Or.inr ((fb.U.meridianB_tubed l).range_core_subset ⟨x, rfl⟩),
      symFam.framing_sub_env k ((symFam.sph k).sphere.range_core_subset ⟨q, rfl⟩)⟩
  have hFarS : ∀ k l, l ∉ NearM k → ∀ u v, (k, u) ≠ (l, v) →
      (symFam.sph k).sphere.core u ≠ (symFam.sph l).sphere.core v :=
    fun k l hnl u v hne hEq => hnl (swarmW13_part2C_hitS_caps hε0 hε1 symFam hne hEq).1
  exact {
    sym_transverse_U_caps := fun k l b q x => by
      by_cases hl : l ∈ NearU k
      · exact (a1_buildU_pair_fineFill fb pre hε0 hε1 hεM symFam k l b (mkUBox k l b hl)).1 q x
      · intro hEq; exact absurd (by
          rw [← swarmW13_part2C_sphereRefl_eq_core, hEq]; cases b <;> exact discCoreMap4D_eq_core _ x)
          (hFarU k l b hl q x)
    sym_transverse_sym := fun k l => by
      by_cases hnm : l ∈ NearM k
      · have hnm' : k ∈ NearM l := by obtain ⟨m, h1, h2⟩ := hnm; exact ⟨m, h2, h1⟩
        exact (a1_buildS_pair_fineFill fb pre hε0 hε1 hεM symFam k l (mkSBox k l hnm hnm')).1
      · intro u v hne hEq
        exact absurd (by rwa [swarmW13_part2C_sphereRefl_eq_core, swarmW13_part2C_sphereRefl_eq_core] at hEq)
          (hFarS k l hnm u v hne)
    sym_pair_fill_U := fun k l b => by
      by_cases hl : l ∈ NearU k
      · exact (a1_buildU_pair_fineFill fb pre hε0 hε1 hεM symFam k l b (mkUBox k l b hl)).2
      · exact ⟨id, fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2),
          fun p => False.elim (hFarU k l b hl p.1.1 p.1.2 p.2)⟩
    sym_pair_fill_sym := fun k l => by
      by_cases hnm : l ∈ NearM k
      · have hnm' : k ∈ NearM l := by obtain ⟨m, h1, h2⟩ := hnm; exact ⟨m, h2, h1⟩
        exact (a1_buildS_pair_fineFill fb pre hε0 hε1 hεM symFam k l (mkSBox k l hnm hnm')).2
      · exact ⟨id, fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2),
          fun p => False.elim (hFarS k l hnm p.1.1 p.1.2 p.2.1 p.2.2)⟩ }

/-- **UNCONDITIONAL Flagship Theorem (`swarmV5FinalM2_A1_symStability_exists`)**:
Completely discharges `SwarmV5FinalM2SymStabilityHyp_A1` (**ZERO extra hypotheses, ZERO
`NorthPoleClear`!**), certifying exact `sphereLocalCoreMap4D` + `swarmW12FineFillRadius η_fill`
Clause-6 ribbon fillers on every `SwarmV5FinalBase` / `SwarmV5FinalM1Pre` pair! -/
theorem swarmV5FinalM2_A1_symStability_exists : SwarmV5FinalM2SymStabilityHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A fb pre
  obtain ⟨ε_stab, hε_stab, hspec⟩ := swarmV5FinalM2_A1_exists_epsMax_stability fb pre
  exact ⟨ε_stab, fun k => (hε_stab k).1, fun ε hε0 _ _ hε_le symFam => ⟨hspec ε hε0 hε_le symFam⟩⟩

/-- **Flagship M2_A1 Reduction (`swarmV5FinalM2_A1_of_pushedW`)**:
With `SwarmV5FinalM2SymStabilityHyp_A1` now proved UNCONDITIONALLY, literal `SwarmV5FinalM2Hyp_A1`
reduces strictly to the pushed cross-generic Whitney discs `SwarmV5FinalM2PushedWHyp_A1`! -/
theorem swarmV5FinalM2_A1_of_pushedW (hPush : SwarmV5FinalM2PushedWHyp_A1) :
    SwarmV5FinalM2Hyp_A1 :=
  swarmV5FinalM2_A1_of_push_and_stability hPush swarmV5FinalM2_A1_symStability_exists

/-- **Minimal 3-Clause Static Neck-0 / Foreign-RibBox Clearance (`SwarmV5FinalM1ThreeClear fb pre`)**:
Exact 3 static clauses consumed by `#69`'s compiled Step 0 (`02_Step0CleanW4D`) + Stage 1
(`03B_Stage1Push4D`) — **ZERO `NorthPoleClear` and ZERO `ribBox_closed_avoid_*`!** -/
structure SwarmV5FinalM1ThreeClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) : Prop where
  M_int_avoid_neck0 : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
      (pre.C_par k).scaledEmbed '' symNeckSet 0
  W_avoid_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2),
    1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
    (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
    l = k ∧ x = pre.x_sym k ∧ q = symHitPole
  M_par_avoid_foreign_ribBox : ∀ k l, k ≠ l →
    Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing)
      ((pre.C_par l).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))

/-- **Full 37-Field `SwarmV5FinalM2_A1` Closure from 3 Static Clauses (`swarmV5FinalM2_A1_of_threeClear`)**:
Wires `#69`'s compiled Step 0 (`swarmV5FinalM2_exists_step0CleanW`), Stage 1
(`swarmV5FinalM2_exists_stage1Push`), and Stage 2 (`swarmV5FinalM2_exists_stage2W`) directly
together with our **UNCONDITIONAL** `swarmV5FinalM2_A1_exists_epsMax_stability`!
**ZERO `NorthPoleClear` needed under Amendment A1!** -/
theorem swarmV5FinalM2_A1_of_threeClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hC : SwarmV5FinalM1ThreeClear fb pre) :
    Nonempty (SwarmV5FinalM2_A1 fb pre) := by
  obtain ⟨ε_stab, hε_stab, hstab_spec⟩ := swarmV5FinalM2_A1_exists_epsMax_stability fb pre
  obtain ⟨st0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre hC.W_avoid_neck0
  obtain ⟨st1⟩ := swarmV5FinalM2_exists_stage1Push fb pre st0
    hC.M_int_avoid_neck0 hC.W_avoid_neck0 hC.M_par_avoid_foreign_ribBox
    ε_stab (fun k => (hε_stab k).1)
  obtain ⟨st2⟩ := swarmV5FinalM2_exists_stage2W fb pre st1
  let pw : SwarmV5FinalM2PushedW_A1 fb pre st1.ε_sym st1.symFam := {
    W' := st2.W', hW'_bij := st2.hW'_bij, hW'_band_eq := st2.hW'_band_eq,
    hW'_band_self_avoid := st2.hW'_band_self_avoid, hW'_self_central := st2.hW'_self_central,
    hW'_env_small_fine := st2.hW'_env_small_fine, hW'_lf := st2.hW'_lf,
    hW'_central_collar := st2.hW'_central_collar, hW'_foreign_collar := st2.hW'_foreign_collar,
    hW'_q_ev := st2.hW'_q_ev, hW'_own_bodyPunc := st2.hW'_own_bodyPunc,
    hW'_foreign_bodyPunc := st2.hW'_foreign_bodyPunc, hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq,
    hW'_transverse := st2.hW'_transverse, hW'_no_triple := st2.hW'_no_triple,
    hW'_outer_meridian_disj := st2.hW'_outer_meridian_disj,
    hW'_sym_hit := st2.hW'_sym_hit, hW'_sym_tr := st2.hW'_sym_tr, hW'_sym_clear := st2.hW'_sym_clear,
    cap_whitney_transverse := st2.cap_whitney_transverse, cap_avoid_W'_dp := st2.cap_avoid_W'_dp,
    W'_avoid_U_segs := st2.W'_avoid_U_segs, W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
  }
  exact swarmV5FinalM2_A1_build_of_sublemmas {
    ε_sym := st1.ε_sym, hε_pos := st1.hε_pos, hε_le := st1.hε_le, hε_le_ηM := st1.hε_le_ηM,
    symFam := st1.symFam, pushedW := pw,
    stab := hstab_spec st1.ε_sym st1.hε_pos st1.hε_le_max st1.symFam
  }

/-- Gateable Prop-level existential stating every `(P, A)` admits `(fb, pre)` with the 3 static
`Part6A3` clearances `SwarmV5FinalM1ThreeClear fb pre` (ZERO `NorthPoleClear`). -/
def SwarmV5FinalExistsM1ThreeClearHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
      SwarmV5FinalM1ThreeClear fb pre

/-- **Direct M4 Master Closure (`swarmV5Final_m4_A1_of_threeClear_and_M3`)**:
Discharges ALL 37 M2_A1 fields (Step 0 + Stage 1 + Stage 2 + Small-`ε` Stability + 3-leg Ribbon
Fills at `sphereLocalCoreMap4D` & `swarmW12FineFillRadius η_fill` + full-framing sphere thinning),
reducing literal `P1AWhitneyCompletionHyp_v5_canon` strictly to `SwarmV5FinalExistsM1ThreeClearHyp`
(3 static `Part6A3` clearances, ZERO `NorthPoleClear`!) and `SwarmV5FinalM3Hyp_A1`! -/
theorem swarmV5Final_m4_A1_of_threeClear_and_M3
    (hM1 : SwarmV5FinalExistsM1ThreeClearHyp)
    (hM3 : SwarmV5FinalM3Hyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, hC⟩ := hM1 η_fill P A
  obtain ⟨m2⟩ := swarmV5FinalM2_A1_of_threeClear fb pre hC
  obtain ⟨caps⟩ := hM3 η_fill P A fb pre m2
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end UncondSymStabilityA1

#print axioms swarmV5FinalM2_A1_symStability_exists
#print axioms swarmV5FinalM2_A1_of_pushedW
#print axioms swarmV5FinalM2_A1_of_threeClear
#print axioms swarmV5Final_m4_A1_of_threeClear_and_M3

end Poincare4DModern.Core
