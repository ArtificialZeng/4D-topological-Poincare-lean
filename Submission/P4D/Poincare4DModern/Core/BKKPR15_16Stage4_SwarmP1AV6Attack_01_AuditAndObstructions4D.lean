import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_03B_WideShellAssemblerV5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03B_SurfaceStageObstruction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalF2Close_01_UncondP1AWhitneyV54D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #75 — Frontier #3 `v6` Adversarial Audit & Obstruction Certificates (Module 01)
(`BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D`)

Machine-checked answers to Q1 (Obstruction 8 kill condition), Q2 (`Slab(k)` non-inclusion in
`bodyObstacle_v4`), and Q3 (Obstructions 9A–9D & scale-budget audit on `03A`/`03B`).
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ExtraAndObstruction8

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical B-cap outer half-collar `w 1 = 0` 3D slab at label `k` (verbatim set used in
`SwarmV5Close.v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`). -/
def v6attack_capBOuterSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) : Set M :=
  (Qv.Q.cornerChart k).chart.scaledEmbed ''
    (swarmModelMeridianB.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})

/-- Independent `Prop` bundle of extra Frontier #2 properties already proved by
`SwarmV5TubedCapsPackage` + `SwarmW07CleanCornerChart` (zero `v7` interface change). -/
structure V6AttackFrontier2Extra
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Prop where
  cornerChart_pw : Pairwise (Disjoint on fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall)
  cornerChart_lf : LocallyFinite (fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall)
  capA_matches_model_collar : ∀ (k : Qv.Q.S.κ) (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing p =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p)
  cap_outer_meridian_disj : ∀ (k l : Qv.Q.S.κ) (b b' : Bool) (p : StandardHandle),
    ((k, b) ≠ (l, b') ∨ ‖(p.1 : Euc 2)‖ < 1 / 2) →
    let j : PreparedCapIndex (Qv.Q.transverseSurface k) :=
      if b then Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
      else Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
    (Qv.capSmooth k j).disc.framing p ∉
      (Qv.Q.cornerChart l).chart.scaledEmbed ''
        ((if b' then swarmModelMeridianB.framing else swarmModelMeridianA.framing) ''
          {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})

/-- Any `SwarmV5TubedCapsPackage S3` immediately yields `V6AttackFrontier2Extra` on
`(swarmV5_assemble_v5_canon S3 Caps).1` without modifying any Frontier #2 file. -/
theorem v6attack_extra_of_tubedCapsPackage
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S3 : SwarmW09Stage3Package η_fill P)
    (Caps : SwarmV5TubedCapsPackage S3) :
    V6AttackFrontier2Extra (swarmV5_assemble_v5_canon S3 Caps).1 := by
  let Qv := (swarmV5_assemble_v5_canon S3 Caps).1
  have hrawA (l : S3.S.κ) (q : StandardHandle) :
      S3.pkg.rawMeridianFraming l false q =
        (S3.pkg.CC.chart l).chart.scaledEmbed (swarmModelMeridianA.framing q) := by
    change (S3.pkg.lift l).meridianA.framing q = _; rw [S3.pkg.lift_eq_canonical l]; rfl
  have hrawB (l : S3.S.κ) (q : StandardHandle) :
      S3.pkg.rawMeridianFraming l true q =
        (S3.pkg.CC.chart l).chart.scaledEmbed (swarmModelMeridianB.framing q) := by
    change (S3.pkg.lift l).meridianB.framing q = _; rw [S3.pkg.lift_eq_canonical l]; rfl
  refine ⟨S3.pkg.CC.pairwise_disjoint, S3.pkg.CC.locally_finite, ?_, ?_⟩
  · intro k p hp
    change (Caps.capA k).disc.framing p = (S3.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.framing p)
    rw [Caps.capA_outer_eq k p hp, S3.pkg.lift_eq_canonical k]; rfl
  · intro k l b b' p hcond
    dsimp only; rintro ⟨_, ⟨q, hq_half, rfl⟩, hEq⟩
    have hEq' : (if b then (Caps.capB k).disc.framing else (Caps.capA k).disc.framing) p =
        S3.pkg.rawMeridianFraming l b' q := by
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢
      · rw [hrawA l q]; exact hEq.symm
      · rw [hrawB l q]; exact hEq.symm
      · rw [hrawA l q]; exact hEq.symm
      · rw [hrawB l q]; exact hEq.symm
    rcases Caps.cap_cases k b p with hraw | hadd
    · rw [hraw] at hEq'
      by_cases hkl : k = l
      · subst hkl
        by_cases hbb : b = b'
        · subst hbb
          have hpq : p = q := by
            cases b
            · exact S3.pkg.meridianA_framing_injective k hEq'
            · exact S3.pkg.meridianB_framing_injective k hEq'
          rcases hcond with hne | hlt
          · exact hne rfl
          · rw [hpq] at hlt; exact not_lt_of_ge hq_half hlt
        · cases b <;> cases b'
          · exact hbb rfl
          · exact Set.disjoint_left.mp (S3.pkg.lift k).meridians_disjoint ⟨p, rfl⟩ ⟨q, hEq'.symm⟩
          · exact Set.disjoint_left.mp (S3.pkg.lift k).meridians_disjoint ⟨q, hEq'.symm⟩ ⟨p, rfl⟩
          · exact hbb rfl
      · exact Set.disjoint_left.mp (S3.pkg.CC.pairwise_disjoint hkl)
          (S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨p, rfl⟩)
          (hEq' ▸ S3.pkg.rawMeridianFraming_subset_imgBall l b' ⟨q, rfl⟩)
    · exact Set.disjoint_left.mp (Caps.added_outer_meridian k l b b') hadd ⟨q, hq_half, hEq'.symm⟩

/-- **Unconditional Frontier #2 Export with `V6AttackFrontier2Extra`** (0 hypotheses, standard axioms). -/
theorem v6attack_f2_exists_v5_with_extra
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ Qv : P1APreparedStage3Output_v5 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core) ∧
      Nonempty (SwarmCliffordModelLiftEq_v5 Qv) ∧
      V6AttackFrontier2Extra Qv := by
  obtain ⟨fb, pre', m2, ⟨rep⟩⟩ := swarmV5FinalF2Close_exists_base_m1_m2_and_repaired η_fill P A
  obtain ⟨caps⟩ := swarmV5FinalM3_exists_of_repairedFill fb pre' m2 rep
  let res := swarmV5_assemble_v5_canon m2.S3' caps
  exact ⟨res.1, fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq],
    ⟨res.2.2⟩, v6attack_extra_of_tubedCapsPackage m2.S3' caps⟩

/-- Every A-cap avoids every 3D B-cap outer slab `v6attack_capBOuterSlab Qv l`. -/
lemma V6AttackFrontier2Extra.capA_disj_capBOuterSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hEx : V6AttackFrontier2Extra Qv)
    (k l : Qv.Q.S.κ) :
    Disjoint
      (Set.range (Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing)
      (v6attack_capBOuterSlab Qv l) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  exact hEx.cap_outer_meridian_disj k l false true p
    (Or.inl (fun h => Bool.noConfusion (congrArg Prod.snd h)))
    ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩, hEq⟩

/-- Every parallel subcap of `capB m` at offset `-(8 * α)` (`0 < α ≤ 1/200`, `0 < ρ ≤ α/8`)
avoids `v6attack_capBOuterSlab Qv l` for **ALL** `l` (both `l ≠ m` AND `l = m`). -/
lemma V6AttackFrontier2Extra.capB_parSubCap_disj_capBOuterSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hEx : V6AttackFrontier2Extra Qv)
    (m l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    let jB : PreparedCapIndex (Qv.Q.transverseSurface m) :=
      Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
    let ho : |-(8 * α)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
    Disjoint
      (Set.range ((Qv.capSmooth m jB).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing)
      (v6attack_capBOuterSlab Qv l) := by
  intro jB ho
  obtain ⟨e, _, he, hn, _, hy1⟩ :=
    (Qv.capSmooth m jB).swarmParSubCap_handle_control_v5 sgn ho hρ0 (by linarith)
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  rw [he p] at hEq
  by_cases hml : m = l
  · subst hml
    by_cases hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · have hep_half : (1 / 2 : ℝ) ≤ ‖((e p).1 : Euc 2)‖ := by rw [hn p]; exact hp_half
      rw [Qv.capSmooth_eq m jB, Qv.capB_matches_model_collar m (e p) hep_half] at hEq
      have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      have hm1 : swarmModelMeridianB.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩))
      have hm2 : swarmModelMeridianB.framing (e p) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨e p, rfl⟩))
      have hw0 : ((e p).2 : Euc 2) 1 = 0 := (swarmMeridianB_handle_injective (hInj4 hm1 hm2 hEq)) ▸ hq.2
      have hbd := abs_le.mp (hy1 p); rw [hw0] at hbd; linarith
    · exact hEx.cap_outer_meridian_disj m m true true (e p)
        (Or.inr (by rw [hn p]; exact not_le.mp hp_half))
        ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩, hEq⟩
  · exact hEx.cap_outer_meridian_disj m l true true (e p)
      (Or.inl (fun h => hml (congrArg Prod.fst h)))
      ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩, hEq⟩

/-- Predicate packaging the exact 2-slit-plane winding-`±1` premise of
`SwarmV5Close.v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`. -/
def V6AttackTwoSlitLoop (L : M → ℂ) {K_obs : Set M} (b : FramedDiskBoundary M K_obs)
    (h : ℝ → BoundaryS1) : Prop :=
  ContinuousOn h (Set.Icc (0 : ℝ) 1) ∧ h 0 = h 1 ∧
  (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
    0 < (L (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).re) ∧
  (∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
    ¬ (0 ≤ (L (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).re ∧
        (L (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).im = 0)) ∧
  (L (b.map ⟨(boundaryS1ToD2 (h 0), ⟨0, mem_closedBall_self zero_le_one⟩), (h 0).2⟩)).im < 0 ∧
  0 < (L (b.map ⟨(boundaryS1ToD2 (h (1 / 2)), ⟨0, mem_closedBall_self zero_le_one⟩), (h (1 / 2)).2⟩)).im

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v6attack_disc_not_twoSlit {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {D : C(ClosedD2, M)} {L : M → ℂ} (hL_cont : Continuous L)
    (hL_ne : ∀ x : ClosedD2, L (D x) ≠ 0)
    (hb : ∀ u : BoundaryS1, D (boundaryS1ToD2 u) =
      b.map ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩)
    {h : ℝ → BoundaryS1} (htw : V6AttackTwoSlitLoop L b h) : False := by
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl_mem (s : ℝ) : cl s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let conePt : ℝ × ℝ → ClosedD2 := fun p =>
    ⟨cl p.1 • (h p.2 : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hcl_mem p.1).1, mem_sphere_zero_iff_norm.mp (h p.2).2, mul_one]
      exact (hcl_mem p.1).2)⟩
  let H : ℝ × ℝ → ℂ := fun p => L (D (conePt p))
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hval : ContinuousOn (fun p : ℝ × ℝ => (conePt p : Euc 2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst).continuousOn.smul
        (continuous_subtype_val.comp_continuousOn (htw.1.comp continuousOn_snd fun _ hp => (by exact hp.2)))
    exact (hL_cont.comp D.continuous).comp_continuousOn fun p hp => tendsto_subtype_rng.mpr (hval p hp)
  have htop (t : ℝ) : H (1, t) =
      L (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩) := by
    dsimp only [H]; rw [← hb (h t)]; congr 2; ext; simp [conePt, cl, boundaryS1ToD2]
  exact SwarmV5Close.v5c_not_nullhomotopic_two_slit_loop H hH_cont
    (fun s _ t _ => hL_ne (conePt (s, t)))
    (fun s _ => by dsimp only [H, conePt]; simp [htw.2.1])
    (fun t _ => by dsimp only [H, conePt]; congr 2; ext; simp [cl])
    (fun t ht => by rw [htop t]; exact htw.2.2.1 t ht)
    (fun t ht => by rw [htop t]; exact htw.2.2.2.1 t ht)
    (by rw [htop 0]; exact htw.2.2.2.2.1)
    (by rw [htop (1 / 2)]; exact htw.2.2.2.2.2)

private lemma v6attack_grope_not_twoSlit
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {k₁ k₂ : Qv.Q.S.κ}
    {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ x : M, L x = 0 → x ∈ v6attack_capBOuterSlab Qv k₁ ∨ x ∈ v6attack_capBOuterSlab Qv k₂)
    {b₀ b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (G : SmoothModelGrope4D b₀ 1) {Bset : Set M}
    (hG_sub : G.carrier ⊆ Bset)
    (hB_disj : Disjoint Bset ((⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
      ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
        Set.range (Qv.capSmooth m c).disc.framing))
    (hb_eq : ∀ p : attachingRegion, b₀.map p = b.map p)
    {h : ℝ → BoundaryS1} (htw : V6AttackTwoSlitLoop L b h) : False := by
  have hL_ne : ∀ x ∈ G.stage.toThickened.coreSurface, L x ≠ 0 := fun x hx h0 => by
    have hxB : x ∈ Bset := hG_sub (Or.inl (Or.inl (Or.inl (G.stage.toThickened.coreSurface_subset hx))))
    rcases hL_zero x h0 with h1 | h2
    · exact Set.disjoint_left.mp hB_disj hxB (Or.inl (Set.mem_iUnion.mpr ⟨k₁, Or.inr h1⟩))
    · exact Set.disjoint_left.mp hB_disj hxB (Or.inl (Set.mem_iUnion.mpr ⟨k₂, Or.inr h2⟩))
  exact SwarmV5Close.v5c_surfaceStage_not_twoSlit_winding G.stage hL_cont hL_ne h htw.1 htw.2.1
    (fun t ht => by rw [hb_eq]; exact htw.2.2.1 t ht)
    (fun t ht => by rw [hb_eq]; exact htw.2.2.2.1 t ht)
    (by rw [hb_eq]; exact htw.2.2.2.2.1)
    (by rw [hb_eq]; exact htw.2.2.2.2.2)

/-- **Q1 — Unconditional Obstruction-8 Kill (`basisA`, ALL `.parallelTorus` & `.localFill` punctures)**:
Under `V6AttackFrontier2Extra Qv` (unconditionally proved in `v6attack_f2_exists_v5_with_extra`)
and `SwarmOblig2BStage1KindClear S1`, `#63`'s `v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`
linking-map premise is **literally `False`** (zero `Z_fill` assumption required). -/
theorem v6attack_obstruction8_basisA_impossible
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : V6AttackFrontier2Extra Qv)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (k₁ k₂ k₃ : Qv.Q.S.κ) (j : Fin (S1.T k₃).stage.toThickened.genus)
    {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ x : M, L x = 0 →
      x ∈ v6attack_capBOuterSlab Qv k₁ ∨ x ∈ v6attack_capBOuterSlab Qv k₂)
    {h : ℝ → BoundaryS1}
    (htw : V6AttackTwoSlitLoop L ((S1.T k₃).stage.toThickened.basisA j) h) : False := by
  obtain ⟨hG, -, hA_eq, -⟩ := S1.stage1_basis_props k₃
  let j0 : Fin (S1.C k₃).g := j.cast hG
  have hmap_eq (p : attachingRegion) :
      ((S1.T k₃).stage.toThickened.basisA j).map p = (S1.t k₃).torusMap j0 (torusBasisAMap p) := by
    have heq := hA_eq j0 p; rwa [show j0.cast hG.symm = j from Fin.ext rfl] at heq
  have hkj := hKind k₃ j0
  cases hk : S1.kind k₃ j0 with
  | localFill V fill htor_eq _ _ _ _ _ =>
    rw [hk] at hkj
    exact v6attack_grope_not_twoSlit hL_cont hL_zero fill.GA
      (fill.hGA_sub.trans (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
      hkj.1 (fun p => by rw [hmap_eq, htor_eq, fill.hbA_map]) htw
  | parallelTorus m sgn α ρ_par hα hρ0 hρ hbasisA _ =>
    let jA : PreparedCapIndex (Qv.Q.transverseSurface m) :=
      Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
    let ho : |8 * α| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    let Csub := (Qv.capSmooth m jA).swarmParSubCap sgn ho hρ0 hρ
    obtain ⟨e, _, he, _, _, _⟩ := (Qv.capSmooth m jA).swarmParSubCap_handle_control_v5 sgn ho hρ0 hρ
    exact v6attack_disc_not_twoSlit (D := Csub.disc.core) hL_cont
      (fun x h0 => by
        have hmem : Csub.disc.core x ∈ Set.range (Qv.capSmooth m jA).disc.framing :=
          ⟨e (x, ⟨0, mem_closedBall_self zero_le_one⟩), (he _).symm⟩
        rcases hL_zero _ h0 with h1 | h2
        · exact Set.disjoint_left.mp (hEx.capA_disj_capBOuterSlab m k₁) hmem h1
        · exact Set.disjoint_left.mp (hEx.capA_disj_capBOuterSlab m k₂) hmem h2)
      (fun u => by rw [hmap_eq, hbasisA]; rfl) htw

/-- **Q1 — Unconditional Obstruction-8 Kill (`basisB`, ALL punctures, including `m = k₁`/`k₂`)**. -/
theorem v6attack_obstruction8_basisB_impossible
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : V6AttackFrontier2Extra Qv)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (k₁ k₂ k₃ : Qv.Q.S.κ) (j : Fin (S1.T k₃).stage.toThickened.genus)
    {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ x : M, L x = 0 →
      x ∈ v6attack_capBOuterSlab Qv k₁ ∨ x ∈ v6attack_capBOuterSlab Qv k₂)
    {h : ℝ → BoundaryS1}
    (htw : V6AttackTwoSlitLoop L ((S1.T k₃).stage.toThickened.basisB j) h) : False := by
  obtain ⟨hG, -, -, hB_eq⟩ := S1.stage1_basis_props k₃
  let j0 : Fin (S1.C k₃).g := j.cast hG
  have hmap_eq (p : attachingRegion) :
      ((S1.T k₃).stage.toThickened.basisB j).map p = (S1.t k₃).torusMap j0 (torusBasisBMap p) := by
    have heq := hB_eq j0 p; rwa [show j0.cast hG.symm = j from Fin.ext rfl] at heq
  have hkj := hKind k₃ j0
  cases hk : S1.kind k₃ j0 with
  | localFill V fill htor_eq _ _ _ _ _ =>
    rw [hk] at hkj
    exact v6attack_grope_not_twoSlit hL_cont hL_zero fill.GB
      (fill.hGB_sub.trans (Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))))
      hkj.1 (fun p => by rw [hmap_eq, htor_eq, fill.hbB_map]) htw
  | parallelTorus m sgn α ρ_par hα hρ0 hρ _ hbasisB =>
    rw [hk] at hkj; obtain ⟨hα0, hα200, hρ8, _, _⟩ := hkj
    let jB : PreparedCapIndex (Qv.Q.transverseSurface m) :=
      Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
    let ho : |-(8 * α)| ≤ 1 / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    let Csub := (Qv.capSmooth m jB).swarmParSubCap sgn ho hρ0 hρ
    exact v6attack_disc_not_twoSlit (D := Csub.disc.core) hL_cont
      (fun x h0 => by
        have hmem : Csub.disc.core x ∈ Set.range Csub.disc.framing :=
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        rcases hL_zero _ h0 with h1 | h2
        · exact Set.disjoint_left.mp (hEx.capB_parSubCap_disj_capBOuterSlab m k₁ sgn hα0 hα200 hρ0 hρ8) hmem h1
        · exact Set.disjoint_left.mp (hEx.capB_parSubCap_disj_capBOuterSlab m k₂ sgn hα0 hα200 hρ0 hρ8) hmem h2)
      (fun u => by rw [hmap_eq, hbasisB]; rfl) htw

/-- **Q2 Non-Automatic Slab Avoidance Witness**: Every `v6attack_capBOuterSlab Qv k` meets
`(Qv.Q.bodyObstacle_v4)ᶜ` (at `u = (1/2, 0), w = 0`), certifying `Disjoint (range D) bodyObstacle_v4`
alone does not imply slab avoidance. -/
theorem v6attack_capBOuterSlab_not_subset_bodyObstacle
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    ∃ x : M, x ∈ v6attack_capBOuterSlab Qv k ∧ x ∉ Qv.Q.bodyObstacle_v4 := by
  let u0 : Euc 2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hu0_norm : ‖u0‖ = 1 / 2 := by
    have hsq : ‖u0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u0]
    nlinarith [norm_nonneg u0]
  let p0 : StandardHandle :=
    (⟨u0, mem_closedBall_zero_iff.mpr (by rw [hu0_norm]; norm_num)⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hmem_cap : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p0) ∈
      Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) :=
    ⟨p0, Qv.capB_matches_model_collar k p0 (by change (1 / 2 : ℝ) ≤ ‖u0‖; rw [hu0_norm])⟩
  refine ⟨(Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p0),
    ⟨swarmModelMeridianB.framing p0, ⟨p0, ⟨by change (1 / 2 : ℝ) ≤ ‖u0‖; rw [hu0_norm], rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rintro ((hObs | hCol) | hBP)
  · rcases hmem_cap with ⟨p, hp⟩; rw [← Qv.capSmooth_eq k jB] at hp
    exact Set.disjoint_left.mp (Qv.capSmooth k jB).disc.disjoint_K ⟨p, hp⟩ hObs
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    have hcar : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p0) ∈
        (Qv.Q.transverseSurface k).carrier :=
      Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem_cap⟩)
    exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m) hcar (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hBP with ⟨m, hB | hP⟩
    · by_cases hkm : k = m
      · subst hkm; rw [hLift.body_thickening_eq k] at hB; rcases hB with ⟨z, hz, hEq⟩
        have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelStage_thickening_subset_ball2 hz))
        have hp4 : swarmModelMeridianB.framing p0 ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p0, rfl⟩))
        have hgt := SwarmV5Geom.swarmModelMeridianB_cliffRhoSq_gt (p := p0)
          (mem_ball_zero_iff.mpr (by change ‖u0‖ < 1; rw [hu0_norm]; norm_num))
        have hle := swarm_oblig2B_modelStage_thickening_norm_sq_le hz
        rw [hInj4 hz4 hp4 hEq] at hle
        change (‖euc4FstCLM (swarmModelMeridianB.framing p0)‖ - 1) ^ 2 +
          (‖euc4SndCLM (swarmModelMeridianB.framing p0)‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 at hle
        unfold SwarmV5Geom.cliffRhoSq at hgt; linarith
      · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k m hkm jB) hmem_cap hB
    · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k m jB) hmem_cap hP

end ExtraAndObstruction8

section WideShellObstructions9

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma v6attack_mem_interior_guideBox {L R_cap ε_cap : ℝ} {p : Euc4}
    (h1 : ‖(euc4ToEuc2Prod p).1‖ < R_cap)
    (h2a : -ε_cap < (euc4ToEuc2Prod p).2 0)
    (h2b : (euc4ToEuc2Prod p).2 0 < L + ε_cap)
    (h3 : |(euc4ToEuc2Prod p).2 1| < ε_cap) :
    p ∈ interior (SwarmV5.close3GuideBox L R_cap ε_cap) := by
  let U : Set Euc4 := {z | ‖euc4FstCLM z‖ < R_cap} ∩
    ({z | -ε_cap < euc4SndCLM z 0 ∧ euc4SndCLM z 0 < L + ε_cap} ∩ {z | |euc4SndCLM z 1| < ε_cap})
  have hU_open : IsOpen U :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          euc4SndCLM.continuous)).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          euc4SndCLM.continuous) continuous_const)).inter
       (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          euc4SndCLM.continuous).abs continuous_const))
  exact mem_interior.mpr ⟨U, fun z hz => ⟨hz.1.le, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, hz.2.2.le⟩,
    hU_open, ⟨h1, ⟨h2a, h2b⟩, h3⟩⟩

omit [SecondCountableTopology M] in
private lemma v6attack_image_mem_nhds_of_bij
    {U_E : Set Euc4} {E : Euc4 → M} {p₀ : Euc4}
    (hUE_open : IsOpen U_E) (hp₀ : p₀ ∈ U_E)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E p₀) ∘ E) p₀))
    {S : Set Euc4} (hS : S ∈ 𝓝 p₀) : E '' S ∈ 𝓝 (E p₀) := by
  let e := chartAt Euc4 (E p₀)
  have hge_cd : ContDiffAt ℝ ∞ (e ∘ E) p₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (mem_chart_source Euc4 (E p₀))).comp p₀ (hE_cd.contMDiffAt (hUE_open.mem_nhds hp₀)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ E) p₀).toLinearMap hE_bij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (e ∘ E) (L : Euc4 →L[ℝ] Euc4) p₀ := by
    have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ E) p₀ := by ext v; rfl
    rw [this]; exact hge_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hstrict.toOpenPartialHomeomorph (e ∘ E)
  have hS_t : ph.source ∩ (E ⁻¹' e.source) ∩ S ∈ 𝓝 p₀ :=
    Filter.inter_mem
      (Filter.inter_mem (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)
        ((hE_cd.continuousOn.continuousAt (hUE_open.mem_nhds hp₀)).preimage_mem_nhds
          (e.open_source.mem_nhds (mem_chart_source Euc4 _)))) hS
  have hnhds_img : (e ∘ E) '' (ph.source ∩ (E ⁻¹' e.source) ∩ S) ∈ 𝓝 (e (E p₀)) := by
    have hmap : ph.symm ⁻¹' (ph.source ∩ (E ⁻¹' e.source) ∩ S) ∩ ph.target ∈ 𝓝 (ph p₀) :=
      Filter.inter_mem
        ((ph.continuousAt_symm (ph.map_source hstrict.mem_toOpenPartialHomeomorph_source)).preimage_mem_nhds
          (by rwa [ph.left_inv hstrict.mem_toOpenPartialHomeomorph_source]))
        (ph.open_target.mem_nhds (ph.map_source hstrict.mem_toOpenPartialHomeomorph_source))
    refine Filter.mem_of_superset hmap fun y hy => ⟨ph.symm y, hy.1, ?_⟩
    change ph (ph.symm y) = y; exact ph.right_inv hy.2
  have hpre : e.source ∩ e ⁻¹' ((e ∘ E) '' (ph.source ∩ (E ⁻¹' e.source) ∩ S)) ∈ 𝓝 (E p₀) :=
    Filter.inter_mem (e.open_source.mem_nhds (mem_chart_source Euc4 _))
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).preimage_mem_nhds hnhds_img)
  refine Filter.mem_of_superset hpre fun x hx => ?_
  rcases hx.2 with ⟨z, hz, hzeq⟩
  exact ⟨z, hz.2, e.injOn hz.1.2 hx.1 hzeq⟩

/-- **Obstruction 9A-1 (Total Vacuity of `v5geom_wideShellRoute_of_guideChart_4d.hBox_disj_far`)**:
`∀ r_far > 0, Disjoint (E '' close3GuideBox L R_cap ε_cap) (T_par '' (full \ close3ChordBall r_far))`
(`03A` L657–660) with fixed `R_cap, ε_cap > 0` is **unconditionally `False`**. -/
theorem v6attack_obs9A_guideChart_hBox_disj_far_false
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l_t : Qv.Q.S.κ) {α ρ_par : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ α / 8)
    {U_E : Set Euc4} {E : Euc4 → M}
    (hUE_open : IsOpen U_E) (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p))
    {L R_cap ε_cap : ℝ} (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap)
    (hBox_sub : SwarmV5.close3GuideBox L R_cap ε_cap ⊆ U_E)
    (hHit_end : E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) =
      (SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap (torusChordMap 0))
    (hBox_disj_far : ∀ r_far > 0, Disjoint (E '' SwarmV5.close3GuideBox L R_cap ε_cap)
      ((SwarmV5.swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          (swarmFullThickTorus4D \ SwarmV5.close3ChordBall r_far))) : False := by
  let pL : Euc4 := euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])
  have hpL_int : pL ∈ interior (SwarmV5.close3GuideBox L R_cap ε_cap) :=
    v6attack_mem_interior_guideBox
      (by simp [pL, euc4ToEuc2Prod_euc2ProdToEuc4, hRcap])
      (by simp [pL, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by simp [pL, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by simp [pL, euc4ToEuc2Prod_euc2ProdToEuc4, hεcap])
  let T_par := SwarmV5.swarmLiftParTorus Qv hLift l_t false
    (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)
  have hW : E '' SwarmV5.close3GuideBox L R_cap ε_cap ∈ 𝓝 (T_par.torusMap (torusChordMap 0)) := by
    rw [← hHit_end]
    exact v6attack_image_mem_nhds_of_bij hUE_open (hBox_sub (interior_subset hpL_int))
      hE_cd (hE_bij _ (hBox_sub (interior_subset hpL_int))) (mem_interior_iff_mem_nhds.mp hpL_int)
  let ray : ℝ → Euc4 := fun s => euc2ProdToEuc4 (WithLp.toLp 2 ![s, 0], 0)
  have hray0 : ray 0 = 0 := by ext i; fin_cases i <;> rfl
  have hray_cont : Continuous ray :=
    contDiff_euc2ProdToEuc4.continuous.comp (Continuous.prodMk
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const))
      continuous_const)
  have hchord0_dom : torusChordMap 0 ∈ T_par.torusOpenDom :=
    T_par.htor_dom_full (by
      rw [show (0 : Euc4) = euc2ProdToEuc4 (0, 0) from by ext i; fin_cases i <;> rfl]
      exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp))
  have hch_at : ContinuousAt torusChordMap (ray 0) := by
    rw [hray0]
    exact contDiffOn_torusChordMap_ball.continuousOn.continuousAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds (by
        change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2
        rw [show (euc4ToEuc2Prod (0 : Euc4)).1 = 0 from by ext i; fin_cases i <;> rfl, norm_zero]; norm_num))
  have hT_at : ContinuousAt T_par.torusMap (torusChordMap (ray 0)) := by
    rw [hray0]; exact T_par.htor_cd.continuousOn.continuousAt (T_par.htor_open.mem_nhds hchord0_dom)
  have hg_cont : ContinuousAt (fun s => T_par.torusMap (torusChordMap (ray s))) 0 :=
    (hT_at.comp hch_at).comp hray_cont.continuousAt
  obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhds_iff.mp
    (hg_cont.preimage_mem_nhds (by rw [hray0]; exact hW))
  let s : ℝ := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ0) (by norm_num)
  have hgs_in_box : T_par.torusMap (torusChordMap (ray s)) ∈ E '' SwarmV5.close3GuideBox L R_cap ε_cap :=
    hδsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  let q : Euc 2 := WithLp.toLp 2 ![s, 0]
  have hq_norm : ‖q‖ = s := by
    have hsq : ‖q‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q, sq_abs]
    nlinarith [norm_nonneg q]
  have hs_half : s ≤ 1 / 2 := min_le_right _ _
  have hz_not_ball : torusChordMap (euc2ProdToEuc4 (q, 0)) ∉ SwarmV5.close3ChordBall (s / 2) := by
    rintro ⟨_, hlt⟩
    have hinv := (SwarmV5.close3ChordInv_torusChordMap (q := q) (v := 0)
      (by rw [hq_norm]; linarith) (by simp) (by simp)).2
    have hq_eq : SwarmV5.close3Q (torusChordMap (euc2ProdToEuc4 (q, 0))) = q := by
      rw [← SwarmV5.close3ChordInv_fst, hinv, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hq_eq, hq_norm] at hlt; linarith
  exact Set.disjoint_left.mp (hBox_disj_far (s / 2) (half_pos hs0)) hgs_in_box
    ⟨torusChordMap (euc2ProdToEuc4 (q, 0)),
      ⟨torusChordMap_mem_swarmFullThickTorus4D (by rw [hq_norm]; linarith) (by simp), hz_not_ball⟩, rfl⟩

/-- **Obstruction 9A-2 (Total Vacuity of `v5geom_wideShellRoute_of_guideChart_4d.hHollowBox_disj_core_far`)**:
`∀ r_far > 0, Disjoint (C.core '' {r_far ≤ ‖u - u_s‖}) (E '' close3HollowGuideBox L R_cap ε_cap)`
(`03A` L661–663) with fixed `R_cap, ε_cap > 0` is **also unconditionally `False`**. -/
theorem v6attack_obs9A_guideChart_hHollowBox_disj_core_far_false
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (C : SmoothCap4D b)
    {U_E : Set Euc4} {E : Euc4 → M}
    (hUE_open : IsOpen U_E) (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p))
    {L R_cap ε_cap : ℝ} (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap)
    (hBox_sub : SwarmV5.close3GuideBox L R_cap ε_cap ⊆ U_E)
    {u_s : Euc 2} (hu_s_open : ‖u_s‖ < 1)
    (hHit_start : E 0 = discCoreMap4D C.disc u_s)
    (hTr_start : IsManifoldTransverseAt 4
      (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => discCoreMap4D C.disc (u_s + u)) 0 0)
    (hHollowBox_disj_core_far : ∀ r_far > 0,
      Disjoint (C.disc.core '' {u : ClosedD2 | r_far ≤ ‖(u : Euc 2) - u_s‖})
        (E '' SwarmV5.close3HollowGuideBox L R_cap ε_cap)) : False := by
  have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
  have h0_int : (0 : Euc4) ∈ interior (SwarmV5.close3GuideBox L R_cap ε_cap) := by
    rw [← h00]
    exact v6attack_mem_interior_guideBox
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hRcap)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp; exact hεcap)
  have h0_mem : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ U_E := h00.symm ▸ hBox_sub (interior_subset h0_int)
  let G_start : Euc4 → M := fun w => C.disc.extMap (euc2ProdToEuc4 (u_s, 0) + w)
  have hGs_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_start Set.univ :=
    (C.disc.contMDiff_extMap.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn
  have hGs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_start 0) ∘ G_start) 0) := by
    let p₀ : StandardHandle :=
      (⟨u_s, mem_closedBall_zero_iff.mpr hu_s_open.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp₀_eq : euc2ProdToEuc4 (u_s, 0) = handleToEuc4 p₀ := rfl
    have hfd_shift : HasFDerivAt (fun w : Euc4 => euc2ProdToEuc4 (u_s, 0) + w)
        (ContinuousLinearMap.id ℝ Euc4) 0 :=
      ((hasFDerivAt_const (euc2ProdToEuc4 (u_s, 0)) (0 : Euc4)).add (hasFDerivAt_id 0)).congr_fderiv (zero_add _)
    have hC_diff : DifferentiableAt ℝ
        (chartAt Euc4 (G_start 0) ∘ C.disc.extMap) (euc2ProdToEuc4 (u_s, 0)) := by
      have hG0 : G_start 0 = C.disc.extMap (euc2ProdToEuc4 (u_s, 0)) := by simp [G_start]
      rw [hG0]
      exact (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source Euc4 _)).comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hc := fderiv_comp (g := chartAt Euc4 (G_start 0) ∘ C.disc.extMap)
      (f := fun w : Euc4 => euc2ProdToEuc4 (u_s, 0) + w) 0 (by simpa using hC_diff) hfd_shift.differentiableAt
    rw [hfd_shift.fderiv, ContinuousLinearMap.comp_id, add_zero] at hc
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_start 0) ∘ C.disc.extMap) ∘
      (fun w => euc2ProdToEuc4 (u_s, 0) + w)) 0)
    rw [hc, show G_start 0 = C.disc.extMap (handleToEuc4 p₀) by simp [G_start, hp₀_eq], hp₀_eq]
    exact C.bij_fderiv p₀
  have hTr' : IsManifoldTransverseAt 4 (fun s : Euc 2 => E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G_start (euc2ProdToEuc4 (u, 0))) 0 0 := by
    have hfun : (fun u : Euc 2 => G_start (euc2ProdToEuc4 (u, 0))) =
        fun u : Euc 2 => discCoreMap4D C.disc (u_s + u) := funext fun u => by
      simp only [G_start, discCoreMap4D]; congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hfun]; exact hTr_start
  obtain ⟨r_Hs, H_start, hrHs0, hHs_cd, hHs0, _, _, hHs_ax, hHs_lift⟩ :=
    geom2B_exists_local_pullback_germ hUE_open h0_mem hE_cd (hE_bij _ h0_mem)
      isOpen_univ trivial hGs_cd hGs_bij (by rw [h00, hHit_start]; simp [G_start, discCoreMap4D]) hTr'
  obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhds_iff.mp
    ((hHs_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrHs0))).preimage_mem_nhds
      (by rw [hHs0]; exact mem_interior_iff_mem_nhds.mp h0_int))
  let s : ℝ := min (min (δ / 2) (r_Hs / 2)) ((1 - ‖u_s‖) / 2)
  have hs0 : 0 < s := lt_min (lt_min (half_pos hδ0) (half_pos hrHs0)) (half_pos (by linarith))
  have hs_lt_δ : s < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hs_lt_rH : s < r_Hs := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hs_lt_rem : s < 1 - ‖u_s‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let u : Euc 2 := WithLp.toLp 2 ![s, 0]
  have hu_norm : ‖u‖ = s := by
    have hsq : ‖u‖ ^ 2 = s ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, sq_abs]
    nlinarith [norm_nonneg u]
  have huv_norm : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ = s := by
    have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [euc2ProdToEuc4, u, sq_abs]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2)))]
  let u_pt : ClosedD2 := ⟨u_s + u, mem_closedBall_zero_iff.mpr (by
    calc ‖u_s + u‖ ≤ ‖u_s‖ + ‖u‖ := norm_add_le _ _
      _ = ‖u_s‖ + s := by rw [hu_norm]
      _ ≤ 1 := by linarith)⟩
  have hE_eq : E (H_start (euc2ProdToEuc4 (u, 0))) = C.disc.core u_pt := by
    have hl := (hHs_lift (euc2ProdToEuc4 (u, 0)) (by rw [mem_ball_zero_iff, huv_norm]; exact hs_lt_rH)).2
    rw [h00, zero_add] at hl; rw [hl, ← discCoreMap4D_eq_core]
    simp only [G_start, discCoreMap4D, u_pt]; congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact Set.disjoint_left.mp (hHollowBox_disj_core_far (s / 2) (half_pos hs0))
    ⟨u_pt, by change s / 2 ≤ ‖(u_s + u) - u_s‖; rw [add_sub_cancel_left, hu_norm]; linarith, rfl⟩
    ⟨H_start (euc2ProdToEuc4 (u, 0)),
      ⟨hδsub (by rw [mem_ball_zero_iff, huv_norm]; exact hs_lt_δ),
       hHs_ax u (by rw [hu_norm]; exact hs0) (by rw [hu_norm]; exact hs_lt_rH)⟩, hE_eq⟩

/-- **Obstruction 9B (Guide-Centerline Limit-Point Theorem)**:
`Disjoint R.hollowEnv S` forces the ENTIRE 2D guide centerline `E (0, s)` to miss `interior S`. -/
theorem v6attack_obs9B_wideShellRoute_centerline_no_interior
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {C : SmoothCap4D b}
    (R : SwarmV5Geom.V5GeomWideShellRoute Qv hLift C) {S : Set M}
    (hDisj : Disjoint R.hollowEnv S)
    {s : Euc 2} (hs0 : s 0 ∈ Set.Icc (-R.ε_cap) (R.L + R.ε_cap)) (hs1 : |s 1| ≤ R.ε_cap) :
    R.E (euc2ProdToEuc4 (0, s)) ∉ interior S := by
  intro hmem
  have hp_box : euc2ProdToEuc4 (0, s) ∈ SwarmV5.close3GuideBox R.L R.R_cap R.ε_cap :=
    ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4, R.hRcap.le],
     by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hs0,
     by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hs1⟩
  obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhds_iff.mp
    ((R.hE_cd.continuousOn.continuousAt (R.hUE_open.mem_nhds (R.hBox_sub hp_box))).preimage_mem_nhds
      (isOpen_interior.mem_nhds hmem))
  let t : ℝ := min (δ / 2) R.R_cap
  have ht0 : 0 < t := lt_min (half_pos hδ0) R.hRcap
  let x : Euc 2 := WithLp.toLp 2 ![t, 0]
  have hx_norm : ‖x‖ = t := by
    have hsq : ‖x‖ ^ 2 = t ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, sq_abs]
    nlinarith [norm_nonneg x]
  have hdist : dist (euc2ProdToEuc4 (x, s)) (euc2ProdToEuc4 (0, s)) < δ := by
    rw [dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 (x, s) - euc2ProdToEuc4 (0, s)‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [euc2ProdToEuc4, x, sq_abs]
    have hn : ‖euc2ProdToEuc4 (x, s) - euc2ProdToEuc4 (0, s)‖ = t := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 (x, s) - euc2ProdToEuc4 (0, s))]
    rw [hn]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact Set.disjoint_left.mp hDisj
    (Or.inl ⟨euc2ProdToEuc4 (x, s),
      ⟨⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hx_norm]; exact min_le_right _ _,
        by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hs0,
        by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hs1⟩,
       by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; dsimp only at h0; rw [h0, norm_zero] at hx_norm; linarith⟩, rfl⟩)
    (interior_subset (hδsub (Metric.mem_ball.mpr hdist)))

private lemma v6attack_wideShellRoute_start_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {C : SmoothCap4D b}
    (R : SwarmV5Geom.V5GeomWideShellRoute Qv hLift C)
    (u : ClosedD2) (hu : (u : Euc 2) = R.u_s) :
    C.disc.core u = R.E (euc2ProdToEuc4 (0, 0)) := by
  have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
  have heq := R.hHs_eq 0 0 (by rw [h00]; exact Metric.mem_ball_self R.hrH0)
  rw [h00, R.hHs0, add_zero] at heq
  rw [h00, heq]
  change C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [← C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
  congr 1; ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, hu]

/-- **Obstruction 9B (Residual 6B' on `V5GeomWideShellChoice`)**:
NO `V5GeomWideShellChoice` can have ANY open core point `baseCap.disc.core u ∈ interior S_lower`
(even at a puncture center `(R j).u_s`). -/
theorem v6attack_obs9B_wideShellChoice_no_interior_lower_hit
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmV5Geom.V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch)
    (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2) :
    ch.baseCap.disc.core u ∉ interior S_lower := by
  match ch with
  | .embedded C _ hOpen _ =>
    exact fun hm => Set.disjoint_left.mp hOpen
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ (interior_subset hm)
  | .widePunctured C g _ R _ _ _ _ _ _ _ _ hC_core hEnv_low _ _ _ _ _ _ _ _ _ _ =>
    by_cases hp : ∃ j : Fin g, (u : Euc 2) = (R j).u_s
    · obtain ⟨j, hj⟩ := hp; change C.disc.core u ∉ interior S_lower
      rw [v6attack_wideShellRoute_start_eq (R j) u hj]
      exact v6attack_obs9B_wideShellRoute_centerline_no_interior (R j) (hEnv_low j)
        ⟨by simp; linarith [(R j).hεcap], by simp; linarith [(R j).hL, (R j).hεcap]⟩
        (by simp [(R j).hεcap.le])
    · push Not at hp
      exact fun hm => Set.disjoint_left.mp hC_core ⟨u, ⟨hu, hp⟩, rfl⟩ (interior_subset hm)

private lemma v6attack_choice_core_no_interior_of_disj
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower S : Set M}
    (ch : SwarmV5Geom.V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch)
    (hDisj : Disjoint (ch.puncturedCore ∪ ch.tubesHollowEnv) S) (u : ClosedD2) :
    ch.baseCap.disc.core u ∉ interior S := by
  match ch with
  | .embedded .. => exact fun hm => Set.disjoint_left.mp hDisj (Or.inl ⟨u, rfl⟩) (interior_subset hm)
  | .widePunctured C g _ R .. =>
    by_cases hp : ∃ j : Fin g, (u : Euc 2) = (R j).u_s
    · obtain ⟨j, hj⟩ := hp; change C.disc.core u ∉ interior S
      rw [v6attack_wideShellRoute_start_eq (R j) u hj]
      exact v6attack_obs9B_wideShellRoute_centerline_no_interior (R j)
        (hDisj.mono_left ((Set.subset_iUnion (fun l => (R l).hollowEnv) j).trans subset_union_right))
        ⟨by simp; linarith [(R j).hεcap], by simp; linarith [(R j).hL, (R j).hεcap]⟩
        (by simp [(R j).hεcap.le])
    · push Not at hp
      exact fun hm => Set.disjoint_left.mp hDisj (Or.inl ⟨u, hp, rfl⟩) (interior_subset hm)

/-- **Obstruction 9C-1 (Residual 6C' on Foreign Stage-1 Thickenings, `03B` L331–334)**. -/
theorem v6attack_obs9C_wideShellSpec_no_interior_foreign_stage1
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmV5Geom.V5GeomWideShellSpec S1 η_branch)
    {k l : Qv.Q.S.κ} (hkl : k ≠ l)
    (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (sp.hG_eq k)))
    (u : ClosedD2) :
    (sp.choiceA k j h).baseCap.disc.core u ∉ interior (S1.T l).stage.toThickened.thickening ∧
    (sp.choiceB k j h).baseCap.disc.core u ∉ interior (S1.T l).stage.toThickened.thickening :=
  ⟨v6attack_choice_core_no_interior_of_disj _ (sp.parBody_disj_foreign_stage1 k l hkl j h).1 u,
   v6attack_choice_core_no_interior_of_disj _ (sp.parBody_disj_foreign_stage1 k l hkl j h).2 u⟩

/-- **Obstruction 9C-2 (Residual 6C' on Closed `.localFill` Balls, `03B` L335–345)**. -/
theorem v6attack_obs9C_wideShellSpec_no_interior_localFill
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmV5Geom.V5GeomWideShellSpec S1 η_branch)
    (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
    (h₁ : S1.isParTorus k₁ (j₁.cast (sp.hG_eq k₁)))
    (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g) (hloc : ¬ S1.isParTorus k₂ j₂) (u : ClosedD2) :
    let LB_cl := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
    (sp.choiceA k₁ j₁ h₁).baseCap.disc.core u ∉ interior LB_cl ∧
    (sp.choiceB k₁ j₁ h₁).baseCap.disc.core u ∉ interior LB_cl := by
  have hd := sp.par_disj_localFill k₁ j₁ h₁ k₂ j₂
  cases hk : S1.kind k₂ j₂ with
  | parallelTorus =>
    exact False.elim (hloc (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  | localFill =>
    simp only [hk] at hd
    exact ⟨v6attack_choice_core_no_interior_of_disj _ (hd.1.mono_left subset_union_left) u,
           v6attack_choice_core_no_interior_of_disj _ (hd.2.1.mono_left subset_union_left) u⟩

/-- **Obstruction 9D (Unpunctured `coarseBodyEnv` in `hPar_clear`, `03B` L837–841)**. -/
theorem v6attack_obs9D_hPar_clear_forbids_punctured_capB_hit
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmV5Geom.V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch)
    (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hClear : Disjoint (ch.coarseBodyEnv ∪ ch.openCapsEnv)
      (SwarmV5.swarmRound2ExactDualCore Qv k M_B)) :
    Disjoint (Set.range ch.baseCap.disc.core) (Set.range M_B.disc.core) :=
  hClear.mono
    (ch.baseCap.disc.range_core_subset.trans (subset_union_left.trans subset_union_left))
    subset_union_right

/-- **Scale-Budget Audit (1)**: `SwarmV5TorusResidual`'s weakened `stage4LoopFillRadius_A3 η_fill`
(`target / 384`) is **54× larger** than `swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`
(`target / 20736`) and **4.5× larger** than `swarmTwoRoundBranchSubRadius` (`target / 1728`). -/
theorem v6attack_scale_loopFill_eq_54_mul_topCap (η_fill : ControlRadius) (t : HalfLine) :
    SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) t * 54 =
      stage4LoopFillRadius_A3 η_fill t ∧
    ¬ stage4LoopFillRadius_A3 η_fill t ≤
        SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) t ∧
    SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t * 9 =
      stage4LoopFillRadius_A3 η_fill t * 2 ∧
    ¬ stage4LoopFillRadius_A3 η_fill t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := by
  have h1 : SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t =
      stage4GropeTargetRadius_A3 η_fill t / 1728 := by
    unfold SwarmV5.swarmTwoRoundBranchSubRadius SwarmV5.swarmGuidePieceRadius
      SwarmV5.swarmGuideGropeTightRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
    norm_num; ring
  have h2 : SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) t =
      stage4GropeTargetRadius_A3 η_fill t / 20736 := by
    unfold SwarmV5.swarmTwoRoundTopCapRadius SwarmV5.swarmTwoRoundBranchSubRadius
      SwarmV5.swarmGuidePieceRadius SwarmV5.swarmGuideGropeTightRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
    norm_num; ring
  have h3 : stage4LoopFillRadius_A3 η_fill t = stage4GropeTargetRadius_A3 η_fill t / 384 := by
    unfold stage4LoopFillRadius_A3 stage4CapSepRadius_A3
    rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega)),
        chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
    norm_num; ring
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  rw [h1, h2, h3]; refine ⟨by ring, by linarith, by ring, by linarith⟩

/-- **Scale-Budget Audit (2)**: Native `stage4TwoRoundEta_v4 η_fill` sits strictly inside a full
extra 3-link star-union step below `swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`. -/
theorem v6attack_scale_twoRoundEta_le_chain3_topCap (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius
        (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) 3 (by omega) t := by
  have hsmall (ε : ControlRadius) : stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
  unfold stage4TwoRoundEta_v4 SwarmV5.swarmTwoRoundTopCapRadius SwarmV5.swarmTwoRoundBranchSubRadius
    SwarmV5.swarmGuidePieceRadius SwarmV5.swarmGuideGropeTightRadius
  have hp1 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))
  have hp2 := hsmall (stage4PieceRadius_A3 η_fill)
  have hp3 := stage4PieceRadius_eq_div_A3 η_fill t
  repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _ (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  norm_num at *; linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]

end WideShellObstructions9

end Poincare4DModern.Core
