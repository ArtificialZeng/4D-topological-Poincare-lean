import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02_UnifiedBaseAndM14D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Frontier #2 Final M3 Top-Down Skeleton & Guaranteed Floor (`SwarmV5FinalM3_01_TopDownSkeleton4D`)

Top-down skeleton for literal **`Poincare4DModern.Core.SwarmV5FinalM3Hyp`** on `#66`'s frozen,
unconditionally non-vacuous consolidated specification (`SwarmV5BaseR3_02A_UnifiedSpec4D` &
`02_UnifiedBaseAndM14D`, where `(fb, pre)` is inhabited unconditionally by
`swarmV5Final_exists_base_and_m1`).

## Contents
- **Section 1 (`FinalSpecCorollaries`)**: Direct corollaries on `(fb, pre, m2)` (`sym_avoid_obs`,
  `sym_avoid_orig_body_punc`, `sym_lf`, `sym_small_doubleFine`, `sym_small`, zero `U ∩ W' ∩ sym`
  triple points `cap_avoid_sym_W'_inter`, `isCompact_WEnv`, `locallyFinite_WEnv`, plus compactness
  and `ball 0 (1/2)` containment of `swarmV5FinalUSegSet`, `open_disj_bdy`, and `liftCap`).
- **Section 2 (`TopDownSkeleton`)**:
  - `SwarmV5FinalM3Sublemmas fb pre m2`: exact minimal finite named list of geometric piping and
    Clause-6 cancellation obligations (M3.1 framed piping `D_capA`/`D_capB` + `pipeSet`/`hitIdx` +
    regularity, outer equality, range containment, and pipe clearances; M3.2 `cap_whitney_clear`;
    M3.3 `cap_transverse`; M3.4 `distinct_pair_fill` and `self_pair_fill`).
  - `swarmV5FinalM3_build_tubedCapsPackage`: discharges ALL 30 fields of
    `SwarmV5TubedCapsPackage m2.S3'` with **ZERO** external missing-input structures beyond
    `#66`'s frozen `(fb, pre, m2)` (25/30 fields derived directly from `(fb, pre, m2)` + M3.1!).
  - `swarmV5FinalM3_of_sublemmas : SwarmV5FinalM3SublemmasHyp → SwarmV5FinalM3Hyp`.
  - `swarmV5FinalM3_m4_of_M2_and_sublemmas : SwarmV5FinalM2Hyp → SwarmV5FinalM3SublemmasHyp → P1AWhitneyCompletionHyp_v5_canon`
    (BASE and M1 already discharged unconditionally via `swarmV5Final_exists_base_and_m1`!).

All results use strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FinalSpecCorollaries

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

lemma swarmV5FinalM3_sym_avoid_obs
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ) :
    Disjoint (Set.range (m2.sym k).sphere.framing) (stage3WhitneyObstacle P fb.B.S3.S.F') :=
  (m2.sym_avoid_bodyObs k).mono_right (fun _ h => Or.inl (Or.inl h))

lemma swarmV5FinalM3_sym_avoid_orig_body_punc
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) :
    Disjoint (Set.range (m2.sym k).sphere.framing)
      ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) :=
  (m2.sym_avoid_bodyObs k).mono_right (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩))

lemma swarmV5FinalM3_sym_lf
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) :
    LocallyFinite fun k => Set.range (m2.sym k).sphere.framing :=
  pre.env_lf.subset m2.sym_framing_sub_env

lemma swarmV5FinalM3_sym_small_doubleFine
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ) :
    HasControlDiameter r
      (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
      (Set.range (m2.sym k).sphere.framing) :=
  (pre.env_small_doubleFine k).mono (m2.sym_framing_sub_env k)

lemma swarmV5FinalM3_sym_small
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ) :
    HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range (m2.sym k).sphere.framing) :=
  (pre.env_small k).mono (m2.sym_framing_sub_env k)

/-- Zero triple points `U ∩ W' ∩ sym`: since `m2.sym m` only meets `m2.W' l` when `m = l` at
`pre.sym_q m`, and `pre.U_cap_avoid_sym_q` rules out `U k b x = pre.sym_q m`, no `U ∩ W'` hit
can lie on any `(m2.sym m).sphere.core`. -/
lemma swarmV5FinalM3_cap_avoid_sym_W'_inter
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l m : fb.B.S3.S.κ) (b : Bool)
    (x y : ClosedD2) (u : SphereS2)
    (hUW : swarmV5FinalUCore fb k b x = (m2.W' l).core y)
    (hUS : swarmV5FinalUCore fb k b x = (m2.sym m).sphere.core u) : False := by
  by_cases hml : m = l
  · subst hml
    obtain ⟨x₀, hx₀_eq, _, hx₀_uniq⟩ := m2.sym_hit_unique m
    obtain ⟨_, rfl⟩ := hx₀_uniq u y (hUS.symm.trans hUW)
    exact pre.U_cap_avoid_sym_q k m b x (hUW.trans hx₀_eq)
  · exact Set.disjoint_left.mp (m2.sym_off_diag m l hml)
      ((m2.sym m).sphere.range_core_subset ⟨u, rfl⟩)
      ⟨y, hUW.symm.trans hUS⟩

lemma swarmV5FinalM3_isCompact_closedEnvelope
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb) (l : fb.B.S3.S.κ) :
    IsCompact (pre.closedEnvelope l) :=
  ((isCompact_range (pre.MA_par l).framing.continuous).union
    (isCompact_range (pre.MB_par l).framing.continuous)).union
    ((isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par l) (pre.hR_par l)).smooth_on.continuousOn.mono
        (Metric.closedBall_subset_ball (by norm_num))))

lemma swarmV5FinalM3_isCompact_WEnv
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) :
    IsCompact (Set.range (m2.W' l).framing ∪ pre.closedEnvelope l) :=
  (isCompact_range (m2.W' l).framing.continuous).union (swarmV5FinalM3_isCompact_closedEnvelope pre l)

lemma swarmV5FinalM3_locallyFinite_WEnv
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) :
    LocallyFinite (fun l => Set.range (m2.W' l).framing ∪ pre.closedEnvelope l) := fun z => by
  obtain ⟨V₁, hV₁, hF₁⟩ := m2.hW'_lf z
  obtain ⟨V₂, hV₂, hF₂⟩ := pre.env_lf z
  refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, (hF₁.union hF₂).subset ?_⟩
  rintro l ⟨y, hyW | hyE, hy1, hy2⟩
  · exact Or.inl ⟨y, hyW, hy1⟩
  · exact Or.inr ⟨y, hyE, hy2⟩

lemma swarmV5FinalM3_open_disj_bdy
    {fb : SwarmV5FinalBase η_fill P A} (k : fb.B.S3.S.κ) (b : Bool)
    (D : CInfFramedDisc (preparedWeakenBoundary
      (if b then (fb.B.S3.pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
       else (fb.B.S3.pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (added : Set M)
    (hcases : ∀ p : StandardHandle,
      D.framing p = fb.B.S3.pkg.rawMeridianFraming k b p ∨ D.framing p ∈ added)
    (hadd_out : Disjoint added
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) :
    Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range (if b then ((fb.B.S3.pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)).map
        else ((fb.B.S3.pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)).map)) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hq⟩
  have hq_norm : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hp_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
  have hq_mer : fb.B.S3.pkg.rawMeridianFraming k b q.1 = D.framing p := by
    cases b
    · exact ((fb.B.S3.pkg.lift k).meridianA.agrees_boundary q).trans hq
    · exact ((fb.B.S3.pkg.lift k).meridianB.agrees_boundary q).trans hq
  rcases hcases p with hraw | hadd
  · have hpq : p = q.1 := by
      cases b
      · exact fb.B.S3.pkg.meridianA_framing_injective k (hraw.symm.trans hq_mer.symm)
      · exact fb.B.S3.pkg.meridianB_framing_injective k (hraw.symm.trans hq_mer.symm)
    rw [hpq] at hp_lt; linarith
  · exact Set.disjoint_left.mp hadd_out hadd
      ⟨q.1, show (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ by linarith, hq_mer⟩

def swarmV5FinalM3LiftCap {Obs : Set M} {hKObs : K ⊆ Obs} {b : FramedDiskBoundary M Obs}
    (D : CInfFramedDisc (preparedWeakenBoundary b hKObs))
    (hclear : Disjoint (Set.range D.framing) Obs)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hopen : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range b.map)) :
    SmoothCap4D b where
  disc := swarmW04CReobstacle D b (fun _ => rfl) hclear
  bij_fderiv := hbij
  open_disj_bdy := hopen

/-- Every intersection between two (or the same) intermediate tubed caps of `fb.U` lies strictly
in `{‖x‖ < 1 / 2} × {‖y‖ < 1 / 2}`. -/
lemma swarmV5FinalM3_U_inter_lt_half
    (fb : SwarmV5FinalBase η_fill P A)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hHit : swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb l b' y) :
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2 := by
  have hone : ∀ (k₁ l₁ : fb.B.S3.S.κ) (b₁ b₂ : Bool) (x₁ y₁ : ClosedD2),
      (k₁, b₁, x₁) ≠ (l₁, b₂, y₁) →
      swarmV5FinalUCore fb k₁ b₁ x₁ = swarmV5FinalUCore fb l₁ b₂ y₁ →
      ‖(x₁ : Euc 2)‖ < 1 / 2 := by
    intro k₁ l₁ b₁ b₂ x₁ y₁ hne₁ hHit₁
    by_contra hge; push Not at hge
    let p₀ : StandardHandle := (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    let q₀ : StandardHandle := (y₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hx_raw : swarmV5FinalUCore fb k₁ b₁ x₁ = fb.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
      cases b₁
      · exact fb.U.meridianA_tubed_outer_eq k₁ p₀ hge
      · exact fb.U.meridianB_tubed_outer_eq k₁ p₀ hge
    have hq_fr : (if b₂ then (fb.U.meridianB_tubed l₁).framing else (fb.U.meridianA_tubed l₁).framing) q₀ =
        fb.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
      have h1 : (if b₂ then (fb.U.meridianB_tubed l₁).framing else (fb.U.meridianA_tubed l₁).framing) q₀ =
          swarmV5FinalUCore fb l₁ b₂ y₁ := by cases b₂ <;> rfl
      rw [h1, ← hHit₁, hx_raw]
    rcases fb.U.cap_cases l₁ b₂ q₀ with hraw | hadd
    · rw [hq_fr] at hraw
      by_cases hk : k₁ = l₁
      · subst hk
        by_cases hb : b₁ = b₂
        · subst hb
          have hpq : p₀ = q₀ := by
            cases b₁
            · exact fb.B.S3.pkg.meridianA_framing_injective k₁ hraw
            · exact fb.B.S3.pkg.meridianB_framing_injective k₁ hraw
          exact hne₁ (by have hx : x₁ = y₁ := congrArg Prod.fst hpq; subst hx; rfl)
        · cases b₁ <;> cases b₂
          · exact hb rfl
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨p₀, rfl⟩ ⟨q₀, hraw.symm⟩
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨q₀, hraw.symm⟩ ⟨p₀, rfl⟩
          · exact hb rfl
      · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hk)
          (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k₁ b₁ ⟨p₀, rfl⟩)
          (hraw ▸ fb.B.S3.pkg.rawMeridianFraming_subset_imgBall l₁ b₂ ⟨q₀, rfl⟩)
    · rw [hq_fr] at hadd
      exact Set.disjoint_left.mp (fb.U.added_outer_meridian l₁ k₁ b₂ b₁) hadd ⟨p₀, hge, rfl⟩
  exact ⟨hone k l b b' x y hne hHit, hone l k b' b y x hne.symm hHit.symm⟩

lemma swarmV5FinalM3_U_dp_mem_segSet
    (fb : SwarmV5FinalBase η_fill P A)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hHit : swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb l b' y) :
    x ∈ swarmV5FinalUSegSet fb k b := by
  by_cases hkb : (k, b) = (l, b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
    have hxy : x ≠ y := fun h => hne (by subst h; rfl)
    right
    exact Set.mem_iUnion.mpr ⟨⟨(x, y), hxy, hHit⟩, Or.inl (swarmV5Seal_mem_closedSeg_left _ _)⟩
  · left; left
    exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hkb,
      Set.mem_iUnion.mpr ⟨⟨(x, y), hHit⟩, swarmV5Seal_mem_closedSeg_left _ _⟩⟩⟩⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmV5FinalM3_locallyFinite_finite_inter_compact {α : Type*}
    {f : α → Set M} (hf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (C ∩ f i).Nonempty}.Finite := by
  classical
  have hcov : ∀ x ∈ C, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : α | (U ∩ f i).Nonempty}.Finite := by
    intro x _
    obtain ⟨U, hU_nhds, hU_fin⟩ := hf x
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ⟨V, hVo, hxV, hU_fin.subset fun i hi =>
      Set.Nonempty.mono (s := V ∩ f i) (t := f i ∩ U) (fun z hz => ⟨hz.2, hVU hz.1⟩) hi⟩
  choose U hVo hxU hUfin using fun x : C => hcov x.1 x.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => U x) (fun x => hVo x)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyC, hyf⟩
  obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.mp (hs hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxs, y, hyU, hyf⟩

set_option maxHeartbeats 800000 in
/-- `swarmV5FinalUSegSet fb k b` is compact (finite union of compact closed line segments). -/
theorem swarmV5FinalM3_isCompact_USegSet
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    IsCompact (swarmV5FinalUSegSet fb k b) := by
  classical
  let capDisc (i : fb.B.S3.S.κ) (c : Bool) :
      CInfFramedDisc (preparedWeakenBoundary
        (if c then (fb.B.S3.pkg.lift i).model.toThickened.basisB
            ((0 : Fin 1).cast (fb.B.S3.pkg.lift i).genus_one.symm)
         else (fb.B.S3.pkg.lift i).model.toThickened.basisA
            ((0 : Fin 1).cast (fb.B.S3.pkg.lift i).genus_one.symm))
        (swarmW05_K_subset_obstacle fb.B.S3.S)) := by
    cases c
    · exact fb.U.meridianA_tubed i
    · exact fb.U.meridianB_tubed i
  have hcap_bij : ∀ i c (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((capDisc i c).extMap (handleToEuc4 p)) ∘ (capDisc i c).extMap)
        (handleToEuc4 p)) := fun i c => by
    cases c; exact fb.U.meridianA_tubed_bij i; exact fb.U.meridianB_tubed_bij i
  have hcap_core : ∀ i c, (capDisc i c).core = swarmV5FinalUCore fb i c := fun i c => by
    cases c <;> rfl
  have hcap_map : ∀ i c, discCoreMap4D (capDisc i c) =
      if c then discCoreMap4D (fb.U.meridianB_tubed i) else discCoreMap4D (fb.U.meridianA_tubed i) :=
    fun i c => by cases c <;> rfl
  have hC_cpt : IsCompact (Set.range (swarmV5FinalUCore fb k b)) :=
    isCompact_range (swarmV5FinalUCore fb k b).continuous
  let L_hit : Set fb.B.S3.S.κ :=
    {l | (Set.range (swarmV5FinalUCore fb k b) ∩
      ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed l).framing ∪
        Set.range (fb.U.meridianB_tubed l).framing)).Nonempty}
  have hL_fin : L_hit.Finite :=
    swarmV5FinalM3_locallyFinite_finite_inter_compact fb.U.transverse_lf hC_cpt
  have hsub_tr : ∀ l c, Set.range (swarmV5FinalUCore fb l c) ⊆
      (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed l).framing ∪
        Set.range (fb.U.meridianB_tubed l).framing := by
    rintro l c _ ⟨x, rfl⟩; cases c
    · exact Or.inl (Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hDist_fin : ∀ l b' (hne : (k, b) ≠ (l, b')),
      {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}.Finite := by
    intro l b' hne
    have hres := disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
      (capDisc k b) (hcap_bij k b) (capDisc l b')
      (fun x y hEq => by
        rw [hcap_core, hcap_core] at hEq
        have h12 := swarmV5FinalM3_U_inter_lt_half fb
          (fun h => hne (by injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)) hEq
        exact ⟨by linarith [h12.1], by linarith [h12.2]⟩)
      (fun x y hEq => by
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr ?_
        rw [hcap_map, hcap_map]
        exact fb.U.cap_transverse k l b b' x y
          (fun h => hne (by injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)))
    simpa only [hcap_core] using hres.1
  have hSelf_fin :
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}.Finite := by
    have hres := disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant
      (capDisc k b) (hcap_bij k b)
      (fun x y hne hEq => by
        rw [hcap_core] at hEq
        have h12 := swarmV5FinalM3_U_inter_lt_half fb
          (fun h => hne (congrArg (fun z => z.2.2) h)) hEq
        exact ⟨by linarith [h12.1], by linarith [h12.2]⟩)
      (fun x y hne hEq => by
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr ?_
        rw [hcap_map]
        exact fb.U.cap_transverse k k b b x y (fun h => hne (congrArg (fun z => z.2.2) h)))
    simpa only [hcap_core] using hres.1
  have hC1 : IsCompact
      (⋃ (l : fb.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}),
        Set.range (closedD2SegPath p.1.1 (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1)) := by
    have hEq : (⋃ (l : fb.B.S3.S.κ) (b' : Bool) (hne : (k, b) ≠ (l, b'))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}),
        Set.range (closedD2SegPath p.1.1 (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1)) =
        ⋃ l ∈ L_hit, ⋃ (b' : Bool) (hne : (k, b) ≠ (l, b'))
          (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}),
          Set.range (closedD2SegPath p.1.1 (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1) := by
      ext x; constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨l, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨b', hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨hne, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨p, hxseg⟩
        have hl : l ∈ L_hit :=
          ⟨swarmV5FinalUCore fb k b p.1.1, ⟨p.1.1, rfl⟩, hsub_tr l b' ⟨p.1.2, p.2.symm⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨l, hl, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hne,
          Set.mem_iUnion.mpr ⟨p, hxseg⟩⟩⟩⟩
      · intro hx; rcases Set.mem_iUnion₂.mp hx with ⟨l, _, hx⟩; exact Set.mem_iUnion.mpr ⟨l, hx⟩
    rw [hEq]
    refine hL_fin.isCompact_biUnion fun l _ => isCompact_iUnion fun b' => isCompact_iUnion fun hne => ?_
    have _ : Finite {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2} :=
      (hDist_fin l b' hne).to_subtype
    exact isCompact_iUnion fun p => isCompact_range (closedD2SegPath _ _).continuous
  have hC2 : IsCompact
      (⋃ (l : fb.B.S3.S.κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}),
        Set.range (closedD2SegPath p.1.2 (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2)) := by
    have hEq : (⋃ (l : fb.B.S3.S.κ) (b' : Bool) (hne : (l, b') ≠ (k, b))
        (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}),
        Set.range (closedD2SegPath p.1.2 (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2)) =
        ⋃ l ∈ L_hit, ⋃ (b' : Bool) (hne : (l, b') ≠ (k, b))
          (p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}),
          Set.range (closedD2SegPath p.1.2 (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2) := by
      ext x; constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨l, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨b', hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨hne, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨p, hxseg⟩
        have hl : l ∈ L_hit :=
          ⟨swarmV5FinalUCore fb k b p.1.2, ⟨p.1.2, rfl⟩, hsub_tr l b' ⟨p.1.1, p.2⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨l, hl, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hne,
          Set.mem_iUnion.mpr ⟨p, hxseg⟩⟩⟩⟩
      · intro hx; rcases Set.mem_iUnion₂.mp hx with ⟨l, _, hx⟩; exact Set.mem_iUnion.mpr ⟨l, hx⟩
    rw [hEq]
    refine hL_fin.isCompact_biUnion fun l _ => isCompact_iUnion fun b' => isCompact_iUnion fun hne => ?_
    have hfinR : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2}.Finite :=
      ((hDist_fin l b' hne.symm).image Prod.swap).subset fun p hp => ⟨(p.2, p.1), hp.symm, rfl⟩
    have _ : Finite {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2} :=
      hfinR.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (closedD2SegPath _ _).continuous
  have hC3 : IsCompact
      (⋃ (p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}),
        Set.range (closedD2SegPath p.1.1 (Classical.choose (fb.U.self_pair_fill k b) p).1.1) ∪
        Set.range (closedD2SegPath p.1.2 (Classical.choose (fb.U.self_pair_fill k b) p).1.2)) := by
    have _ : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2} :=
      hSelf_fin.to_subtype
    exact isCompact_iUnion fun p =>
      (isCompact_range (closedD2SegPath _ _).continuous).union
        (isCompact_range (closedD2SegPath _ _).continuous)
  exact (hC1.union hC2).union hC3

end FinalSpecCorollaries

/-! ## Section 2: Exact Minimal Named M3 Sublemmas & 30-Field Top-Down Assembly -/

section TopDownSkeleton

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- **Exact Minimal Named Geometric Sub-Lemmas for Final M3 (`SwarmV5FinalM3Sublemmas fb pre m2`)**:
Every field is directly consumed in the 30-field assembly of `SwarmV5TubedCapsPackage m2.S3'` on
`#66`'s frozen non-vacuous types `(fb, pre, m2)` (zero extra missing-input hypotheses):
- **M3.1 (Ambient framed piping data & clearances)**: `D_capA`, `D_capB`, `D_capA_bij`, `D_capB_bij`,
  `pipeSet`, `hitIdx`, `hitIdx_meets`, `D_cap_outer_eq`, `D_cap_cases`, `pipeSet_sub_W'`,
  `pipeSet_avoid_bodyPunc`, `pipeSet_avoid_collar`, `pipeSet_avoid_outer_meridian`.
- **M3.2 (Whitney-core clearance of piped caps)**: `cap_whitney_clear`.
- **M3.3 (Mutual & self transversality of piped caps)**: `cap_transverse`.
- **M3.4 (Signed algebraic triviality & `η_fill`-controlled Clause-6 filling discs avoiding
  `bodyObstacle_v4`)**: `distinct_pair_fill`, `self_pair_fill`. -/
structure SwarmV5FinalM3Sublemmas
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre) where
  -- M3.1: Smooth ambient framed piping of `fb.U` caps into parallel copies of `m2.sym l`
  D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisA
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisB
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capA_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capA k).extMap (handleToEuc4 p)) ∘ (D_capA k).extMap) (handleToEuc4 p))
  D_capB_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capB k).extMap (handleToEuc4 p)) ∘ (D_capB k).extMap) (handleToEuc4 p))
  pipeSet : fb.B.S3.S.κ → Bool → Set M
  hitIdx : fb.B.S3.S.κ → Bool → Set fb.B.S3.S.κ
  hitIdx_meets : ∀ k b l, l ∈ hitIdx k b →
    (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ∩
      Set.range (m2.W' l).framing).Nonempty
  D_cap_outer_eq : ∀ k (b : Bool) (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p
  D_cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p ∨
    (if b then (D_capB k).framing else (D_capA k).framing) p ∈
      pipeSet k b ∪ ⋃ l ∈ hitIdx k b, Set.range (m2.sym l).sphere.framing
  pipeSet_sub_W' : ∀ k b, pipeSet k b ⊆ ⋃ l ∈ hitIdx k b, Set.range (m2.W' l).framing
  pipeSet_avoid_bodyPunc : ∀ k b l, Disjoint (pipeSet k b)
    ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing)
  pipeSet_avoid_collar : ∀ k b l,
    Disjoint (pipeSet k b) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  pipeSet_avoid_outer_meridian : ∀ k b l b', Disjoint (pipeSet k b)
    (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  -- M3.2: Complete Whitney-core clearance of piped caps
  cap_whitney_clear : ∀ k (b : Bool),
    Disjoint (Set.range (if b then (D_capB k).framing else (D_capA k).framing))
      (⋃ l, Set.range (m2.W' l).core)
  -- M3.3: Mutual and self transversality stability of piped caps
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k))
      (if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)) x.1 y.1
  -- M3.4: Signed algebraic triviality & `η_fill`-controlled Clause-6 fillings avoiding `bodyObstacle_v4`
  distinct_pair_fill : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (D_capB k).core else (D_capA k).core
    let g : C(ClosedD2, M) := if b' then (D_capB l).core else (D_capA l).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k)
    let gMap : Euc 2 → M := if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  self_pair_fill : ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (D_capB k).core else (D_capA k).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k)
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))

/-- **Complete 30-Field Assembly of `SwarmV5TubedCapsPackage m2.S3'`** on `#66`'s frozen types
`(fb, pre, m2)` (25/30 fields derived directly from `(fb, pre, m2)` + M3.1; 5/30 passed through from
M3.2–M3.4). -/
def swarmV5FinalM3_build_tubedCapsPackage
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} (sub : SwarmV5FinalM3Sublemmas fb pre m2) :
    SwarmV5TubedCapsPackage m2.S3' := by
  let U_k (k : fb.B.S3.S.κ) : Set M :=
    (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.U.meridianA_tubed k).framing ∪ Set.range (fb.U.meridianB_tubed k).framing
  let WEnv (l : fb.B.S3.S.κ) : Set M := Set.range (m2.W' l).framing ∪ pre.closedEnvelope l
  let addedF (k : fb.B.S3.S.κ) (b : Bool) : Set M :=
    fb.U.added k b ∪ sub.pipeSet k b ∪ ⋃ l ∈ sub.hitIdx k b, Set.range (m2.sym l).sphere.framing
  have hCap_clear : ∀ k (b : Bool),
      Disjoint (Set.range (if b then (sub.D_capB k).framing else (sub.D_capA k).framing))
        (stage3WhitneyObstacle P fb.B.S3.S.F') := fun k b => by
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hobs; cases b
    · rcases sub.D_cap_cases k false p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_clear k) ⟨p, hU.symm⟩ hobs
      · obtain ⟨l, _, hW⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k false hP)
        exact Set.disjoint_left.mp (m2.W' l).disjoint_K hW hobs
      · obtain ⟨l, _, hSl⟩ := Set.mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_obs m2 l) hSl hobs
    · rcases sub.D_cap_cases k true p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_clear k) ⟨p, hU.symm⟩ hobs
      · obtain ⟨l, _, hW⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k true hP)
        exact Set.disjoint_left.mp (m2.W' l).disjoint_K hW hobs
      · obtain ⟨l, _, hSl⟩ := Set.mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_obs m2 l) hSl hobs
  have hCap_cases : ∀ k (b : Bool) (p : StandardHandle),
      (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) p =
        fb.B.S3.pkg.rawMeridianFraming k b p ∨
      (if b then (sub.D_capB k).framing else (sub.D_capA k).framing) p ∈ addedF k b := fun k b p => by
    rcases sub.D_cap_cases k b p with hU | (hP | hS)
    · rw [hU]; exact (fb.U.cap_cases k b p).imp_right fun h => Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inr hP))
    · exact Or.inr (Or.inr hS)
  have hAdd_outer : ∀ k l b b', Disjoint (addedF k b)
      (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    fun k l b b' =>
      ((fb.U.added_outer_meridian k l b b').union_left
        (sub.pipeSet_avoid_outer_meridian k b l b')).union_left
        (Set.disjoint_iUnion₂_left.mpr fun m _ => m2.sym_avoid_outer_meridian m l b')
  have hAdd_forBody : ∀ k l, k ≠ l → ∀ b,
      Disjoint (addedF k b) (fb.B.S3.pkg.lift l).model.toThickened.thickening :=
    fun k l hkl b =>
      ((fb.U.added_foreign_body k l hkl b).union_left
        ((sub.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_left)).union_left
        (Set.disjoint_iUnion₂_left.mpr fun m _ =>
          (swarmV5FinalM3_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_left)
  have hAdd_punc : ∀ k l b,
      Disjoint (addedF k b) (Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) :=
    fun k l b =>
      ((fb.U.added_puncture k l b).union_left
        ((sub.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_right)).union_left
        (Set.disjoint_iUnion₂_left.mpr fun m _ =>
          (swarmV5FinalM3_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_right)
  have hCap_collar : ∀ k l (b : Bool),
      Disjoint (Set.range (if b then (sub.D_capB k).framing else (sub.D_capA k).framing))
        (Set.range (fb.B.S3.S.outerCollar l).collarMap) := fun k l b => by
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hcol; cases b
    · rcases sub.D_cap_cases k false p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_collar_clear k l) ⟨p, hU.symm⟩ hcol
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_collar k false l) hP hcol
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (m2.sym_avoid_collar m l) hSm hcol
    · rcases sub.D_cap_cases k true p with hU | (hP | hS)
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_collar_clear k l) ⟨p, hU.symm⟩ hcol
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_collar k true l) hP hcol
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (m2.sym_avoid_collar m l) hSm hcol
  have hCap_int_core : ∀ k (b : Bool),
      Disjoint ((if b then (sub.D_capB k).core else (sub.D_capA k).core) ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (fb.B.S3.pkg.lift k).model.toThickened.coreSurface := fun k b => by
    rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hcore
    have hthick := (fb.B.S3.pkg.lift k).model.toThickened.coreSurface_subset hcore
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩); cases b
    · rcases sub.D_cap_cases k false p0 with hU | (hP | hS)
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_int_disj_core k) ⟨x, hx, hU.symm⟩ hcore
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_bodyPunc k false k) hP (Or.inl hthick)
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_orig_body_punc m2 m k) hSm (Or.inl hthick)
    · rcases sub.D_cap_cases k true p0 with hU | (hP | hS)
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_int_disj_core k) ⟨x, hx, hU.symm⟩ hcore
      · exact Set.disjoint_left.mp (sub.pipeSet_avoid_bodyPunc k true k) hP (Or.inl hthick)
      · obtain ⟨m, _, hSm⟩ := Set.mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_orig_body_punc m2 m k) hSm (Or.inl hthick)
  have hStar_sub : ∀ k, (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (sub.D_capA k).framing ∪ Set.range (sub.D_capB k).framing ⊆
      U_k k ∪ ⋃ l ∈ {l : fb.B.S3.S.κ | (U_k k ∩ WEnv l).Nonempty}, WEnv l := fun k y hy => by
    have hHit_mem : ∀ (b : Bool) (l : fb.B.S3.S.κ), l ∈ sub.hitIdx k b →
        (U_k k ∩ WEnv l).Nonempty := fun b l hl => by
      obtain ⟨z, hzU, hzW⟩ := sub.hitIdx_meets k b l hl
      refine ⟨z, ?_, Or.inl hzW⟩
      cases b; exact Or.inl (Or.inr hzU); exact Or.inr hzU
    rcases hy with (hB | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hB))
    · rcases sub.D_cap_cases k false p with hU | (hP | hS)
      · exact Or.inl (Or.inl (Or.inr ⟨p, hU.symm⟩))
      · obtain ⟨l, hl, hWl⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k false hP)
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem false l hl, Or.inl hWl⟩)
      · obtain ⟨l, hl, hSl⟩ := Set.mem_iUnion₂.mp hS
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem false l hl, Or.inr (m2.sym_framing_sub_env l hSl)⟩)
    · rcases sub.D_cap_cases k true p with hU | (hP | hS)
      · exact Or.inl (Or.inr ⟨p, hU.symm⟩)
      · obtain ⟨l, hl, hWl⟩ := Set.mem_iUnion₂.mp (sub.pipeSet_sub_W' k true hP)
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem true l hl, Or.inl hWl⟩)
      · obtain ⟨l, hl, hSl⟩ := Set.mem_iUnion₂.mp hS
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hHit_mem true l hl, Or.inr (m2.sym_framing_sub_env l hSl)⟩)
  exact {
    capA := fun k => swarmV5FinalM3LiftCap (sub.D_capA k) (hCap_clear k false) (sub.D_capA_bij k)
      (swarmV5FinalM3_open_disj_bdy k false (sub.D_capA k) (addedF k false)
        (hCap_cases k false) (hAdd_outer k k false false))
    capB := fun k => swarmV5FinalM3LiftCap (sub.D_capB k) (hCap_clear k true) (sub.D_capB_bij k)
      (swarmV5FinalM3_open_disj_bdy k true (sub.D_capB k) (addedF k true)
        (hCap_cases k true) (hAdd_outer k k true true))
    capA_int_disj_core := fun k => hCap_int_core k false
    capB_int_disj_core := fun k => hCap_int_core k true
    transverse_small := fun k =>
      (swarmW13_hasControlDiameter_starUnion3 (fb.U_small_fine k)
        (fun l _ => m2.hW'_env_small_fine l)).mono (hStar_sub k)
    transverse_lf :=
      (swarmW13_locallyFinite_starUnion fb.U.transverse_lf
        (swarmV5FinalM3_locallyFinite_WEnv m2) (swarmV5FinalM3_isCompact_WEnv m2)).subset hStar_sub
    meridianA_raw := fb.U.meridianA_raw
    meridianB_raw := fb.U.meridianB_raw
    meridianA_raw_core_eq := fb.U.meridianA_raw_core_eq
    meridianB_raw_core_eq := fb.U.meridianB_raw_core_eq
    meridianA_tubed := fb.U.meridianA_tubed
    meridianB_tubed := fb.U.meridianB_tubed
    meridianA_dual_tube := fun k =>
      ⟨fb.U.offA k, fb.U.gA k, fb.U.offA_ne k, fb.U.gA_core_rng k, fb.U.meridianA_dual_prep k⟩
    meridianB_dual_tube := fun k =>
      ⟨fb.U.offB k, fb.U.gB k, fb.U.offB_ne k, fb.U.gB_core_rng k, fb.U.meridianB_dual_prep k⟩
    meridianA_tubed_clear := fb.U.meridianA_tubed_clear
    meridianB_tubed_clear := fb.U.meridianB_tubed_clear
    capA_outer_eq := fun k p hp =>
      (sub.D_cap_outer_eq k false p hp).trans (fb.U.meridianA_tubed_outer_eq k p hp)
    capB_outer_eq := fun k p hp =>
      (sub.D_cap_outer_eq k true p hp).trans (fb.U.meridianB_tubed_outer_eq k p hp)
    added := addedF
    cap_cases := hCap_cases
    added_foreign_body := hAdd_forBody
    added_puncture := hAdd_punc
    added_outer_meridian := hAdd_outer
    capA_whitney_clear := fun k => sub.cap_whitney_clear k false
    capB_whitney_clear := fun k => sub.cap_whitney_clear k true
    capA_collar_clear := fun k l => hCap_collar k l false
    capB_collar_clear := fun k l => hCap_collar k l true
    cap_transverse := sub.cap_transverse
    distinct_pair_fill := sub.distinct_pair_fill
    self_pair_fill := sub.self_pair_fill
  }

/-- Gateable Prop-level bundle of the exact minimal named geometric sublemmas for Final M3. -/
def SwarmV5FinalM3SublemmasHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre),
    Nonempty (SwarmV5FinalM3Sublemmas fb pre m2)

/-- **Phase-1 Flagship Floor Theorem #1 (`swarmV5FinalM3_of_sublemmas`)**:
Reduces literal `SwarmV5FinalM3Hyp` on `#66`'s frozen types (`(fb, pre)` inhabited unconditionally
by `swarmV5Final_exists_base_and_m1`) to the minimal named geometric piping/cancellation sublemmas
`SwarmV5FinalM3Sublemmas fb pre m2`, discharging all 30 fields of `SwarmV5TubedCapsPackage m2.S3'`. -/
theorem swarmV5FinalM3_of_sublemmas
    (hSub : SwarmV5FinalM3SublemmasHyp) :
    SwarmV5FinalM3Hyp := by
  intro η_fill M _ _ _ _ r K ι P A fb pre m2
  obtain ⟨sub⟩ := hSub η_fill P A fb pre m2
  exact ⟨swarmV5FinalM3_build_tubedCapsPackage sub⟩

/-- **Phase-1 Flagship Floor Theorem #2 (`swarmV5FinalM3_m4_of_M2_and_sublemmas`)**:
Direct M4 composition into literal `P1AWhitneyCompletionHyp_v5_canon` with BASE and M1 already
discharged unconditionally by `swarmV5Final_exists_base_and_m1`! -/
theorem swarmV5FinalM3_m4_of_M2_and_sublemmas
    (hM2 : SwarmV5FinalM2Hyp)
    (hSub : SwarmV5FinalM3SublemmasHyp) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3 hM2 (swarmV5FinalM3_of_sublemmas hSub)

end TopDownSkeleton

#print axioms swarmV5FinalM3_of_sublemmas
#print axioms swarmV5FinalM3_m4_of_M2_and_sublemmas

end Poincare4DModern.Core
