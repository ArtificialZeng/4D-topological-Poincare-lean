import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C1_FinalM2SeamAuditAndStability4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C2a_FinalM1ExtraWitness4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C2b_SingleHitBall2Finish4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_02_Step0CleanW4D

/-!
# AGY #20 v5 — Frontier #2 Final M2 Stage 1 Multi-Sphere Ribbon Push-Off (`Part6C2_FinalM2Stage1Push4D`)

Given ANY `(fb : SwarmV5FinalBase η_fill P A, pre : SwarmV5FinalM1Pre fb, extra : SwarmW09CFinalM1Extra fb pre)`:
1. Runs compiled Step 0 (`SwarmV5FinalM2_02_Step0CleanW4D.swarmV5FinalM2_exists_step0CleanW`)
   using `extra.W_avoid_neck0`, yielding `W_s0 l` transverse to `MA_par / MB_par` and fixing
   `V_fix₀ l ⊇ swarmV5FinalM2KChart fb l` + `{bandStart l ≤ ‖p.1‖}`.
2. Builds the Stage 1 local setup on `W_s0` with `p6c2CoreEnv` (`MA_par ∪ MB_par ∪ C_par '' swarmW09CSymCoreUnivBox`)
   and computes the Stage 1 per-sphere upper bound `ε_req k > 0`.
3. Feeds `ε_req` into `Part6C1.swarmW09C_exists_finalM2_epsStab`, obtaining
   `stab : SwarmW09CFinalM2EpsStab fb pre` with `ε_sym k := stab.ε_max k ≤ ε_req k` so that ONE
   uniform `ε_sym` simultaneously satisfies Stage 1 ribbon push-off AND `03B1` M3 2-parameter
   constant-offset stability!
4. Calls `pre.build_sym ε_sym` to construct `symFam : SwarmV5FinalSymSphereFamily ...`, runs
   `Part6C2b.swarmW09C_singleHit_finish{A,B}_ball2` at every hit `(l, h)`, and glues via
   `swarmW13_thin_disc_in_balls` + `swarmW13_piecewise_diffeo_disc` to build
   `SwarmW09CStage1Push fb pre` preserving an open neighborhood `V_fix l ⊇ swarmV5FinalM2KChart fb l`
   (protecting `x_q l`, `pre.x_sym l`, and `swarmV5SealBodyModelDisc`!), `{bandStart l ≤ ‖p.1‖}`,
   `hW₁_env_small_fine`, `hW₁_chart_core_disj`, and ALL collar/body/puncture/outer-meridian clearances.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FinalM2Stage1Push

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact neck domain on `SphereS2` where `1/64 ≤ symRadSqB ∧ 1/64 ≤ symRadSqA`. -/
private abbrev p6c2SymNeckDom : Set SphereS2 :=
  {q : SphereS2 | 1 / 64 ≤ symRadSqB q.1 ∧ 1 / 64 ≤ symRadSqA q.1}

private lemma p6c2_isCompact_symNeckDom : IsCompact p6c2SymNeckDom := by
  have hS : IsCompact (Set.univ : Set SphereS2) :=
    isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)
  have hcl : IsClosed p6c2SymNeckDom :=
    (isClosed_le continuous_const (contDiff_symRadSqB.continuous.comp continuous_subtype_val)).inter
      (isClosed_le continuous_const (contDiff_symRadSqA.continuous.comp continuous_subtype_val))
  exact hS.of_isClosed_subset hcl (Set.subset_univ _)

private abbrev p6c2CoreEnv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).core ∪ Set.range (pre.MB_par k).core ∪
    (pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox

private abbrev p6c2HitSuppEnv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing ∪
    (pre.C_par k).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ (symRibBoxB ∪ symRibBoxA))

private abbrev p6c2AvoidExtra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) (side : Bool) : Set M :=
  Set.range (swarmV5FinalM2ParDisc pre k (!side)).core ∪
  (⋃ k' ∈ {k' : fb.B.S3.S.κ | k' ≠ k}, p6c2CoreEnv pre k') ∪
  stage3WhitneyObstacle P fb.B.S3.S.F' ∪
  (⋃ m : fb.B.S3.S.κ, Set.range (fb.B.S3.S.outerCollar m).collarMap) ∪
  (⋃ m : fb.B.S3.S.κ, swarmV5FinalM2BodySet fb m) ∪
  (⋃ m : fb.B.S3.S.κ, ⋃ b : Bool,
    fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
  (⋃ m : fb.B.S3.S.κ,
    (fb.B.S3.S.whitney m).framing '' {p : StandardHandle | fb.B.S3.bandStart m ≤ ‖(p.1 : Euc 2)‖}) ∪
  {pre.sym_q k}

private abbrev p6c2AvoidInt
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) (side : Bool) : Set M :=
  (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) ∪
    p6c2AvoidExtra fb pre k side

private lemma p6c2_symRibBoxes_subset_univ :
    symRibBoxB ∪ symRibBoxA ⊆ swarmW09CSymRibUnivBox := by
  rintro z (⟨hn, h0, h2, _⟩ | ⟨hn, h2, h0, _⟩)
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inr ⟨by linarith, by linarith⟩⟩

private abbrev p6c2WeakenW
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ)
    (W : CInfFramedDisc (fb.B.S3.S.b_W l)) :
    CInfFramedDisc (swarmV5M2WeakenBdy (Set.subset_union_left.trans Set.subset_union_left :
      K ⊆ stage3WhitneyObstacle P fb.B.S3.S.F') (fb.B.S3.S.b_W l)) :=
  swarmV5M2WeakenDisc (Set.subset_union_left.trans Set.subset_union_left) W

/-- **Stage 1 Multi-Sphere Ribbon Push-Off Output (`SwarmW09CStage1Push fb pre`)**:
Carries `stab : SwarmW09CFinalM2EpsStab fb pre`, `symFam` built at `ε_sym := stab.ε_max`,
and globally `C^∞` everywhere-regular pushed Whitney discs `W₁ l` avoiding all `(symFam.sph k).sphere.core`
outside `(pre.x_sym k, symHitPole)` while preserving `V_fix l ⊇ swarmV5FinalM2KChart fb l` and
`{bandStart l ≤ ‖p.1‖}`, ready for Stage 2 fixed-compact cross-genericity + curve avoidance (`Part6C`). -/
structure SwarmW09CStage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) where
  stab : SwarmW09CFinalM2EpsStab fb pre
  ε_sym : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le_stab : ∀ k, ε_sym k ≤ stab.ε_max k
  hε_le64 : ∀ k, ε_sym k ≤ 1 / 64
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε_sym
  W₁ : ∀ l, CInfFramedDisc (fb.B.S3.S.b_W l)
  V_fix : fb.B.S3.S.κ → Set (Euc 2)
  hVf_open : ∀ l, IsOpen (V_fix l)
  hKc_sub : ∀ l, swarmV5FinalM2KChart fb l ⊆ V_fix l
  hVf_core : ∀ l (x : ClosedD2), x.1 ∈ V_fix l → (W₁ l).core x = (fb.B.S3.S.whitney l).core x
  hVf_map_open : ∀ l, ∀ u ∈ V_fix l ∩ OpenD2,
    discCoreMap4D (W₁ l) u = discCoreMap4D (fb.B.S3.S.whitney l) u
  hW₁_bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W₁ l).extMap (handleToEuc4 p)) ∘ (W₁ l).extMap) (handleToEuc4 p))
  hW₁_band_eq : ∀ l (p : StandardHandle), fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (W₁ l).framing p = (fb.B.S3.S.whitney l).framing p
  hW₁_rng_sub : ∀ l, Set.range (W₁ l).framing ⊆
    Set.range (fb.B.S3.S.whitney l).framing ∪
      ⋃ k ∈ {k : fb.B.S3.S.κ | (Set.range (fb.B.S3.S.whitney l).framing ∩ pre.closedEnvelope k).Nonempty},
        pre.closedEnvelope k
  hW₁_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W₁ l).framing ∪ pre.closedEnvelope l)
  hW₁_lf : LocallyFinite fun l => Set.range (W₁ l).framing
  hW₁_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
    (symFam.sph k).sphere.core u = (W₁ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole
  hW₁_sym_hit : ∀ k, (W₁ k).core (pre.x_sym k) = pre.sym_q k
  hW₁_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W₁ k))
    (swarmV5SphereCoreAt (symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  hW₁_central_collar : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W₁ l).core x ∉ (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf
  hW₁_foreign_collar : ∀ l m, l ≠ m →
    Disjoint (Set.range (W₁ l).core) (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  hW₁_own_bodyPunc : ∀ l (x : ClosedD2),
    (W₁ l).core x ∈ swarmV5FinalM2BodySet fb l →
    (W₁ l).core x = (fb.B.S3.S.whitney l).core x
  hW₁_own_body_no_dp : ∀ l (x y : ClosedD2),
    (W₁ l).core x ∈ swarmV5FinalM2BodySet fb l →
    (W₁ l).core y = (W₁ l).core x → y = x
  hW₁_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W₁ l).core) (swarmV5FinalM2BodySet fb k)
  hW₁_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W₁ l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W₁ l).core x ∉ (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW₁_outer_clear : ∀ k l, k ≠ l →
    Disjoint ((W₁ k).core '' {x : ClosedD2 | fb.B.S3.bandStart k ≤ ‖(x : Euc 2)‖})
      (Set.range (W₁ l).framing)
  hW₁_self_central : ∀ l (x y : ClosedD2), x ≠ y → (W₁ l).core x = (W₁ l).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart l ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart l ∧
    x.1 ∉ swarmV5FinalM2KChart fb l ∧ y.1 ∉ swarmV5FinalM2KChart fb l
  hW₁_chart_core_disj : ∀ l m (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    x.1 ∉ swarmV5FinalM2KChart fb l →
    (W₁ l).core x ∉ swarmV5FinalM2ChartWCore fb m

set_option maxHeartbeats 4800000 in
/-- **Main Stage 1 Multi-Sphere Ribbon Push-Off Theorem (`swarmW09C_exists_stage1Push`)**:
Unconditionally builds `SwarmW09CStage1Push fb pre` from `(fb, pre, extra)`, unifying
Step 0 (`SwarmV5FinalM2_02`), Stage 1 (`Part1E` + `Part6C2b`), and `03B1` stability (`Part6C1`). -/
theorem swarmW09C_exists_stage1Push
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (extra : SwarmW09CFinalM1Extra fb pre) :
    Nonempty (SwarmW09CStage1Push fb pre) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := fb.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := fb.B.S3.S.whitney
  let bS : κ → ℝ := fb.B.S3.bandStart
  -- 0. Step 0 Clean Whitney Discs (`W₀ ↦ W_s0`)
  obtain ⟨s0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre extra.W_avoid_neck0
  let W_s0 : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := s0.W₁
  have hParCore_eq : ∀ k (s : Bool) (u : ClosedD2),
      (swarmV5FinalM2ParDisc pre k s).core u = (if s then (pre.MB_par k).core else (pre.MA_par k).core) u := by
    intro k s u; cases s <;> rfl
  have hParFraming_mem_env : ∀ (k : κ) (s : Bool) (p : StandardHandle),
      (swarmV5FinalM2ParDisc pre k s).framing p ∈ pre.closedEnvelope k := by
    intro k s p; cases s
    · exact Or.inl (Or.inl ⟨p, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, rfl⟩)
  -- Helper: `W_s0 l` agrees with `W₀ l` outside `{‖x‖ < bS l ∧ x.1 ∉ KChart l}`
  have hWs0_eq_W0_of : ∀ (l : κ) (x : ClosedD2),
      (bS l ≤ ‖(x : Euc 2)‖ ∨ x.1 ∈ swarmV5FinalM2KChart fb l) →
      (W_s0 l).core x = (W₀ l).core x := fun l x hx => by
    rcases hx with hge | hK
    · exact s0.hband_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
    · exact s0.hVf_core l x (s0.hKc_sub l hK)
  -- Helper: `W_s0 l` hits `C_par k '' symNeckSet 0` ONLY at `(k, pre.x_sym k, symHitPole)`
  have hWs0_neck0 : ∀ (k l : κ) (x : ClosedD2) (q : SphereS2),
      1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
      (W_s0 l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
      l = k ∧ x = pre.x_sym k ∧ q = symHitPole := by
    intro k l x q hB hA hEq
    by_cases hReg : ‖(x : Euc 2)‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l
    · exfalso
      exact s0.hcl_avoid l x hReg.1 hReg.2
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, symCore 0 q.1, Or.inr ⟨q, ⟨hB, hA⟩, rfl⟩, hEq.symm⟩)))
    · have hx0 : (W_s0 l).core x = (W₀ l).core x := by
        apply hWs0_eq_W0_of l x
        by_cases hge : bS l ≤ ‖(x : Euc 2)‖
        · exact Or.inl hge
        · right; by_contra hnot; exact hReg ⟨lt_of_not_ge hge, hnot⟩
      exact extra.W_avoid_neck0 k l x q hB hA (hx0.symm.trans hEq)
  -- Compactness & closedness of envelopes and avoidance sets
  have hCpar_cl2_cpt : ∀ k : κ, IsCompact ((pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2) := fun k =>
    (isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
        (Metric.closedBall_subset_ball (by norm_num)))
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union (hCpar_cl2_cpt k)
  have hCoreEnv_sub : ∀ k, p6c2CoreEnv pre k ⊆ pre.closedEnvelope k := fun k => by
    refine Set.union_subset_union ?_ (Set.image_mono (fun z hz =>
      Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz)))
    exact Set.union_subset_union (pre.MA_par k).range_core_subset (pre.MB_par k).range_core_subset
  have hCoreEnv_cl : ∀ k, IsClosed (p6c2CoreEnv pre k) := fun k => by
    have hbox_cpt : IsCompact ((pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox) :=
      swarmW09C_isCompact_symCoreUnivBox.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmW09C_symCoreUnivBox_subset_ball2 hz)))
    exact (((isCompact_range (pre.MA_par k).core.continuous).union
      (isCompact_range (pre.MB_par k).core.continuous)).union hbox_cpt).isClosed
  have hCoreEnv_lf : LocallyFinite (p6c2CoreEnv pre) := pre.env_lf.subset hCoreEnv_sub
  have hObs_cl : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') := by
    refine P.isClosed_K_union_bdy.union ?_
    exact (fb.B.hF_lf.subset fun i => (fb.B.S3.S.F' i).range_core_subset).isClosed_iUnion
      fun i => (isCompact_range (fb.B.S3.S.F' i).core.continuous).isClosed
  have hColAll_cl : IsClosed (⋃ m : κ, Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact fb.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBodyPuncAll_cl : IsClosed (⋃ m : κ, swarmV5FinalM2BodySet fb m) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fun m => fb.B.S3.pkg.body_and_puncture_subset_imgBall m).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have hOuterMerAll_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool,
        fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
      refine fb.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => ?_
      rintro _ ⟨p, hp, rfl⟩
      cases b
      · left; right; exact ⟨p, fb.U.meridianA_tubed_outer_eq m p hp⟩
      · right; exact ⟨p, fb.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun b => by
      have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
      cases b
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have hWBandAll_cl : IsClosed (⋃ m : κ, (W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖}) :=
    (fb.B.S3.S.whitney_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (W₀ m).framing.continuous).isClosed
  have hcp_cl2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hsymq_mem_coreUniv : ∀ k : κ, pre.sym_q k ∈ (pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox :=
    fun k => ⟨DiffTop.cliffordParam 1 (0, 0), swarmW09C_symNeckSet0_subset_coreUniv cliffordParam_mem_symNeckSet0, rfl⟩
  have hsymq_mem_cl2 : ∀ k : κ, pre.sym_q k ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
    fun k => ⟨DiffTop.cliffordParam 1 (0, 0), hcp_cl2, rfl⟩
  have hsymq_not_M : ∀ k l (side : Bool) (u : ClosedD2),
      pre.sym_q k ≠ (swarmV5FinalM2ParDisc pre l side).core u := by
    intro k l side u hEq
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · rw [hParCore_eq] at hEq
        exact extra.M_int_avoid_neck0 k side u hu (hEq ▸ ⟨DiffTop.cliffordParam 1 (0, 0),
          cliffordParam_mem_symNeckSet0, rfl⟩)
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hcp_b4 : DiffTop.cliffordParam 1 (0, 0) ∈ oc.dom :=
          Metric.closedBall_subset_ball (by norm_num) hcp_cl2
        cases side
        · have hcol : (pre.MA_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianA (pre.ηM_sym k) p0) :=
            pre.hMA_col k p0 (by linarith)
          rw [show (swarmV5FinalM2ParDisc pre k false).core u = (pre.MA_par k).core u from rfl, hcol] at hEq
          have hz := oc.injective hcp_b4 (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2 hEq
          exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).2.2 hz.symm
        · have hcol : (pre.MB_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianB (pre.ηM_sym k) p0) :=
            pre.hMB_col k p0 (by linarith)
          rw [show (swarmV5FinalM2ParDisc pre k true).core u = (pre.MB_par k).core u from rfl, hcol] at hEq
          have hz := oc.injective hcp_b4 (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1 hEq
          exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).1.2 hz.symm
    · refine Set.disjoint_left.mp (pre.M_par_avoid_foreign_model l k (Ne.symm hkl)) ?_ (hsymq_mem_coreUniv k)
      cases side
      · exact Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
      · exact Or.inr ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
  -- 1. Finite hit set `Hits l` on `W_s0 l`, pairwise-separated radii `r_sep l h` avoiding `KChart l`
  let Hits : κ → Set (κ × Bool × ClosedD2 × ClosedD2) := fun l =>
    {h | (W_s0 l).core h.2.2.1 = (swarmV5FinalM2ParDisc pre h.1 h.2.1).core h.2.2.2}
  have hHit_clean : ∀ l h, h ∈ Hits l →
      ‖(h.2.2.1 : Euc 2)‖ < bS l ∧ h.2.2.1.1 ∉ swarmV5FinalM2KChart fb l ∧
      ‖(h.2.2.2 : Euc 2)‖ < 1 / 2 ∧ h.2.2.2.1 ∉ pre.M_bad h.1 h.2.1 :=
    fun l ⟨k, s, x, u⟩ hMem => s0.hM_clean l k s x u hMem
  have hHit_x_inj : ∀ l h₁ h₂, h₁ ∈ Hits l → h₂ ∈ Hits l → h₁.2.2.1 = h₂.2.2.1 → h₁ = h₂ := by
    intro l ⟨k₁, s₁, x₁, u₁⟩ ⟨k₂, s₂, x₂, u₂⟩ h₁ h₂ hxEq
    dsimp only at hxEq; subst hxEq
    have h₁' : (W_s0 l).core x₁ = (if s₁ then (pre.MB_par k₁).core else (pre.MA_par k₁).core) u₁ :=
      h₁.trans (hParCore_eq k₁ s₁ u₁)
    have h₂' : (W_s0 l).core x₁ = (if s₂ then (pre.MB_par k₂).core else (pre.MA_par k₂).core) u₂ :=
      h₂.trans (hParCore_eq k₂ s₂ u₂)
    have hEqM := h₁'.symm.trans h₂'
    have hcl := (hHit_clean l _ h₁).2.2.2
    by_cases hks : (k₁, s₁) = (k₂, s₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hks
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · exact absurd (pre.M_self_dp_in_bad k₁ s₁ u₁ u₂ hu hEqM).1 hcl
    · exact absurd (pre.M_cross_in_bad k₁ k₂ s₁ s₂ u₁ u₂ hks hEqM) hcl
  have hHits_fin : ∀ l : κ, (Hits l).Finite := fun l => by
    let NearK : Set κ := {k : κ | (Set.range (W_s0 l).core ∩ pre.closedEnvelope k).Nonempty}
    have hNearK_fin : NearK.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf (isCompact_range (W_s0 l).core.continuous)
    have hPair_fin : ∀ (k : κ) (s : Bool),
        {p : ClosedD2 × ClosedD2 | (W_s0 l).core p.1 = (swarmV5FinalM2ParDisc pre k s).core p.2}.Finite := by
      intro k s
      have hint : ∀ x u : ClosedD2, (W_s0 l).core x = (swarmV5FinalM2ParDisc pre k s).core u →
          ‖(x : Euc 2)‖ < 1 ∧ ‖(u : Euc 2)‖ < 1 := fun x u hEq =>
        let hb := hHit_clean l (k, s, x, u) hEq
        ⟨hb.1.trans ((fb.B.S3.bandStart_lt_half l).trans (by norm_num)), hb.2.2.1.trans (by norm_num)⟩
      exact swarmV5M2_finite_transverse_disc_hits P.orient (W_s0 l) (swarmV5FinalM2ParDisc pre k s)
        (s0.hbij l) hint (s0.hM_tr l k s)
    refine (hNearK_fin.biUnion fun k _ => Set.finite_iUnion fun s => (hPair_fin k s).image
      (fun p : ClosedD2 × ClosedD2 => (k, s, p.1, p.2))).subset ?_
    rintro ⟨k, s, x, u⟩ hMem
    refine Set.mem_iUnion₂.mpr ⟨k, ⟨(W_s0 l).core x, ⟨x, rfl⟩, ?_⟩,
      Set.mem_iUnion.mpr ⟨s, ⟨(x, u), hMem, rfl⟩⟩⟩
    rw [hMem]; exact hParFraming_mem_env k s (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hSep_ex : ∀ l : κ, ∃ r_sep : Hits l → ℝ,
      (∀ h, 0 < r_sep h) ∧
      (∀ h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep h < bS l) ∧
      (∀ h, Disjoint (Metric.ball (h.1.2.2.1 : Euc 2) (r_sep h)) (swarmV5FinalM2KChart fb l)) ∧
      (∀ h₁ h₂ : Hits l, h₁ ≠ h₂ → r_sep h₁ + r_sep h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)) := by
    intro l
    have hKc_open : IsOpen (swarmV5FinalM2KChart fb l)ᶜ := (swarmV5FinalM2_KChart_closed fb l).isOpen_compl
    have hBall_kc : ∀ h : Hits l, ∃ r_kc : ℝ, 0 < r_kc ∧
        Metric.ball (h.1.2.2.1 : Euc 2) r_kc ⊆ (swarmV5FinalM2KChart fb l)ᶜ := fun h =>
      Metric.isOpen_iff.mp hKc_open _ (hHit_clean l h.1 h.2).2.1
    choose r_kc hr_kc_pos hr_kc_sub using hBall_kc
    let _ : Fintype (Hits l) := (hHits_fin l).fintype
    let F : Finset (Hits l) := Finset.univ
    let Dists : Finset ℝ :=
      ((F ×ˢ F).filter fun p => p.1 ≠ p.2).image (fun p => dist (p.1.1.2.2.1 : Euc 2) (p.2.1.2.2.1 : Euc 2)) ∪
      F.image (fun h => bS l - ‖(h.1.2.2.1 : Euc 2)‖) ∪
      F.image (fun h => r_kc h) ∪ {1 / 2}
    have hDists_ne : Dists.Nonempty := ⟨1 / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    have hDists_pos : ∀ d ∈ Dists, 0 < d := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd123 | hd4
      · rcases Finset.mem_union.mp hd123 with hd12 | hd3
        · rcases Finset.mem_union.mp hd12 with hd1 | hd2
          · obtain ⟨⟨h₁, h₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hd1
            have hne := (Finset.mem_filter.mp hmem).2
            exact dist_pos.mpr fun hx => hne (Subtype.ext (hHit_x_inj l h₁.1 h₂.1 h₁.2 h₂.2 (Subtype.ext hx)))
          · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hd2
            exact sub_pos.mpr (hHit_clean l h.1 h.2).1
        · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hd3
          exact hr_kc_pos h
      · rw [Finset.mem_singleton.mp hd4]; norm_num
    let δ : ℝ := (Dists.inf' hDists_ne id) / 4
    have hδ_pos : 0 < δ := by
      have : 0 < Dists.inf' hDists_ne id := (Finset.lt_inf'_iff hDists_ne).mpr hDists_pos
      dsimp only [δ]; linarith
    have hδ_le : ∀ d ∈ Dists, 4 * δ ≤ d := fun d hd => by
      have : Dists.inf' hDists_ne id ≤ d := Finset.inf'_le id hd
      dsimp only [δ]; linarith
    refine ⟨fun _ => δ, fun _ => hδ_pos, ?_, ?_, ?_⟩
    · intro h
      have hm : bS l - ‖(h.1.2.2.1 : Euc 2)‖ ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, rfl⟩)))
      linarith [hδ_le _ hm]
    · intro h
      have hm : r_kc h ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, rfl⟩))
      have hδ_rkc : δ ≤ r_kc h := by linarith [hδ_le _ hm]
      exact Set.disjoint_left.mpr fun u hu hK => hr_kc_sub h (Metric.ball_subset_ball hδ_rkc hu) hK
    · intro h₁ h₂ hne
      have hm : dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2) ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(h₁, h₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)))
      linarith [hδ_le _ hm]
  choose r_sep hr_sep_pos hr_sep_band hr_sep_kc hr_sep_pw using hSep_ex
  -- 2. Closed avoidance sets `p6c2AvoidExtra` & `p6c2AvoidInt`, and Stage 0–1 local data `D_hit`
  have hAvoidExtra_cl : ∀ k side, IsClosed (p6c2AvoidExtra fb pre k side) := fun k side => by
    have hOpp_cl : IsClosed (Set.range (swarmV5FinalM2ParDisc pre k (!side)).core) :=
      (isCompact_range (swarmV5FinalM2ParDisc pre k (!side)).core.continuous).isClosed
    have hFor_cl : IsClosed (⋃ k' ∈ {k' : κ | k' ≠ k}, p6c2CoreEnv pre k') := by
      have : (⋃ k' ∈ {k' : κ | k' ≠ k}, p6c2CoreEnv pre k') =
          ⋃ k' : {k' : κ // k' ≠ k}, p6c2CoreEnv pre k'.1 := by ext x; simp
      rw [this]; exact (hCoreEnv_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun k' => hCoreEnv_cl k'.1
    exact ((((((hOpp_cl.union hFor_cl).union hObs_cl).union hColAll_cl).union
      hBodyPuncAll_cl).union hOuterMerAll_cl).union hWBandAll_cl).union isClosed_singleton
  have hAvoidExtra_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ < 15 / 16),
      u ∉ pre.M_bad k side →
      (swarmV5FinalM2ParDisc pre k side).core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        p6c2AvoidExtra fb pre k side := by
    intro k side u hu hnot hIn
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hM_mem : (swarmV5FinalM2ParDisc pre k side).core uc ∈
        Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing := by
      cases side
      · exact Or.inl ((pre.MA_par k).range_core_subset ⟨uc, rfl⟩)
      · exact Or.inr ((pre.MB_par k).range_core_subset ⟨uc, rfl⟩)
    rcases hIn with ((((((hOpp | hFor) | hObs) | hCol) | hBP) | hMer) | hWB) | hSym
    · obtain ⟨a, ha⟩ := hOpp
      rw [hParCore_eq, hParCore_eq] at ha
      exact hnot (pre.M_cross_in_bad k k side (!side) uc a (by cases side <;> simp) ha.symm)
    · obtain ⟨k', hk', hk'm⟩ := Set.mem_iUnion₂.mp hFor
      rcases hk'm with (⟨a, ha⟩ | ⟨a, ha⟩) | hCh
      · rw [hParCore_eq] at ha
        exact hnot (pre.M_cross_in_bad k k' side false uc a (fun h => hk' (congrArg Prod.fst h).symm) ha.symm)
      · rw [hParCore_eq] at ha
        exact hnot (pre.M_cross_in_bad k k' side true uc a (fun h => hk' (congrArg Prod.fst h).symm) ha.symm)
      · exact Set.disjoint_left.mp (pre.M_par_avoid_foreign_model k k' (Ne.symm hk')) hM_mem hCh
    · exact Set.disjoint_left.mp (pre.M_par_avoid_obs k) hM_mem hObs
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (pre.M_par_avoid_collar k m) hM_mem hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hBP
      exact Set.disjoint_left.mp (pre.M_par_avoid_orig_body_punc k m) hM_mem hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hMer; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
      exact Set.disjoint_left.mp (pre.M_par_avoid_outer_meridian k m b) hM_mem hb
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hWB
      exact Set.disjoint_left.mp (pre.M_par_avoid_whitney_band k m) hM_mem hm
    · exact hsymq_not_M k k side uc hSym.symm
  have hAvoidInt_cl : ∀ k side, IsClosed (p6c2AvoidInt fb pre k side) := fun k side => by
    have hcpt : IsCompact (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) :=
      (isCompact_symRibBoxB.union isCompact_symRibBoxA).union (isCompact_symNeckSet 0)
    have hsub : symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0 ⊆ Metric.ball (0 : Euc4) 4 :=
      Set.union_subset (Set.union_subset symRibBoxB_subset_ball4 symRibBoxA_subset_ball4)
        (by rintro _ ⟨q, _, rfl⟩
            exact Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q))
    exact (hcpt.image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono hsub)).isClosed.union
        (hAvoidExtra_cl k side)
  have hAvoidInt_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ ≤ 1 / 2),
      u ∉ pre.M_bad k side →
      (swarmV5FinalM2ParDisc pre k side).core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        p6c2AvoidInt fb pre k side := by
    intro k side u hu hnot hIn
    rcases hIn with ⟨z, hz, hzEq⟩ | hEx
    · rw [hParCore_eq] at hzEq
      rcases hz with (hB | hA) | hN
      · exact pre.M_int_avoid_neck_rib k side (1 / 64) (by norm_num) le_rfl
          ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hu ⟨z, Or.inl (Or.inr hB), hzEq⟩
      · exact pre.M_int_avoid_neck_rib k side (1 / 64) (by norm_num) le_rfl
          ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hu ⟨z, Or.inr hA, hzEq⟩
      · exact extra.M_int_avoid_neck0 k side ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hu ⟨z, hN, hzEq⟩
    · exact hAvoidExtra_disj k side u (by linarith) hnot hEx
  have hStage01_ex : ∀ (l : κ) (h : Hits l),
      ∃ D : SwarmW13SingleHitStage01 (p6c2WeakenW fb l (W_s0 l)) (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1)
          h.1.2.2.1.1 h.1.2.2.2.1 (bS l),
        D.r_h ≤ r_sep l h / 3 ∧
        Disjoint D.Supp01 (p6c2AvoidExtra fb pre h.1.1 h.1.2.1) ∧
        Disjoint
          ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (p6c2AvoidExtra fb pre h.1.1 h.1.2.1) ∧
        Disjoint ((W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ D.r_h})
          (p6c2AvoidInt fb pre h.1.1 h.1.2.1) ∧
        Disjoint
          ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (p6c2AvoidInt fb pre h.1.1 h.1.2.1) ∧
        (∀ u v : Euc 2, D.r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < D.r_h → ‖v‖ < 3 / 2 →
          (W_s0 l).extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ p6c2AvoidInt fb pre h.1.1 h.1.2.1) := by
    intro l ⟨⟨k, side, x, u⟩, hMem⟩
    have hcl := hHit_clean l (k, side, x, u) hMem
    have hR_le1 : bS l ≤ 1 := (fb.B.S3.bandStart_lt_half l).le.trans (by norm_num)
    have hseg_notF : ∀ t : ℝ, -(7 / 8 : ℝ) ≤ t → t ≤ -(1 / 2 : ℝ) →
        (WithLp.toLp 2 ![t, 0] : Euc 2) ∉ pre.M_bad k side := fun t htl hth hF => by
      have hlt := pre.M_bad_sub_half k side _ hF
      have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by rw [norm_sq_toLp2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]
    have hParBij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmV5FinalM2ParDisc pre k side).extMap (handleToEuc4 p)) ∘
          (swarmV5FinalM2ParDisc pre k side).extMap) (handleToEuc4 p)) := by
      cases side
      · exact pre.MA_par_bij k
      · exact pre.MB_par_bij k
    have hSelfBad : ∀ a b : ClosedD2, a ≠ b →
        (swarmV5FinalM2ParDisc pre k side).core a = (swarmV5FinalM2ParDisc pre k side).core b →
        a.1 ∈ pre.M_bad k side ∧ b.1 ∈ pre.M_bad k side := fun a b hab hEq => by
      rw [hParCore_eq, hParCore_eq] at hEq
      exact pre.M_self_dp_in_bad k side a b hab hEq
    obtain ⟨D, hrmax, hS, hCore, _, hWint, hMint, hAnn⟩ := swarmW13_exists_singleHit_stage01
      (p6c2WeakenW fb l (W_s0 l)) (swarmV5FinalM2ParDisc pre k side) (s0.hbij l) hParBij
      hcl.1 hR_le1 (hcl.2.2.1.trans (by norm_num))
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hMem)
      (s0.hM_tr l k side x u) (pre.M_bad_fin k side) hcl.2.2.2 hseg_notF hSelfBad
      (hAvoidExtra_cl k side) (hAvoidExtra_disj k side)
      (hAvoidInt_cl k side) (hAvoidInt_disj k side)
      (hAvoidInt_disj k side u.1 hcl.2.2.1.le hcl.2.2.2)
      (div_pos (hr_sep_pos l ⟨(k, side, x, u), hMem⟩) (by norm_num : (0 : ℝ) < 3))
    exact ⟨D, hrmax, hS, hCore, hWint, hMint, hAnn⟩
  choose D_hit hD_rmax hD_avExtra hD_coreExtra hD_avInt hD_mintInt hD_annInt using hStage01_ex
  -- 3. Stage 1 uniform `ε_req k > 0`, unified with `Part6C1.swarmW09C_exists_finalM2_epsStab`!
  have hEpsReq_ex : ∀ k : κ, ∃ ε_req : ℝ, 0 < ε_req ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_req →
        ε ≤ 1 / 64 ∧ ε ≤ pre.ηM_sym k / 2 ∧
        (∀ (l : κ) (h : Hits l), h.1.1 = k →
          4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
          Disjoint ((W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
            ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
          Disjoint ((W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
            ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing ''
              {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
          Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
            ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
          Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
            ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing ''
              {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
          Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
            ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
        Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
          ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
        Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
          ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
        Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
          ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
        Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})
          ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
        (∀ (l : κ) (h : Hits l), h.1.1 ≠ k →
          Disjoint ((D_hit l h).Supp01 ∪ (W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
            ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.C_par k).scaledEmbed '' symNeckSet ε)) ∧
        (∀ (l : κ),
          Disjoint ((W_s0 l).core '' {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
            ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.C_par k).scaledEmbed ''
               ((fun q : SphereS2 => symCore ε q.1) '' (p6c2SymNeckDom ∩ swarmV5M2SymPoleOpenNbhdᶜ)))) := by
    intro k
    have hdiv_le : ∀ {ε ρ : ℝ}, ε ≤ pre.ηM_sym k * ρ → ε / pre.ηM_sym k ≤ ρ := fun h =>
      (div_le_iff₀ (pre.hηM_pos k)).mpr (by rw [mul_comm]; exact h)
    have hWs0_lf : LocallyFinite fun l : κ => Set.range (W_s0 l).framing :=
      fb.B.S3.S.whitney_lf.subset s0.hsub
    let NearL : Set κ := {l : κ | (pre.closedEnvelope k ∩ Set.range (W_s0 l).framing).Nonempty}
    have hNearL_fin : NearL.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact hWs0_lf (hEnv_cpt k)
    let NearK' : Set κ := {k' : κ | (pre.closedEnvelope k ∩ pre.closedEnvelope k').Nonempty}
    have hNearK'_fin : NearK'.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf (hEnv_cpt k)
    let RelL : Set κ := NearL ∪ ⋃ k' ∈ NearK', {l : κ | (pre.closedEnvelope k' ∩ Set.range (W_s0 l).framing).Nonempty}
    have hRelL_fin : RelL.Finite := hNearL_fin.union
      (hNearK'_fin.biUnion fun k' _ =>
        swarmV5M2_locallyFinite_finite_inter_compact hWs0_lf (hEnv_cpt k'))
    have hRibB_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxB) :=
      (isCompact_symRibBoxB.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          symRibBoxB_subset_ball4)).isClosed
    have hRibA_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxA) :=
      (isCompact_symRibBoxA.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          symRibBoxA_subset_ball4)).isClosed
    have hHalf_cpt : IsCompact {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2} :=
      (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
    obtain ⟨ρ_b1, hρb1_pos, _, hρb1⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
      hHalf_cpt hRibB_cl fun u hu ⟨z, hz, hEq⟩ =>
        pre.M_int_avoid_neck_rib k true (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
    obtain ⟨ρ_b2, hρb2_pos, _, hρb2⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MA_par k) hRibB_cl fun u ⟨z, hz, hEq⟩ => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k false (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MA_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianA (pre.ηM_sym k) p0) :=
          pre.hMA_col k p0 (by linarith)
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxB_subset_ball4 hz)
          (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2 hEq
        exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).2.1 (hzeq ▸ hz)
    obtain ⟨ρ_b3, hρb3_pos, _, hρb3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
      hHalf_cpt hRibA_cl fun u hu ⟨z, hz, hEq⟩ =>
        pre.M_int_avoid_neck_rib k false (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inr hz, hEq⟩
    obtain ⟨ρ_b4, hρb4_pos, _, hρb4⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MB_par k) hRibA_cl fun u ⟨z, hz, hEq⟩ => by
      by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
      · exact pre.M_int_avoid_neck_rib k true (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inr hz, hEq⟩
      · push Not at hu
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : (pre.MB_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianB (pre.ηM_sym k) p0) :=
          pre.hMB_col k p0 (by linarith)
        rw [hcol] at hEq
        let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
        have hzeq := oc.injective (symRibBoxA_subset_ball4 hz)
          (swarmV5M2_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1 hEq
        exact (swarmV5M2_symFlat_core_avoid_rib_pole (pre.ηM_sym k) u).1.1 (hzeq ▸ hz)
    let ε_b : ℝ := min (min (1 / 64) (pre.ηM_sym k / 2))
      (pre.ηM_sym k * min (min ρ_b1 ρ_b2) (min ρ_b3 ρ_b4))
    have hεb_pos : 0 < ε_b :=
      lt_min (lt_min (by norm_num) (half_pos (pre.hηM_pos k)))
        (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρb1_pos hρb2_pos) (lt_min hρb3_pos hρb4_pos)))
    have hεL_ex : ∀ l : κ, ∃ ε_l : ℝ, 0 < ε_l ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_l →
          (∀ h : Hits l, h.1.1 = k →
            4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
            Disjoint ((W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
              ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
            Disjoint ((W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
              ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing ''
                {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
            Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                  ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
              ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
            Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
              ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing ''
                {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
            Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
              ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
          (∀ h : Hits l, h.1.1 ≠ k →
            Disjoint ((D_hit l h).Supp01 ∪ (W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
              ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
               (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
               (pre.C_par k).scaledEmbed '' symNeckSet ε)) ∧
          Disjoint ((W_s0 l).core '' {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
            ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.C_par k).scaledEmbed ''
               ((fun q : SphereS2 => symCore ε q.1) '' (p6c2SymNeckDom ∩ swarmV5M2SymPoleOpenNbhdᶜ))) := by
      intro l
      let K_out_dom : Set ClosedD2 := {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖}
      have hKout_cl : IsClosed K_out_dom := by
        have : K_out_dom = ⋂ h : Hits l, {x : ClosedD2 | (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} := by
          ext x; simp [K_out_dom]
        rw [this]; exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hKout_img_cl : IsClosed ((W_s0 l).core '' K_out_dom) :=
        (hKout_cl.isCompact.image (W_s0 l).core.continuous).isClosed
      obtain ⟨ρ_dA, hρdA_pos, _, hρdA⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MA_par k) hKout_img_cl
        fun u ⟨x, hxOut, hxEq⟩ => by
          have hmem : (k, false, x, u) ∈ Hits l := hxEq
          have hle := hxOut ⟨(k, false, x, u), hmem⟩
          simp only [sub_self, norm_zero] at hle; linarith [(D_hit l ⟨(k, false, x, u), hmem⟩).r_h_pos]
      obtain ⟨ρ_dB, hρdB_pos, _, hρdB⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MB_par k) hKout_img_cl
        fun u ⟨x, hxOut, hxEq⟩ => by
          have hmem : (k, true, x, u) ∈ Hits l := hxEq
          have hle := hxOut ⟨(k, true, x, u), hmem⟩
          simp only [sub_self, norm_zero] at hle; linarith [(D_hit l ⟨(k, true, x, u), hmem⟩).r_h_pos]
      have hQout_cpt : IsCompact (p6c2SymNeckDom ∩ swarmV5M2SymPoleOpenNbhdᶜ) :=
        p6c2_isCompact_symNeckDom.inter_right isOpen_swarmV5M2SymPoleOpenNbhd.isClosed_compl
      obtain ⟨ε_dP, hεdP_pos, hεdP⟩ := swarmV5M2_exists_eps_avoid_symCore_on_compact
        (pre.C_par k) (pre.hR_par k) hQout_cpt hKout_img_cl (by
          rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨_, ⟨q, ⟨⟨hB, hA⟩, hqnot⟩, rfl⟩, hEq⟩
          have huniq := hWs0_neck0 k l x q hB hA hEq.symm
          exact hqnot (huniq.2.2 ▸ symHitPole_mem_swarmV5M2SymPoleOpenNbhd))
      have hPerHit : ∀ h : Hits l, ∃ ε_h : ℝ, 0 < ε_h ∧
          ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_h →
            (h.1.1 = k →
              4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
              Disjoint ((W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing ''
                  {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                    ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((swarmV5FinalM2ParDisc pre k (!h.1.2.1)).framing ''
                  {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((swarmV5FinalM2ParDisc pre k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
            (h.1.1 ≠ k →
              Disjoint ((D_hit l h).Supp01 ∪ (W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
                 (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
                 (pre.C_par k).scaledEmbed '' symNeckSet ε)) := by
        intro h
        let Wball : Set M := (W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h}
        have hWball_cl : IsClosed Wball :=
          ((isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
            (W_s0 l).core.continuous).isClosed
        by_cases hkEq : h.1.1 = k
        · let D := D_hit l h
          have hMcore_cl : IsClosed ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) := by
            have hdom : IsCompact {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} :=
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact
            exact (hdom.image (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing.continuous).isClosed
          have hMint_cl : IsClosed ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) := by
            have hdom : IsCompact {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube} :=
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
                  (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const))).isCompact
            exact (hdom.image (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing.continuous).isClosed
          obtain ⟨ε_n1, hεn1_pos, hεn1⟩ := swarmW13_exists_eps_avoid_neck (pre.C_par h.1.1) (pre.hR_par h.1.1) hWball_cl
            ((hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inr hz, hEq⟩)
          obtain ⟨ε_n2, hεn2_pos, hεn2⟩ := swarmW13_exists_eps_avoid_neck (pre.C_par h.1.1) (pre.hR_par h.1.1) hMint_cl
            ((hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inr hz, hEq⟩)
          have hW_disj_opp : ∀ u : ClosedD2, (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)).core u ∉ Wball := fun u hmem =>
            Set.disjoint_left.mp (hD_avInt l h) hmem
              (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩))))))))
          have hMcore_disj_opp : ∀ u : ClosedD2, (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)).core u ∉
              ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
                {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}) := fun u hmem =>
            Set.disjoint_left.mp (hD_coreExtra l h) hmem
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨u, rfl⟩)))))))
          have hOutDom_cpt : IsCompact {u : ClosedD2 | u.1 ∉ D.K_u_open} :=
            (D.K_u_open_isOpen.isClosed_compl.preimage continuous_subtype_val).isCompact
          obtain ⟨ρ_1, hρ1_pos, _, hρ1⟩ := swarmV5M2_disc_tube_avoid_closed_univ
            (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)) hWball_cl hW_disj_opp
          obtain ⟨ρ_2, hρ2_pos, _, hρ2⟩ := swarmV5M2_disc_tube_avoid_closed_univ
            (swarmV5FinalM2ParDisc pre h.1.1 (!h.1.2.1)) hMcore_cl hMcore_disj_opp
          obtain ⟨ρ_3, hρ3_pos, _, hρ3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1) hOutDom_cpt hMcore_cl
            (fun u hu hmem => Set.disjoint_left.mp D.core_out_disj hmem ⟨u, hu, rfl⟩)
          let ε_h : ℝ := min (min (min (pre.ηM_sym k * D.ρ_cap) (1 / 4) / 4) (min ε_n1 ε_n2))
            (pre.ηM_sym k * min (min ρ_1 ρ_2) ρ_3)
          have hεh_pos : 0 < ε_h :=
            lt_min (lt_min (div_pos (lt_min (mul_pos (pre.hηM_pos k) D.ρ_cap_pos) (by norm_num)) (by norm_num))
              (lt_min hεn1_pos hεn2_pos)) (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρ1_pos hρ2_pos) hρ3_pos))
          refine ⟨ε_h, hεh_pos, fun {ε} hε0 hεle => ⟨fun _ => ?_, fun hne => absurd hkEq hne⟩⟩
          have hdiv1 : ε / pre.ηM_sym k ≤ ρ_1 := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
          have hdiv2 : ε / pre.ηM_sym k ≤ ρ_2 := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
          have hdiv3 : ε / pre.ηM_sym k ≤ ρ_3 := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
          have hcap : 4 * ε ≤ min (pre.ηM_sym k * D.ρ_cap) (1 / 4) := by
            have := hεle.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
          subst hkEq
          refine ⟨hcap,
            hεn1 ε hε0 (hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
            hρ1.symm.mono_right (Set.image_mono fun p hp => hp.trans hdiv1),
            hεn2 ε hε0 (hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))),
            hρ2.symm.mono_right (Set.image_mono fun p hp => hp.trans hdiv2),
            hρ3.symm.mono_right (Set.image_mono fun p hp =>
              And.intro (fun ho => hp.1 (D.K_u_open_sub_big ho)) (hp.2.trans hdiv3))⟩
        · have hUnion_cl : IsClosed ((D_hit l h).Supp01 ∪ Wball) := (D_hit l h).Supp01_cpt.isClosed.union hWball_cl
          have hUnion_disj_coreEnv : Disjoint ((D_hit l h).Supp01 ∪ Wball) (p6c2CoreEnv pre k) := by
            refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact (hD_avExtra l h).mono_right fun y hy =>
                Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, fun heq => hkEq heq.symm, hy⟩)))))))
            · exact (hD_avInt l h).mono_right fun y hy =>
                Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, fun heq => hkEq heq.symm, hy⟩))))))))
          obtain ⟨ρ_fA, hρfA_pos, _, hρfA⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MA_par k) hUnion_cl
            fun u hmem => Set.disjoint_left.mp hUnion_disj_coreEnv hmem (Or.inl (Or.inl ⟨u, rfl⟩))
          obtain ⟨ρ_fB, hρfB_pos, _, hρfB⟩ := swarmV5M2_disc_tube_avoid_closed_univ (pre.MB_par k) hUnion_cl
            fun u hmem => Set.disjoint_left.mp hUnion_disj_coreEnv hmem (Or.inl (Or.inr ⟨u, rfl⟩))
          obtain ⟨ε_fS, hεfS_pos, hεfS⟩ := swarmW13_exists_eps_avoid_neck
            (pre.C_par k) (pre.hR_par k) hUnion_cl (hUnion_disj_coreEnv.mono_right (by
              rintro _ ⟨z, hz, rfl⟩
              exact Or.inr ⟨z, swarmW09C_symNeckSet0_subset_coreUniv hz, rfl⟩))
          refine ⟨min ε_fS (pre.ηM_sym k * min ρ_fA ρ_fB),
            lt_min hεfS_pos (mul_pos (pre.hηM_pos k) (lt_min hρfA_pos hρfB_pos)),
            fun {ε} hε0 hεle => ⟨fun hEq => absurd hEq hkEq, fun _ => ?_⟩⟩
          have hdivA : ε / pre.ηM_sym k ≤ ρ_fA := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le))
          have hdivB : ε / pre.ηM_sym k ≤ ρ_fB := hdiv_le ((hεle.trans (min_le_right _ _)).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
          refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨
            hρfA.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivA),
            hρfB.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivB)⟩,
            hεfS ε hε0 (hεle.trans (min_le_left _ _))⟩
      choose ε_hit hεhit_pos hεhit_spec using hPerHit
      let _ : Fintype (Hits l) := (hHits_fin l).fintype
      let ε_d : ℝ := min ε_dP (pre.ηM_sym k * min ρ_dA ρ_dB)
      have hεd_pos : 0 < ε_d := lt_min hεdP_pos (mul_pos (pre.hηM_pos k) (lt_min hρdA_pos hρdB_pos))
      obtain ⟨hmin_pos, hmin_le_d, hmin_le_h⟩ := swarmV5M2_finset_fold_min_pos ε_d ε_hit hεd_pos hεhit_pos
      refine ⟨Finset.univ.fold min ε_d ε_hit, hmin_pos, fun {ε} hε0 hεle => ⟨
        fun h hk => (hεhit_spec h hε0 (hεle.trans (hmin_le_h h))).1 hk,
        fun h hk => (hεhit_spec h hε0 (hεle.trans (hmin_le_h h))).2 hk, ?_⟩⟩
      have hle_d : ε ≤ ε_d := hεle.trans hmin_le_d
      have hdivA : ε / pre.ηM_sym k ≤ ρ_dA := hdiv_le ((hle_d.trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (pre.hηM_pos k).le))
      have hdivB : ε / pre.ηM_sym k ≤ ρ_dB := hdiv_le ((hle_d.trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (pre.hηM_pos k).le))
      refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨
        hρdA.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivA),
        hρdB.symm.mono_right (Set.image_mono fun p hp => hp.trans hdivB)⟩,
        hεdP hε0 (hle_d.trans (min_le_left _ _))⟩
    choose ε_L hεL_pos hεL_spec using hεL_ex
    let _ : Fintype RelL := hRelL_fin.fintype
    obtain ⟨hmin_pos, hmin_le_b, hmin_le_L⟩ :=
      swarmV5M2_finset_fold_min_pos ε_b (fun l : RelL => ε_L l.1) hεb_pos (fun l => hεL_pos l.1)
    let ε_req : ℝ := Finset.univ.fold min ε_b (fun l : RelL => ε_L l.1)
    refine ⟨ε_req, hmin_pos, fun {ε} hε0 hεle => ?_⟩
    have hεle_b : ε ≤ ε_b := hεle.trans hmin_le_b
    have hεle64 : ε ≤ 1 / 64 := hεle_b.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hεleηM : ε ≤ pre.ηM_sym k / 2 := hεle_b.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hneck_sub_env : (pre.C_par k).scaledEmbed '' symNeckSet ε ⊆ pre.closedEnvelope k := by
      rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩
      exact Or.inr ⟨symCore ε q.1, swarmV5M2_symCore_mem_closedBall2 hε0.le (hεle64.trans (by norm_num)) q, rfl⟩
    have hsub_env : ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
        (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
        (pre.C_par k).scaledEmbed '' symNeckSet ε) ⊆ pre.closedEnvelope k := by
      rintro y ((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | hN)
      · exact Or.inl (Or.inl ⟨p, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
      · exact hneck_sub_env hN
    have hdivb1 : ε / pre.ηM_sym k ≤ ρ_b1 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
    have hdivb2 : ε / pre.ηM_sym k ≤ ρ_b2 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
    have hdivb3 : ε / pre.ηM_sym k ≤ ρ_b3 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (pre.hηM_pos k).le))
    have hdivb4 : ε / pre.ηM_sym k ≤ ρ_b4 := hdiv_le ((hεle_b.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (pre.hηM_pos k).le))
    refine ⟨hεle64, hεleηM, ?_,
      hρb1.mono_left (Set.image_mono fun p hp => And.intro hp.1 (hp.2.trans hdivb1)),
      hρb2.mono_left (Set.image_mono fun p hp => hp.trans hdivb2),
      hρb3.mono_left (Set.image_mono fun p hp => And.intro hp.1 (hp.2.trans hdivb3)),
      hρb4.mono_left (Set.image_mono fun p hp => hp.trans hdivb4), ?_, ?_⟩
    · intro l h hk
      have hlRel : l ∈ RelL := Or.inl ⟨(W_s0 l).core h.1.2.2.1, by
        have hEq : (W_s0 l).core h.1.2.2.1 = (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).core h.1.2.2.2 := h.2
        rw [hEq, hk]
        exact hParFraming_mem_env k h.1.2.1 (h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨(h.1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
      exact (hεL_spec l hε0 (hεle.trans (hmin_le_L ⟨l, hlRel⟩))).1 h hk
    · intro l h hk
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hε0 (hεle.trans (hmin_le_L ⟨l, hlRel⟩))).2.1 h hk
      · refine (Set.disjoint_union_left.mpr ⟨?_, ?_⟩).mono_right hsub_env
        · refine Set.disjoint_left.mpr fun y hy1 hy2 => hlRel (Or.inr (Set.mem_iUnion₂.mpr ⟨h.1.1, ?_, ?_⟩))
          · refine ⟨y, hy2, ?_⟩
            obtain ⟨p, _, hpEq⟩ := (D_hit l h).Supp01_sub hy1
            rw [← hpEq]; exact hParFraming_mem_env h.1.1 h.1.2.1 p
          · refine ⟨(W_s0 l).core h.1.2.2.1, ?_, ⟨(h.1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
            have hEq : (W_s0 l).core h.1.2.2.1 = (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).core h.1.2.2.2 := h.2
            rw [hEq]; exact hParFraming_mem_env h.1.1 h.1.2.1 (h.1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩)
        · refine Set.disjoint_left.mpr fun y ⟨x, _, hxEq⟩ hy2 => hlRel (Or.inl ⟨y, hy2, ?_⟩)
          exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxEq⟩
    · intro l
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hε0 (hεle.trans (hmin_le_L ⟨l, hlRel⟩))).2.2
      · refine Disjoint.mono_right
          ((Set.union_subset_union_right _ (Set.image_mono (Set.image_mono Set.inter_subset_left))).trans hsub_env)
          (Set.disjoint_left.mpr fun y ⟨x, _, hxEq⟩ hy2 =>
            hlRel (Or.inl ⟨y, hy2, ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxEq⟩⟩))
  choose ε_req hεreq_pos hεreq_spec using hEpsReq_ex
  -- Unify with `03B1` M3 stability threshold (`Part6C1.swarmW09C_exists_finalM2_epsStab`)!
  obtain ⟨stab, hstab_le⟩ := swarmW09C_exists_finalM2_epsStab fb pre ε_req hεreq_pos
  let ε_sym : κ → ℝ := stab.ε_max
  have hε_pos : ∀ k, 0 < ε_sym k := stab.hε_pos
  have hε_le64 : ∀ k, ε_sym k ≤ 1 / 64 := stab.hε_le64
  have hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2 := stab.hε_le_ηM
  have hEps := fun k => hεreq_spec k (hε_pos k) (hstab_le k)
  -- Build `symFam` via `pre.build_sym`!
  obtain ⟨symFam⟩ := pre.build_sym ε_sym hε_pos hε_le64
  -- 4. Stage 2 open-ball-2 ribbon finish at every hit `(l, h)` via `Part6C2b`
  have hFinish_ex : ∀ (l : κ) (h : Hits l),
      ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ p6c2HitSuppEnv pre h.1.1 ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W_s0 l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (D_hit l h).r_h →
          ∀ k : κ, Φ_h ((W_s0 l).core x) ∉ Set.range (symFam.sph k).sphere.core) := by
    intro l ⟨⟨k₀, side, x₀, u₀⟩, hMem⟩
    let h : Hits l := ⟨(k₀, side, x₀, u₀), hMem⟩
    have ha := (hEps k₀).2.2.1 l h rfl
    have hSupp01_caps : (D_hit l h).Supp01 ⊆
        Set.range (pre.MA_par k₀).framing ∪ Set.range (pre.MB_par k₀).framing := fun y hy => by
      obtain ⟨p, _, hpEq⟩ := (D_hit l h).Supp01_sub hy
      rw [← hpEq]; cases side
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨p, rfl⟩
    have hBuildFin : ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ (D_hit l h).Supp01 ∪
          (pre.C_par k₀).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ (symRibBoxB ∪ symRibBoxA)) ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (D_hit l h).r_h / 2 < ‖u - x₀.1‖ → ‖u - x₀.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (W_s0 l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - x₀.1‖ < (D_hit l h).r_h →
          Φ_h ((W_s0 l).core x) ∉ Set.range (symFam.sph k₀).sphere.core) := by
      cases side
      · obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear⟩ := swarmW09C_singleHit_finishA_ball2
          (pre.C_par k₀) (pre.hR_par k₀) (p6c2WeakenW fb l (W_s0 l)) (pre.MA_par k₀) (pre.MB_par k₀)
          (hε_pos k₀) ((hε_le64 k₀).trans (by norm_num)) (pre.hηM_pos k₀) (pre.hηM_le1 k₀)
          (fun p hp => pre.hMA_col k₀ p (by linarith)) (fun p hp => pre.hMB_col k₀ p (by linarith))
          (D_hit l h) (symFam.sph k₀) ha.1
          ((hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)
          ha.2.1 ha.2.2.1
          ((hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)
          ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
          (hEps k₀).2.2.2.2.2.1 (hEps k₀).2.2.2.2.2.2.1
          (fun u v hlo hhi hv hmem => hD_annInt l h u v hlo hhi hv
            (Or.inl (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inr hz), hEq⟩)))
        exact ⟨Φ_h, Supp_h, hcpt,
          hsub.trans (Set.union_subset_union_right _ (Set.image_mono (Set.inter_subset_inter_right _ Set.subset_union_right))),
          hout, hann, hclear⟩
      · obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear⟩ := swarmW09C_singleHit_finishB_ball2
          (pre.C_par k₀) (pre.hR_par k₀) (p6c2WeakenW fb l (W_s0 l)) (pre.MA_par k₀) (pre.MB_par k₀)
          (hε_pos k₀) ((hε_le64 k₀).trans (by norm_num)) (pre.hηM_pos k₀) (pre.hηM_le1 k₀)
          (fun p hp => pre.hMA_col k₀ p (by linarith)) (fun p hp => pre.hMB_col k₀ p (by linarith))
          (D_hit l h) (symFam.sph k₀) ha.1
          ((hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)
          ha.2.1 ha.2.2.1
          ((hD_mintInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)
          ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
          (hEps k₀).2.2.2.1 (hEps k₀).2.2.2.2.1
          (fun u v hlo hhi hv hmem => hD_annInt l h u v hlo hhi hv
            (Or.inl (by obtain ⟨z, hz, hEq⟩ := hmem; exact ⟨z, Or.inl (Or.inl hz), hEq⟩)))
        exact ⟨Φ_h, Supp_h, hcpt,
          hsub.trans (Set.union_subset_union_right _ (Set.image_mono (Set.inter_subset_inter_right _ Set.subset_union_left))),
          hout, hann, hclear⟩
    obtain ⟨Φ_h, Supp_h, hcpt, hsub, hout, hann, hclear₀⟩ := hBuildFin
    refine ⟨Φ_h, Supp_h, hcpt,
      hsub.trans (Set.union_subset_union_left _ hSupp01_caps),
      hout, hann, fun x hx k hHit => ?_⟩
    by_cases hkk₀ : k = k₀
    · exact hclear₀ x hx (hkk₀ ▸ hHit)
    · obtain ⟨q, hqEq⟩ := hHit
      have hsym_mem : (symFam.sph k).sphere.core q ∈
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_sym k / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_sym k / pre.ηM_sym k} ∪
           (pre.C_par k).scaledEmbed '' symNeckSet (ε_sym k)) := by
        rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (symFam.sph k) q with hA | hB | ⟨hBq, hAq, hM⟩
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr hB)
        · exact Or.inr ⟨symCore (ε_sym k) q.1, ⟨q, ⟨hBq.le, hAq.le⟩, rfl⟩, hM.symm⟩
      have hnot_Supp : (symFam.sph k).sphere.core q ∉ Supp_h := fun hS => by
        rcases hsub hS with hS01 | hRib
        · exact Set.disjoint_left.mp ((hEps k).2.2.2.2.2.2.2.1 l h (Ne.symm hkk₀)) (Or.inl hS01) hsym_mem
        · have hrib_univ : (symFam.sph k).sphere.core q ∈ (pre.C_par k₀).scaledEmbed '' swarmW09CSymRibUnivBox := by
            obtain ⟨z, ⟨_, hzR⟩, hzEq⟩ := hRib
            exact ⟨z, p6c2_symRibBoxes_subset_univ hzR, hzEq⟩
          have hrib_cl2 : (symFam.sph k).sphere.core q ∈ (pre.C_par k₀).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 := by
            obtain ⟨z, ⟨hz2, _⟩, hzEq⟩ := hRib
            exact ⟨z, Metric.ball_subset_closedBall hz2, hzEq⟩
          rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (symFam.sph k) q with hA | hB | ⟨_, _, hM⟩
          · exact Set.disjoint_left.mp (extra.M_par_avoid_foreign_ribBox k k₀ hkk₀)
              (Or.inl (Set.image_subset_range _ _ hA)) hrib_univ
          · exact Set.disjoint_left.mp (extra.M_par_avoid_foreign_ribBox k k₀ hkk₀)
              (Or.inr (Set.image_subset_range _ _ hB)) hrib_univ
          · have hk_cl2 : (symFam.sph k).sphere.core q ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
              ⟨symCore (ε_sym k) q.1,
                swarmV5M2_symCore_mem_closedBall2 (hε_pos k).le ((hε_le64 k).trans (by norm_num)) q, hM.symm⟩
            exact Set.disjoint_left.mp (pre.C_par_pw hkk₀)
              ((pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le
                (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hk_cl2))
              ((pre.C_par k₀).scaledEmbed_subset_imgBall (pre.hR_par k₀).le
                (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hrib_cl2))
      have hWx_eq : (W_s0 l).core x = (symFam.sph k).sphere.core q := by
        have h1 := congrArg Φ_h.toHomeomorph.symm hqEq.symm
        rw [Φ_h.toHomeomorph.symm_apply_apply, (hout _ hnot_Supp).2] at h1
        exact h1
      exact Set.disjoint_left.mp ((hEps k).2.2.2.2.2.2.2.1 l h (Ne.symm hkk₀)) (Or.inr ⟨x, hx.le, hWx_eq⟩) hsym_mem
  choose Φ_hit Supp_hit hSupp_cpt hSupp_env hΦ_out hAnn_out hIn_clear using hFinish_ex
  -- Clearances of `p6c2HitSuppEnv pre k` against every obstacle set!
  have hHitEnv_sub_env : ∀ k : κ, p6c2HitSuppEnv pre k ⊆ pre.closedEnvelope k := fun k =>
    Set.union_subset_union_right _ (Set.image_mono fun z hz => Metric.ball_subset_closedBall hz.1)
  have hHitEnv_avoid_obs : ∀ k : κ, Disjoint (p6c2HitSuppEnv pre k) (stage3WhitneyObstacle P fb.B.S3.S.F') := fun k => by
    refine Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_obs k, ?_⟩
    exact (pre.ribBox_avoid_bodyObs k).mono
      (Set.image_mono (Set.inter_subset_inter_right _ p6c2_symRibBoxes_subset_univ))
      (Set.subset_union_left.trans Set.subset_union_left)
  have hHitEnv_avoid_collar : ∀ k m : κ, Disjoint (p6c2HitSuppEnv pre k) (Set.range (fb.B.S3.S.outerCollar m).collarMap) :=
    fun k m => Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_collar k m,
      (pre.ribBox_avoid_collar k m).mono_left (Set.image_mono (Set.inter_subset_inter_right _ p6c2_symRibBoxes_subset_univ))⟩
  have hHitEnv_avoid_bodyPunc : ∀ k m : κ, Disjoint (p6c2HitSuppEnv pre k) (swarmV5FinalM2BodySet fb m) :=
    fun k m => Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_orig_body_punc k m,
      (pre.chart_ball2_avoid_orig_body_punc k m).mono_left (Set.image_mono Set.inter_subset_left)⟩
  have hHitEnv_avoid_outerMer : ∀ k m (b : Bool),
      Disjoint (p6c2HitSuppEnv pre k)
        (fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    fun k m b => Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_outer_meridian k m b,
      (pre.ribBox_avoid_outer_meridian k m b).mono_left (Set.image_mono (Set.inter_subset_inter_right _ p6c2_symRibBoxes_subset_univ))⟩
  have hHitEnv_avoid_WBand : ∀ k m : κ,
      Disjoint (p6c2HitSuppEnv pre k) ((W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖}) :=
    fun k m => Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_whitney_band k m,
      (pre.ribBox_avoid_whitney_band k m).mono_left (Set.image_mono (Set.inter_subset_inter_right _ p6c2_symRibBoxes_subset_univ))⟩
  have hHitEnv_avoid_chartWCore : ∀ k m : κ,
      Disjoint (p6c2HitSuppEnv pre k) (swarmV5FinalM2ChartWCore fb m) := fun k m => by
    rw [Set.disjoint_left]
    rintro y ((hA | hB) | ⟨z, ⟨_, hzR⟩, rfl⟩) ⟨hyW, hyC⟩
    · exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W k m false) ⟨hA, hyW⟩ hyC
    · exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W k m true) ⟨hB, hyW⟩ hyC
    · obtain ⟨x, hx⟩ := hyW
      exact (pre.W_avoid_chart_rib_and_Mcollar k m x).1 ⟨z, hzR, hx.symm⟩
  -- 5. Assemble `W₁ l` via `swarmW13_thin_disc_in_balls` + `swarmW13_piecewise_diffeo_disc`
  have hW₁_ex : ∀ l : κ, ∃ W₁ : CInfFramedDisc (fb.B.S3.S.b_W l),
      (∀ p : StandardHandle, (∀ h : Hits l, 2 * (D_hit l h).r_h ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖) →
        W₁.framing p = (W_s0 l).framing p) ∧
      (∀ x : ClosedD2, (∃ h : Hits l, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (D_hit l h).r_h ∧
        W₁.core x = Φ_hit l h ((W_s0 l).core x)) ∨ W₁.core x = (W_s0 l).core x) ∧
      Set.range W₁.framing ⊆ Set.range (W_s0 l).framing ∪
        ⋃ k ∈ {k : κ | (Set.range (W_s0 l).framing ∩ pre.closedEnvelope k).Nonempty}, p6c2HitSuppEnv pre k ∧
      (∀ x : ClosedD2, x ≠ pre.x_sym l → ∀ k : κ, W₁.core x ∉ Set.range (symFam.sph k).sphere.core) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₁.extMap (handleToEuc4 p)) ∘ W₁.extMap) (handleToEuc4 p))) := by
    intro l
    let _ : Fintype (Hits l) := (hHits_fin l).fintype
    let N : ℕ := Fintype.card (Hits l)
    let eH : Fin N ≃ Hits l := (Fintype.equivFin (Hits l)).symm
    let c : Fin N → Euc 2 := fun j => (eH j).1.2.2.1.1
    let rad : Fin N → ℝ := fun j => (D_hit l (eH j)).r_h
    let sc : Fin N → ℝ := fun j => (D_hit l (eH j)).s_thin
    have hrad_pos : ∀ j, 0 < rad j := fun j => (D_hit l (eH j)).r_h_pos
    have h2rad_lt_sep : ∀ j, 2 * rad j < r_sep l (eH j) := fun j => by
      have := hD_rmax l (eH j); linarith [hr_sep_pos l (eH j)]
    have h2rad_sub : ∀ j, Metric.ball (c j) (2 * rad j) ⊆ OpenD2 := fun j u hu => by
      rw [mem_ball_zero_iff]
      have h1 : ‖u - c j‖ < r_sep l (eH j) := lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hu) (h2rad_lt_sep j)
      have h2 := hr_sep_band l (eH j)
      have h3 := norm_sub_norm_le u (c j)
      have h4 := fb.B.S3.bandStart_lt_half l
      linarith
    have hpw2 : Pairwise fun i j : Fin N =>
        Disjoint (Metric.ball (c i) (2 * rad i)) (Metric.ball (c j) (2 * rad j)) := fun i j hij => by
      dsimp only; rw [Set.disjoint_left]; intro u hui huj
      have h1 : dist u (c i) < r_sep l (eH i) := lt_trans (Metric.mem_ball.mp hui) (h2rad_lt_sep i)
      have h2 : dist u (c j) < r_sep l (eH j) := lt_trans (Metric.mem_ball.mp huj) (h2rad_lt_sep j)
      have h3 := hr_sep_pw l (eH i) (eH j) (fun h => hij (eH.injective h))
      have htr := dist_triangle (c i) u (c j); rw [dist_comm (c i) u] at htr; linarith
    have hSupp_K : ∀ j, Disjoint (Supp_hit l (eH j)) (stage3WhitneyObstacle P fb.B.S3.S.F') := fun j =>
      (hHitEnv_avoid_obs (eH j).1.1).mono_left (hSupp_env l (eH j))
    have hOut_clear : ∀ x : ClosedD2, x ≠ pre.x_sym l →
        (∀ j : Fin N, rad j ≤ ‖(x : Euc 2) - c j‖) →
        ∀ k : κ, (W_s0 l).core x ∉ Set.range (symFam.sph k).sphere.core := by
      intro x hxne hout k ⟨q, hqEq⟩
      have hout' : ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖ := fun h => by
        have h1 := hout (eH.symm h)
        dsimp only [rad, c] at h1
        rwa [Equiv.apply_symm_apply] at h1
      rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (symFam.sph k) q with hA | hB | ⟨hBq, hAq, hMod⟩
      · exact Set.disjoint_left.mp ((hEps k).2.2.2.2.2.2.2.2 l) ⟨x, hout', rfl⟩ (Or.inl (Or.inl (hqEq ▸ hA)))
      · exact Set.disjoint_left.mp ((hEps k).2.2.2.2.2.2.2.2 l) ⟨x, hout', rfl⟩ (Or.inl (Or.inr (hqEq ▸ hB)))
      · by_cases hP : q ∈ swarmV5M2SymPoleOpenNbhd
        · rw [swarmV5M2_symCore_eq_zero_of_abs_le (ε_sym k) hP.1.le hP.2.1.le] at hMod
          have huniq := hWs0_neck0 k l x q hBq.le hAq.le (hqEq.symm.trans hMod)
          exact hxne (huniq.1 ▸ huniq.2.1)
        · exact Set.disjoint_left.mp ((hEps k).2.2.2.2.2.2.2.2 l) ⟨x, hout', rfl⟩
            (Or.inr ⟨symCore (ε_sym k) q.1, ⟨q, ⟨⟨hBq.le, hAq.le⟩, hP⟩, rfl⟩, (hqEq.symm.trans hMod).symm⟩)
    obtain ⟨W_thin, _, _, _, _, hlam_core, hWthin_ext, hWthin_core, hWthin_rng, hWthin_out, hWthin_bij⟩ :=
      swarmW13_thin_disc_in_balls (W_s0 l) (s0.hbij l) c (fun j => 2 * rad j) sc
        (fun j => by linarith [hrad_pos j]) h2rad_sub hpw2
        (fun j => (D_hit l (eH j)).s_thin_pos) (fun j => (D_hit l (eH j)).s_thin_le)
    have hAnn_thin : ∀ j (u v : Euc 2), rad j / 2 < ‖u - c j‖ → ‖u - c j‖ < rad j → ‖v‖ < 3 / 2 →
        W_thin.extMap (euc2ProdToEuc4 (u, v)) ∉ Supp_hit l (eH j) := by
      intro j u v hlo hhi hv
      rw [hWthin_ext]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by ext i; fin_cases i <;> rfl
      rw [h1, h2, hlam_core j u (by linarith)]
      exact hAnn_out l (eH j) u v hlo hhi hv
    obtain ⟨W₁', _, hfr_out', hcore_in', hcore_out', hrng', hbij'⟩ := swarmW13_piecewise_diffeo_disc
      W_thin hWthin_bij c rad hrad_pos
      (fun j => (Metric.ball_subset_ball (by linarith [hrad_pos j])).trans (h2rad_sub j))
      (fun i j hij => (hpw2 hij).mono (Metric.ball_subset_ball (by linarith [hrad_pos i]))
        (Metric.ball_subset_ball (by linarith [hrad_pos j])))
      (fun j => Supp_hit l (eH j)) (fun j => Φ_hit l (eH j))
      (fun j => (hSupp_cpt l (eH j)).isClosed) hSupp_K (fun j => hΦ_out l (eH j)) hAnn_thin
    refine ⟨W₁', fun p hp => ?_, fun x => ?_, ?_, fun x hxne k hHit => ?_, hbij'⟩
    · rw [hfr_out' p (fun j => by linarith [hp (eH j), hrad_pos j]), hWthin_out p (fun j => hp (eH j))]
    · by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex
        exact Or.inl ⟨eH j, hj, by rw [hcore_in' j x hj, hWthin_core]⟩
      · push Not at hex
        exact Or.inr (by rw [hcore_out' x hex, hWthin_core])
    · refine (hrng'.trans (Set.union_subset_union_left _ hWthin_rng)).trans (Set.union_subset_union_right _ ?_)
      refine Set.iUnion_subset fun j => (hSupp_env l (eH j)).trans ?_
      refine Set.subset_biUnion_of_mem (u := fun k => p6c2HitSuppEnv pre k) ?_
      refine ⟨(W_s0 l).core (eH j).1.2.2.1, ⟨((eH j).1.2.2.1, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
      have hEq : (W_s0 l).core (eH j).1.2.2.1 = (swarmV5FinalM2ParDisc pre (eH j).1.1 (eH j).1.2.1).core (eH j).1.2.2.2 := (eH j).2
      rw [hEq]
      exact hParFraming_mem_env (eH j).1.1 (eH j).1.2.1 ((eH j).1.2.2.2, ⟨0, mem_closedBall_self zero_le_one⟩)
    · by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex
        rw [hcore_in' j x hj, hWthin_core] at hHit
        exact hIn_clear l (eH j) x hj k hHit
      · push Not at hex
        rw [hcore_out' x hex, hWthin_core] at hHit
        exact hOut_clear x hxne hex k hHit
  choose W₁ hW₁_fr_out hW₁_core_cases hW₁_rng_hit hW₁_clear hW₁_bij using hW₁_ex
  -- 6. Verify every field of `SwarmW09CStage1Push`!
  have h2r_lt_sep : ∀ l (h : Hits l), 2 * (D_hit l h).r_h < r_sep l h := fun l h => by
    have := hD_rmax l h; linarith [hr_sep_pos l h]
  let V_fix : κ → Set (Euc 2) := fun l =>
    s0.V_fix l ∩ (⋃ h : Hits l, Metric.closedBall (h.1.2.2.1 : Euc 2) (2 * (D_hit l h).r_h))ᶜ
  have hVf_open : ∀ l, IsOpen (V_fix l) := fun l => by
    let _ : Fintype (Hits l) := (hHits_fin l).fintype
    exact (s0.hVf_open l).inter (isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall).isOpen_compl
  have hKc_sub : ∀ l, swarmV5FinalM2KChart fb l ⊆ V_fix l := fun l u hu => by
    refine ⟨s0.hKc_sub l hu, ?_⟩
    intro hmem
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hmem
    exact Set.disjoint_left.mp (hr_sep_kc l h)
      (Metric.closedBall_subset_ball (h2r_lt_sep l h) hh) hu
  have hVf_core : ∀ l (x : ClosedD2), x.1 ∈ V_fix l → (W₁ l).core x = (W₀ l).core x := fun l x hx => by
    have hout : ∀ h : Hits l, 2 * (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖ := fun h => by
      by_contra hlt; push Not at hlt
      exact hx.2 (Set.mem_iUnion.mpr ⟨h, by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt.le⟩)
    exact (hW₁_fr_out l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hout).trans (s0.hVf_core l x hx.1)
  have hVf_map_open : ∀ l, ∀ u ∈ V_fix l ∩ OpenD2, discCoreMap4D (W₁ l) u = discCoreMap4D (W₀ l) u := by
    intro l u ⟨huV, huO⟩
    let uc : ClosedD2 := ⟨u, ball_subset_closedBall huO⟩
    rw [discCoreMap4D_eq_core (W₁ l) uc, discCoreMap4D_eq_core (W₀ l) uc]
    exact hVf_core l uc huV
  have hW₁_band_eq : ∀ l (p : StandardHandle), bS l ≤ ‖(p.1 : Euc 2)‖ → (W₁ l).framing p = (W₀ l).framing p := by
    intro l p hp
    have hout : ∀ h : Hits l, 2 * (D_hit l h).r_h ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖ := fun h => by
      have h1 := hr_sep_band l h; have h2 := h2r_lt_sep l h
      have h3 := norm_sub_norm_le (p.1 : Euc 2) h.1.2.2.1.1; linarith
    exact (hW₁_fr_out l p hout).trans (s0.hband_eq l p hp)
  have hW₁_rng_sub : ∀ l, Set.range (W₁ l).framing ⊆
      Set.range (W₀ l).framing ∪
        ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}, pre.closedEnvelope k := fun l => by
    refine (hW₁_rng_hit l).trans (Set.union_subset_union (s0.hsub l) ?_)
    refine Set.iUnion₂_subset fun k hk => ?_
    obtain ⟨y, hyW, hyE⟩ := hk
    exact (hHitEnv_sub_env k).trans (Set.subset_biUnion_of_mem (u := fun k => pre.closedEnvelope k)
      ⟨y, s0.hsub l hyW, hyE⟩)
  have hW₁_env_small_fine : ∀ l, HasControlDiameter r
      (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range (W₁ l).framing ∪ pre.closedEnvelope l) := fun l => by
    have hl_mem : l ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty} :=
      ⟨pre.sym_q l, ⟨(pre.x_sym l, ⟨0, mem_closedBall_self zero_le_one⟩), pre.x_sym_hit l⟩,
        Or.inr (hsymq_mem_cl2 l)⟩
    have hsub : Set.range (W₁ l).framing ∪ pre.closedEnvelope l ⊆
        Set.range (W₀ l).framing ∪
          ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}, pre.closedEnvelope k :=
      Set.union_subset (hW₁_rng_sub l)
        ((Set.subset_biUnion_of_mem (u := fun k => pre.closedEnvelope k) hl_mem).trans Set.subset_union_right)
    exact (swarmW13_hasControlDiameter_starUnion3 (fb.W_small_doubleFine l)
      (fun k _ => pre.env_small_doubleFine k)).mono hsub
  have hW₁_sym_hit : ∀ k : κ, (W₁ k).core (pre.x_sym k) = pre.sym_q k := fun k =>
    (hVf_core k (pre.x_sym k) (hKc_sub k (swarmV5FinalM2_xsym_mem_KChart pre k))).trans (pre.x_sym_hit k)
  have hW₁_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
      (symFam.sph k).sphere.core u = (W₁ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole := by
    intro l k x u hEq
    have hx_eq : x = pre.x_sym l := by
      by_contra hne; exact hW₁_clear l x hne k ⟨u, hEq⟩
    subst hx_eq
    have hEq' : (symFam.sph k).sphere.core u = pre.sym_q l := hEq.trans (hW₁_sym_hit l)
    have hkl : l = k := by
      by_contra hne
      rcases swarmV5M2_symSphere_core_cases (hε_pos k) (pre.hηM_pos k) (symFam.sph k) u with hA | hB | ⟨_, _, hM⟩
      · exact Set.disjoint_left.mp (pre.M_par_avoid_foreign_model k l (Ne.symm hne))
          (Or.inl (Set.image_subset_range _ _ (hEq' ▸ hA))) (hsymq_mem_coreUniv l)
      · exact Set.disjoint_left.mp (pre.M_par_avoid_foreign_model k l (Ne.symm hne))
          (Or.inr (Set.image_subset_range _ _ (hEq' ▸ hB))) (hsymq_mem_coreUniv l)
      · have hk_cl2 : pre.sym_q l ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
          ⟨symCore (ε_sym k) u.1,
            swarmV5M2_symCore_mem_closedBall2 (hε_pos k).le ((hε_le64 k).trans (by norm_num)) u, hM.symm.trans hEq'⟩
        exact Set.disjoint_left.mp (pre.C_par_pw (Ne.symm hne))
          ((pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le
            (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) hk_cl2))
          ((pre.C_par l).scaledEmbed_subset_imgBall (pre.hR_par l).le
            (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)) (hsymq_mem_cl2 l)))
    subst hkl
    refine ⟨rfl, rfl, ?_⟩
    have hsym_out : pre.x_sym l ∈ {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} := fun h => by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp (hr_sep_kc l h)
        (by rw [Metric.mem_ball, dist_eq_norm]; linarith [h2r_lt_sep l h, (D_hit l h).r_h_pos])
        (swarmV5FinalM2_xsym_mem_KChart pre l)
    have hWs0_sym : (W_s0 l).core (pre.x_sym l) = pre.sym_q l :=
      (hWs0_eq_W0_of l (pre.x_sym l) (Or.inr (swarmV5FinalM2_xsym_mem_KChart pre l))).trans (pre.x_sym_hit l)
    rcases swarmV5M2_symSphere_core_cases (hε_pos l) (pre.hηM_pos l) (symFam.sph l) u with hA | hB | ⟨hBq, hAq, hMod⟩
    · exact False.elim (Set.disjoint_left.mp ((hEps l).2.2.2.2.2.2.2.2 l) ⟨pre.x_sym l, hsym_out, hWs0_sym⟩
        (Or.inl (Or.inl (hEq' ▸ hA))))
    · exact False.elim (Set.disjoint_left.mp ((hEps l).2.2.2.2.2.2.2.2 l) ⟨pre.x_sym l, hsym_out, hWs0_sym⟩
        (Or.inl (Or.inr (hEq' ▸ hB))))
    · by_cases hP : u ∈ swarmV5M2SymPoleOpenNbhd
      · rw [swarmV5M2_symCore_eq_zero_of_abs_le (ε_sym l) hP.1.le hP.2.1.le] at hMod
        exact (hWs0_neck0 l l (pre.x_sym l) u hBq.le hAq.le (hWs0_sym.trans (hEq'.symm.trans hMod))).2.2
      · exact False.elim (Set.disjoint_left.mp ((hEps l).2.2.2.2.2.2.2.2 l) ⟨pre.x_sym l, hsym_out, hWs0_sym⟩
          (Or.inr ⟨symCore (ε_sym l) u.1, ⟨u, ⟨⟨hBq.le, hAq.le⟩, hP⟩, rfl⟩, (hEq'.symm.trans hMod).symm⟩))
  have hW₁_sym_tr : ∀ k : κ, IsManifoldTransverseAt 4 (discCoreMap4D (W₁ k))
      (swarmV5SphereCoreAt (symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0 := by
    intro k
    have hevW : discCoreMap4D (W₁ k) =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (W₀ k) := by
      have hmem : (pre.x_sym k).1 ∈ V_fix k ∩ OpenD2 :=
        ⟨hKc_sub k (swarmV5FinalM2_xsym_mem_KChart pre k),
          mem_ball_zero_iff.mpr ((pre.x_sym_lt_band k).trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
      filter_upwards [((hVf_open k).inter Metric.isOpen_ball).mem_nhds hmem] with u hu
      exact hVf_map_open k u hu
    have hevS := swarmV5M2_sphereCoreAt_symHitPole_evEq (symFam.sph k)
    intro hEq
    have hEq0 : discCoreMap4D (W₀ k) (pre.x_sym k).1 =
        (pre.C_par k).scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus 0))) :=
      hevW.self_of_nhds.symm.trans (hEq.trans hevS.self_of_nhds)
    have htr0 := pre.x_sym_transverse k 0 hEq0
    dsimp only [IsManifoldTransverseAt] at htr0 ⊢
    have he_eq : chartAt Euc4 (discCoreMap4D (W₁ k) (pre.x_sym k).1) =
        chartAt Euc4 (discCoreMap4D (W₀ k) (pre.x_sym k).1) := congrArg (chartAt Euc4) hevW.self_of_nhds
    rw [he_eq, (hevW.fun_comp _).fderiv_eq, (hevS.fun_comp _).fderiv_eq]
    exact htr0
  have hPhi_pres : ∀ (l : κ) (h : Hits l) {A_set : Set M},
      Disjoint (p6c2HitSuppEnv pre h.1.1) A_set →
      ∀ y : M, Φ_hit l h y ∈ A_set ↔ y ∈ A_set := fun l h _ hdisj y => by
    constructor
    · intro hmem
      have hnot : Φ_hit l h y ∉ Supp_hit l h := fun hS =>
        Set.disjoint_left.mp hdisj (hSupp_env l h hS) hmem
      have h1 := (hΦ_out l h _ hnot).2
      rw [(Φ_hit l h).toHomeomorph.symm_apply_apply] at h1
      rwa [h1]
    · intro hmem
      have hnot : y ∉ Supp_hit l h := fun hS => Set.disjoint_left.mp hdisj (hSupp_env l h hS) hmem
      rwa [(hΦ_out l h y hnot).1]
  -- Helper: any `x` in a hit ball `‖x - x_h‖ < r_h` has `‖x‖ < bS l` and `x.1 ∉ KChart l`!
  have hHitBall_reg : ∀ (l : κ) (h : Hits l) (x : ClosedD2),
      ‖(x : Euc 2) - h.1.2.2.1.1‖ < (D_hit l h).r_h →
      ‖(x : Euc 2)‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l := by
    intro l h x hx
    have hlt : ‖(x : Euc 2) - h.1.2.2.1.1‖ < r_sep l h := by linarith [h2r_lt_sep l h, (D_hit l h).r_h_pos]
    refine ⟨?_, ?_⟩
    · have h1 := hr_sep_band l h; have h2 := norm_sub_norm_le (x : Euc 2) h.1.2.2.1.1; linarith
    · exact fun hK => Set.disjoint_left.mp (hr_sep_kc l h) (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) hK
  have hW₁_own_bodyPunc : ∀ l (x : ClosedD2),
      (W₁ l).core x ∈ swarmV5FinalM2BodySet fb l → (W₁ l).core x = (W₀ l).core x := by
    intro l x hBP
    rcases hW₁_core_cases l x with ⟨h, hx, hEq⟩ | hEq
    · exfalso
      rw [hEq, hPhi_pres l h (hHitEnv_avoid_bodyPunc h.1.1 l)] at hBP
      have hreg := hHitBall_reg l h x hx
      exact s0.hcl_avoid l x hreg.1 hreg.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hBP⟩))))))))
    · by_cases hReg : ‖(x : Euc 2)‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l
      · exfalso
        exact s0.hcl_avoid l x hReg.1 hReg.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hEq ▸ hBP⟩))))))))
      · rw [hEq]
        apply hWs0_eq_W0_of l x
        by_cases hge : bS l ≤ ‖(x : Euc 2)‖
        · exact Or.inl hge
        · right; by_contra hnot; exact hReg ⟨lt_of_not_ge hge, hnot⟩
  have hW₁_chart_core_disj : ∀ l m (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      x.1 ∉ swarmV5FinalM2KChart fb l → (W₁ l).core x ∉ swarmV5FinalM2ChartWCore fb m := by
    intro l m x hx_lt hx_notK hMem
    rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
    · rw [hEq, hPhi_pres l h (hHitEnv_avoid_chartWCore h.1.1 m)] at hMem
      exact s0.hcl_avoid l x hx_lt hx_notK (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hMem⟩))))
    · exact s0.hcl_avoid l x hx_lt hx_notK (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hEq ▸ hMem⟩))))
  have hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      (W₁ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := by
    intro l x hx hMem
    have hW0_not : (W₀ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := by
      rintro ⟨q, hq, hqEq⟩
      by_cases hq2 : (q.2 : Euc 2) = 0
      · have hcore : (W₀ l).framing q = (W₀ l).core q.1 := by
          change (W₀ l).framing (q.1, q.2) = (W₀ l).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hq2)
        rw [hcore] at hqEq
        have hqb : bS l ≤ ‖(q.1 : Euc 2)‖ := hq
        have hne : q.1 ≠ x := fun h => by rw [h] at hqb; linarith
        linarith [(fb.W_self_band_clear l q.1 x hne hqEq).1]
      · have hEqp := fb.B.S3.band_regular_injective l q (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hq) (Or.inl rfl) (Or.inl hq2) hqEq
        exact hq2 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hEqp)
    rcases hW₁_core_cases l x with ⟨h, hxb, hEq⟩ | hEq
    · rw [hEq, hPhi_pres l h (hHitEnv_avoid_WBand h.1.1 l)] at hMem
      have hreg := hHitBall_reg l h x hxb
      exact s0.hcl_avoid l x hreg.1 hreg.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hMem)))))
    · by_cases hK : x.1 ∈ swarmV5FinalM2KChart fb l
      · exact hW0_not ((hWs0_eq_W0_of l x (Or.inr hK)) ▸ (hEq ▸ hMem))
      · exact s0.hcl_avoid l x hx hK (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hEq ▸ hMem))))))
  refine ⟨{
    stab := stab
    ε_sym := ε_sym
    hε_pos := hε_pos
    hε_le_stab := fun _ => le_rfl
    hε_le64 := hε_le64
    hε_le_ηM := hε_le_ηM
    symFam := symFam
    W₁ := W₁
    V_fix := V_fix
    hVf_open := hVf_open
    hKc_sub := hKc_sub
    hVf_core := hVf_core
    hVf_map_open := hVf_map_open
    hW₁_bij := hW₁_bij
    hW₁_band_eq := hW₁_band_eq
    hW₁_rng_sub := hW₁_rng_sub
    hW₁_env_small_fine := hW₁_env_small_fine
    hW₁_lf := (swarmW13_locallyFinite_starUnion fb.B.S3.S.whitney_lf pre.env_lf hEnv_cpt).subset hW₁_rng_sub
    hW₁_sym_clear := hW₁_sym_clear
    hW₁_sym_hit := hW₁_sym_hit
    hW₁_sym_tr := hW₁_sym_tr
    hW₁_central_collar := fun l x hx hMem => by
      have hWs0_not : (W_s0 l).core x ∉ (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf := by
        by_cases hReg : ‖(x : Euc 2)‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l
        · exact fun hm => s0.hcl_avoid l x hReg.1 hReg.2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))))
        · rw [hWs0_eq_W0_of l x (by
            by_cases hge : bS l ≤ ‖(x : Euc 2)‖
            · exact Or.inl hge
            · right; by_contra hnot; exact hReg ⟨lt_of_not_ge hge, hnot⟩)]
          exact fb.B.S3.central_core_clear l x hx
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h ((hHitEnv_avoid_collar h.1.1 l).mono_right (Set.image_subset_range _ _))] at hMem
        exact hWs0_not hMem
      · exact hWs0_not (hEq ▸ hMem)
    hW₁_foreign_collar := fun l m hlm => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hCol
      have hWs0_not : (W_s0 l).core x ∉ Set.range (fb.B.S3.S.outerCollar m).collarMap := by
        by_cases hReg : ‖(x : Euc 2)‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l
        · exact fun hm => s0.hcl_avoid l x hReg.1 hReg.2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Ne.symm hlm, hm⟩)))))))))
        · rw [hWs0_eq_W0_of l x (by
            by_cases hge : bS l ≤ ‖(x : Euc 2)‖
            · exact Or.inl hge
            · right; by_contra hnot; exact hReg ⟨lt_of_not_ge hge, hnot⟩)]
          exact fun hm => Set.disjoint_left.mp (fb.B.S3.foreign_core_clear l m hlm) ⟨x, rfl⟩ hm
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h (hHitEnv_avoid_collar h.1.1 m)] at hCol; exact hWs0_not hCol
      · exact hWs0_not (hEq ▸ hCol)
    hW₁_own_bodyPunc := hW₁_own_bodyPunc
    hW₁_own_body_no_dp := fun l x y hxBP hEq => by
      have hx0 := hW₁_own_bodyPunc l x hxBP
      have hy0 := hW₁_own_bodyPunc l y (hEq ▸ hxBP)
      obtain ⟨z, hz, hzEq⟩ := swarmV5FinalM2_bodySet_subset_chart4 fb l hxBP
      exact fb.hQNF_own_inj l y x z hz (hy0.symm.trans (hEq.trans hzEq.symm)) (hx0.symm.trans hzEq.symm)
    hW₁_foreign_bodyPunc := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hBP
      have hWs0_not : (W_s0 l).core x ∉ swarmV5FinalM2BodySet fb k := by
        by_cases hReg : ‖(x : Euc 2)‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l
        · exact fun hm => s0.hcl_avoid l x hReg.1 hReg.2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hm⟩))))))))
        · rw [hWs0_eq_W0_of l x (by
            by_cases hge : bS l ≤ ‖(x : Euc 2)‖
            · exact Or.inl hge
            · right; by_contra hnot; exact hReg ⟨lt_of_not_ge hge, hnot⟩)]
          rintro (hB | hP)
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.body_foreign_whitney_clear k l hkl) hB ⟨x, rfl⟩
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.puncture_avoids_whitney k) hP (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h (hHitEnv_avoid_bodyPunc h.1.1 k)] at hBP; exact hWs0_not hBP
      · exact hWs0_not (hEq ▸ hBP)
    hW₁_outer_meridian_disj := fun k l b => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hMer
      have hWs0_not : (W_s0 l).core x ∉
          fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} := by
        by_cases hReg : ‖(x : Euc 2)‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l
        · exact fun hm => s0.hcl_avoid l x hReg.1 hReg.2
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, hm⟩⟩)))))))
        · rw [hWs0_eq_W0_of l x (by
            by_cases hge : bS l ≤ ‖(x : Euc 2)‖
            · exact Or.inl hge
            · right; by_contra hnot; exact hReg ⟨lt_of_not_ge hge, hnot⟩)]
          rintro ⟨p, _, hpEq⟩
          cases b
          · exact Set.disjoint_left.mp (fb.B.hmerA_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
          · exact Set.disjoint_left.mp (fb.B.hmerB_raw_disj_whitney k l) ⟨p, hpEq⟩ ⟨x, rfl⟩
      rcases hW₁_core_cases l x with ⟨h, _, hEq⟩ | hEq
      · rw [hEq, hPhi_pres l h (hHitEnv_avoid_outerMer h.1.1 k b)] at hMer; exact hWs0_not hMer
      · exact hWs0_not (hEq ▸ hMer)
    hW₁_band_self_avoid := hW₁_band_self_avoid
    hW₁_outer_clear := fun k l hkl => by
      rw [Set.disjoint_left]; rintro y ⟨x, hx, rfl⟩ hyL
      have hx0 : (W₁ k).core x = (W₀ k).core x := hW₁_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
      rw [hx0] at hyL
      rcases hW₁_rng_hit l hyL with hyWs0 | hyEnv
      · exact Set.disjoint_left.mp (fb.W_outer_clear k l hkl) ⟨x, hx, rfl⟩ (s0.hsub l hyWs0)
      · obtain ⟨m, _, hm⟩ := Set.mem_iUnion₂.mp hyEnv
        exact Set.disjoint_left.mp (hHitEnv_avoid_WBand m k) hm
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx, rfl⟩
    hW₁_self_central := fun l x y hne hEq => by
      have hband : ‖(x : Euc 2)‖ < bS l ∧ ‖(y : Euc 2)‖ < bS l := by
        by_cases hxb : bS l ≤ ‖(x : Euc 2)‖
        · by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
          · exfalso
            have hx0 : (W₁ l).core x = (W₀ l).core x := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
            have hy0 : (W₁ l).core y = (W₀ l).core y := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
            linarith [(fb.W_self_band_clear l x y hne (hx0.symm.trans (hEq.trans hy0))).1]
          · push Not at hyb; exfalso
            have hx0 : (W₁ l).core x = (W₀ l).core x := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
            exact hW₁_band_self_avoid l y hyb ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxb, hx0.symm.trans hEq⟩
        · push Not at hxb
          by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
          · exfalso
            have hy0 : (W₁ l).core y = (W₀ l).core y := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
            exact hW₁_band_self_avoid l x hxb ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hyb, hy0.symm.trans hEq.symm⟩
          · push Not at hyb; exact ⟨hxb, hyb⟩
      refine ⟨hband.1, hband.2, ?_, ?_⟩
      · intro hxK
        have hx0 : (W₁ l).core x = (W₀ l).core x := hVf_core l x (hKc_sub l hxK)
        obtain ⟨x', hx'4, hxx'⟩ := hxK
        have hxe : x' = x := Subtype.ext hxx'; rw [hxe] at hx'4
        by_cases hyK : y.1 ∈ swarmV5FinalM2KChart fb l
        · have hy0 : (W₁ l).core y = (W₀ l).core y := hVf_core l y (hKc_sub l hyK)
          obtain ⟨z, hz, hzEq⟩ := hx'4
          exact hne (fb.hQNF_own_inj l x y z hz hzEq.symm (hy0.symm.trans (hEq.symm.trans (hx0.trans hzEq.symm))))
        · exact hW₁_chart_core_disj l l y hband.2 hyK ⟨⟨x, hx0.symm.trans hEq⟩, hEq ▸ hx0 ▸ hx'4⟩
      · intro hyK
        have hy0 : (W₁ l).core y = (W₀ l).core y := hVf_core l y (hKc_sub l hyK)
        obtain ⟨y', hy'4, hyy'⟩ := hyK
        have hye : y' = y := Subtype.ext hyy'; rw [hye] at hy'4
        by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb l
        · have hx0 : (W₁ l).core x = (W₀ l).core x := hVf_core l x (hKc_sub l hxK)
          obtain ⟨z, hz, hzEq⟩ := hy'4
          exact hne (fb.hQNF_own_inj l x y z hz (hx0.symm.trans (hEq.trans (hy0.trans hzEq.symm))) hzEq.symm)
        · exact hW₁_chart_core_disj l l x hband.1 hxK ⟨⟨y, hy0.symm.trans hEq.symm⟩, hEq.symm ▸ hy0 ▸ hy'4⟩
    hW₁_chart_core_disj := hW₁_chart_core_disj
  }⟩

end FinalM2Stage1Push

#print axioms swarmW09C_exists_stage1Push

end Poincare4DModern.Core
