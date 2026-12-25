import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_GenericCapsAndVoronoi4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1D_PushedCapAdapter4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04B2B: Partner Pre-Builders & Global Shell Plan
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D`)

Zero-circularity global Stage-2 shell plan over all punctures `S2BPuncIdx Sel`:
1. **Indexing & Closed Shell Obstacle (`Section 1`)**:
   - `S2BPuncIdx`, `s2bOppBranch`, `s2bBranchOfTor`, finiteness of `InPunc y` & `InTor t`,
   - `s2bShellObs` (11 closed pieces: `stage3WhitneyObstacle`, own/foreign outer collars, foreign
     Stage-1 thickenings, other Stage-1 tori on `t.1`, own retained base, `s2bLocalFillGropeUnion`,
     `M_A1 ∪ exactDualCore M_B1`, `extra05E_crescentUnion`, `s2bThinCapBdyB`, and all non-outer
     `G.C` cores), closedness, and disjointness from `(S1.t t.1).torusMap t.2.1 '' s2bTorusAwayCompact isB`.
2. **Pure Sequential Halving (`Section 2`)**:
   - `s2b_fin_seq_halving`: inductive choice over `Fin N` guaranteeing `val j < val i / 2` for `i < j`.
3. **Global Shell Plan (`Section 3`)**:
   - `S2BGlobalShellPlan` (free radii — zero `isDefEq` blowup) and `s2b_exists_globalShellPlan`:
     Stage A (per-cap `H_y` via `s2b_exists_multi_ray_strips_2d`, uniform `(R_Ψ, ε_Ψ)`, `r_H`,
     `H_start`, `hHitBuilder`), Stage B (uniform `r_far, δ_far, r_opp, ε_0, δ_col_opp`), and
     Stage C (per-torus sequential halving yielding pairwise-disjoint shells across ALL punctures
     with full obstacle/cap/opposite-cap/collar-pullback clearance and `ε_min_tor t > 0`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Puncture Indexing, Opposite Branches & Closed Shell Obstacle -/

section PuncIdxAndShellObs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global puncture index across all Stage-1 `.parallelTorus` branches `x` of `Sel`. -/
abbrev S2BPuncIdx
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    {G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core}
    (Sel : Extra05EPunctureSelection G) : Type :=
  Σ x : Idx, {u : ClosedD2 // u ∈ Sel.P x}

/-- Opposite branch (`basisA ↔ basisB`) on the same Stage-1 `.parallelTorus` torus. -/
def s2bOppBranch
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq :=
  match y with
  | ⟨k, ⟨.inl j, h⟩⟩ => ⟨k, ⟨.inr j, h⟩⟩
  | ⟨k, ⟨.inr j, h⟩⟩ => ⟨k, ⟨.inl j, h⟩⟩

/-- Canonical `.parallelTorus` branch on Stage-1 torus `t` with side `isB`. -/
def s2bBranchOfTor
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq :=
  let j' : Fin (S1.T t.1).stage.toThickened.genus := t.2.1.cast (hG_eq t.1).symm
  if isB then
    ⟨t.1, ⟨.inr j', by simpa [j'] using t.2.2⟩⟩
  else
    ⟨t.1, ⟨.inl j', by simpa [j'] using t.2.2⟩⟩

lemma s2bParBranchTorusIdx_opp
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    s2bParBranchTorusIdx (s2bOppBranch y) = s2bParBranchTorusIdx y := by
  rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl

lemma s2bOppBranch_isRight
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    (s2bOppBranch y).2.1.isRight = !y.2.1.isRight := by
  rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl

lemma s2bParBranchTorusIdx_branchOfTor
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    s2bParBranchTorusIdx (s2bBranchOfTor hG_eq t isB) = t := by
  rcases t with ⟨k, ⟨j, h⟩⟩
  cases isB <;> exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext rfl)))

lemma s2bBranchOfTor_isRight
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    (s2bBranchOfTor hG_eq t isB).2.1.isRight = isB := by
  cases isB <;> simp [s2bBranchOfTor]

lemma s2bOppBranch_branchOfTor
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    s2bOppBranch (s2bBranchOfTor hG_eq t isB) = s2bBranchOfTor hG_eq t (!isB) := by
  cases isB <;> simp [s2bBranchOfTor, s2bOppBranch]

lemma s2b_eq_branchOfTor_of_torusIdx
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    {y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq}
    {t : SwarmV5.SwarmStage1ParPunctureIdx S1}
    (ht : s2bParBranchTorusIdx y = t) :
    y = s2bBranchOfTor hG_eq t y.2.1.isRight := by
  subst ht
  rcases y with ⟨k, ⟨j | j, h⟩⟩
  · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Sum.inl (Fin.ext rfl))))
  · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Sum.inr (Fin.ext rfl))))

lemma s2b_branchOfTor_ne_opp
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    s2bBranchOfTor hG_eq t isB ≠ s2bBranchOfTor hG_eq t (!isB) := by
  intro h
  have h1 := congrArg (fun y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq => y.2.1.isRight) h
  rw [s2bBranchOfTor_isRight, s2bBranchOfTor_isRight] at h1
  cases isB <;> simp at h1

omit [SecondCountableTopology M] in
lemma s2b_partner_snd_inj
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    {G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core}
    (Sel : Extra05EPunctureSelection G)
    {p₁ p₂ : S2BPuncIdx Sel}
    (hEq : Sel.partner p₁.1 p₁.2 = Sel.partner p₂.1 p₂.2) : p₁ = p₂ := by
  have hhit : (G.C (Sel.partner p₁.1 p₁.2).1).disc.core (Sel.partner p₁.1 p₁.2).2 =
      (G.C p₂.1).disc.core p₂.2.1 := by
    rw [hEq, ← Sel.partner_hit p₂.1 p₂.2]
  rcases Sel.partner_unique p₁.1 p₁.2 p₂.1 p₂.2.1 hhit with h1 | h2
  · rcases p₁ with ⟨x₁, ⟨u₁, hu₁⟩⟩; rcases p₂ with ⟨x₂, ⟨u₂, hu₂⟩⟩
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; rfl
  · exfalso
    have hnot := Sel.partner_not_P p₁.1 p₁.2
    rw [← h2] at hnot
    exact hnot p₂.2.2

omit [SecondCountableTopology M] in
lemma s2b_inPunc_finite
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    {G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core}
    (Sel : Extra05EPunctureSelection G) (y : Idx) :
    {p : S2BPuncIdx Sel | (Sel.partner p.1 p.2).1 = y}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2)
    ((Sel.partner_set_fin y).subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2, Prod.ext hp rfl⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    exact s2b_partner_snd_inj Sel (Prod.ext (hp₁.trans hp₂.symm) hEq)

lemma s2b_inTor_finite
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    {C₀ : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq, SmoothCap4D (s2bParBdry x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq → Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := hG_eq)) C₀ orient Z_open Z_core}
    (Sel : Extra05EPunctureSelection G) (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    {p : S2BPuncIdx Sel | s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t}.Finite := by
  refine ((s2b_inPunc_finite Sel (s2bBranchOfTor hG_eq t false)).union
    (s2b_inPunc_finite Sel (s2bBranchOfTor hG_eq t true))).subset fun p hp => ?_
  have hy := s2b_eq_branchOfTor_of_torusIdx hp
  cases hb : (Sel.partner p.1 p.2).1.2.1.isRight <;> rw [hb] at hy
  · exact Or.inl hy
  · exact Or.inr hy

lemma s2b_isCompact_swarmRetainedBase
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    IsCompact (S1.B.swarmRetainedBase S1.ρ k) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hF_cont : Continuous ((S1.B.base k).F (S1.ρ k)) := by
    have ha_room := S1.B.a_room k
    have ha_pos : 0 < S1.B.a k := lt_trans (Qv.Q.bandStart_pos k) ha_room.1
    have hPrep_cd : ContDiff ℝ ∞ (preparedThinMap (S1.ρ k).1 (S1.B.a k)) :=
      (contDiff_affDisc4DInv 0 2).comp
        ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))
    exact (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp hPrep_cd.continuous
  have hcl : IsClosed {p : StandardHandle | ∀ l, (S1.δ k).1 l ≤ ‖(p.1 : Euc 2) - (S1.C k).u l‖} := by
    have hEq : {p : StandardHandle | ∀ l, (S1.δ k).1 l ≤ ‖(p.1 : Euc 2) - (S1.C k).u l‖} =
        ⋂ l, {p : StandardHandle | (S1.δ k).1 l ≤ ‖(p.1 : Euc 2) - (S1.C k).u l‖} := by
      ext p; simp
    rw [hEq]
    exact isClosed_iInter fun l =>
      isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image hF_cont

/-- Exact closed Stage-2 shell obstacle for Stage-1 `.parallelTorus` torus `t` and side `isB`. -/
def s2bShellObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (ρ_B : Qv.Q.S.κ → ℝ)
    (r_far_cap r_opp_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) : Set M :=
  let y_self := s2bBranchOfTor sep.hG_eq t isB
  let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
  ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf) ∪
  (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
  (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) ∪
  (⋃ j' : {j' : Fin (S1.C t.1).g // j' ≠ t.2.1}, (S1.t t.1).torusMap j'.1 '' modelPuncturedTorus4D) ∪
  S1.B.swarmRetainedBase S1.ρ t.1 ∪
  s2bLocalFillGropeUnion S1 ∪
  (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
    SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
  extra05E_crescentUnion Qv ∪
  s2bThinCapBdyB Qv ρ_B ∪
  (⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    if x = y_self then
      (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_far_cap x}
    else if x = y_opp then
      (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_opp_cap x}
    else
      Set.range (G.C x).disc.core)

lemma s2b_isClosed_shellObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (r_far_cap r_opp_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    IsClosed (s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have h1 : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') := Qv.Q.S.isClosed_obstacleW
  have h2 : IsClosed ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf) :=
    (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar t.1).isEmbedding.continuous).isClosed
  have h3 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
    (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed
  have h4 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) :=
    ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  have h5 : IsClosed (⋃ j' : {j' : Fin (S1.C t.1).g // j' ≠ t.2.1},
      (S1.t t.1).torusMap j'.1 '' modelPuncturedTorus4D) :=
    isClosed_iUnion_of_finite fun j' =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t t.1).htor_cd j'.1).continuousOn.mono ((S1.t t.1).htor_dom j'.1))).isClosed
  have h6 : IsClosed (S1.B.swarmRetainedBase S1.ρ t.1) := (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed
  have h7 : IsClosed (s2bLocalFillGropeUnion S1) := s2bLocalFillGropeUnion_isClosed S1
  have h8 : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
      SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := s2b_isClosed_iUnion_MA1_exactDualCore sep
  have h9 : IsClosed (extra05E_crescentUnion Qv) := extra05E_crescentUnion_isClosed Qv hLift hFull
  have h11 : IsClosed (⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      if x = s2bBranchOfTor sep.hG_eq t isB then
        (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_far_cap x}
      else if x = s2bBranchOfTor sep.hG_eq t (!isB) then
        (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_opp_cap x}
      else Set.range (G.C x).disc.core) := by
    refine (G.lf.subset fun x => ?_).isClosed_iUnion fun x => ?_
    · split_ifs
      · exact (Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset
      · exact (Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset
      · exact (G.C x).disc.range_core_subset
    · split_ifs
      · exact ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
          (G.C x).disc.core.continuous).isClosed
      · exact ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
          (G.C x).disc.core.continuous).isClosed
      · exact (isCompact_range (G.C x).disc.core.continuous).isClosed
  exact (((((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).union h8).union
    h9).union hρB_cl).union h11

private lemma s2b_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  unfold torusBasisAMap
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨_, mem_closedBall_zero_iff.mpr hv.le⟩), ⟨?_, trivial⟩, rfl⟩
  have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    have h1 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi],
      by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
  have hsq : 1 ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)]
  change (1 / 16 : ℝ) ≤ _
  nlinarith [hsq, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma s2b_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  unfold torusBasisBMap
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  refine ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨p.1.1.1, p.2⟩),
    ⟨_, mem_closedBall_zero_iff.mpr hv.le⟩), ⟨?_, trivial⟩, rfl⟩
  have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    have h1 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi],
      by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
  have hsq : 1 ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)]
  change (1 / 16 : ℝ) ≤ _
  nlinarith [hsq, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

lemma s2b_torusAway_disj_shellObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    {ρ_B : Qv.Q.S.κ → ℝ}
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    {r_far_cap r_opp_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    (hrfar_lt : ∀ x, r_far_cap x < 1) (hropp_lt : ∀ x, r_opp_cap x < 1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (isB : Bool) :
    Disjoint ((S1.t t.1).torusMap t.2.1 '' s2bTorusAwayCompact isB)
      (s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t isB) := by
  have hAw_sub : (S1.t t.1).torusMap t.2.1 '' s2bTorusAwayCompact isB ⊆
      (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D :=
    Set.image_mono (by exact fun _ hz => hz.1)
  have hMod_T : (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D ⊆
      (S1.T t.1).stage.toThickened.thickening := fun _ hy =>
    S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hy⟩)
  rw [Set.disjoint_left]
  rintro y hyAw hyObs
  have hyMod : y ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := hAw_sub hyAw
  have hyT : y ∈ (S1.T t.1).stage.toThickened.thickening := hMod_T hyMod
  rcases hyObs with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11)
  · exact Set.disjoint_left.mp ((S1.t t.1).htor_K t.2.1) hyMod h1
  · exact Set.disjoint_left.mp (S1.torus_own_collar t.1 t.2.1) hyMod h2
  · rcases mem_iUnion.mp h3 with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l hne.symm t.2.1) hyMod hl
  · rcases mem_iUnion.mp h4 with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (S1.stage1_pw hne.symm) hyT hl
  · rcases mem_iUnion.mp h5 with ⟨⟨j', hne⟩, hj'⟩
    exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hne.symm) hyMod hj'
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_away_clear_retBase S1 t.1 t.2.1 isB) hyAw h6
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2) hyMod h7
  · rcases mem_iUnion.mp h8 with ⟨m, hm⟩
    exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m t.1 t.2.1) hyMod hm
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hCorner_pw hCr_sub hClear t.2.2) hyMod h9
  · exact Set.disjoint_left.mp (hρB_disj t.1 t.2.1 t.2.2) hyMod h10
  · rcases mem_iUnion.mp h11 with ⟨x, hx⟩
    split_ifs at hx with h1x h2x
    · rcases hx with ⟨u, hu, rfl⟩
      have hu_open : (u : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hu.trans_lt (hrfar_lt x))
      exact G.open_disj x u hu_open (Or.inl (Or.inl (mem_iUnion.mpr ⟨t.1, hyT⟩)))
    · rcases hx with ⟨u, hu, rfl⟩
      have hu_open : (u : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hu.trans_lt (hropp_lt x))
      exact G.open_disj x u hu_open (Or.inl (Or.inl (mem_iUnion.mpr ⟨t.1, hyT⟩)))
    · rcases hx with ⟨u, rfl⟩
      by_cases hu_open : (u : Euc 2) ∈ OpenD2
      · exact G.open_disj x u hu_open (Or.inl (Or.inl (mem_iUnion.mpr ⟨t.1, hyT⟩)))
      · have hu1 : ‖(u : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hu_open (mem_ball_zero_iff.mpr h))
        let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbEq : (G.C x).disc.core u = (s2bParBdry x).map p_att := (G.C x).disc.agrees_boundary p_att
        have htx : s2bParBranchTorusIdx x ≠ t := by
          intro heq
          have hxEq := s2b_eq_branchOfTor_of_torusIdx heq
          cases hb : x.2.1.isRight <;> rw [hb] at hxEq <;> cases isB <;> simp_all
        by_cases hkx : x.1 = t.1
        · rcases x with ⟨kx, ⟨jx | jx, hpx⟩⟩
          · dsimp only at hkx; subst hkx
            have hjne : jx.cast (sep.hG_eq t.1) ≠ t.2.1 := fun h => htx (by
              ext
              · rfl
              · exact heq_of_eq (Subtype.ext h))
            have hmem_jx : (G.C ⟨t.1, ⟨.inl jx, hpx⟩⟩).disc.core u ∈
                (S1.t t.1).torusMap (jx.cast (sep.hG_eq t.1)) '' modelPuncturedTorus4D := by
              rw [hbEq]
              have hbp := (S1.stage1_basis_props t.1).2.2.1 (jx.cast (sep.hG_eq t.1)) p_att
              have hcast : (jx.cast (sep.hG_eq t.1)).cast (S1.stage1_basis_props t.1).1.symm = jx := by
                ext; rfl
              rw [hcast] at hbp
              exact ⟨torusBasisAMap p_att, s2b_torusBasisAMap_mem p_att, hbp.symm⟩
            exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hjne) hmem_jx hyMod
          · dsimp only at hkx; subst hkx
            have hjne : jx.cast (sep.hG_eq t.1) ≠ t.2.1 := fun h => htx (by
              ext
              · rfl
              · exact heq_of_eq (Subtype.ext h))
            have hmem_jx : (G.C ⟨t.1, ⟨.inr jx, hpx⟩⟩).disc.core u ∈
                (S1.t t.1).torusMap (jx.cast (sep.hG_eq t.1)) '' modelPuncturedTorus4D := by
              rw [hbEq]
              have hbp := (S1.stage1_basis_props t.1).2.2.2 (jx.cast (sep.hG_eq t.1)) p_att
              have hcast : (jx.cast (sep.hG_eq t.1)).cast (S1.stage1_basis_props t.1).1.symm = jx := by
                ext; rfl
              rw [hcast] at hbp
              exact ⟨torusBasisBMap p_att, s2b_torusBasisBMap_mem p_att, hbp.symm⟩
            exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hjne) hmem_jx hyMod
        · have hmem_Tx : (G.C x).disc.core u ∈ (S1.T x.1).stage.toThickened.thickening := by
            rw [hbEq]
            rcases x with ⟨kx, ⟨jx | jx, _⟩⟩
            · exact (S1.T kx).stage.toThickened.basisA_subset jx ⟨p_att, rfl⟩
            · exact (S1.T kx).stage.toThickened.basisB_subset jx ⟨p_att, rfl⟩
          exact Set.disjoint_left.mp (S1.stage1_pw hkx) hmem_Tx hyT

end PuncIdxAndShellObs

/-! ## Section 2: Pure Finite Sequential Halving Lemma -/

section FinSeqHalving

/-- Inductive sequential halving over `Fin N`: builds `f : ∀ i, α i` and `bound : Fin N → ℝ`
such that `0 < val i (f i) < bound i ≤ ε_base`, `P i (bound i) (f i)`, and
`val j (f j) < val i (f i) / 2` whenever `i < j`. -/
lemma s2b_fin_seq_halving :
    ∀ (N : ℕ) {α : Fin N → Type*} (val : ∀ i, α i → ℝ) (P : ∀ i, ℝ → α i → Prop)
      (ε_base : ℝ), 0 < ε_base →
      (∀ (i : Fin N) (ε_max : ℝ), 0 < ε_max → ∃ a : α i, P i ε_max a ∧ 0 < val i a ∧ val i a < ε_max) →
      ∃ (f : ∀ i : Fin N, α i) (bound : Fin N → ℝ),
        (∀ i, 0 < bound i ∧ bound i ≤ ε_base) ∧
        (∀ i, P i (bound i) (f i) ∧ 0 < val i (f i) ∧ val i (f i) < bound i) ∧
        (∀ i j : Fin N, i < j → val j (f j) < val i (f i) / 2)
  | 0, _, _, _, _, _, _ =>
      ⟨fun i => Fin.elim0 i, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | N + 1, α, val, P, ε_base, hε0, hstep => by
      obtain ⟨a₀, hP0, hv0_pos, hv0_lt⟩ := hstep 0 ε_base hε0
      have hε' : 0 < val 0 a₀ / 2 := half_pos hv0_pos
      obtain ⟨f_t, b_t, hbt, hPt, hsep_t⟩ := s2b_fin_seq_halving N
        (α := fun i => α i.succ) (val := fun i => val i.succ) (P := fun i => P i.succ)
        (val 0 a₀ / 2) hε' (fun i => hstep i.succ)
      refine ⟨Fin.cases a₀ f_t, Fin.cases ε_base b_t, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases ⟨hε0, le_rfl⟩ (fun j => ?_) i
        exact ⟨(hbt j).1, (hbt j).2.trans (by linarith only [hv0_pos, hv0_lt])⟩
      · intro i; exact Fin.cases ⟨hP0, hv0_pos, hv0_lt⟩ hPt i
      · intro i j hij
        refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i j hij
        · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j hij
          exact (hPt j').2.2.trans_le (hbt j').2
        · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j' hij' => ?_) j hij
          exact hsep_t i' j' (Fin.succ_lt_succ_iff.mp hij')

end FinSeqHalving

/-! ## Section 3: Global Shell Plan (`S2BGlobalShellPlan` & `s2b_exists_globalShellPlan`) -/

section GlobalShellPlan

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Global Zero-Circularity Stage-2 Shell Plan (`S2BGlobalShellPlan`)**:
Parameterized by free radii (`η η_cap η_pre2 η_sep η_tor`) to avoid `isDefEq` blowup.
Bundles per-cap multi-ray strips `H_y`, per-puncture start transitions `(r_H, H_start)`,
uniform strip charts `(R_Ψ, ε_Ψ)`, collar hits `(r_col_hit, r_hit, τ_star, φ_star, s_star, ε_s,
ε_t0, ε_t1)`, pairwise-disjoint shells clearing `s2bShellObs`, opposite-cap collar pullbacks
`δ_col_opp`, and per-torus inner radius margin `ε_min_tor`. -/
structure S2BGlobalShellPlan
    {η η_cap η_pre2 η_sep : ControlRadius} (η_tor : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (ρ_B : Qv.Q.S.κ → ℝ) where
  tr : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight
  -- Per partner cap `y`: 2D multi-ray strip diffeomorphism `H_y`
  r_lo : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  r_1 : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hr_lo_ge : ∀ y, 1 / 2 ≤ r_lo y
  hr_lo_r1 : ∀ y, r_lo y < r_1 y
  hr_1_lt1 : ∀ y, r_1 y < 1
  hP_lt_rlo : ∀ y, ∀ u ∈ Sel.P y, ‖(u : Euc 2)‖ < r_lo y
  hPart_lt_rlo : ∀ p : S2BPuncIdx Sel, ‖((Sel.partner p.1 p.2).2 : Euc 2)‖ < r_lo (Sel.partner p.1 p.2).1
  H_y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → (Euc 2 ≃ₜ Euc 2)
  ε_strip : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  τ_min : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hH_cd : ∀ y, ContDiff ℝ ∞ (H_y y)
  hHinv_cd : ∀ y, ContDiff ℝ ∞ (H_y y).symm
  hH_out : ∀ y u, r_1 y ≤ ‖u‖ → H_y y u = u ∧ (H_y y).symm u = u
  hH_lt : ∀ y u, ‖u‖ < r_1 y → ‖H_y y u‖ < r_1 y
  hεstrip : ∀ y, 0 < ε_strip y ∧ ε_strip y ≤ (r_lo y / 2) / 8
  hτmin : ∀ y, 0 < τ_min y ∧ τ_min y ≤ 1 / 64
  -- Per puncture `p`: ray angle, uniform strip chart, start transition, shell parameters
  τ_p : S2BPuncIdx Sel → ℝ
  hτp_mem : ∀ p, τ_p p ∈ Set.Ioc (0 : ℝ) (1 / 64)
  hτp_ge : ∀ p, τ_min (Sel.partner p.1 p.2).1 ≤ τ_p p
  hH_ray : ∀ p, H_y (Sel.partner p.1 p.2).1
    ((r_lo (Sel.partner p.1 p.2).1 / 2) • rotAngle2D (τ_p p) torusAntiE0) = (Sel.partner p.1 p.2).2.1
  hRay_pw : ∀ p₁ p₂ : S2BPuncIdx Sel,
    (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
    let y := (Sel.partner p₁.1 p₁.2).1
    ∀ s₁ s₂ : Euc 2, -ε_strip y ≤ s₁ 0 → |s₁ 1| ≤ ε_strip y →
      -ε_strip y ≤ s₂ 0 → |s₂ 1| ≤ ε_strip y →
      s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₁) torusAntiE0) s₁ ≠
      s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₂) torusAntiE0) s₂
  hRay_off_P : ∀ p (s : Euc 2),
    let y := (Sel.partner p.1 p.2).1;
    -(ε_strip y) ≤ s 0 → |s 1| ≤ ε_strip y →
    H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) s) ∉
      (Subtype.val '' (Sel.P y : Set ClosedD2))
  R_Ψ : S2BPuncIdx Sel → ℝ
  ε_Ψ : S2BPuncIdx Sel → ℝ
  hRΨ : ∀ p, 0 < R_Ψ p ∧ R_Ψ p ≤ 1
  hεΨ : ∀ p, 0 < ε_Ψ p ∧ ε_Ψ p ≤ ε_strip (Sel.partner p.1 p.2).1
  r_H : S2BPuncIdx Sel → ℝ
  H_start : S2BPuncIdx Sel → (Euc4 → Euc4)
  hrH : ∀ p, 0 < r_H p ∧ r_H p ≤ 1 / 4
  hrH_in : ∀ p, ‖(p.2.1 : Euc 2)‖ + r_H p / 2 < 1
  hHs_cd : ∀ p, ContDiffOn ℝ ∞ (H_start p) (Metric.ball (0 : Euc4) (r_H p))
  hHs0 : ∀ p, H_start p 0 = 0
  hHs_bij : ∀ p, Function.Bijective (fderiv ℝ (H_start p) 0)
  hAs_bij : ∀ p, Function.Bijective (euc4FstCLM.comp ((fderiv ℝ (H_start p) 0).comp
    (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHs_axis : ∀ p (u : Euc 2), 0 < ‖u‖ → ‖u‖ < r_H p →
    (euc4ToEuc2Prod (H_start p (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  -- Per puncture `p`: collar hit & shell parameters
  r_col_hit : S2BPuncIdx Sel → ℝ
  r_hit : S2BPuncIdx Sel → ℝ
  τ_star : S2BPuncIdx Sel → ℝ
  φ_star : S2BPuncIdx Sel → ℝ
  s_star : S2BPuncIdx Sel → ℝ
  ε_s : S2BPuncIdx Sel → ℝ
  ε_t0 : S2BPuncIdx Sel → ℝ
  ε_t1 : S2BPuncIdx Sel → ℝ
  hp_params : ∀ p, S2BShellParams (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p)
  hr1_rcol : ∀ p, r_1 (Sel.partner p.1 p.2).1 < r_col_hit p
  hrcol_rhit : ∀ p, r_col_hit p < r_hit p
  hrhit_lt1 : ∀ p, r_hit p < 1
  hUΨ_open : ∀ p,
    let y := (Sel.partner p.1 p.2).1
    IsOpen {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ p ∧
      (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_Ψ p)) ((r_hit p - r_lo y / 2) + ε_Ψ p) ∧
      |(euc4SndCLM z) 1| < ε_Ψ p}
  hΨ_bij : ∀ p,
    let y := (Sel.partner p.1 p.2).1
    ∀ z ∈ {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ p ∧
      (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_Ψ p)) ((r_hit p - r_lo y / 2) + ε_Ψ p) ∧
      |(euc4SndCLM z) 1| < ε_Ψ p},
      Function.Bijective (fderiv ℝ (chartAt Euc4
        ((G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
          (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM z)), euc4FstCLM z))) ∘
        fun z => (G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
          (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM z)), euc4FstCLM z))) z)
  hΨ_inj : ∀ p,
    let y := (Sel.partner p.1 p.2).1
    Set.InjOn (fun z => (G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
      (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM z)), euc4FstCLM z)))
      {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ p ∧
        (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_Ψ p)) ((r_hit p - r_lo y / 2) + ε_Ψ p) ∧
        |(euc4SndCLM z) 1| < ε_Ψ p}
  hHs_lift : ∀ p,
    let y := (Sel.partner p.1 p.2).1
    ∀ w ∈ Metric.ball (0 : Euc4) (r_H p),
      H_start p w ∈ {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ p ∧
        (euc4SndCLM z) 0 ∈ Set.Ioo (-(ε_Ψ p)) ((r_hit p - r_lo y / 2) + ε_Ψ p) ∧
        |(euc4SndCLM z) 1| < ε_Ψ p} ∧
      (G.C y).disc.extMap (euc2ProdToEuc4 (H_y y (s2bRayAffFun (r_lo y / 2)
        (rotAngle2D (τ_p p) torusAntiE0) (euc4SndCLM (H_start p w))), euc4FstCLM (H_start p w))) =
        (G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1 + euc4FstCLM w, euc4SndCLM w))
  hRay_hit_W : ∀ p,
    let y := (Sel.partner p.1 p.2).1
    euc2ProdToEuc4 (r_hit p • rotAngle2D (τ_p p) torusAntiE0, 0) ∈ (tr y).W_col
  hS_dom_V : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    ∃ U_T : Set Euc4, IsOpen U_T ∧ swarmFullThickTorus4D ⊆ U_T ∧
      U_T ⊆ swarmParTorusOpenDom ∧ S '' U_T ⊆ V.V_inj t
  hS_hit : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
      (torusChordMap 0) = (tr y).H (euc2ProdToEuc4 (r_hit p • rotAngle2D (τ_p p) torusAntiE0, 0))
  hS_ball_V : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    ∀ w ∈ Metric.ball (0 : Euc4) (r_H p),
      S (torusChordMap w) ∈ (tr y).V_col ∧
      ‖(tr y).H_inv (S (torusChordMap w)) -
        euc2ProdToEuc4 (r_hit p • rotAngle2D (τ_p p) torusAntiE0, 0)‖ <
        min (min (R_Ψ p) (ε_Ψ p)) (r_col_hit p - r_1 y)
  hAe_bij : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((tr y).H_inv ∘ S ∘ torusChordMap) 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHe_axis : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H p →
      euc4SndCLM ((tr y).H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0
  hCore_disj_far : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    Disjoint (Set.range (G.C y).disc.core)
      ((S1.t t.1).torusMap t.2.1 '' (S '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (r_H p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})))
  -- Shell clearances & global pairwise disjointness
  r_far_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  r_opp_cap : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ
  hr_far_lt : ∀ y, r_far_cap y < 1
  hr_far_W : ∀ y (u : ClosedD2), r_far_cap y ≤ ‖(u : Euc 2)‖ →
    euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col
  hr_opp_lt : ∀ y, r_opp_cap y < 1
  hShell_disj_ownMod : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    Disjoint (((S1.t t.1).torusMap t.2.1 ∘ S) '' swarmFullThickTorus4D)
      ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D)
  hShell_disj_obs : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    Disjoint (((S1.t t.1).torusMap t.2.1 ∘ S) '' swarmFullThickTorus4D)
      (s2bShellObs Qv hLift S1 sep G ρ_B r_far_cap r_opp_cap t y.2.1.isRight)
  hShell_disj_otherCap : ∀ p (sgn : Bool) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    x ≠ (Sel.partner p.1 p.2).1 →
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    Disjoint (((S1.t t.1).torusMap t.2.1 ∘ S) '' swarmFullThickTorus4D) (Set.range (G.C x).disc.core)
  hShell_pw : ∀ p₁ p₂ : S2BPuncIdx Sel, p₁ ≠ p₂ → ∀ sgn₁ sgn₂ : Bool,
    let y₁ := (Sel.partner p₁.1 p₁.2).1; let t₁ := s2bParBranchTorusIdx y₁
    let y₂ := (Sel.partner p₂.1 p₂.2).1; let t₂ := s2bParBranchTorusIdx y₂
    let S₁ := s2bShellPinched y₁.2.1.isRight (τ_star p₁) (φ_star p₁) (s_star p₁) (ε_s p₁) (ε_t0 p₁) (ε_t1 p₁) sgn₁
    let S₂ := s2bShellPinched y₂.2.1.isRight (τ_star p₂) (φ_star p₂) (s_star p₂) (ε_s p₂) (ε_t0 p₂) (ε_t1 p₂) sgn₂
    Disjoint (((S1.t t₁.1).torusMap t₁.2.1 ∘ S₁) '' swarmFullThickTorus4D)
      (((S1.t t₂.1).torusMap t₂.2.1 ∘ S₂) '' swarmFullThickTorus4D)
  hShell_small : ∀ p (sgn : Bool),
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let S := s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p) (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn
    HasControlDiameter r η_tor (((S1.t t.1).torusMap t.2.1 ∘ S) '' swarmFullThickTorus4D)
  -- Per-torus inner radius margin & opposite-cap collar pullback (for `S2B_04B2C`, `S2B_05A`, `S2B_05C`)
  ε_min_tor : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ
  hεmin_pos : ∀ t, 0 < ε_min_tor t
  hεmin_le : ∀ p, ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ≤ ε_s p - ε_t0 p
  δ_col_opp : SwarmV5.SwarmStage1ParPunctureIdx S1 → Bool → ℝ
  hδcol_opp : ∀ t isB, 0 < δ_col_opp t isB ∧ δ_col_opp t isB < 1 / 2 ∧
    let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
    ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col_opp t isB →
      let q := s2bCollarOutPt (!isB) θ w_in δ_v
      q ∈ (tr y_opp).V_col ∧
      max (G.r_col y_opp) (3 / 4) < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
      ‖euc4FstCLM ((tr y_opp).H_inv q)‖ < 1 ∧
      ‖euc4FstCLM ((tr y_opp).H_inv q) - θ‖ < 1 / 16 ∧
      ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < 1 / 16
  hShell_col_opp : ∀ p,
    let y := (Sel.partner p.1 p.2).1
    ε_s p + ε_t0 p < δ_col_opp (s2bParBranchTorusIdx y) y.2.1.isRight

set_option maxHeartbeats 1600000 in
/-- **Unconditional Existence of `S2BGlobalShellPlan` (`s2b_exists_globalShellPlan`)**:
Executes Stage A (per-cap multi-ray strips + pre-`r_hit` `r_H`, `H_start`, `hHitBuilder`),
Stage B (uniform far/opp/obstacle shell thresholds), and Stage C (per-torus sequential halving). -/
theorem s2b_exists_globalShellPlan
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B)) :
    Nonempty (S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B) := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  -- Stage A.0: Collar transitions `tr y` for every branch `y : Idx`.
  have htr_ex (y : Idx) := s2b_exists_parBranch_collarTransition G V y
  let tr : ∀ y : Idx, S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight :=
    fun y => Classical.choice (htr_ex y)
  -- Stage A.1: Per-cap enumeration of incoming punctures `InPunc y` and 2D multi-ray strips `H_y`.
  let inPuncFin (y : Idx) : Finset (S2BPuncIdx Sel) := (s2b_inPunc_finite Sel y).toFinset
  let mY (y : Idx) : ℕ := (inPuncFin y).card
  let eY (y : Idx) : Fin (mY y) ≃ {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = y} :=
    ((inPuncFin y).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inPunc_finite Sel y))
  let ptsY (y : Idx) : Finset ClosedD2 :=
    Sel.P y ∪ (inPuncFin y).image fun p => (Sel.partner p.1 p.2).2
  let maxNormY (y : Idx) : ℝ :=
    if hne : (ptsY y).Nonempty then (ptsY y).sup' hne (fun u => ‖(u : Euc 2)‖) else 0
  have hmaxNorm_lt (y : Idx) : maxNormY y < G.r_col y := by
    dsimp only [maxNormY]
    split_ifs with hne
    · rw [Finset.sup'_lt_iff]; intro u hu
      rcases Finset.mem_union.mp hu with huP | huV
      · exact Sel.P_lt_rcol y u huP
      · rcases Finset.mem_image.mp huV with ⟨p, hp, rfl⟩
        have hpy : (Sel.partner p.1 p.2).1 = y := (s2b_inPunc_finite Sel y).mem_toFinset.mp hp
        have hlt := Sel.partner_lt_rcol p.1 p.2; rwa [hpy] at hlt
    · linarith only [(G.hr_col y).1]
  have hnorm_le_max (y : Idx) {u : ClosedD2} (hu : u ∈ ptsY y) : ‖(u : Euc 2)‖ ≤ maxNormY y := by
    dsimp only [maxNormY]
    have hne : (ptsY y).Nonempty := ⟨u, hu⟩
    rw [dite_eq_left hne]; exact Finset.le_sup' (fun w : ClosedD2 => ‖(w : Euc 2)‖) hu
  let r_lo (y : Idx) : ℝ := (max (1 / 2) (maxNormY y) + 1) / 2
  let r_1 (y : Idx) : ℝ := (r_lo y + 1) / 2
  have hmax_lt1 (y : Idx) : max (1 / 2) (maxNormY y) < 1 :=
    max_lt (by norm_num) ((hmaxNorm_lt y).trans (G.hr_col y).2)
  have hrlo_ge (y : Idx) : 1 / 2 ≤ r_lo y := by
    dsimp only [r_lo]; linarith only [le_max_left (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_gt_max (y : Idx) : maxNormY y < r_lo y := by
    dsimp only [r_lo]; linarith only [le_max_right (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_lt1 (y : Idx) : r_lo y < 1 := by
    dsimp only [r_lo]; linarith only [hmax_lt1 y]
  have hrlo_lt_r1 (y : Idx) : r_lo y < r_1 y := by
    dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hr1_lt1 (y : Idx) : r_1 y < 1 := by
    dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hP_lt_rlo (y : Idx) : ∀ u ∈ Sel.P y, ‖(u : Euc 2)‖ < r_lo y := fun u hu =>
    (hnorm_le_max y (Finset.mem_union_left _ hu)).trans_lt (hrlo_gt_max y)
  have hPart_lt_rlo (p : S2BPuncIdx Sel) :
      ‖((Sel.partner p.1 p.2).2 : Euc 2)‖ < r_lo (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1
    have hp_in : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    exact (hnorm_le_max y (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp_in, rfl⟩))).trans_lt
      (hrlo_gt_max y)
  let τ_min (y : Idx) : ℝ := 1 / (64 * ((mY y : ℝ) + 1))
  have hτmin (y : Idx) : 0 < τ_min y ∧ τ_min y ≤ 1 / 64 := by
    have hm_ge : (1 : ℝ) ≤ (mY y : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (mY y)]
    refine ⟨by dsimp only [τ_min]; positivity, ?_⟩
    dsimp only [τ_min]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]; linarith only [hm_ge]
  let τ_fin (y : Idx) (i : Fin (mY y)) : ℝ := ((i.1 : ℝ) + 1) / (64 * ((mY y : ℝ) + 1))
  have hτfin_inj (y : Idx) : Function.Injective (τ_fin y) := fun i j hEq => by
    have hden : (64 * ((mY y : ℝ) + 1)) ≠ 0 := by positivity
    have h1 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' hden).mp hEq
    have h2 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith only [h1]
    exact Fin.ext (Nat.cast_injective h2)
  have hτfin_mem (y : Idx) (i : Fin (mY y)) : τ_fin y i ∈ Set.Ioc (0 : ℝ) (1 / 64) := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_le : (i.1 : ℝ) + 1 ≤ (mY y : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right i.2.le 1
    refine ⟨by dsimp only [τ_fin]; positivity, ?_⟩
    dsimp only [τ_fin]; rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 64)]; linarith only [hi_le]
  have hτfin_ge (y : Idx) (i : Fin (mY y)) : τ_min y ≤ τ_fin y i := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_ge : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
    exact div_le_div_of_nonneg_right hi_ge hden.le
  let Z_y (y : Idx) : Set (Euc 2) := Subtype.val '' (Sel.P y : Set ClosedD2)
  have hStrip_ex (y : Idx) := s2b_exists_multi_ray_strips_2d
    (hrlo_ge y) (hrlo_lt_r1 y) (hr1_lt1 y)
    (v := fun i : Fin (mY y) => ((Sel.partner (eY y i).1.1 (eY y i).1.2).2 : Euc 2))
    (fun i j hEq => (eY y).injective (Subtype.ext (s2b_partner_snd_inj Sel
      (Prod.ext ((eY y i).2.trans (eY y j).2.symm) (Subtype.ext hEq)))))
    (fun i => by
      rw [mem_ball_zero_iff]
      have hlt := hPart_lt_rlo (eY y i).1; rwa [(eY y i).2] at hlt)
    ((Sel.P y).finite_toSet.image Subtype.val)
    (fun z ⟨u, hu, hzu⟩ => by rw [← hzu, mem_ball_zero_iff]; exact hP_lt_rlo y u hu)
    (fun i ⟨u, hu, huEq⟩ => by
      have hnot := Sel.partner_not_P (eY y i).1.1 (eY y i).1.2
      rw [(eY y i).2] at hnot
      exact hnot (Subtype.ext huEq ▸ hu))
    (τ_fin y) (hτfin_inj y) (hτfin_mem y)
  choose H_y ε_strip hH_cd hHinv_cd hH_out hH_lt hH_ray_fin hεstrip0 hεstrip_le hRay_pw_fin hRay_off_fin
    using hStrip_ex
  -- Map each puncture `p` to its `Fin (mY y_p)` index `idxY p`.
  let idxY (p : S2BPuncIdx Sel) : Fin (mY (Sel.partner p.1 p.2).1) :=
    (eY (Sel.partner p.1 p.2).1).symm ⟨p, rfl⟩
  have hidxY_eq (p : S2BPuncIdx Sel) : (eY (Sel.partner p.1 p.2).1 (idxY p)).1 = p :=
    congrArg Subtype.val ((eY (Sel.partner p.1 p.2).1).apply_symm_apply ⟨p, rfl⟩)
  let τ_p (p : S2BPuncIdx Sel) : ℝ := τ_fin (Sel.partner p.1 p.2).1 (idxY p)
  have hτp_mem (p : S2BPuncIdx Sel) : τ_p p ∈ Set.Ioc (0 : ℝ) (1 / 64) := hτfin_mem _ _
  have hτp_ge (p : S2BPuncIdx Sel) : τ_min (Sel.partner p.1 p.2).1 ≤ τ_p p := hτfin_ge _ _
  have hH_ray (p : S2BPuncIdx Sel) :
      H_y (Sel.partner p.1 p.2).1 ((r_lo (Sel.partner p.1 p.2).1 / 2) • rotAngle2D (τ_p p) torusAntiE0) =
        (Sel.partner p.1 p.2).2.1 := by
    dsimp only [τ_p]
    have h1 := hH_ray_fin (Sel.partner p.1 p.2).1 (idxY p)
    dsimp only at h1
    rw [h1, hidxY_eq p]
  have hτ_eq_any {p : S2BPuncIdx Sel} {y : Idx} (hy : (Sel.partner p.1 p.2).1 = y) :
      τ_p p = τ_fin y ((eY y).symm ⟨p, hy⟩) := by
    subst hy; rfl
  have hRay_pw : ∀ p₁ p₂ : S2BPuncIdx Sel,
      (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
      let y := (Sel.partner p₁.1 p₁.2).1
      ∀ s₁ s₂ : Euc 2, -ε_strip y ≤ s₁ 0 → |s₁ 1| ≤ ε_strip y →
        -ε_strip y ≤ s₂ 0 → |s₂ 1| ≤ ε_strip y →
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₁) torusAntiE0) s₁ ≠
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₂) torusAntiE0) s₂ := by
    intro p₁ p₂ hy hne
    set y := (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (mY y) := (eY y).symm ⟨p₁, rfl⟩
    let i₂ : Fin (mY y) := (eY y).symm ⟨p₂, hy.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by
      have h' := congrArg (fun k => (eY y k).1) h
      simpa [i₁, i₂] using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]
    exact hRay_pw_fin y i₁ i₂ hi_ne
  have hRay_off_P : ∀ p (s : Euc 2),
      let y := (Sel.partner p.1 p.2).1;
      -(ε_strip y) ≤ s 0 → |s 1| ≤ ε_strip y →
      H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) s) ∉
        (Subtype.val '' (Sel.P y : Set ClosedD2)) := fun p s hs0 hs1 =>
    hRay_off_fin (Sel.partner p.1 p.2).1 (idxY p) s hs0 hs1
  -- Stage A.2: Uniform strip charts `(R_Ψ p, ε_Ψ p)` via `s2b_exists_cap_uniform_strip_params`.
  have hθp_n (p : S2BPuncIdx Sel) : ‖rotAngle2D (τ_p p) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hUnif_ex (p : S2BPuncIdx Sel) :=
    s2b_exists_cap_uniform_strip_params (G.C (Sel.partner p.1 p.2).1)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1] : 0 < r_lo (Sel.partner p.1 p.2).1 / 2)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1, hrlo_lt_r1 (Sel.partner p.1 p.2).1] :
        r_lo (Sel.partner p.1 p.2).1 / 2 < r_1 (Sel.partner p.1 p.2).1)
      (hr1_lt1 (Sel.partner p.1 p.2).1) (hεstrip0 (Sel.partner p.1 p.2).1)
      (hεstrip_le (Sel.partner p.1 p.2).1) (hθp_n p)
      (H_y (Sel.partner p.1 p.2).1) (hH_cd (Sel.partner p.1 p.2).1)
      (hHinv_cd (Sel.partner p.1 p.2).1) (hH_out (Sel.partner p.1 p.2).1)
      (hH_lt (Sel.partner p.1 p.2).1)
      (fun x₁ x₂ hx₁ hx₂ hEq => by
        set y := (Sel.partner p.1 p.2).1
        have hnotP : ∀ x : ClosedD2,
            (x.1 ∈ H_y y '' (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) ''
              {s : Euc 2 | s 0 ∈ Set.Icc (-(ε_strip y)) (1 - r_lo y / 2) ∧ |s 1| ≤ ε_strip y}) ∨
              r_1 y ≤ ‖x.1‖) → x ∉ Sel.P y := by
          intro x hx hmem
          rcases hx with ⟨_, ⟨s, hs, rfl⟩, hxEq⟩ | hr1x
          · exact hRay_off_P p s hs.1.1 hs.2 ⟨x, hmem, hxEq.symm⟩
          · linarith only [hP_lt_rlo y x hmem, hrlo_lt_r1 y, hr1x]
        by_contra hne
        exact Sel.self_inj_off_P y x₁ x₂ (hnotP x₁ hx₁) (hnotP x₂ hx₂) hne hEq)
  choose R_Ψ ε_Ψ hRΨ0 hRΨ1 hεΨ0 hεΨ_le _hΨ_cd hUnif_hit using hUnif_ex
  -- Stage A.3: Pre-`r_hit` start transition `(r_Hs p, H_start p)` via `s2b_exists_start_transition_4d`.
  have hStart_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    let Φ_p : Euc 2 ≃ₜ Euc 2 := (s2bRayAff (r_lo y / 2) (hθp_n p)).trans (H_y y)
    let hmid_gt : r_1 y < (r_1 y + 1) / 2 := by linarith only [hr1_lt1 y]
    let hmid_lt : (r_1 y + 1) / 2 < 1 := by linarith only [hr1_lt1 y]
    let hU0 := hUnif_hit p hmid_gt hmid_lt
    s2b_exists_start_transition_4d (G.C p.1) (G.C y) (Sel.partner_hit p.1 p.2)
      ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact Sel.partner_hit p.1 p.2)).mp
        (Sel.partner_transv p.1 p.2))
      Φ_p ((hH_cd y).comp (contDiff_s2bRayAffFun _ _))
      ((contDiff_s2bRayAffInv _ _).comp (hHinv_cd y))
      (by
        change H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) 0) = _
        have h0 : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        rw [h0, s2bRayAffFun_axis, add_zero]; exact hH_ray p)
      hU0.1
      (by
        refine ⟨by rw [map_zero, norm_zero]; exact hRΨ0 p, ⟨?_, ?_⟩, ?_⟩
        · rw [map_zero]; change -(ε_Ψ p) < 0; linarith only [hεΨ0 p]
        · rw [map_zero]; change (0 : ℝ) < ((r_1 y + 1) / 2 - r_lo y / 2) + ε_Ψ p
          linarith only [hrlo_ge y, hrlo_lt_r1 y, hmid_gt, hεΨ0 p]
        · rw [map_zero]; simp [hεΨ0 p])
      hU0.2.1 hU0.2.2
  choose r_Hs H_start hrHs0 hHs_cd_raw hHs0 hHs_bij hAs_bij hHs_axis_raw hHs_lift_raw using hStart_ex
  -- Stage A.4: Pre-`r_hit` collar hit builder via `s2b_exists_collar_hit` (`S2B_04A5`).
  have hHit_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    s2b_exists_collar_hit (tr y)
      (by rw [abs_of_pos (hτp_mem p).1]; linarith only [(hτp_mem p).2] : |τ_p p| < 1 / 32)
      (lt_min (lt_min (hRΨ0 p) (hεΨ0 p)) (by linarith only [hr1_lt1 y] : 0 < (1 - r_1 y) / 2))
      (by linarith only [(hτmin y).1] : 0 < τ_min y / 4)
      (by linarith only [hrlo_ge y, hrlo_lt_r1 y, hr1_lt1 y] : 1 / 2 ≤ (r_1 y + 1) / 2)
      (by linarith only [hr1_lt1 y] : (r_1 y + 1) / 2 < 1)
  choose r_H_hit r_col_hit hrHh0 hrHh_le hrlo_rcol hrcol_lt1 hRay_W_col hHitBuilder using hHit_ex
  let r_H (p : S2BPuncIdx Sel) : ℝ := min (min (r_Hs p) (r_H_hit p)) ((1 - ‖(p.2.1 : Euc 2)‖) / 2)
  have hrH0 (p : S2BPuncIdx Sel) : 0 < r_H p :=
    lt_min (lt_min (hrHs0 p) (hrHh0 p)) (by
      have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
      linarith only [h1])
  have hrH_le (p : S2BPuncIdx Sel) : r_H p ≤ 1 / 4 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (hrHh_le p)
  have hrH_in (p : S2BPuncIdx Sel) : ‖(p.2.1 : Euc 2)‖ + r_H p / 2 < 1 := by
    have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
    have h2 : r_H p ≤ (1 - ‖(p.2.1 : Euc 2)‖) / 2 := min_le_right _ _
    linarith only [h1, h2]
  -- Stage B.1: Per-puncture far-shell & opposite-cap core thresholds (`S2B_04B1B`).
  have hFar_ex (p : S2BPuncIdx Sel) :=
    s2b_cap_core_disj_shell_far (V.hVinj_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (tr (Sel.partner p.1 p.2).1) (hrH0 p)
  choose r_far_p δ_far_p _hrf_ge hrf_lt1 hδfar0 hFar_spec using hFar_ex
  have hOpp_ex_y (y : Idx) :
      ∃ r_opp : ℝ, 1 / 2 ≤ r_opp ∧ r_opp < 1 ∧
        ∀ (u : ClosedD2), r_opp ≤ ‖(u : Euc 2)‖ →
          ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ (sgn : Bool),
            τ_min y / 2 ≤ τ → ε_t1 ≤ (τ_min y / 2) / 4 →
            (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆
              V.V_inj (s2bParBranchTorusIdx y)) →
            (G.C (s2bOppBranch y)).disc.core u ∉
              (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1 ''
                (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inr j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).2])
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inl j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).2])
  have hOpp_ex (p : S2BPuncIdx Sel) := hOpp_ex_y (Sel.partner p.1 p.2).1
  choose r_opp_p _hro_ge hro_lt1 hOpp_spec using hOpp_ex
  -- Per-cap `r_W y ∈ [1/2, 1)` so `r_W y ≤ ‖u‖ → (u, 0) ∈ (tr y).W_col`, then `r_far_cap y` & `r_opp_cap y` (`< 1`).
  have hrW_ex (y : Idx) : ∃ r_W : ℝ, 1 / 2 ≤ r_W ∧ r_W < 1 ∧
      ∀ u : ClosedD2, r_W ≤ ‖(u : Euc 2)‖ → euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col := by
    obtain ⟨δ, hδ0, hδ⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open (tr y).hW_open (tr y).hAtt_sub
    refine ⟨max (1 / 2) (1 - δ / 2), le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ0]), fun u hu => ?_⟩
    have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
    have hu_le1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    let θ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
    have hθ : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    apply hδ
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (θ, 0),
      ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ],
       by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u.1, 0) - euc2ProdToEuc4 (θ, 0) = euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0) := by
      have hu_eq : (u : Euc 2) - θ = (‖(u : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [← hu_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(u : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
        simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnm : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(u : Euc 2)‖ := by
      nlinarith only [hsq, hu_le1, norm_nonneg (euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0))]
    rw [hnm]; linarith only [(le_max_right _ _).trans hu, hδ0]
  choose r_W _hrW_ge hrW_lt1 hrW_mem using hrW_ex
  let r_far_cap (y : Idx) : ℝ :=
    if hne : (inPuncFin y).Nonempty then max (r_W y) ((inPuncFin y).sup' hne r_far_p) else r_W y
  have hrfar_lt (y : Idx) : r_far_cap y < 1 := by
    dsimp only [r_far_cap]; split_ifs with hne
    · exact max_lt (hrW_lt1 y) ((Finset.sup'_lt_iff hne).mpr fun p _ => hrf_lt1 p)
    · exact hrW_lt1 y
  have hrfar_W (y : Idx) (u : ClosedD2) (hu : r_far_cap y ≤ ‖(u : Euc 2)‖) :
      euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col := by
    refine hrW_mem y u (le_trans ?_ hu)
    dsimp only [r_far_cap]; split_ifs with hne
    · exact le_max_left _ _
    · exact le_rfl
  have hrfar_le (p : S2BPuncIdx Sel) : r_far_p p ≤ r_far_cap (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1
    have hp : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_far_cap]; rw [dite_eq_left ⟨p, hp⟩]
    exact le_trans (Finset.le_sup' r_far_p hp) (le_max_right _ _)
  let r_opp_cap (y : Idx) : ℝ :=
    if hne : (inPuncFin (s2bOppBranch y)).Nonempty then
      max (1 / 2) ((inPuncFin (s2bOppBranch y)).sup' hne r_opp_p)
    else 1 / 2
  have hropp_lt (y : Idx) : r_opp_cap y < 1 := by
    dsimp only [r_opp_cap]; split_ifs with hne
    · exact max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun p _ => hro_lt1 p)
    · norm_num
  have hropp_le (p : S2BPuncIdx Sel) : r_opp_p p ≤ r_opp_cap (s2bOppBranch (Sel.partner p.1 p.2).1) := by
    set y := (Sel.partner p.1 p.2).1
    have hopp2 : s2bOppBranch (s2bOppBranch y) = y := by rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
    have hp : p ∈ inPuncFin (s2bOppBranch (s2bOppBranch y)) := by
      rw [hopp2]; exact (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_opp_cap]; rw [dite_eq_left ⟨p, hp⟩]
    exact le_trans (Finset.le_sup' r_opp_p hp) (le_max_right _ _)
  -- Stage B.2: Per-torus shell obstacle thresholds (`s2b_stage1Shell_threshold` on `UG := V.V_inj t`)
  -- and opposite-cap collar pullback thresholds (`s2b_collar_pullback_into_open`).
  have hTh_ex (t : TorIdx) (isB : Bool) :=
    s2b_stage1Shell_threshold P.continuous_r (R_target := stage4TwoRoundEta_v4 η_fill)
      (V.hVinj_open t)
      (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t))
      (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz))
      (V.hMod_Vinj t) ((V.hVinj_inj t).mono (V.hMod_Vinj t)) isB
      (s2b_isClosed_shellObs Qv hLift hFull S1 sep G hρB_cl r_far_cap r_opp_cap t isB)
      (s2b_torusAway_disj_shellObs Qv hLift hCorner_pw hCr_sub S1 hClear sep G hρB_disj hrfar_lt hropp_lt t isB)
      ((V.hUtor_small t).mono ((Set.image_mono (by exact fun _ hz => hz.1)).trans (V.hUtor_sub t)))
  choose ε_th V_th hεth0 _hεth64 _hVth_open _hMod_Vth hVth_sub _hVth_inj hTh_spec using hTh_ex
  have hColOpp_ex (t : TorIdx) (isB : Bool) :
      let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
      ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col < 1 / 2 ∧
        ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col →
          let q := s2bCollarOutPt (!isB) θ w_in δ_v
          q ∈ (tr y_opp).V_col ∧
          max (G.r_col y_opp) (3 / 4) < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q)‖ < 1 ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q) - θ‖ < 1 / 16 ∧
          ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < 1 / 16 := by
    intro y_opp
    have hlo0 : 0 < max (G.r_col y_opp) (3 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlo1 : max (G.r_col y_opp) (3 / 4) < 1 := max_lt (G.hr_col y_opp).2 (by norm_num)
    have hisB_eq : y_opp.2.1.isRight = !isB := s2bBranchOfTor_isRight sep.hG_eq t (!isB)
    obtain ⟨δ, hδ0, hδ1, hspec⟩ := s2b_collar_pullback_into_open (tr y_opp) hlo0 hlo1 (by norm_num : (0 : ℝ) < 1 / 16)
    exact ⟨δ, hδ0, hδ1, fun hθ hw hdv0 hdv1 => by simpa only [hisB_eq] using hspec hθ hw hdv0 hdv1⟩
  choose δ_col_opp hδcol_opp_spec using hColOpp_ex
  -- Stage C: Per-torus sequential halving over finite `InTor t`.
  let inTorFin (t : TorIdx) : Finset (S2BPuncIdx Sel) := (s2b_inTor_finite Sel t).toFinset
  let nT (t : TorIdx) : ℕ := (inTorFin t).card
  let eT (t : TorIdx) : Fin (nT t) ≃ {p : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t} :=
    ((inTorFin t).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inTor_finite Sel t))
  let ε_base (t : TorIdx) : ℝ :=
    min (min (ε_th t false) (ε_th t true))
      (min (min ((δ_col_opp t false) / 2) ((δ_col_opp t true) / 2))
        (if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne δ_far_p else 1))
  have hεbase0 (t : TorIdx) : 0 < ε_base t := by
    refine lt_min (lt_min (hεth0 t false) (hεth0 t true))
      (lt_min (lt_min (half_pos (hδcol_opp_spec t false).1) (half_pos (hδcol_opp_spec t true).1)) ?_)
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ => hδfar0 p
    · norm_num
  -- Pack per-puncture shell tuple type `ShellTuple` & named predicate `PSpec`
  let ShellTuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let PSpec (p : S2BPuncIdx Sel) (ε_max : ℝ) (a : ShellTuple) : Prop :=
    let y := (Sel.partner p.1 p.2).1
    let r_hit := a.1; let τ_s := a.2.1; let φ_s := a.2.2.1; let s_s := a.2.2.2.1
    let ε_s := a.2.2.2.2.1; let δ_t := a.2.2.2.2.2
    r_col_hit p < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_max ∧ ε_s ≤ 1 / 64 ∧
    |τ_s - τ_p p| < τ_min y / 4 ∧ |τ_s| ≤ 1 / 32 ∧
    |φ_s| < min (τ_min y / 4) ε_max ∧ |φ_s| ≤ 1 / 64 ∧
    |s_s| < min (τ_min y / 4) ε_max ∧ |s_s| ≤ 1 / 64 ∧
    0 < δ_t ∧ δ_t ≤ ε_s / 16 ∧
    ∀ {ε_t0 ε_t1 : ℝ}, 0 < ε_t0 → ε_t0 ≤ ε_t1 → ε_t1 < δ_t → ∀ sgn : Bool,
      let S := s2bShellPinched y.2.1.isRight τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn
      S2BShellParams τ_s φ_s s_s ε_s ε_t0 ε_t1 ∧
      S (torusChordMap 0) = (tr y).H (euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) (r_H_hit p),
        S (torusChordMap w) ∈ (tr y).V_col ∧
        ‖(tr y).H_inv (S (torusChordMap w)) - euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)‖ <
          min (min (R_Ψ p) (ε_Ψ p)) ((1 - r_1 y) / 2)) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((tr y).H_inv ∘ S ∘ torusChordMap) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H_hit p →
        euc4SndCLM ((tr y).H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) ∧
      (∀ r ∈ Set.Icc (r_col_hit p) r_hit,
        (tr y).H (euc2ProdToEuc4 (r • rotAngle2D (τ_p p) torusAntiE0, 0)) ∉
          S '' (swarmFullThickTorus4D ∩
            {z : Euc4 | (r_H_hit p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
              ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
  have hTorChoice (t : TorIdx) :=
    s2b_fin_seq_halving (nT t) (α := fun _ => ShellTuple)
      (val := fun _ a => a.2.2.2.2.1)
      (P := fun i ε_max a => PSpec (eT t i).1 ε_max a)
      (ε_base t) (hεbase0 t) (fun i ε_max hεm => by
        obtain ⟨rh, τs, φs, ss, εs, δt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
          hHitBuilder (eT t i).1 ε_max hεm
        exact ⟨(rh, τs, φs, ss, εs, δt), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h3, h4⟩)
  choose fTor bTor hbTor hfTor hSepTor using hTorChoice
  -- Read off per-puncture shell parameters via `idxT p`.
  let idxT (p : S2BPuncIdx Sel) : Fin (nT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) :=
    (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)).symm ⟨p, rfl⟩
  have hidxT_eq (p : S2BPuncIdx Sel) :
      (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1 = p :=
    congrArg Subtype.val ((eT _).apply_symm_apply ⟨p, rfl⟩)
  let tup (p : S2BPuncIdx Sel) : ShellTuple :=
    fTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let bnd (p : S2BPuncIdx Sel) : ℝ :=
    bTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let r_hit (p : S2BPuncIdx Sel) : ℝ := (tup p).1
  let τ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.1
  let φ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.1
  let s_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.1
  let ε_s (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.1
  let δ_t (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.2
  let ε_t0 (p : S2BPuncIdx Sel) : ℝ :=
    min (δ_t p / 2) (min (ε_s p / 8) (τ_min (Sel.partner p.1 p.2).1 / 8))
  let ε_t1 (p : S2BPuncIdx Sel) : ℝ := ε_t0 p
  -- Extract raw specification for any puncture `p`.
  have hPspec (p : S2BPuncIdx Sel) : PSpec p (bnd p) (tup p) := by
    have h := (hfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1
    rwa [hidxT_eq p] at h
  have hεb_le (p : S2BPuncIdx Sel) : bnd p ≤ ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hbTor _ _).2
  have hεt0_pos (p : S2BPuncIdx Sel) : 0 < ε_t0 p :=
    lt_min (half_pos (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
      (lt_min (by linarith only [(hPspec p).2.2.1]) (by linarith only [(hτmin (Sel.partner p.1 p.2).1).1]))
  have hεt0_lt_δt (p : S2BPuncIdx Sel) : ε_t0 p < δ_t p :=
    (min_le_left _ _).trans_lt (half_lt_self (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
  have hPbuild (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (hPspec p).2.2.2.2.2.2.2.2.2.2.2.2.2 (hεt0_pos p) le_rfl (hεt0_lt_δt p) sgn
  have hεs_lt_th (p : S2BPuncIdx Sel) :
      ε_s p < ε_th (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight := by
    have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
      (hPspec p).2.2.2.1.trans_le (hεb_le p)
    cases (Sel.partner p.1 p.2).1.2.1.isRight
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hTh_p (p : S2BPuncIdx Sel) (sgn : Bool) :=
    hTh_spec (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight
      (hPbuild p sgn).1 sgn (hεs_lt_th p)
  have hbnd_le_far (p : S2BPuncIdx Sel) : bnd p ≤ δ_far_p p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp_in : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    refine (hεb_le p).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    rw [dite_eq_left ⟨p, hp_in⟩]; exact Finset.inf'_le δ_far_p hp_in
  have hS_sub_Vinj (p : S2BPuncIdx Sel) (sgn : Bool) :
      s2bShellPinched (Sel.partner p.1 p.2).1.2.1.isRight (τ_star p) (φ_star p) (s_star p)
        (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hTh_p p sgn).2.2.1.trans (hVth_sub _ _)
  -- Per-torus inner radius margin `ε_min_tor t > 0`.
  let ε_min_tor (t : TorIdx) : ℝ :=
    if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne (fun p => ε_s p - ε_t0 p) else 1 / 64
  have hεmin_pos (t : TorIdx) : 0 < ε_min_tor t := by
    dsimp only [ε_min_tor]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro p _
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [(hPspec p).2.2.1, h1]
    · norm_num
  have hεmin_le (p : S2BPuncIdx Sel) :
      ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ≤ ε_s p - ε_t0 p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    dsimp only [ε_min_tor]; rw [dite_eq_left ⟨p, hp⟩]
    exact Finset.inf'_le (fun q => ε_s q - ε_t0 q) hp
  refine ⟨{
    tr := tr, r_lo := r_lo, r_1 := r_1, hr_lo_ge := hrlo_ge, hr_lo_r1 := hrlo_lt_r1, hr_1_lt1 := hr1_lt1,
    hP_lt_rlo := hP_lt_rlo, hPart_lt_rlo := hPart_lt_rlo, H_y := H_y, ε_strip := ε_strip, τ_min := τ_min,
    hH_cd := hH_cd, hHinv_cd := hHinv_cd, hH_out := hH_out, hH_lt := hH_lt,
    hεstrip := fun y => ⟨hεstrip0 y, hεstrip_le y⟩, hτmin := hτmin,
    τ_p := τ_p, hτp_mem := hτp_mem, hτp_ge := hτp_ge, hH_ray := hH_ray, hRay_pw := hRay_pw, hRay_off_P := hRay_off_P,
    R_Ψ := R_Ψ, ε_Ψ := ε_Ψ, hRΨ := fun p => ⟨hRΨ0 p, hRΨ1 p⟩, hεΨ := fun p => ⟨hεΨ0 p, hεΨ_le p⟩,
    r_H := r_H, H_start := H_start, hrH := fun p => ⟨hrH0 p, hrH_le p⟩, hrH_in := hrH_in,
    hHs_cd := fun p => (hHs_cd_raw p).mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))),
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij,
    hHs_axis := fun p u hu0 hu => hHs_axis_raw p u hu0 (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    r_col_hit := r_col_hit, r_hit := r_hit, τ_star := τ_star, φ_star := φ_star, s_star := s_star,
    ε_s := ε_s, ε_t0 := ε_t0, ε_t1 := ε_t1, hp_params := fun p => (hPbuild p false).1,
    hr1_rcol := fun p => lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1]) (hrlo_rcol p),
    hrcol_rhit := fun p => (hPspec p).1, hrhit_lt1 := fun p => (hPspec p).2.1,
    hUΨ_open := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).1,
    hΨ_bij := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.1,
    hΨ_inj := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.2,
    hHs_lift := fun p w hw => by
      obtain ⟨hU0, hEq⟩ := hHs_lift_raw p w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)
      have hmid_lt_hit : (r_1 (Sel.partner p.1 p.2).1 + 1) / 2 < r_hit p :=
        (hrlo_rcol p).trans (hPspec p).1
      exact ⟨⟨hU0.1, ⟨hU0.2.1.1, by linarith only [hU0.2.1.2, hmid_lt_hit]⟩, hU0.2.2⟩, hEq⟩,
    hRay_hit_W := fun p => hRay_W_col p (r_hit p) ⟨(hPspec p).1.le, (hPspec p).2.1.le⟩,
    hS_dom_V := fun p sgn =>
      ⟨_, (hTh_p p sgn).1, (hTh_p p sgn).2.1, inter_subset_left,
        fun _ ⟨z, hz, hzeq⟩ => hzeq ▸ hVth_sub _ _ hz.2⟩,
    hS_hit := fun p sgn => (hPbuild p sgn).2.1,
    hS_ball_V := fun p sgn w hw => by
      obtain ⟨hV, hd⟩ := (hPbuild p sgn).2.2.1 w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)
      have hgap : (1 - r_1 (Sel.partner p.1 p.2).1) / 2 ≤ r_col_hit p - r_1 (Sel.partner p.1 p.2).1 := by
        linarith only [hrlo_rcol p]
      exact ⟨hV, hd.trans_le (min_le_min le_rfl hgap)⟩,
    hAe_bij := fun p sgn => (hPbuild p sgn).2.2.2.1,
    hHe_axis := fun p sgn u hu0 hu =>
      (hPbuild p sgn).2.2.2.2.1 u hu0 (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
    hCore_disj_far := fun p sgn => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hmem
      by_cases hu : r_far_p p ≤ ‖(u : Euc 2)‖
      · exact hFar_spec p u hu (hPbuild p sgn).1 sgn
          ((hPspec p).2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.1.trans_le (hbnd_le_far p))
          (hS_sub_Vinj p sgn) hmem
      · push Not at hu
        rcases hmem with ⟨_, ⟨z, ⟨hz_full, _⟩, rfl⟩, hEq⟩
        have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
        have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
        refine Set.disjoint_left.mp hObs ⟨z, hz_full, hEq⟩ ?_
        refine Or.inr (mem_iUnion.mpr ⟨y, ?_⟩)
        rw [ite_eq_left hy_self]
        exact ⟨u, hu.le.trans (hrfar_le p), rfl⟩,
    r_far_cap := r_far_cap, r_opp_cap := r_opp_cap, hr_far_lt := hrfar_lt, hr_far_W := hrfar_W,
    hr_opp_lt := hropp_lt,
    hShell_disj_ownMod := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.1,
    hShell_disj_obs := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.1,
    hShell_disj_otherCap := fun p sgn x hxy => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
      have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
      have hy_opp : s2bOppBranch y = s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight) := by
        conv_lhs => rw [hy_self]
        exact s2bOppBranch_branchOfTor sep.hG_eq t y.2.1.isRight
      rw [Set.disjoint_left]
      rintro _ hSh ⟨u, rfl⟩
      by_cases hxopp : x = s2bOppBranch y
      · subst hxopp
        by_cases hu : r_opp_p p ≤ ‖(u : Euc 2)‖
        · have hτ_ge : τ_min y / 2 ≤ τ_star p := by
            have h1 := (abs_lt.mp (hPspec p).2.2.2.2.2.1).1
            linarith only [h1, hτp_ge p, (hτmin y).1]
          have hεt1_le : ε_t1 p ≤ (τ_min y / 2) / 4 := by
            have h1 : ε_t1 p ≤ τ_min y / 8 := (min_le_right _ _).trans (min_le_right _ _)
            linarith only [h1]
          have hmem : (G.C (s2bOppBranch y)).disc.core u ∈
              (S1.t t.1).torusMap t.2.1 '' (s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p)
                (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D) := by
            simpa only [Set.image_comp] using hSh
          exact hOpp_spec p u hu (hPbuild p sgn).1 sgn hτ_ge hεt1_le (hS_sub_Vinj p sgn) hmem
        · push Not at hu
          refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨s2bOppBranch y, ?_⟩))
          rw [ite_eq_right (by rw [← hy_self]; exact hxy), ite_eq_left hy_opp]
          exact ⟨u, hu.le.trans (hropp_le p), rfl⟩
      · refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨x, ?_⟩))
        rw [ite_eq_right (by rwa [← hy_self]), ite_eq_right (by rwa [← hy_opp])]
        exact ⟨u, rfl⟩,
    hShell_pw := fun p₁ p₂ hne sgn₁ sgn₂ => by
      set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
      set t₂ := s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1
      by_cases ht : t₁ = t₂
      · -- Same Stage-1 torus `t₁ = t₂`: separated by sequential halving + `s2bShellMid_disj_of_eps_sep`!
        let i₁ : Fin (nT t₁) := (eT t₁).symm ⟨p₁, rfl⟩
        let i₂ : Fin (nT t₁) := (eT t₁).symm ⟨p₂, ht.symm⟩
        have hi_ne : i₁ ≠ i₂ := fun h => hne (by
          have h' := congrArg (fun k => (eT t₁ k).1) h
          simpa [i₁, i₂] using h')
        have hε_sep : ε_t0 p₁ + ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := by
          have h1_le : ε_t0 p₁ ≤ ε_s p₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
          have h2_le : ε_t0 p₂ ≤ ε_s p₂ / 8 := (min_le_right _ _).trans (min_le_left _ _)
          have hεs_of : ∀ {p : S2BPuncIdx Sel} {t : TorIdx}
              (h : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t),
              ε_s p = (fTor t ((eT t).symm ⟨p, h⟩)).2.2.2.2.1 := by
            rintro p t rfl; rfl
          have hεs1 : ε_s p₁ = (fTor t₁ i₁).2.2.2.2.1 := hεs_of rfl
          have hεs2 : ε_s p₂ = (fTor t₁ i₂).2.2.2.2.1 := hεs_of ht.symm
          rcases lt_or_gt_of_ne hi_ne with hlt | hgt
          · have hs := hSepTor t₁ i₁ i₂ hlt
            rw [← hεs1, ← hεs2] at hs
            have hdiff : ε_s p₁ / 2 < ε_s p₁ - ε_s p₂ := by linarith only [hs]
            have habs : ε_s p₁ - ε_s p₂ ≤ |ε_s p₁ - ε_s p₂| := le_abs_self _
            linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
          · have hs := hSepTor t₁ i₂ i₁ hgt
            rw [← hεs1, ← hεs2] at hs
            have hdiff : ε_s p₂ / 2 < ε_s p₂ - ε_s p₁ := by linarith only [hs]
            have habs : ε_s p₂ - ε_s p₁ ≤ |ε_s p₁ - ε_s p₂| := by rw [abs_sub_comm]; exact le_abs_self _
            linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
        have hMid_disj := s2bShellMid_disj_of_eps_sep
          (Sel.partner p₁.1 p₁.2).1.2.1.isRight (Sel.partner p₂.1 p₂.2).1.2.1.isRight
          (hPbuild p₁ sgn₁).1 (hPbuild p₂ sgn₂).1 sgn₁ sgn₂ hε_sep
        rw [← s2bShellPinched_image_fullThick, ← s2bShellPinched_image_fullThick] at hMid_disj
        have hInj_eq : ∀ {t a : TorIdx} (h : a = t) {z₁ z₂ : Euc4},
            z₁ ∈ V.V_inj t → z₂ ∈ V.V_inj a →
            (S1.t a.1).torusMap a.2.1 z₂ = (S1.t t.1).torusMap t.2.1 z₁ → z₂ = z₁ := by
          intro t a h z₁ z₂ hz₁ hz₂ heq; subst h; exact V.hVinj_inj a hz₂ hz₁ heq
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
        have hSz := hInj_eq ht.symm (hS_sub_Vinj p₁ sgn₁ ⟨z₁, hz₁, rfl⟩)
          (hS_sub_Vinj p₂ sgn₂ ⟨z₂, hz₂, rfl⟩) hEq
        exact Set.disjoint_left.mp hMid_disj ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hSz⟩
      · -- Distinct Stage-1 tori `t₁ ≠ t₂`: separated by `V.hUtor_pw`!
        have hSub1 : ((S1.t t₁.1).torusMap t₁.2.1 ∘
            s2bShellPinched (Sel.partner p₁.1 p₁.2).1.2.1.isRight
              (τ_star p₁) (φ_star p₁) (s_star p₁) (ε_s p₁) (ε_t0 p₁) (ε_t1 p₁) sgn₁) ''
            swarmFullThickTorus4D ⊆ V.U_tor t₁ := by
          rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₁ sgn₁)).trans (V.hVinj_Utor t₁)
        have hSub2 : ((S1.t t₂.1).torusMap t₂.2.1 ∘
            s2bShellPinched (Sel.partner p₂.1 p₂.2).1.2.1.isRight
              (τ_star p₂) (φ_star p₂) (s_star p₂) (ε_s p₂) (ε_t0 p₂) (ε_t1 p₂) sgn₂) ''
            swarmFullThickTorus4D ⊆ V.U_tor t₂ := by
          rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₂ sgn₂)).trans (V.hVinj_Utor t₂)
        exact (V.hUtor_pw ht).mono hSub1 hSub2,
    hShell_small := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.2,
    ε_min_tor := ε_min_tor, hεmin_pos := hεmin_pos, hεmin_le := hεmin_le,
    δ_col_opp := δ_col_opp, hδcol_opp := hδcol_opp_spec,
    hShell_col_opp := fun p => by
      have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
        (hPspec p).2.2.2.1.trans_le (hεb_le p)
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hcol : ε_s p < δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1] }⟩

end GlobalShellPlan

#print axioms s2b_isClosed_shellObs
#print axioms s2b_torusAway_disj_shellObs
#print axioms s2b_fin_seq_halving
#print axioms s2b_exists_globalShellPlan

end Poincare4DModern.Core
