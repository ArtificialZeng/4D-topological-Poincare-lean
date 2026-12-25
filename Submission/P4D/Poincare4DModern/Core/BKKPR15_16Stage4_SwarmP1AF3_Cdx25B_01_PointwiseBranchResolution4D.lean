import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pointwise assembly: keep the frozen witness and all three data packages,
but consume a single jointly chosen body and its two cap families. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private extra05E_bodyBranch_bA_of_punctured extra05E_bodyBranch_bB_of_punctured extra05E_bodyBranch_bA_of_punctured' extra05E_bodyBranch_bB_of_punctured' extra05E_toPushedBranchDataAux extra05E_toPushedBranchData_eq_aux extra05E_toPushedBranchData_bodyEnv extra05E_toPushedBranchData_openCapsEnv_embedded extra05E_toPushedBranchData_openCapsEnv_punctured extra05E_capCastBoundary_extMap' from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

lemma cdx25B_generic_small
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) := by
  classical
  intro x
  have h0 : HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (extra05E_sub25_initCap sep x).disc.framing) := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  exact h0.mono (G.sub x)

lemma cdx25B_body_small
    (Body : Extra05ESub25BodyData G) : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Body.branch x).bodyEnv := by
  classical
  have hG_small := cdx25B_generic_small G
  intro x
  cases hBx : Body.branch x with
  | embedded E =>
    have hW : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range E.C.disc.framing) :=
      (hG_small x).mono E.hSub_G
    have hle : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05E_r1BodyRadius η_fill t := fun t => by
      rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
      have hch : chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
          extra05E_r1BodyRadius η_fill t :=
        chainControlRadius_le_self _ (by omega) t
      have hpos := (chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t
      linarith
    simpa [Extra05ESub25BodyBranch.bodyEnv] using hasControlDiameter_mono_radius hle hW
  | punctured Q =>
    have hSub : (Q.C.disc.framing '' {p : StandardHandle | ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} ∪
        ⋃ j, Q.torusMap j '' modelPuncturedTorus4D) ⊆
        Set.range (G.C x).disc.framing ∪ ⋃ j : Fin Q.g, (Q.T_arm j ∪ Q.S_shell j) :=
      union_subset_union ((Set.image_subset_range _ _).trans Q.hSub_G) (iUnion_mono Q.htor_sub_armShell)
    simpa [Extra05ESub25BodyBranch.bodyEnv] using
      extra05E_sub25_bodyCarrier_small η_fill (hG_small x)
        (fun j => (hG_small (Q.target j)).mono (Q.hT_sub j)) Q.hS_small Q.hCT Q.hTS hSub

lemma cdx25B_childA_small
    (Body : Extra05ESub25BodyData G) (chA : Extra05ESub25ChildAData Body) : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (chA.CA x j).disc.framing) := by
  classical
  intro x j
  let y := (Body.branch x).target j
  let l_y := S1.parTorusLabel y.1 ((Sum.elim id id y.2.1).cast (sep.hG_eq y.1)) y.2.2
  have hM_small : HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (if y.2.1.isRight then Set.range (sep.M_A1 l_y).disc.framing
       else Set.range (sep.M_B1 l_y).disc.framing) := by
    split_ifs
    · exact sep.hMA1_small l_y
    · exact sep.validMB1.hSmall l_y
  exact extra05E_sub25_childA_small η_fill hM_small (chA.hSub_Mcap x j)

lemma cdx25B_childB_small
    (Body : Extra05ESub25BodyData G) (chB : Extra05ESub25ChildBData Body) : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (chB.CB x j).disc.framing) :=
    fun x j =>
      extra05E_sub25_childB_small η_fill (chB.hMer_small x j) (chB.hCball_small x j)
        (sep.validMB1.hSmall (chB.m_dual x j)) (chB.hCM x j) (chB.hSdual_sub x j)
        (chB.hMerS x j) (chB.hSub_merS x j)

set_option maxHeartbeats 1200000 in
/-- Resolve Stage 2 from the *same* concrete Body and its two literal child data packages. -/
def cdx25B_branchResolution
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body) :
    SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill) := by
  classical
  have hBody_diam := cdx25B_body_small Body
  have hCA_diam := cdx25B_childA_small Body chA
  have hCB_diam := cdx25B_childB_small Body chB
  -- Helper: `bodyEnv ∪ openCapsEnv` meets `extra05E_sub25_fullBranch_small`
  let B_push (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    extra05E_toPushedBranchData Body chA chB x
  have hPush_small : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
        ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv) := by
    intro x
    have hB_eq : (B_push x).bodyEnv = (Body.branch x).bodyEnv :=
      extra05E_toPushedBranchData_bodyEnv Body chA chB x
    cases hBx : Body.branch x with
    | embedded E =>
      have hOpen_eq : (B_push x).openCapsEnv = E.C.disc.framing '' handleInterior :=
        extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx
      have hSub : (B_push x).bodyEnv ∪ (B_push x).openCapsEnv ⊆ (Body.branch x).bodyEnv := by
        rw [hB_eq, hOpen_eq, hBx]
        exact union_subset Subset.rfl (Set.image_subset_range _ _)
      have hFull0 := (extra05E_sub25_fullBranch_small η_fill (ι_c := Empty) (hBody_diam x)
        (C_top := Empty.elim) (fun i => i.elim) (fun i => i.elim)).2
      exact hFull0.mono (hSub.trans subset_union_left)
    | punctured Q =>
      have hOpen_eq := extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx
      let C_top : Fin (Body.branch x).genus ⊕ Fin (Body.branch x).genus → Set M :=
        Sum.elim (fun j => Set.range (chA.CA x j).disc.framing)
                 (fun j => Set.range (chB.CB x j).disc.framing)
      have hC_diam : ∀ s, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top s) := by
        rintro (j | j)
        · exact hCA_diam x j
        · exact hCB_diam x j
      have hBC : ∀ s, ((Body.branch x).bodyEnv ∩ C_top s).Nonempty := by
        let a₀ : attachingRegion := extra05E_baseAttPt
        have hGen : (Body.branch x).genus = Q.g := by simp [hBx, Extra05ESub25BodyBranch.genus]
        have hBenv_eq : (Body.branch x).bodyEnv =
            Q.C.disc.framing '' {p : StandardHandle | ∀ l : Fin Q.g, Q.δ l ≤ ‖(p.1 : Euc 2) - Q.u l‖} ∪
              ⋃ l : Fin Q.g, Q.torusMap l '' modelPuncturedTorus4D := by
          simp [hBx, Extra05ESub25BodyBranch.bodyEnv]
        have hbA_sub (j : Fin (Body.branch x).genus) :
            ((Body.branch x).bA j).map a₀ ∈ (Body.branch x).bodyEnv := by
          have hj_eq : ((Body.branch x).bA j).map a₀ = Q.torusMap (j.cast hGen) (torusBasisAMap a₀) := by
            rw [extra05E_bodyBranch_bA_of_punctured' hBx hGen j, Q.hbA_eq]
          rw [hj_eq, hBenv_eq]; exact Or.inr (mem_iUnion.mpr ⟨j.cast hGen, torusBasisAMap a₀,
            extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)
        have hbB_sub (j : Fin (Body.branch x).genus) :
            ((Body.branch x).bB j).map a₀ ∈ (Body.branch x).bodyEnv := by
          have hj_eq : ((Body.branch x).bB j).map a₀ = Q.torusMap (j.cast hGen) (torusBasisBMap a₀) := by
            rw [extra05E_bodyBranch_bB_of_punctured' hBx hGen j, Q.hbB_eq]
          rw [hj_eq, hBenv_eq]
          refine Or.inr (mem_iUnion.mpr ⟨j.cast hGen, torusBasisBMap a₀, ?_, rfl⟩)
          refine ⟨((⟨torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_torusAntiE0]⟩,
            ⟨basePointS1.1, basePointS1.2⟩),
            ⟨torusAntiE0, by rw [mem_closedBall_zero_iff, norm_torusAntiE0]⟩), ⟨?_, trivial⟩, ?_⟩
          · change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖basePointS1.1 - torusBaseE0‖ ^ 2
            have hdiff : torusAntiE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 := by
              ext i; fin_cases i <;> (simp [torusAntiE0, torusBaseE0]; try ring)
            have hnorm : ‖torusAntiE0 - torusBaseE0‖ = 2 := by
              rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                norm_torusBaseE0, mul_one]
            rw [hnorm]; nlinarith [sq_nonneg ‖basePointS1.1 - torusBaseE0‖]
          · unfold torusBasisBMap a₀ extra05E_baseAttPt; simp [rotAngle2D]
        rintro (j | j)
        · exact ⟨((Body.branch x).bA j).map a₀, hbA_sub j, ⟨a₀.1, (chA.CA x j).disc.agrees_boundary a₀⟩⟩
        · exact ⟨((Body.branch x).bB j).map a₀, hbB_sub j, ⟨a₀.1, (chB.CB x j).disc.agrees_boundary a₀⟩⟩
      have hSub : (B_push x).bodyEnv ∪ (B_push x).openCapsEnv ⊆
          (Body.branch x).bodyEnv ∪ ⋃ s, C_top s := by
        rw [hB_eq, hOpen_eq]
        refine union_subset_union Subset.rfl (union_subset ?_ ?_)
        · exact iUnion_subset fun j =>
            (Set.image_subset_range _ _).trans (Set.subset_iUnion C_top (.inl j))
        · exact iUnion_subset fun j =>
            (Set.image_subset_range _ _).trans (Set.subset_iUnion C_top (.inr j))
      exact (extra05E_sub25_fullBranch_small η_fill (hBody_diam x) hC_diam hBC).2.mono hSub
  -- Helper: `bodyEnv` and `openCapsEnv` clear `v5cStage1ExtObstacle S1 x.1`
  have hBody_clear_ext : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (Body.branch x).bodyEnv (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
    intro x
    cases hBx : Body.branch x with
    | embedded E => simpa [Extra05ESub25BodyBranch.bodyEnv] using E.hRange_clear_ext
    | punctured Q => simpa [Extra05ESub25BodyBranch.bodyEnv] using Q.hBody_clear_ext
  have hOpen_clear_ext : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (B_push x).openCapsEnv (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
    intro x
    cases hBx : Body.branch x with
    | embedded E =>
      rw [extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx]
      exact E.hRange_clear_ext.mono_left (Set.image_subset_range _ _)
    | punctured Q =>
      rw [extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx]
      exact Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => chA.hOpen_disj_ext x j)
        (disjoint_iUnion_left.mpr fun j => chB.hOpen_disj_ext x j)
  -- **Step 3 (Unconditional — `05E_02`)**: package `SwarmOblig2BBranchResolution` & assemble `S2_r1`
  let R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill) := {
    hG_eq := sep.hG_eq
    branchA := fun k j h => B_push ⟨k, ⟨.inl j, h⟩⟩
    branchB := fun k j h => B_push ⟨k, ⟨.inr j, h⟩⟩
    parBodies_pw := fun x y hxy => by
      have hdisj : Disjoint (B_push x).bodyEnv (B_push y).bodyEnv := by
        dsimp only [B_push]
        rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x,
          extra05E_toPushedBranchData_bodyEnv Body chA chB y]
        exact Body.bodies_pw hxy
      rcases x with ⟨k₁, ⟨j₁ | j₁, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨j₂ | j₂, h₂⟩⟩ <;> exact hdisj
    parBody_disj_foreign_stage1 := fun k l hkl j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint (B_push x).bodyEnv (S1.T l).stage.toThickened.thickening := by
        rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]
        refine (hBody_clear_ext x).mono_right ?_
        rw [hx]
        exact (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          (S1.T m.1).stage.toThickened.thickening) ⟨l, hkl.symm⟩).trans
          (subset_union_left.trans subset_union_left)
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ => by
      cases hk₂ : S1.kind k₂ j₂ with
      | parallelTorus => trivial
      | localFill =>
        have hLB_sub (k : Qv.Q.S.κ) :
            (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
            SwarmV5Close.v5cStage1ExtObstacle S1 k := by
          intro y hy
          have hy' : y ∈ (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂}) :=
            Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le)) hy
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, by simpa [hk₂] using hy'⟩⟩))
        have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
            Disjoint ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv)
              ((S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})) :=
          (Disjoint.union_left
            (by rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]; exact hBody_clear_ext x)
            (hOpen_clear_ext x)).mono_right (hLB_sub x.1)
        exact ⟨hOne ⟨k₁, ⟨.inl j₁, h₁⟩⟩, hOne ⟨k₁, ⟨.inr j₁, h₁⟩⟩⟩
    parOpenCaps_disj_stage1 := fun k l j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint (B_push x).openCapsEnv (S1.T l).stage.toThickened.thickening := by
        cases hBx : Body.branch x with
        | embedded E =>
          rw [extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx]
          by_cases hlk : l = k
          · rw [hlk, ← hx]
            exact E.hOpen_lower.mono_left (Set.image_mono (by exact fun p hp => hp.1))
          · have hSub : (S1.T l).stage.toThickened.thickening ⊆
                SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
              rw [hx]
              exact (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
                (S1.T m.1).stage.toThickened.thickening) ⟨l, hlk⟩).trans
                (subset_union_left.trans subset_union_left)
            exact (E.hRange_clear_ext.mono_left (Set.image_subset_range _ _)).mono_right hSub
        | punctured Q =>
          rw [extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx]
          exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun i => chA.hOpen_disj_stage1 x i l)
            (disjoint_iUnion_left.mpr fun i => chB.hOpen_disj_stage1 x i l)
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have hCore : Disjoint (B_push x).openCapsEnv (B_push y).bodyEnv := by
        dsimp only [B_push]
        rw [extra05E_toPushedBranchData_bodyEnv Body chA chB y]
        cases hBx : Body.branch x with
        | embedded E =>
          rw [extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx]
          have hSub : E.C.disc.framing '' handleInterior ⊆ (Body.branch x).bodyEnv := by
            rw [hBx]; exact Set.image_subset_range _ _
          exact (Body.bodies_pw hxy).mono_left hSub
        | punctured Q =>
          rw [extra05E_toPushedBranchData_openCapsEnv_punctured Body chA chB x hBx]
          exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun j => chA.hOpen_disj_body x j y)
            (disjoint_iUnion_left.mpr fun j => chB.hOpen_disj_body x j y)
      rcases x with ⟨k₁, ⟨j₁ | j₁, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨j₂ | j₂, h₂⟩⟩ <;> exact hCore
    parOwnCollar := fun k j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv)
            ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) :=
        (Disjoint.union_left
          (by rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]; exact hBody_clear_ext x)
          (hOpen_clear_ext x)).mono_right (by rw [hx]; exact subset_union_left.trans subset_union_right)
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    parForeignCollar := fun k l hkl j h => by
      have hOne (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.1 = k) :
          Disjoint ((B_push x).bodyEnv ∪ (B_push x).openCapsEnv)
            (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
        have hSub : Set.range (Qv.Q.S.outerCollar l).collarMap ⊆
            SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
          rw [hx]
          exact (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
            Set.range (Qv.Q.S.outerCollar m.1).collarMap) ⟨l, hkl.symm⟩).trans
            (subset_union_right.trans subset_union_right)
        exact (Disjoint.union_left
          (by rw [extra05E_toPushedBranchData_bodyEnv Body chA chB x]; exact hBody_clear_ext x)
          (hOpen_clear_ext x)).mono_right hSub
      exact ⟨hOne ⟨k, ⟨.inl j, h⟩⟩ rfl, hOne ⟨k, ⟨.inr j, h⟩⟩ rfl⟩
    parSmall := fun k j h => ⟨hPush_small ⟨k, ⟨.inl j, h⟩⟩, hPush_small ⟨k, ⟨.inr j, h⟩⟩⟩
  }
  exact R

#print axioms cdx25B_branchResolution
end Poincare4DModern.Core
