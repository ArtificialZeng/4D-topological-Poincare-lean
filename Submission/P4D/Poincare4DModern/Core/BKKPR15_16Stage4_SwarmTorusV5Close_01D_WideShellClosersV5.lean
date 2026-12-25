import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_01C_WideShellAssemblerV5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 01D: V5 Stage-1 External Obstacle & Branch-Resolution Closers
(`BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5`)

Packages the output of `swarmV5Close_assemble_wideShell_general` (`01C`) directly into literal
`SwarmV5.SwarmOblig2BBranchResolution S1 η_branch`:
1. **`v5cStage1ExtObstacle`** & **`isClosed_v5cStage1ExtObstacle`**: Standard closed Stage-1
   external obstacle (foreign Stage-1 thickenings, closed `.localFill` balls, own closed half outer
   collar, foreign outer collars).
2. **`swarmV5Close_branchResolution_of_wideShellSpec`**: Direct closer from a thickening-avoiding
   wide-shell spec.
3. **`swarmV5Close_branchResolution_of_pushed_branches`**: Functorial push-forward closer from any
   global `Ψ : SmoothDiffeo4D M` image of core-avoiding assembled branches.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section WideShellClosersV5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v5c_lf_of_hasControlDiameter_and_meet'
    {κ : Type*} {r : M → HalfLine} {η : ControlRadius}
    (hr_cont : Continuous r) (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {F S : κ → Set M} (hF_lf : LocallyFinite F)
    (hmeet : ∀ k : κ, (S k ∩ F k).Nonempty) (hsmall : ∀ k : κ, HasControlDiameter r η (S k)) :
    LocallyFinite S := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hF_lf ?_
  intro R; obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η R
  refine ⟨R + C, fun k x hx hxr => ?_⟩
  obtain ⟨y, hyS, hyF⟩ := hmeet k
  have hd' : |(r x).1 - (r y).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (hsmall k x hx y hyS).le.trans (hC _ hxr)
  exact ⟨y, hyF, by linarith [(abs_le.mp hd').1]⟩

/-- Standard Stage-1 external closed obstacle `v5cStage1ExtObstacle S1 k`: foreign Stage-1 thickenings,
all closed `.localFill` balls, own closed half outer collar, and all foreign outer collars! -/
def v5cStage1ExtObstacle
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) : Set M :=
  (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
  (⋃ k₂ : Qv.Q.S.κ, ⋃ j₂ : Fin (S1.C k₂).g,
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
    | .parallelTorus .. => ∅) ∪
  (((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
   ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.outerCollar l.1).collarMap)

lemma isClosed_v5cStage1ExtObstacle
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    IsClosed (v5cStage1ExtObstacle S1 k) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hStage1_lf : LocallyFinite (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine v5c_lf_of_hasControlDiameter_and_meet' P.continuous_r P.proper_r Qv.Q.S.whitney_lf
      (fun l => ⟨(Qv.Q.S.b_W l).map a₀, (S1.T l).stage.toThickened.bdry_subset ⟨a₀, rfl⟩,
        ⟨a₀.1, (Qv.Q.S.whitney l).agrees_boundary a₀⟩⟩) S1.stage1_small_capSep
  have hFor_cl : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) :=
    (hStage1_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  have hLoc_cl : IsClosed (⋃ k₂ : Qv.Q.S.κ, ⋃ j₂ : Fin (S1.C k₂).g,
      match S1.kind k₂ j₂ with
      | .localFill .. =>
          (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
      | .parallelTorus .. => ∅) := by
    have hPrep_in_handle (k₂ : Qv.Q.S.κ) (p : StandardHandle) :
        ∃ q : StandardHandle, preparedThinMap (S1.ρ k₂).1 (S1.B.a k₂) (handleToEuc4 p) = handleToEuc4 q := by
      let s : ℝ := thinNormalScale (S1.ρ k₂).1 (2 * S1.B.a k₂) (2 * ‖(p.1 : Euc 2)‖)
      have hρle1 : (S1.ρ k₂).1 ≤ 1 := (S1.ρ k₂).2.2.trans (S1.B.base k₂).ρmax_le
      have hs0 : 0 ≤ s := le_trans (S1.ρ k₂).2.1.le (thinNormalScale_bounds hρle1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρle1 _).2
      refine ⟨(p.1, ⟨s • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), ?_⟩
      simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ext <;> simp [s, smul_smul]
    have hF_cont (k₂ : Qv.Q.S.κ) : Continuous ((S1.B.base k₂).F (S1.ρ k₂)) := by
      have ha_room := S1.B.a_room k₂
      have ha_pos : 0 < S1.B.a k₂ := lt_trans (Qv.Q.bandStart_pos k₂) ha_room.1
      have hPrep_cd : ContDiff ℝ ∞ (preparedThinMap (S1.ρ k₂).1 (S1.B.a k₂)) :=
        (contDiff_affDisc4DInv 0 2).comp
          ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))
      exact (Qv.Q.S.whitney k₂).contMDiff_extMap.continuous.comp hPrep_cd.continuous
    have hPer_cpt (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g) : IsCompact (match S1.kind k₂ j₂ with
        | .localFill .. => (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
        | .parallelTorus .. => ∅) := by
      cases S1.kind k₂ j₂ with
      | parallelTorus => exact isCompact_empty
      | localFill =>
        have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂} :=
          isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
        exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image (hF_cont k₂)
    have hSub_k (k₂ : Qv.Q.S.κ) :
        (⋃ j₂ : Fin (S1.C k₂).g, match S1.kind k₂ j₂ with
          | .localFill .. => (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
          | .parallelTorus .. => ∅) ⊆ Set.range (Qv.Q.S.whitney k₂).framing := by
      refine iUnion_subset fun j₂ => ?_
      cases S1.kind k₂ j₂ with
      | parallelTorus => exact empty_subset _
      | localFill =>
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
        obtain ⟨q, hq⟩ := hPrep_in_handle k₂ p
        exact ⟨q, by change (Qv.Q.S.whitney k₂).framing q = (Qv.Q.S.whitney k₂).extMap _; rw [hq, (Qv.Q.S.whitney k₂).extMap_eq q]⟩
    exact (Qv.Q.S.whitney_lf.subset hSub_k).isClosed_iUnion fun k₂ => (isCompact_iUnion (hPer_cpt k₂)).isClosed
  have hCol_cl : IsClosed (((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
      ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) := by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed.union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
  exact (hFor_cl.union hLoc_cl).union hCol_cl

lemma v5cStage1ExtObstacle_foreign_stage1_sub
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {k l : Qv.Q.S.κ} (hkl : k ≠ l) :
    (S1.T l).stage.toThickened.thickening ⊆ v5cStage1ExtObstacle S1 k :=
  (subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
    (S1.T m.1).stage.toThickened.thickening) ⟨l, hkl.symm⟩).trans (subset_union_left.trans subset_union_left)

lemma v5cStage1ExtObstacle_ownCollar_sub
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf ⊆ v5cStage1ExtObstacle S1 k :=
  subset_union_left.trans subset_union_right

lemma v5cStage1ExtObstacle_foreignCollar_sub
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {k l : Qv.Q.S.κ} (hkl : k ≠ l) :
    Set.range (Qv.Q.S.outerCollar l).collarMap ⊆ v5cStage1ExtObstacle S1 k :=
  (subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
    Set.range (Qv.Q.S.outerCollar m.1).collarMap) ⟨l, hkl.symm⟩).trans (subset_union_right.trans subset_union_right)

lemma v5cStage1ExtObstacle_localFill_disj
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k₁ k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g)
    {SA SB : Set M}
    (hA : Disjoint SA (v5cStage1ExtObstacle S1 k₁))
    (hB : Disjoint SB (v5cStage1ExtObstacle S1 k₁)) :
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint SA LB ∧ Disjoint SB LB
    | .parallelTorus .. => True := by
  generalize hk : S1.kind k₂ j₂ = x
  cases x with
  | parallelTorus => trivial
  | localFill =>
    have hLB_sub :
        (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
        v5cStage1ExtObstacle S1 k₁ := by
      intro z hz
      refine Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, ?_⟩⟩))
      rw [hk]
      exact Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le)) hz
    exact ⟨hA.mono_right hLB_sub, hB.mono_right hLB_sub⟩

/-- **Direct V5 `SwarmV5.SwarmOblig2BBranchResolution` Closer (`swarmV5Close_branchResolution_of_wideShellSpec`)**:
Packages the output of `swarmV5Close_assemble_wideShell_general` (with `S_lower k = (S1.T k).stage.toThickened.thickening`
and `Z_ext k = v5cStage1ExtObstacle S1 k`) straight into a literal `SwarmV5.SwarmOblig2BBranchResolution S1 η_branch`! -/
theorem swarmV5Close_branchResolution_of_wideShellSpec
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmV5CloseWideShellSpec S1
      (fun k => (S1.T k).stage.toThickened.thickening) (v5cStage1ExtObstacle S1) η_branch)
    (hOpen_S1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
      Disjoint (sp.choiceA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
      Disjoint (sp.choiceB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening)
    (hOpen_Zext : ∀ k (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
      Disjoint (sp.choiceA k j h).openCapsEnv (v5cStage1ExtObstacle S1 k) ∧
      Disjoint (sp.choiceB k j h).openCapsEnv (v5cStage1ExtObstacle S1 k))
    (hOpen_other : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sp.hG_eq), x ≠ y →
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (sp.choiceA x.1 j h).openCapsEnv | .inr j, h => (sp.choiceB x.1 j h).openCapsEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (sp.choiceA y.1 j h).coarseBodyEnv | .inr j, h => (sp.choiceB y.1 j h).coarseBodyEnv)) :
    ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 η_branch,
      R.hG_eq = sp.hG_eq ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        (R.branchA k j h).bodyEnv ⊆ (sp.choiceA k j h).coarseBodyEnv ∧
        (R.branchA k j h).openCapsEnv ⊆ (sp.choiceA k j h).openCapsEnv) ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        (R.branchB k j h).bodyEnv ⊆ (sp.choiceB k j h).coarseBodyEnv ∧
        (R.branchB k j h).openCapsEnv ⊆ (sp.choiceB k j h).openCapsEnv) := by
  obtain ⟨branchA, branchB, hPw, hA, hB⟩ := swarmV5Close_assemble_wideShell_general sp
  refine ⟨{
    hG_eq := sp.hG_eq
    branchA := branchA
    branchB := branchB
    parBodies_pw := fun x y hxy => by
      have h := hPw hxy
      rcases x with ⟨_, ⟨_ | _, _⟩⟩ <;> rcases y with ⟨_, ⟨_ | _, _⟩⟩ <;> exact h
    parBody_disj_foreign_stage1 := fun k l hkl j h =>
      ⟨(hA k j h).1.mono_right (v5cStage1ExtObstacle_foreign_stage1_sub S1 hkl),
       (hB k j h).1.mono_right (v5cStage1ExtObstacle_foreign_stage1_sub S1 hkl)⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ =>
      v5cStage1ExtObstacle_localFill_disj S1 k₁ k₂ j₂
        (Disjoint.union_left (hA k₁ j₁ h₁).1 ((hOpen_Zext k₁ j₁ h₁).1.mono_left (hA k₁ j₁ h₁).2.2.1))
        (Disjoint.union_left (hB k₁ j₁ h₁).1 ((hOpen_Zext k₁ j₁ h₁).2.mono_left (hB k₁ j₁ h₁).2.2.1))
    parOpenCaps_disj_stage1 := fun k l j h =>
      ⟨(hOpen_S1 k l j h).1.mono_left (hA k j h).2.2.1,
       (hOpen_S1 k l j h).2.mono_left (hB k j h).2.2.1⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have h := hOpen_other x y hxy
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩
      · exact h.mono (hA k₁ a h₁).2.2.1 (hA k₂ b h₂).2.1
      · exact h.mono (hA k₁ a h₁).2.2.1 (hB k₂ b h₂).2.1
      · exact h.mono (hB k₁ a h₁).2.2.1 (hA k₂ b h₂).2.1
      · exact h.mono (hB k₁ a h₁).2.2.1 (hB k₂ b h₂).2.1
    parOwnCollar := fun k j h =>
      ⟨Disjoint.union_left
          ((hA k j h).1.mono_right (v5cStage1ExtObstacle_ownCollar_sub S1 k))
          ((hOpen_Zext k j h).1.mono (hA k j h).2.2.1 (v5cStage1ExtObstacle_ownCollar_sub S1 k)),
       Disjoint.union_left
          ((hB k j h).1.mono_right (v5cStage1ExtObstacle_ownCollar_sub S1 k))
          ((hOpen_Zext k j h).2.mono (hB k j h).2.2.1 (v5cStage1ExtObstacle_ownCollar_sub S1 k))⟩
    parForeignCollar := fun k l hkl j h =>
      ⟨Disjoint.union_left
          ((hA k j h).1.mono_right (v5cStage1ExtObstacle_foreignCollar_sub S1 hkl))
          ((hOpen_Zext k j h).1.mono (hA k j h).2.2.1 (v5cStage1ExtObstacle_foreignCollar_sub S1 hkl)),
       Disjoint.union_left
          ((hB k j h).1.mono_right (v5cStage1ExtObstacle_foreignCollar_sub S1 hkl))
          ((hOpen_Zext k j h).2.mono (hB k j h).2.2.1 (v5cStage1ExtObstacle_foreignCollar_sub S1 hkl))⟩
    parSmall := fun k j h => ⟨(hA k j h).2.2.2, (hB k j h).2.2.2⟩ },
    rfl,
    fun k j h => ⟨(hA k j h).2.1, (hA k j h).2.2.1⟩,
    fun k j h => ⟨(hB k j h).2.1, (hB k j h).2.2.1⟩⟩

/-- **Branch-Resolution Push-Forward**:
Packages any global `Ψ : SmoothDiffeo4D M` image `(bA', bB')` of an assembled `S_lower`-avoiding
family `(branchA, branchB)` (each constructed via `swarmV5Close_pushedBranch_mapDiffeoRel`) into a
literal `SwarmV5.SwarmOblig2BBranchResolution S1 η_branch`! -/
theorem swarmV5Close_branchResolution_of_pushed_branches
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S_lower : Qv.Q.S.κ → Set M}
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (branchA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      S1.isParTorus k (j.cast (hG_eq k)) →
        SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j) (S_lower k))
    (branchB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      S1.isParTorus k (j.cast (hG_eq k)) →
        SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j) (S_lower k))
    (hPw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq =>
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).bodyEnv | .inr j, h => (branchB x.1 j h).bodyEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv))
    (hOpen_other : ∀ x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq, x ≠ y →
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).openCapsEnv | .inr j, h => (branchB x.1 j h).openCapsEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv))
    (Ψ : SmoothDiffeo4D M)
    (bA' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      S1.isParTorus k (j.cast (hG_eq k)) →
        SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j)
          (S1.T k).stage.toThickened.thickening)
    (bB' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      S1.isParTorus k (j.cast (hG_eq k)) →
        SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j)
          (S1.T k).stage.toThickened.thickening)
    (hbodyA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      (bA' k j h).bodyEnv = Ψ '' (branchA k j h).bodyEnv)
    (hbodyB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      (bB' k j h).bodyEnv = Ψ '' (branchB k j h).bodyEnv)
    (hopenA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      (bA' k j h).openCapsEnv = Ψ '' (branchA k j h).openCapsEnv)
    (hopenB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      (bB' k j h).openCapsEnv = Ψ '' (branchB k j h).openCapsEnv)
    (hΨ_ZextA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (Ψ '' ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv)) (v5cStage1ExtObstacle S1 k))
    (hΨ_ZextB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (Ψ '' ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)) (v5cStage1ExtObstacle S1 k))
    (hΨ_openS1A : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (Ψ '' (branchA k j h).openCapsEnv) (S1.T l).stage.toThickened.thickening)
    (hΨ_openS1B : ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint (Ψ '' (branchB k j h).openCapsEnv) (S1.T l).stage.toThickened.thickening)
    (hΨ_smA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      HasControlDiameter r η_branch (Ψ '' ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv)))
    (hΨ_smB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      HasControlDiameter r η_branch (Ψ '' ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv))) :
    ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 η_branch,
      R.hG_eq = hG_eq ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
        (R.branchA k j h).bodyEnv = Ψ '' (branchA k j h).bodyEnv ∧
        (R.branchA k j h).openCapsEnv = Ψ '' (branchA k j h).openCapsEnv) ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
        (R.branchB k j h).bodyEnv = Ψ '' (branchB k j h).bodyEnv ∧
        (R.branchB k j h).openCapsEnv = Ψ '' (branchB k j h).openCapsEnv) := by
  refine ⟨{
    hG_eq := hG_eq
    branchA := bA'
    branchB := bB'
    parBodies_pw := fun x y hxy => by
      have h := Set.disjoint_image_of_injective Ψ.injective (hPw hxy)
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩ <;> dsimp only at h ⊢
      · rw [hbodyA k₁ a h₁, hbodyA k₂ b h₂]; exact h
      · rw [hbodyA k₁ a h₁, hbodyB k₂ b h₂]; exact h
      · rw [hbodyB k₁ a h₁, hbodyA k₂ b h₂]; exact h
      · rw [hbodyB k₁ a h₁, hbodyB k₂ b h₂]; exact h
    parBody_disj_foreign_stage1 := fun k l hkl j h => by
      rw [hbodyA k j h, hbodyB k j h]
      exact ⟨(hΨ_ZextA k j h).mono (Set.image_mono subset_union_left)
          (v5cStage1ExtObstacle_foreign_stage1_sub S1 hkl),
        (hΨ_ZextB k j h).mono (Set.image_mono subset_union_left)
          (v5cStage1ExtObstacle_foreign_stage1_sub S1 hkl)⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ =>
      v5cStage1ExtObstacle_localFill_disj S1 k₁ k₂ j₂
        (by rw [hbodyA k₁ j₁ h₁, hopenA k₁ j₁ h₁, ← Set.image_union]; exact hΨ_ZextA k₁ j₁ h₁)
        (by rw [hbodyB k₁ j₁ h₁, hopenB k₁ j₁ h₁, ← Set.image_union]; exact hΨ_ZextB k₁ j₁ h₁)
    parOpenCaps_disj_stage1 := fun k l j h => by
      rw [hopenA k j h, hopenB k j h]; exact ⟨hΨ_openS1A k l j h, hΨ_openS1B k l j h⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have h := Set.disjoint_image_of_injective Ψ.injective (hOpen_other x y hxy)
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩ <;> dsimp only at h ⊢
      · rw [hopenA k₁ a h₁, hbodyA k₂ b h₂]; exact h
      · rw [hopenA k₁ a h₁, hbodyB k₂ b h₂]; exact h
      · rw [hopenB k₁ a h₁, hbodyA k₂ b h₂]; exact h
      · rw [hopenB k₁ a h₁, hbodyB k₂ b h₂]; exact h
    parOwnCollar := fun k j h => by
      rw [hbodyA k j h, hopenA k j h, hbodyB k j h, hopenB k j h, ← Set.image_union, ← Set.image_union]
      exact ⟨(hΨ_ZextA k j h).mono_right (v5cStage1ExtObstacle_ownCollar_sub S1 k),
        (hΨ_ZextB k j h).mono_right (v5cStage1ExtObstacle_ownCollar_sub S1 k)⟩
    parForeignCollar := fun k l hkl j h => by
      rw [hbodyA k j h, hopenA k j h, hbodyB k j h, hopenB k j h, ← Set.image_union, ← Set.image_union]
      exact ⟨(hΨ_ZextA k j h).mono_right (v5cStage1ExtObstacle_foreignCollar_sub S1 hkl),
        (hΨ_ZextB k j h).mono_right (v5cStage1ExtObstacle_foreignCollar_sub S1 hkl)⟩
    parSmall := fun k j h => by
      rw [hbodyA k j h, hopenA k j h, hbodyB k j h, hopenB k j h, ← Set.image_union, ← Set.image_union]
      exact ⟨hΨ_smA k j h, hΨ_smB k j h⟩ },
    rfl,
    fun k j h => ⟨hbodyA k j h, hopenA k j h⟩,
    fun k j h => ⟨hbodyB k j h, hopenB k j h⟩⟩

end WideShellClosersV5

#print axioms swarmV5Close_branchResolution_of_wideShellSpec
#print axioms swarmV5Close_branchResolution_of_pushed_branches

end SwarmV5Close

end Poincare4DModern.Core
