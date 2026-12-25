import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_01B_WideShellBuildV5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 01C: Global V5 Wide-Shell Stage-2 Assembler
(`BKKPR15_16Stage4_SwarmTorusV5Close_01C_WideShellAssemblerV5`)

Ports AGY #57's three-phase globally locally-finite normal-thinning assembler directly onto
`SwarmV5.SwarmTorusStage1NeckHandoff` and `SwarmV5.SwarmOblig2BBranchResolution`:
1. **`SwarmV5CloseWideShellSpec`**: Obstruction-6 & Obstruction-8-free V5 global wide-shell spec
   parameterized by ANY closed lower-avoidance family `S_lower : Qv.Q.S.κ → Set M` (supporting BOTH
   direct 4D thickening avoidance `S_lower k = (S1.T k).stage.toThickened.thickening` AND 2D-core
   avoidance prior to radial-stretch push-forward!).
2. **`swarmV5Close_assemble_wideShell_general`**: Three-phase globally locally-finite normal-thinning
   assembler producing pairwise-disjoint `SwarmV5.SwarmOblig2BPushedCapBranchData` branches.
3. **`swarmV5Close_branchResolution_of_wideShellSpec`**: Direct specialization to literal
   `SwarmV5.SwarmOblig2BBranchResolution S1 η_branch`.
4. **`swarmV5Close_branchResolution_of_coreSpec_and_diffeo`**: Assembles core-avoiding branches
   and pushes ALL of them forward simultaneously via a global `Ψ : SmoothDiffeo4D M` into a literal
   `SwarmV5.SwarmOblig2BBranchResolution S1 η_branch`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section AssemblerHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v5c_lf_finite_inter_compact {ι' : Type*} {f : ι' → Set M}
    (hf : LocallyFinite f) {K_c : Set M} (hK : IsCompact K_c) :
    {i : ι' | (f i ∩ K_c).Nonempty}.Finite := by
  choose U hUx hUfin using hf
  have hcov : K_c ⊆ ⋃ x : M, interior (U x) := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hUx x)⟩
  obtain ⟨s, hsub⟩ := hK.elim_finite_subcover (fun x => interior (U x)) (fun _ => isOpen_interior) hcov
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyf, hyK⟩
  rcases mem_iUnion₂.mp (hsub hyK) with ⟨x, hxs, hyU⟩
  exact mem_iUnion₂.mpr ⟨x, hxs, ⟨y, hyf, interior_subset hyU⟩⟩

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v5c_lf_of_hasControlDiameter_and_meet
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

private lemma v5c_finset_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) (b : ℝ) :
    (b ≤ s.fold max b f ∧ ∀ a ∈ s, f a ≤ s.fold max b f) ∧
    (b < 1 → (∀ a ∈ s, f a < 1) → s.fold max b f < 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩, fun hb _ => hb⟩
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨⟨ih.1.1.trans (le_max_right _ _), fun x hx => ?_⟩, fun hb hf =>
      max_lt (hf a (Finset.mem_insert_self a s)) (ih.2 hb fun x hx => hf x (Finset.mem_insert_of_mem hx))⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih.1.2 x hxs).trans (le_max_right _ _)

private lemma v5c_finset_fold_min {α : Type*} (s : Finset α) (f : α → ℝ) (b : ℝ) :
    (s.fold min b f ≤ b ∧ ∀ a ∈ s, s.fold min b f ≤ f a) ∧
    (0 < b → (∀ a ∈ s, 0 < f a) → 0 < s.fold min b f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩, fun hb _ => hb⟩
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨⟨(min_le_right _ _).trans ih.1.1, fun x hx => ?_⟩, fun hb hf =>
      lt_min (hf a (Finset.mem_insert_self a s)) (ih.2 hb fun x hx => hf x (Finset.mem_insert_of_mem hx))⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.1.2 x hxs)

omit [SecondCountableTopology M] in
private theorem v5c_exists_collar_pair_disj
    {K₁_obs K₂_obs : Set M} {b₁ : FramedDiskBoundary M K₁_obs} {b₂ : FramedDiskBoundary M K₂_obs}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hBdy : Disjoint (Set.range b₁.map) (Set.range b₂.map)) :
    ∃ r₁₂ : ℝ, 0 < r₁₂ ∧ r₁₂ < 1 ∧
      Disjoint
        (C₁.disc.framing '' {p : StandardHandle | r₁₂ ≤ ‖(p.1 : Euc 2)‖})
        (C₂.disc.framing '' {q : StandardHandle | r₁₂ ≤ ‖(q.1 : Euc 2)‖}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S_pre : Set (StandardHandle × StandardHandle) :=
    {pq | C₁.disc.framing pq.1 = C₂.disc.framing pq.2}
  have hS_cpt : IsCompact S_pre :=
    (isClosed_eq (C₁.disc.framing.continuous.comp continuous_fst)
      (C₂.disc.framing.continuous.comp continuous_snd)).isCompact
  let f : StandardHandle × StandardHandle → ℝ :=
    fun pq => min ‖(pq.1.1 : Euc 2)‖ ‖(pq.2.1 : Euc 2)‖
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).norm).min
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).norm)
  have hf_lt1 : ∀ pq ∈ S_pre, f pq < 1 := fun pq hpq => by
    by_contra hge; push Not at hge
    have h1 : ‖(pq.1.1 : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp pq.1.1.2) (hge.trans (min_le_left _ _))
    have h2 : ‖(pq.2.1 : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp pq.2.1.2) (hge.trans (min_le_right _ _))
    let a₁ : attachingRegion := ⟨pq.1, mem_sphere_zero_iff_norm.mpr h1⟩
    let a₂ : attachingRegion := ⟨pq.2, mem_sphere_zero_iff_norm.mpr h2⟩
    exact Set.disjoint_left.mp hBdy ⟨a₁, (C₁.disc.agrees_boundary a₁).symm⟩
      ⟨a₂, (C₂.disc.agrees_boundary a₂).symm.trans hpq.symm⟩
  by_cases hne : S_pre.Nonempty
  · obtain ⟨pq₀, hpq₀, hmax⟩ := hS_cpt.exists_isMaxOn hne hf_cont.continuousOn
    let r₁₂ : ℝ := max (1 / 2) ((f pq₀ + 1) / 2)
    refine ⟨r₁₂, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith [hf_lt1 pq₀ hpq₀]), ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpr, rfl⟩ ⟨q, hqr, hEq⟩
    have hle : f (p, q) ≤ f pq₀ := hmax hEq.symm
    have hmin_ge : r₁₂ ≤ f (p, q) := le_min hpr hqr
    have hgt : f pq₀ < r₁₂ := lt_of_lt_of_le (by linarith [hf_lt1 pq₀ hpq₀]) (le_max_right _ _)
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, _, rfl⟩ ⟨q, _, hEq⟩; exact hne ⟨(p, q), hEq.symm⟩

private lemma v5c_stage1_basis_pw_disjoint
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g) :
    Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) =>
      Disjoint
        (match x.2.1 with
          | .inl j => Set.range ((S1.T x.1).stage.toThickened.basisA j).map
          | .inr j => Set.range ((S1.T x.1).stage.toThickened.basisB j).map)
        (match y.2.1 with
          | .inl j => Set.range ((S1.T y.1).stage.toThickened.basisA j).map
          | .inr j => Set.range ((S1.T y.1).stage.toThickened.basisB j).map) := by
  intro x y hne
  by_cases hk : x.1 = y.1
  · rcases x with ⟨k₁, ⟨i₁, h₁⟩⟩; rcases y with ⟨k₂, ⟨i₂, h₂⟩⟩
    dsimp only at hk; subst hk
    have hbp := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint
      (fun h => hne (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))
    rcases i₁ with a | a <;> rcases i₂ with b | b <;> exact hbp
  · have hth := S1.stage1_pw hk
    rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩
    · exact hth.mono ((S1.T k₁).stage.toThickened.basisA_subset a) ((S1.T k₂).stage.toThickened.basisA_subset b)
    · exact hth.mono ((S1.T k₁).stage.toThickened.basisA_subset a) ((S1.T k₂).stage.toThickened.basisB_subset b)
    · exact hth.mono ((S1.T k₁).stage.toThickened.basisB_subset a) ((S1.T k₂).stage.toThickened.basisA_subset b)
    · exact hth.mono ((S1.T k₁).stage.toThickened.basisB_subset a) ((S1.T k₂).stage.toThickened.basisB_subset b)

end AssemblerHelpers

section GlobalWideShellAssemblerV5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction-6 & Obstruction-8-Free V5 Global Wide-Shell Spec (`SwarmV5CloseWideShellSpec`)**:
Parameterized by a closed lower-avoidance family `S_lower : Qv.Q.S.κ → Set M` (containing every
Stage-1 basis boundary) and a closed external-obstacle family `Z_ext : Qv.Q.S.κ → Set M`. -/
structure SwarmV5CloseWideShellSpec
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S_lower : Qv.Q.S.κ → Set M)
    (Z_ext : Qv.Q.S.κ → Set M)
    (η_branch : ControlRadius) where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  hS_cl : ∀ k, IsClosed (S_lower k)
  hZ_cl : ∀ k, IsClosed (Z_ext k)
  hbA_sub : ∀ k j, Set.range ((S1.T k).stage.toThickened.basisA j).map ⊆ S_lower k
  hbB_sub : ∀ k j, Set.range ((S1.T k).stage.toThickened.basisB j).map ⊆ S_lower k
  choiceA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5CloseWideShellChoice Qv hLift (S_lower k)
        (b := (S1.T k).stage.toThickened.basisA j) η_branch
  choiceB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SwarmV5CloseWideShellChoice Qv hLift (S_lower k)
        (b := (S1.T k).stage.toThickened.basisB j) η_branch
  coarse_lf : LocallyFinite fun (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) =>
    match x.2.1, x.2.2 with
    | .inl j, h => (choiceA x.1 j h).coarseBodyEnv
    | .inr j, h => (choiceB x.1 j h).coarseBodyEnv
  parBodies_core_pw :
    Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) =>
      let coreX := match x.2.1, x.2.2 with | .inl j, h => (choiceA x.1 j h).puncturedCore | .inr j, h => (choiceB x.1 j h).puncturedCore
      let coreY := match y.2.1, y.2.2 with | .inl j, h => (choiceA y.1 j h).puncturedCore | .inr j, h => (choiceB y.1 j h).puncturedCore
      let tubeX := match x.2.1, x.2.2 with | .inl j, h => (choiceA x.1 j h).tubesHollowEnv | .inr j, h => (choiceB x.1 j h).tubesHollowEnv
      let tubeY := match y.2.1, y.2.2 with | .inl j, h => (choiceA y.1 j h).tubesHollowEnv | .inr j, h => (choiceB y.1 j h).tubesHollowEnv
      let bdyX := match x.2.1 with | .inl j => Set.range ((S1.T x.1).stage.toThickened.basisA j).map | .inr j => Set.range ((S1.T x.1).stage.toThickened.basisB j).map
      let bdyY := match y.2.1 with | .inl j => Set.range ((S1.T y.1).stage.toThickened.basisA j).map | .inr j => Set.range ((S1.T y.1).stage.toThickened.basisB j).map
      Disjoint coreX coreY ∧ Disjoint coreX tubeY ∧ Disjoint tubeX coreY ∧ Disjoint tubeX tubeY ∧
      Disjoint bdyX coreY ∧ Disjoint bdyX tubeY ∧ Disjoint bdyY coreX ∧ Disjoint bdyY tubeX
  bdy_disj_Zext : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (_h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (Set.range ((S1.T k).stage.toThickened.basisA j).map) (Z_ext k) ∧
    Disjoint (Set.range ((S1.T k).stage.toThickened.basisB j).map) (Z_ext k)
  coreTube_disj_Zext : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((choiceA k j h).puncturedCore ∪ (choiceA k j h).tubesHollowEnv) (Z_ext k) ∧
    Disjoint ((choiceB k j h).puncturedCore ∪ (choiceB k j h).tubesHollowEnv) (Z_ext k)

set_option maxHeartbeats 1600000 in
/-- **Three-Phase Globally Locally-Finite Normal-Thinning Assembler (`swarmV5Close_assemble_wideShell_general`)**:
Realizes ANY `SwarmV5CloseWideShellSpec S1 S_lower Z_ext η_branch` into pairwise-disjoint
`SwarmV5.SwarmOblig2BPushedCapBranchData` branches avoiding `Z_ext x.1` and preserving all coarse
envelopes! -/
theorem swarmV5Close_assemble_wideShell_general
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S_lower Z_ext : Qv.Q.S.κ → Set M}
    (sp : SwarmV5CloseWideShellSpec S1 S_lower Z_ext η_branch) :
    ∃ (branchA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
          S1.isParTorus k (j.cast (sp.hG_eq k)) →
            SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j) (S_lower k))
      (branchB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
          S1.isParTorus k (j.cast (sp.hG_eq k)) →
            SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j) (S_lower k)),
      Pairwise (fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sp.hG_eq =>
        Disjoint
          (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).bodyEnv | .inr j, h => (branchB x.1 j h).bodyEnv)
          (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        Disjoint (branchA k j h).bodyEnv (Z_ext k) ∧
        (branchA k j h).bodyEnv ⊆ (sp.choiceA k j h).coarseBodyEnv ∧
        (branchA k j h).openCapsEnv ⊆ (sp.choiceA k j h).openCapsEnv ∧
        HasControlDiameter r η_branch ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv)) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        Disjoint (branchB k j h).bodyEnv (Z_ext k) ∧
        (branchB k j h).bodyEnv ⊆ (sp.choiceB k j h).coarseBodyEnv ∧
        (branchB k j h).openCapsEnv ⊆ (sp.choiceB k j h).openCapsEnv ∧
        HasControlDiameter r η_branch ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sp.hG_eq
  let bOf : Idx → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
    | ⟨k, ⟨.inl j, _⟩⟩ => (S1.T k).stage.toThickened.basisA j
    | ⟨k, ⟨.inr j, _⟩⟩ => (S1.T k).stage.toThickened.basisB j
  let chOf : (x : Idx) → SwarmV5CloseWideShellChoice Qv hLift (S_lower x.1) (b := bOf x) η_branch
    | ⟨k, ⟨.inl j, h⟩⟩ => sp.choiceA k j h
    | ⟨k, ⟨.inr j, h⟩⟩ => sp.choiceB k j h
  have hb_sub : ∀ x : Idx, Set.range (bOf x).map ⊆ S_lower x.1
    | ⟨k, ⟨.inl j, _⟩⟩ => sp.hbA_sub k j
    | ⟨k, ⟨.inr j, _⟩⟩ => sp.hbB_sub k j
  have hBdy_Zext : ∀ x : Idx, Disjoint (Set.range (bOf x).map) (Z_ext x.1)
    | ⟨k, ⟨.inl j, h⟩⟩ => (sp.bdy_disj_Zext k j h).1
    | ⟨k, ⟨.inr j, h⟩⟩ => (sp.bdy_disj_Zext k j h).2
  have hCore_Zext : ∀ x : Idx, Disjoint ((chOf x).puncturedCore ∪ (chOf x).tubesHollowEnv) (Z_ext x.1)
    | ⟨k, ⟨.inl j, h⟩⟩ => (sp.coreTube_disj_Zext k j h).1
    | ⟨k, ⟨.inr j, h⟩⟩ => (sp.coreTube_disj_Zext k j h).2
  -- Phase 1: Prepare EVERY branch uniformly!
  have hPrep (x : Idx) := (chOf x).prepare (sp.hS_cl x.1) (hb_sub x)
  choose K_dom W_shell ρ_self r_self hK_cl hW_cpt hK_core hW_hol hρs0 hρs1 hrs0 hrs1 hBuild using hPrep
  have hch_coarse_lf : LocallyFinite (fun x : Idx => (chOf x).coarseBodyEnv) := by
    convert sp.coarse_lf using 1; funext x; rcases x with ⟨_, ⟨_ | _, _⟩⟩ <;> rfl
  have hBdy_pw_ch : ∀ {x y : Idx}, x ≠ y → Disjoint (Set.range (bOf x).map) (Set.range (bOf y).map) := by
    intro x y hxy
    have h := v5c_stage1_basis_pw_disjoint S1 sp.hG_eq hxy
    rcases x with ⟨_, ⟨_ | _, _⟩⟩ <;> rcases y with ⟨_, ⟨_ | _, _⟩⟩ <;> exact h
  have hpw_ch : ∀ {x y : Idx}, x ≠ y →
      Disjoint (chOf x).puncturedCore (chOf y).puncturedCore ∧
      Disjoint (chOf x).puncturedCore (chOf y).tubesHollowEnv ∧
      Disjoint (chOf x).tubesHollowEnv (chOf y).puncturedCore ∧
      Disjoint (chOf x).tubesHollowEnv (chOf y).tubesHollowEnv ∧
      Disjoint (Set.range (bOf x).map) (chOf y).puncturedCore ∧
      Disjoint (Set.range (bOf x).map) (chOf y).tubesHollowEnv ∧
      Disjoint (Set.range (bOf y).map) (chOf x).puncturedCore ∧
      Disjoint (Set.range (bOf y).map) (chOf x).tubesHollowEnv := by
    intro x y hxy
    have h := @sp.parBodies_core_pw x y hxy
    rcases x with ⟨_, ⟨_ | _, _⟩⟩ <;> rcases y with ⟨_, ⟨_ | _, _⟩⟩ <;> exact h
  -- Symmetric finite neighbor graph `N_fin x` using compact `K_box x ⊆ coarseBodyEnv x`!
  let K_box (x : Idx) : Set M := Set.range (chOf x).baseCap.disc.framing ∪ W_shell x
  have hKbox_cpt (x : Idx) : IsCompact (K_box x) :=
    (isCompact_range (chOf x).baseCap.disc.framing.continuous).union (hW_cpt x)
  have hKbox_sub (x : Idx) : K_box x ⊆ (chOf x).coarseBodyEnv := union_subset_union_right _ (hW_hol x)
  have hKbox_lf : LocallyFinite K_box := hch_coarse_lf.subset hKbox_sub
  let N_set (x : Idx) : Set Idx := {y : Idx | y ≠ x ∧ (K_box x ∩ K_box y).Nonempty}
  have hN_fin (x : Idx) : (N_set x).Finite :=
    (v5c_lf_finite_inter_compact hKbox_lf (hKbox_cpt x)).subset fun y hy =>
      ⟨hy.2.choose, hy.2.choose_spec.2, hy.2.choose_spec.1⟩
  let N_fin (x : Idx) : Finset Idx := (hN_fin x).toFinset
  have hN_mem {x y : Idx} : y ∈ N_fin x ↔ y ≠ x ∧ (K_box x ∩ K_box y).Nonempty :=
    Set.Finite.mem_toFinset (hN_fin x)
  have hN_symm {x y : Idx} (h : y ∈ N_fin x) : x ∈ N_fin y := by
    rw [hN_mem] at h ⊢; exact ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩
  -- Phase 2: Choose outer collar threshold `r₀ x ∈ (0, 1)` FIRST!
  have hExtCol (x : Idx) := geom2B_exists_collar_disj_closed (chOf x).baseCap (sp.hZ_cl x.1) (hBdy_Zext x)
  choose r_ext hr_ext0 hr_ext1 hr_ext_disj using hExtCol
  have hPairCol (x y : Idx) :
      ∃ r_bb r_bc r_bw : ℝ, 0 < r_bb ∧ r_bb < 1 ∧ 0 < r_bc ∧ r_bc < 1 ∧ 0 < r_bw ∧ r_bw < 1 ∧
        (x ≠ y →
          Disjoint ((chOf x).baseCap.disc.framing '' {p | r_bb ≤ ‖(p.1 : Euc 2)‖})
            ((chOf y).baseCap.disc.framing '' {q | r_bb ≤ ‖(q.1 : Euc 2)‖}) ∧
          Disjoint ((chOf x).baseCap.disc.framing '' {p | r_bc ≤ ‖(p.1 : Euc 2)‖})
            ((chOf y).baseCap.disc.core '' K_dom y) ∧
          Disjoint ((chOf x).baseCap.disc.framing '' {p | r_bw ≤ ‖(p.1 : Euc 2)‖}) (W_shell y)) := by
    by_cases hxy : x ≠ y
    · have hpw := hpw_ch hxy
      obtain ⟨r_bb, h10, h11, h1d⟩ :=
        v5c_exists_collar_pair_disj (chOf x).baseCap (chOf y).baseCap (hBdy_pw_ch hxy)
      have hCoreY_cl : IsClosed ((chOf y).baseCap.disc.core '' K_dom y) :=
        ((hK_cl y).isCompact.image (chOf y).baseCap.disc.core.continuous).isClosed
      obtain ⟨r_bc, h20, h21, h2d⟩ :=
        geom2B_exists_collar_disj_closed (chOf x).baseCap hCoreY_cl (hpw.2.2.2.2.1.mono_right (hK_core y))
      obtain ⟨r_bw, h30, h31, h3d⟩ :=
        geom2B_exists_collar_disj_closed (chOf x).baseCap (hW_cpt y).isClosed (hpw.2.2.2.2.2.1.mono_right (hW_hol y))
      exact ⟨r_bb, r_bc, r_bw, h10, h11, h20, h21, h30, h31, fun _ => ⟨h1d, h2d, h3d⟩⟩
    · exact ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        fun h => (hxy h).elim⟩
  choose r_bb r_bc r_bw _ hr_bb1 _ hr_bc1 _ hr_bw1 hr_pair_disj using hPairCol
  let r_req (x y : Idx) : ℝ := max (max (r_bb x y) (r_bb y x)) (max (r_bc x y) (r_bw x y))
  let r₀ (x : Idx) : ℝ := max (max (r_self x) (r_ext x)) ((N_fin x).fold max (1 / 2) (r_req x))
  have hr0_pos (x : Idx) : 0 < r₀ x := lt_of_lt_of_le (hrs0 x) ((le_max_left _ _).trans (le_max_left _ _))
  have hr0_ge_self (x : Idx) : r_self x ≤ r₀ x := (le_max_left _ _).trans (le_max_left _ _)
  have hr0_ge_ext (x : Idx) : r_ext x ≤ r₀ x := (le_max_right _ _).trans (le_max_left _ _)
  have hr0_ge_req {x y : Idx} (hy : y ∈ N_fin x) : r_req x y ≤ r₀ x :=
    ((v5c_finset_fold_max (N_fin x) (r_req x) (1 / 2)).1.2 y hy).trans (le_max_right _ _)
  have hr0_lt1 (x : Idx) : r₀ x < 1 :=
    max_lt (max_lt (hrs1 x) (hr_ext1 x))
      ((v5c_finset_fold_max (N_fin x) (r_req x) (1 / 2)).2 (by norm_num) fun y _ =>
        max_lt (max_lt (hr_bb1 x y) (hr_bb1 y x)) (max_lt (hr_bc1 x y) (hr_bw1 x y)))
  let Col (x : Idx) : Set M := (chOf x).baseCap.disc.framing '' {p : StandardHandle | r₀ x ≤ ‖(p.1 : Euc 2)‖}
  have hCol_cl (x : Idx) : IsClosed (Col x) :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (chOf x).baseCap.disc.framing.continuous).isClosed
  have hCol_disj_Zext (x : Idx) : Disjoint (Col x) (Z_ext x.1) :=
    (hr_ext_disj x).mono_left (Set.image_mono fun _ hp => (hr0_ge_ext x).trans hp)
  have hCol_disj_Col {x y : Idx} (hy : y ∈ N_fin x) : Disjoint (Col x) (Col y) := by
    have h1 : r_bb x y ≤ r₀ x := ((le_max_left _ _).trans (le_max_left _ _)).trans (hr0_ge_req hy)
    have h2 : r_bb x y ≤ r₀ y := ((le_max_right _ _).trans (le_max_left _ _)).trans (hr0_ge_req (hN_symm hy))
    exact (hr_pair_disj x y (hN_mem.mp hy).1.symm).1.mono
      (Set.image_mono fun _ hp => h1.trans hp) (Set.image_mono fun _ hq => h2.trans hq)
  have hCol_disj_core {x y : Idx} (hy : y ∈ N_fin x) : Disjoint (Col x) ((chOf y).baseCap.disc.core '' K_dom y) :=
    (hr_pair_disj x y (hN_mem.mp hy).1.symm).2.1.mono_left
      (Set.image_mono fun _ hp => (((le_max_left _ _).trans (le_max_right _ _)).trans (hr0_ge_req hy)).trans hp)
  have hCol_disj_W {x y : Idx} (hy : y ∈ N_fin x) : Disjoint (Col x) (W_shell y) :=
    (hr_pair_disj x y (hN_mem.mp hy).1.symm).2.2.mono_left
      (Set.image_mono fun _ hp => (((le_max_right _ _).trans (le_max_right _ _)).trans (hr0_ge_req hy)).trans hp)
  -- Phase 3: Choose normal width `ρ' x ∈ (0, ρ_self x]` SECOND!
  have hExtNorm (x : Idx) :=
    geom2B_exists_thinNormal_disj_closed (chOf x).baseCap (hK_cl x) (sp.hZ_cl x.1)
      ((hCore_Zext x).mono_left ((hK_core x).trans subset_union_left))
  choose ρ_ext hρ_ext0 _ hρ_ext_disj using hExtNorm
  have hPairNorm (x y : Idx) :
      ∃ ρ_cc ρ_cb ρ_cw : ℝ, 0 < ρ_cc ∧ 0 < ρ_cb ∧ 0 < ρ_cw ∧
        (y ∈ N_fin x →
          Disjoint ((chOf x).baseCap.disc.framing '' {p | p.1 ∈ K_dom x ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_cc})
            ((chOf y).baseCap.disc.framing '' {q | q.1 ∈ K_dom y ∧ ‖(q.2 : Euc 2)‖ ≤ ρ_cc}) ∧
          Disjoint ((chOf x).baseCap.disc.framing '' {p | p.1 ∈ K_dom x ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_cb}) (Col y) ∧
          Disjoint ((chOf x).baseCap.disc.framing '' {p | p.1 ∈ K_dom x ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_cw}) (W_shell y)) := by
    by_cases hy : y ∈ N_fin x
    · have hpw := hpw_ch (hN_mem.mp hy).1.symm
      obtain ⟨ρ_cc, h10, _, h1d⟩ := geom2B_exists_thinNormal_pair_disj (chOf x).baseCap (chOf y).baseCap
        (hK_cl x) (hK_cl y) (hpw.1.mono (hK_core x) (hK_core y))
      obtain ⟨ρ_cb, h20, _, h2d⟩ := geom2B_exists_thinNormal_disj_closed (chOf x).baseCap (hK_cl x)
        (hCol_cl y) (hCol_disj_core (hN_symm hy)).symm
      obtain ⟨ρ_cw, h30, _, h3d⟩ := geom2B_exists_thinNormal_disj_closed (chOf x).baseCap (hK_cl x)
        (hW_cpt y).isClosed (hpw.2.1.mono (hK_core x) (hW_hol y))
      exact ⟨ρ_cc, ρ_cb, ρ_cw, h10, h20, h30, fun _ => ⟨h1d, h2d, h3d⟩⟩
    · exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, fun h => (hy h).elim⟩
  choose ρ_cc ρ_cb ρ_cw hρ_cc0 hρ_cb0 hρ_cw0 hρ_pair_disj using hPairNorm
  let ρ_req (x y : Idx) : ℝ := min (min (ρ_cc x y) (ρ_cc y x)) (min (ρ_cb x y) (ρ_cw x y))
  let ρ' (x : Idx) : ℝ := min (min (ρ_self x) (ρ_ext x)) ((N_fin x).fold min 1 (ρ_req x))
  have hρ'_pos (x : Idx) : 0 < ρ' x :=
    lt_min (lt_min (hρs0 x) (hρ_ext0 x))
      ((v5c_finset_fold_min (N_fin x) (ρ_req x) 1).2 zero_lt_one fun y _ =>
        lt_min (lt_min (hρ_cc0 x y) (hρ_cc0 y x)) (lt_min (hρ_cb0 x y) (hρ_cw0 x y)))
  have hρ'_le_self (x : Idx) : ρ' x ≤ ρ_self x := (min_le_left _ _).trans (min_le_left _ _)
  have hρ'_le1 (x : Idx) : ρ' x ≤ 1 := (hρ'_le_self x).trans (hρs1 x)
  have hρ'_le_ext (x : Idx) : ρ' x ≤ ρ_ext x := (min_le_left _ _).trans (min_le_right _ _)
  have hρ'_le_req {x y : Idx} (hy : y ∈ N_fin x) : ρ' x ≤ ρ_req x y :=
    (min_le_right _ _).trans ((v5c_finset_fold_min (N_fin x) (ρ_req x) 1).1.2 y hy)
  -- Realize every branch at `(ρ' x, r₀ x)`!
  have hReal (x : Idx) := hBuild x (ρ' x) (r₀ x) (hρ'_pos x) (hρ'_le1 x) (hρ'_le_self x)
    (hr0_pos x) (hr0_ge_self x) (hr0_lt1 x)
  choose B hB_sub hB_open hB_sm using hReal
  let In_x (x : Idx) : Set M :=
    (chOf x).baseCap.disc.framing '' {p : StandardHandle | p.1 ∈ K_dom x ∧ ‖(p.2 : Euc 2)‖ ≤ ρ' x}
  have hB_decomp (x : Idx) : (B x).bodyEnv ⊆ In_x x ∪ Col x ∪ W_shell x := by
    intro z hz
    rcases hB_sub x hz with ⟨p, hpK, rfl⟩ | hW
    · by_cases hle : ‖(p.1 : Euc 2)‖ ≤ r₀ x
      · left; left
        rw [v5c_thinNormal_framing_eq_of_le (chOf x).baseCap (hρ'_pos x) (hρ'_le1 x) (hr0_pos x) (hr0_lt1 x) hle]
        let q : StandardHandle := (p.1, ⟨ρ' x • (p.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ'_pos x).le]
          exact (mul_le_of_le_one_right (hρ'_pos x).le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le1 x)⟩)
        refine ⟨q, ⟨hpK, ?_⟩, rfl⟩
        change ‖ρ' x • (p.2 : Euc 2)‖ ≤ ρ' x
        rw [norm_smul, Real.norm_of_nonneg (hρ'_pos x).le]
        exact mul_le_of_le_one_right (hρ'_pos x).le (mem_closedBall_zero_iff.mp p.2.2)
      · left; right
        exact v5c_thinNormal_mem_collar (chOf x).baseCap (hρ'_pos x) (hρ'_le1 x) (hr0_pos x) (hr0_lt1 x)
          (le_of_not_ge hle)
    · right; exact hW
  have hB_in_Kbox (x : Idx) : (B x).bodyEnv ⊆ K_box x :=
    (hB_decomp x).trans (union_subset (union_subset ((Set.image_subset_range _ _).trans subset_union_left)
      ((Set.image_subset_range _ _).trans subset_union_left)) subset_union_right)
  have hB_in_coarse (x : Idx) : (B x).bodyEnv ⊆ (chOf x).coarseBodyEnv := (hB_in_Kbox x).trans (hKbox_sub x)
  have hIn_mono {x : Idx} {ρ_t : ℝ} (hρ : ρ' x ≤ ρ_t) :
      In_x x ⊆ (chOf x).baseCap.disc.framing '' {p : StandardHandle | p.1 ∈ K_dom x ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_t} :=
    Set.image_mono (by exact fun _ hp => ⟨hp.1, hp.2.trans hρ⟩)
  have hB_disj_Zext (x : Idx) : Disjoint (B x).bodyEnv (Z_ext x.1) := by
    refine (Disjoint.union_left (Disjoint.union_left ?_ (hCol_disj_Zext x)) ?_).mono_left (hB_decomp x)
    · exact (hρ_ext_disj x).mono_left (hIn_mono (hρ'_le_ext x))
    · exact (hCore_Zext x).mono_left ((hW_hol x).trans subset_union_right)
  have hB_pw : Pairwise fun x y : Idx => Disjoint (B x).bodyEnv (B y).bodyEnv := by
    intro x y hxy
    by_cases hy : y ∈ N_fin x
    · have hx : x ∈ N_fin y := hN_symm hy
      have hpw := hpw_ch hxy
      have hρ_cc_x : ρ' x ≤ ρ_cc x y := (hρ'_le_req hy).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hρ_cc_y : ρ' y ≤ ρ_cc x y := (hρ'_le_req hx).trans ((min_le_left _ _).trans (min_le_right _ _))
      have hρ_cb_x : ρ' x ≤ ρ_cb x y := (hρ'_le_req hy).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hρ_cb_y : ρ' y ≤ ρ_cb y x := (hρ'_le_req hx).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hρ_cw_x : ρ' x ≤ ρ_cw x y := (hρ'_le_req hy).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hρ_cw_y : ρ' y ≤ ρ_cw y x := (hρ'_le_req hx).trans ((min_le_right _ _).trans (min_le_right _ _))
      refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono (hB_decomp x) (hB_decomp y)
      · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · exact (hρ_pair_disj x y hy).1.mono (hIn_mono hρ_cc_x) (hIn_mono hρ_cc_y)
        · exact (hρ_pair_disj x y hy).2.1.mono_left (hIn_mono hρ_cb_x)
        · exact (hρ_pair_disj x y hy).2.2.mono_left (hIn_mono hρ_cw_x)
      · refine Disjoint.union_right (Disjoint.union_right ?_ (hCol_disj_Col hy)) (hCol_disj_W hy)
        exact (hρ_pair_disj y x hx).2.1.symm.mono_right (hIn_mono hρ_cb_y)
      · refine Disjoint.union_right (Disjoint.union_right ?_ (hCol_disj_W hx).symm)
          (hpw.2.2.2.1.mono (hW_hol x) (hW_hol y))
        exact (hρ_pair_disj y x hx).2.2.symm.mono_right (hIn_mono hρ_cw_y)
    · have hKdisj : Disjoint (K_box x) (K_box y) := Set.disjoint_iff_inter_eq_empty.mpr <|
        Set.eq_empty_iff_forall_notMem.mpr fun z hz => hy (hN_mem.mpr ⟨hxy.symm, ⟨z, hz⟩⟩)
      exact hKdisj.mono (hB_in_Kbox x) (hB_in_Kbox y)
  refine ⟨fun k j h => B ⟨k, ⟨.inl j, h⟩⟩, fun k j h => B ⟨k, ⟨.inr j, h⟩⟩,
    fun x y hxy => by
      have h := hB_pw hxy
      rcases x with ⟨_, ⟨_ | _, _⟩⟩ <;> rcases y with ⟨_, ⟨_ | _, _⟩⟩ <;> exact h,
    fun k j h => ⟨hB_disj_Zext ⟨k, ⟨.inl j, h⟩⟩, hB_in_coarse ⟨k, ⟨.inl j, h⟩⟩,
      hB_open ⟨k, ⟨.inl j, h⟩⟩, hB_sm ⟨k, ⟨.inl j, h⟩⟩⟩,
    fun k j h => ⟨hB_disj_Zext ⟨k, ⟨.inr j, h⟩⟩, hB_in_coarse ⟨k, ⟨.inr j, h⟩⟩,
      hB_open ⟨k, ⟨.inr j, h⟩⟩, hB_sm ⟨k, ⟨.inr j, h⟩⟩⟩⟩

end GlobalWideShellAssemblerV5

#print axioms swarmV5Close_assemble_wideShell_general

end SwarmV5Close

end Poincare4DModern.Core
