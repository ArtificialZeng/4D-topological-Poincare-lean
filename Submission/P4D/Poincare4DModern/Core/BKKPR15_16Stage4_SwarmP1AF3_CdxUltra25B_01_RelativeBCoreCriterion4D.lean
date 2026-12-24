import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact relative criterion for eliminating Case B inside the original cap
carriers. One may first replace only the B branches, preserving some outer
collar of radius in [1/2,1), without supplying any genericity or A-branch
replacement. The resulting generic family still refers to the given sep,
with its original obstacles and carrier containment. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Abstract
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {Idx : Type} {K_obs : Set M}
  {b : Idx → FramedDiskBoundary M K_obs}
  {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
  {orient : SmoothOrientation4D M} {Z_open : Set M} {Z_core : Idx → Set M}

/-- B-only replacement data, relative to the original framing ranges. -/
structure CdxUltra25BRelativeCores
    (b : Idx → FramedDiskBoundary M K_obs)
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (Z_open : Set M) (Z_core : Idx → Set M) (bad : Idx → Bool) where
  C : ∀ x : {x : Idx // bad x = true}, SmoothCap4D (b x.1)
  t : {x : Idx // bad x = true} → ℝ
  ht : ∀ x, 1 / 2 ≤ t x ∧ t x < 1
  sub : ∀ x, Set.range (C x).disc.framing ⊆ Set.range (C₀ x.1).disc.framing
  collar : ∀ x (p : StandardHandle), t x ≤ ‖(p.1 : Euc 2)‖ →
    (C x).disc.framing p = (C₀ x.1).disc.framing p
  open_disj : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 →
    (C x).disc.core u ∉ Z_open
  core_disj : ∀ x, Disjoint (Set.range (C x).disc.core) (Z_core x.1)
  core_inj : ∀ x y (u v : ClosedD2), (C x).disc.core u = (C y).disc.core v →
    (x,u) = (y,v)

set_option maxHeartbeats 2000000 in
/-- Exact criterion: the B-only geometric replacement is necessary and
sufficient for generic Case-A-only selection. The A caps and their generic
sweep do not enter the geometric input. -/
theorem cdxUltra25B_relative_cores_iff_caseA
    (bad : Idx → Bool)
    (hZopen_cl : IsClosed Z_open)
    (hZcore_cl : ∀ x, IsClosed (Z_core x))
    (hBdy_sub_Zopen : ∀ x, Set.range (b x).map ⊆ Z_open)
    (hBdy_pw : Pairwise fun x y : Idx => Disjoint (Set.range (b x).map) (Set.range (b y).map))
    (hInit_lf : LocallyFinite fun x : Idx => Set.range (C₀ x).disc.framing)
    (hInit_open : ∀ x (u : ClosedD2), (u : Euc 2) ∈ OpenD2 → (C₀ x).disc.core u ∉ Z_open)
    (hInit_core : ∀ x, Disjoint (Set.range (C₀ x).disc.core) (Z_core x)) :
    Nonempty (CdxUltra25BRelativeCores b C₀ Z_open Z_core bad) ↔
      ∃ G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core,
        ∃ Sel : Extra05EPunctureSelection G,
          ∀ x (u : Sel.P x), bad (Sel.partner x u).1 = false := by
  classical
  constructor
  · rintro ⟨R⟩
    let D (x : Idx) : SmoothCap4D (b x) :=
      if h : bad x = true then R.C ⟨x,h⟩ else C₀ x
    let t (x : Idx) : ℝ := if h : bad x = true then R.t ⟨x,h⟩ else 1/2
    have ht (x : Idx) : 1/2 ≤ t x ∧ t x < 1 := by
      by_cases hx : bad x = true
      · simpa [t,hx] using R.ht ⟨x,hx⟩
      · simp [t,hx]; norm_num
    have hSub (x : Idx) : Set.range (D x).disc.framing ⊆ Set.range (C₀ x).disc.framing := by
      by_cases hx : bad x = true
      · simpa [D,hx] using R.sub ⟨x,hx⟩
      · simp [D,hx]
    have hCol (x : Idx) (p : StandardHandle) (hp : t x ≤ ‖(p.1 : Euc 2)‖) :
        (D x).disc.framing p = (C₀ x).disc.framing p := by
      by_cases hx : bad x = true
      · simpa [D,hx] using R.collar ⟨x,hx⟩ p (by simpa [t,hx] using hp)
      · simp [D,hx]
    have hOpen (x : Idx) (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2) :
        (D x).disc.core u ∉ Z_open := by
      by_cases hx : bad x = true
      · simpa [D,hx] using R.open_disj ⟨x,hx⟩ u hu
      · simpa [D,hx] using hInit_open x u hu
    have hCore (x : Idx) : Disjoint (Set.range (D x).disc.core) (Z_core x) := by
      by_cases hx : bad x = true
      · simpa [D,hx] using R.core_disj ⟨x,hx⟩
      · simpa [D,hx] using hInit_core x
    have hB (x y : Idx) (u v : ClosedD2) (hx : bad x = true)
        (hy : bad y = true) (he : (D x).disc.core u = (D y).disc.core v) :
        (x,u) = (y,v) := by
      have e := R.core_inj ⟨x,hx⟩ ⟨y,hy⟩ u v (by simpa [D,hx,hy] using he)
      exact congrArg (fun p : {z : Idx // bad z = true} × ClosedD2 => (p.1.1,p.2)) e
    obtain ⟨H,hH⟩ := cdxUltra25_exists_generic_preserve_disjoint_cores b D orient Z_open Z_core
      hZopen_cl hZcore_cl hBdy_sub_Zopen hBdy_pw (hInit_lf.subset hSub) hOpen hCore bad hB
    let G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core := {
      C := H.C
      r_col := fun x => max (t x) (H.r_col x)
      hr_col := fun x => ⟨(ht x).1.trans (le_max_left _ _), max_lt (ht x).2 (H.hr_col x).2⟩
      sub := fun x => (H.sub x).trans (hSub x)
      collar := fun x p hp => (H.collar x p ((le_max_right _ _).trans hp)).trans
        (hCol x p ((le_max_left _ _).trans hp))
      open_disj := H.open_disj
      core_disj := H.core_disj
      self_tr := H.self_tr
      pair_tr := H.pair_tr
      no_triple := H.no_triple
      self_fin := H.self_fin
      pair_fin := H.pair_fin
      hit_lt_rcol_self := fun x u v hne he => ⟨(H.hit_lt_rcol_self x u v hne he).1.trans_le (le_max_right _ _),
        (H.hit_lt_rcol_self x u v hne he).2.trans_le (le_max_right _ _)⟩
      hit_lt_rcol_pair := fun x y hne u v he => ⟨(H.hit_lt_rcol_pair x y hne u v he).1.trans_le (le_max_right _ _),
        (H.hit_lt_rcol_pair x y hne u v he).2.trans_le (le_max_right _ _)⟩
      lf := H.lf
      enum := H.enum
      enum_inj := H.enum_inj }
    exact ⟨G, (cdxUltra25_preferred_puncture_selection_iff G bad).mpr hH⟩
  · rintro ⟨G,Sel,hSel⟩
    have hB := (cdxUltra25_preferred_puncture_selection_iff G bad).mp ⟨Sel,hSel⟩
    refine ⟨{
      C := fun x => G.C x.1
      t := fun x => G.r_col x.1
      ht := fun x => G.hr_col x.1
      sub := fun x => G.sub x.1
      collar := fun x => G.collar x.1
      open_disj := fun x => G.open_disj x.1
      core_disj := fun x => G.core_disj x.1
      core_inj := ?_ }⟩
    intro x y u v he
    have h := hB x.1 y.1 u v x.2 y.2 he
    exact Prod.ext (Subtype.ext (congrArg (fun p : Idx × ClosedD2 => p.1) h))
      (congrArg (fun p : Idx × ClosedD2 => p.2) h)

end Abstract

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
set_option maxHeartbeats 3000000 in
/-- Fixed-sep literal criterion. No full general-position family is required
as geometric input: only a relative replacement for B is necessary. -/
theorem cdxUltra25B_sub25_relative_cores_iff_caseA
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    Nonempty (CdxUltra25BRelativeCores
      (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) (extra05E_sub25_Zopen Qv S1)
      (extra05E_sub25_Zcore sep) (fun x => x.2.1.isRight)) ↔
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      ∃ Sel : Extra05EPunctureSelection G,
        ∀ x (u : Sel.P x), (Sel.partner x u).1.2.1.isRight = false := by
  classical
  have hStage1_lf := extra05E_stage1_thickening_lf S1
  have hZopen_cl : IsClosed (extra05E_sub25_Zopen Qv S1) :=
    ((hStage1_lf.isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      IsClosed (extra05E_sub25_Zcore sep x) := fun x =>
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
      (extra05E_isClosed_iUnion_MA1_exactDualCore sep)
  have hBdy_sub_Zopen : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Set.range (extra05E_sub25_parBdry x).map ⊆ extra05E_sub25_Zopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact ((S1.T k).stage.toThickened.basisA_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
    · exact ((S1.T k).stage.toThickened.basisB_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
  have hBdy_pw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Disjoint (Set.range (extra05E_sub25_parBdry x).map)
        (Set.range (extra05E_sub25_parBdry y).map) := by
    rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have hdisj := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint hi
      cases i₁ <;> cases i₂ <;> exact hdisj
    · have hS1_pw := S1.stage1_pw hk
      have hSub1 : Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₁, ⟨i₁, h₁⟩⟩).map ⊆
          (S1.T k₁).stage.toThickened.thickening := by
        cases i₁ with
        | inl j₁ => exact (S1.T k₁).stage.toThickened.basisA_subset j₁
        | inr j₁ => exact (S1.T k₁).stage.toThickened.basisB_subset j₁
      have hSub2 : Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k₂, ⟨i₂, h₂⟩⟩).map ⊆
          (S1.T k₂).stage.toThickened.thickening := by
        cases i₂ with
        | inl j₂ => exact (S1.T k₂).stage.toThickened.basisA_subset j₂
        | inr j₂ => exact (S1.T k₂).stage.toThickened.basisB_subset j₂
      exact hS1_pw.mono hSub1 hSub2
  have hInit_lf : LocallyFinite fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Set.range (extra05E_sub25_initCap sep x).disc.framing := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine extra05E_lf_of_finite_fiber_and_control (η := extra05_r1WhitRadius η_fill) P.continuous_r P.proper_r
      (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => x.1) (fun k => ?_)
      hStage1_lf (fun x => ?_) (fun x => ?_)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} →
          SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'
      change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisA j).map a₀,
          ⟨a₀.1, (sep.C_parA k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
      · exact ⟨((S1.T k).stage.toThickened.basisB j).map a₀,
          ⟨a₀.1, (sep.C_parB k j h).disc.agrees_boundary a₀⟩,
          (S1.T k).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
    · rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
  have hInit_open : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      (u : Euc 2) ∈ OpenD2 →
      (extra05E_sub25_initCap sep x).disc.core u ∉ extra05E_sub25_Zopen Qv S1 := by
    rintro ⟨k, ⟨j | j, h⟩⟩ u hu hmem
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · rw [hlk] at hl
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).1 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).1 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).1 ⟨u, hu, rfl⟩ hm
    · rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · rw [hlk] at hl
          exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2 ⟨u, hu, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u, hu, rfl⟩ hm
  have hInit_core : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint (Set.range (extra05E_sub25_initCap sep x).disc.core) (extra05E_sub25_Zcore sep x) := by
    rintro ⟨k, ⟨j | j, h⟩⟩
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).1
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).1)
    · exact Disjoint.union_right (sep.hCpar_clear_ext k j h).2
        (disjoint_iUnion_right.mpr fun m => (sep.hCpar_disj_M1 m k j h).2)
  exact cdxUltra25B_relative_cores_iff_caseA (orient := P.orient)
    (fun x => x.2.1.isRight) hZopen_cl hZcore_cl hBdy_sub_Zopen hBdy_pw
    hInit_lf hInit_open hInit_core

#print axioms cdxUltra25B_relative_cores_iff_caseA
#print axioms cdxUltra25B_sub25_relative_cores_iff_caseA
end Poincare4DModern.Core
