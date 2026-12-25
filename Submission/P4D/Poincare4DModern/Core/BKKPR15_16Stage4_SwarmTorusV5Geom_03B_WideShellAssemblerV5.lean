import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_03A_WideShellRouteV5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_03B_GlobalWideShellAssembler

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Frontier #3 `v5_canon` — Module 03B: V5 Global Wide-Shell Assembler & Round-2 Exact-Dual Closure -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
namespace SwarmV5Geom
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff
section WideShellAssemblerV5Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma v5geom_thinNormal_injective {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    Function.Injective (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing := by
  intro p q hEq
  have hpq := hInj hEq
  dsimp only at hpq
  have h1 : p.1 = q.1 := by simpa using congrArg Prod.fst hpq
  have h2_val : thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖ • (p.2 : Euc 2) =
      thinNormalScale ρ r₀ ‖(q.1 : Euc 2)‖ • (q.2 : Euc 2) :=
    congrArg (fun x : StandardHandle => (x.2 : Euc 2)) hpq
  rw [h1] at h2_val
  have hs_pos : 0 < thinNormalScale ρ r₀ ‖(q.1 : Euc 2)‖ :=
    lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1
  exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne' h2_val))

omit [SecondCountableTopology M] in
private lemma v5geom_thinNormal_open_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), hp, rfl⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v5geom_lf_finite_inter_compact {ι' : Type*} {f : ι' → Set M}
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
private lemma v5geom_lf_of_hasControlDiameter_and_meet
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

private lemma v5geom_finset_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) (b : ℝ) :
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

private lemma v5geom_finset_fold_min {α : Type*} (s : Finset α) (f : α → ℝ) (b : ℝ) :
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

private lemma v5geom_rot_anti_dist {x : ℝ} (hx : |x| ≤ 1) :
    (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := by
  rw [euc2_norm_sq_expand]
  simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
  have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
    apply Real.cos_pos_of_mem_Ioo
    have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    constructor <;> linarith [abs_le.mp ha]
  nlinarith

private lemma v5geom_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [v5geom_rot_anti_dist hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma v5geom_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [v5geom_rot_anti_dist hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

end WideShellAssemblerV5Helpers

section WideShellSpecV5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **V5 Obstruction-6-Free Per-Branch Wide-Shell Choice (`V5GeomWideShellChoice`)**. -/
inductive V5GeomWideShellChoice
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (S_lower : Set M)
    (η_branch : ControlRadius) where
  | embedded
      (C : SmoothCap4D b)
      (hInj : Function.Injective C.disc.framing)
      (hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
      (hSmall : HasControlDiameter r η_branch (Set.range C.disc.framing))
  | widePunctured
      (C : SmoothCap4D b) (g : ℕ) (hg : 1 ≤ g)
      (R : Fin g → V5GeomWideShellRoute Qv hLift C)
      (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
      (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
      (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
      (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
      (r_col : ℝ) (hrcol0 : 0 < r_col) (hrcol1 : r_col < 1)
      (hC_collar_lower : Disjoint
        (C.disc.framing '' {p : StandardHandle | r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) S_lower)
      (hC_core_punc_lower : Disjoint
        (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s}) S_lower)
      (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
      (CA : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := 8 * (R j).α)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (CB : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := -(8 * (R j).α))
          (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
      (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
      (hCA_disj_env : ∀ j sgn, Disjoint (SwarmV5.swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
      (hCB_disj_env : ∀ j sgn, Disjoint (SwarmV5.swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
      (hCA_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
      (hCB_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
      (hC_small : HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
      (hEnv_small : ∀ j, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv)

namespace V5GeomWideShellChoice

def baseCap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M} {η_branch : ControlRadius}
    (ch : V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch) : SmoothCap4D b :=
  match ch with | .embedded C .. => C | .widePunctured C .. => C

def puncturedCore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M} {η_branch : ControlRadius}
    (ch : V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => Set.range C.disc.core
  | .widePunctured C _ _ R .. => C.disc.core '' {u : ClosedD2 | ∀ j, (u : Euc 2) ≠ (R j).u_s}

def tubesHollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M} {η_branch : ControlRadius}
    (ch : V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with | .embedded .. => ∅ | .widePunctured _ _ _ R .. => ⋃ j, (R j).hollowEnv

def coarseBodyEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M} {η_branch : ControlRadius}
    (ch : V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  Set.range ch.baseCap.disc.framing ∪ ch.tubesHollowEnv

def openCapsEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M} {η_branch : ControlRadius}
    (ch : V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => C.disc.framing '' handleInterior
  | .widePunctured _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. =>
      (⋃ j, ⋃ sgn : Bool, SwarmV5.swarmTwoRoundOpenCap (CA j sgn)) ∪
      (⋃ j, ⋃ sgn : Bool, SwarmV5.swarmTwoRoundOpenCap (CB j sgn))

theorem prepare
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M} {η_branch : ControlRadius}
    (hS_cl : IsClosed S_lower) (hb_sub : Set.range b.map ⊆ S_lower)
    (ch : V5GeomWideShellChoice Qv hLift S_lower (b := b) η_branch) :
    ∃ (K_dom : Set ClosedD2) (W_shell : Set M) (ρ_max r_min : ℝ),
      IsClosed K_dom ∧ IsCompact W_shell ∧
      ch.baseCap.disc.core '' K_dom ⊆ ch.puncturedCore ∧
      W_shell ⊆ ch.tubesHollowEnv ∧
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ 0 < r_min ∧ r_min < 1 ∧
      (∀ (ρ' r₀ : ℝ) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (_hρ'_le : ρ' ≤ ρ_max)
        (hr0_pos : 0 < r₀) (_hr0_ge : r_min ≤ r₀) (hr0_lt1 : r₀ < 1),
        let C' := ch.baseCap.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
        ∃ B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower,
          B.bodyEnv ⊆ C'.disc.framing '' {p : StandardHandle | p.1 ∈ K_dom} ∪ W_shell ∧
          B.openCapsEnv ⊆ ch.openCapsEnv ∧
          HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv)) := by
  cases ch with
  | embedded C hInj hOpen hSm =>
    refine ⟨Set.univ, ∅, 1, 1 / 2, isClosed_univ, isCompact_empty,
      by simp [puncturedCore, baseCap], Subset.rfl, zero_lt_one, le_rfl, by norm_num, by norm_num, ?_⟩
    intro ρ' r₀ hρ'0 hρ'1 _ hr0_pos _ hr0_lt1
    let C' := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
    refine ⟨.embedded C' (v5geom_thinNormal_injective C hInj hρ'0 hρ'1 hr0_pos hr0_lt1)
        (hOpen.mono_left (v5geom_thinNormal_open_sub C hρ'0 hρ'1 hr0_pos hr0_lt1)), ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩; exact Or.inl ⟨p, trivial, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
      have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
      refine ⟨(p.1, ⟨s • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), ⟨hp.1, ?_⟩, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_ball_zero_iff.mp hp.2, norm_nonneg (p.2 : Euc 2)]
    · exact hSm.mono (union_subset (C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1)
        ((Set.image_subset_range _ _).trans (C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1)))
  | widePunctured C g hg R hu_gap hCore hEnv_pw hEnv_K r_col hrcol0 hrcol1
      hC_col hC_core hEnv_low CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm =>
    obtain ⟨sgn, r_punc, y_min, ρ_max, r_min, hrp, hρmax0, hρmax1, hrmin0, hrmin1, _, hBuild⟩ :=
      v5geom_wideShell_prepare_and_build Qv hLift hS_cl hb_sub C hg R hu_gap hCore
        hEnv_pw hEnv_K hrcol0 hrcol1 hC_col hC_core hEnv_low
        CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm
    let K_dom : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
    let W_shell : Set M := ⋃ j : Fin g, (R j).wideShellEnv (y_min j)
    have hK_cl : IsClosed K_dom := by
      have hEq : K_dom = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by ext u; simp [K_dom]
      rw [hEq]; exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    refine ⟨K_dom, W_shell, ρ_max, r_min, hK_cl,
      isCompact_iUnion fun j => (R j).isCompact_wideShellEnv (y_min j),
      Set.image_mono (fun u hu j heq => by
        have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu j
        rw [heq, sub_self, norm_zero] at hle; linarith [(hrp j).1]),
      iUnion_mono fun j => (R j).wideShellEnv_subset_hollowEnv (hrp j).2.2.2,
      hρmax0, hρmax1, hrmin0, hrmin1, ?_⟩
    intro ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
    obtain ⟨B, hB_sub, hO_eq, hSm⟩ := hBuild ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
    refine ⟨B, hB_sub, ?_, hSm⟩
    rw [hO_eq]
    exact union_subset_union
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => SwarmV5.swarmTwoRoundOpenCap (CA j s)) (sgn j))
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => SwarmV5.swarmTwoRoundOpenCap (CB j s)) (sgn j))

end V5GeomWideShellChoice

/-- **V5 Obstruction-6-Free Global Wide-Shell Stage-2 Specification (`V5GeomWideShellSpec`)**. -/
structure V5GeomWideShellSpec
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (η_branch : ControlRadius) where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  choiceA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      V5GeomWideShellChoice Qv hLift (S1.T k).stage.toThickened.thickening
        (b := (S1.T k).stage.toThickened.basisA j) η_branch
  choiceB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      V5GeomWideShellChoice Qv hLift (S1.T k).stage.toThickened.thickening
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
  parBody_disj_foreign_stage1 : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint ((choiceA k j h).puncturedCore ∪ (choiceA k j h).tubesHollowEnv) (S1.T l).stage.toThickened.thickening ∧
      Disjoint ((choiceB k j h).puncturedCore ∪ (choiceB k j h).tubesHollowEnv) (S1.T l).stage.toThickened.thickening
  par_disj_localFill : ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (S1.T k₁).stage.toThickened.genus)
    (h₁ : S1.isParTorus k₁ (j₁.cast (hG_eq k₁))) (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g),
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        let LB_cl := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
        Disjoint ((choiceA k₁ j₁ h₁).puncturedCore ∪ (choiceA k₁ j₁ h₁).tubesHollowEnv ∪ (choiceA k₁ j₁ h₁).openCapsEnv) LB_cl ∧
        Disjoint ((choiceB k₁ j₁ h₁).puncturedCore ∪ (choiceB k₁ j₁ h₁).tubesHollowEnv ∪ (choiceB k₁ j₁ h₁).openCapsEnv) LB_cl ∧
        Disjoint (Set.range ((S1.T k₁).stage.toThickened.basisA j₁).map) LB_cl ∧
        Disjoint (Set.range ((S1.T k₁).stage.toThickened.basisB j₁).map) LB_cl
    | .parallelTorus .. => True
  parOpenCaps_disj_stage1 : ∀ k l (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (choiceA k j h).openCapsEnv (S1.T l).stage.toThickened.thickening ∧
    Disjoint (choiceB k j h).openCapsEnv (S1.T l).stage.toThickened.thickening
  parOpenCaps_disj_otherParBodies :
    ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq), x ≠ y →
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (choiceA x.1 j h).openCapsEnv | .inr j, h => (choiceB x.1 j h).openCapsEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (choiceA y.1 j h).coarseBodyEnv | .inr j, h => (choiceB y.1 j h).coarseBodyEnv)
  parOwnCollar : ∀ k (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((choiceA k j h).puncturedCore ∪ (choiceA k j h).tubesHollowEnv ∪ (choiceA k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    Disjoint ((choiceB k j h).puncturedCore ∪ (choiceB k j h).tubesHollowEnv ∪ (choiceB k j h).openCapsEnv)
      ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)
  parForeignCollar : ∀ k l, k ≠ l →
    ∀ (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (j.cast (hG_eq k))),
      Disjoint ((choiceA k j h).puncturedCore ∪ (choiceA k j h).tubesHollowEnv ∪ (choiceA k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
      Disjoint ((choiceB k j h).puncturedCore ∪ (choiceB k j h).tubesHollowEnv ∪ (choiceB k j h).openCapsEnv)
        (Set.range (Qv.Q.S.outerCollar l).collarMap)

private lemma v5geom_stage1_basis_pw_disjoint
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

set_option maxHeartbeats 1600000 in
/-- **V5 Three-Phase Global Wide-Shell Stage-2 Assembler (`v5geom_branchResolution_of_wideShellSpec`)**. -/
theorem v5geom_branchResolution_of_wideShellSpec
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : V5GeomWideShellSpec S1 η_branch) :
    ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 η_branch,
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        (R.branchA k j h).bodyEnv ⊆ (sp.choiceA k j h).coarseBodyEnv ∧
        (R.branchA k j h).openCapsEnv ⊆ (sp.choiceA k j h).openCapsEnv) ∧
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        (R.branchB k j h).bodyEnv ⊆ (sp.choiceB k j h).coarseBodyEnv ∧
        (R.branchB k j h).openCapsEnv ⊆ (sp.choiceB k j h).openCapsEnv) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sp.hG_eq
  let bOf : Idx → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
    | ⟨k, ⟨.inl j, _⟩⟩ => (S1.T k).stage.toThickened.basisA j
    | ⟨k, ⟨.inr j, _⟩⟩ => (S1.T k).stage.toThickened.basisB j
  let chOf : (x : Idx) → V5GeomWideShellChoice Qv hLift (S1.T x.1).stage.toThickened.thickening
      (b := bOf x) η_branch
    | ⟨k, ⟨.inl j, h⟩⟩ => sp.choiceA k j h
    | ⟨k, ⟨.inr j, h⟩⟩ => sp.choiceB k j h
  have hb_sub : ∀ x : Idx, Set.range (bOf x).map ⊆ (S1.T x.1).stage.toThickened.thickening
    | ⟨k, ⟨.inl j, _⟩⟩ => (S1.T k).stage.toThickened.basisA_subset j
    | ⟨k, ⟨.inr j, _⟩⟩ => (S1.T k).stage.toThickened.basisB_subset j
  have hPrep (x : Idx) := (chOf x).prepare (S1.T x.1).stage.toThickened.isCompact_thickening.isClosed (hb_sub x)
  choose K_dom W_shell ρ_self r_self hK_cl hW_cpt hK_core hW_hol hρs0 hρs1 hrs0 hrs1 hBuild using hPrep
  have hStage1_lf : LocallyFinite (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine v5geom_lf_of_hasControlDiameter_and_meet P.continuous_r P.proper_r Qv.Q.S.whitney_lf
      (fun l => ⟨(Qv.Q.S.b_W l).map a₀, (S1.T l).stage.toThickened.bdry_subset ⟨a₀, rfl⟩,
        ⟨a₀.1, (Qv.Q.S.whitney l).agrees_boundary a₀⟩⟩) S1.stage1_small_capSep
  let Z_forS1 (k : Qv.Q.S.κ) : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening
  have hZ_forS1_cl (k : Qv.Q.S.κ) : IsClosed (Z_forS1 k) :=
    (hStage1_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  let Z_loc : Set M := ⋃ k : Qv.Q.S.κ, ⋃ j : Fin (S1.C k).g,
    match S1.kind k j with
    | .localFill .. =>
        (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j})
    | .parallelTorus .. => ∅
  have hZ_loc_cl : IsClosed Z_loc := by
    have hPrep_in_handle (k : Qv.Q.S.κ) (p : StandardHandle) :
        ∃ q : StandardHandle, preparedThinMap (S1.ρ k).1 (S1.B.a k) (handleToEuc4 p) = handleToEuc4 q := by
      let s : ℝ := thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * ‖(p.1 : Euc 2)‖)
      have hρle1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
      have hs0 : 0 ≤ s := le_trans (S1.ρ k).2.1.le (thinNormalScale_bounds hρle1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρle1 _).2
      refine ⟨(p.1, ⟨s • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), ?_⟩
      simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ext <;> simp [s, smul_smul]
    have hF_cont (k : Qv.Q.S.κ) : Continuous ((S1.B.base k).F (S1.ρ k)) := by
      have ha_room := S1.B.a_room k
      have ha_pos : 0 < S1.B.a k := lt_trans (Qv.Q.bandStart_pos k) ha_room.1
      have hPrep_cd : ContDiff ℝ ∞ (preparedThinMap (S1.ρ k).1 (S1.B.a k)) :=
        (contDiff_affDisc4DInv 0 2).comp
          ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))
      exact (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp hPrep_cd.continuous
    have hPer_cpt (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : IsCompact (match S1.kind k j with
        | .localFill .. => (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j})
        | .parallelTorus .. => ∅) := by
      cases S1.kind k j with
      | parallelTorus => exact isCompact_empty
      | localFill =>
        have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j} :=
          isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
        exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image (hF_cont k)
    have hSub_k (k : Qv.Q.S.κ) :
        (⋃ j : Fin (S1.C k).g, match S1.kind k j with
          | .localFill .. => (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j})
          | .parallelTorus .. => ∅) ⊆ Set.range (Qv.Q.S.whitney k).framing := by
      refine iUnion_subset fun j => ?_
      cases S1.kind k j with
      | parallelTorus => exact empty_subset _
      | localFill =>
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
        obtain ⟨q, hq⟩ := hPrep_in_handle k p
        exact ⟨q, by change (Qv.Q.S.whitney k).framing q = (Qv.Q.S.whitney k).extMap _; rw [hq, (Qv.Q.S.whitney k).extMap_eq q]⟩
    exact (Qv.Q.S.whitney_lf.subset hSub_k).isClosed_iUnion fun k => (isCompact_iUnion (hPer_cpt k)).isClosed
  let Z_col (k : Qv.Q.S.κ) : Set M :=
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
    ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.outerCollar l.1).collarMap
  have hZ_col_cl (k : Qv.Q.S.κ) : IsClosed (Z_col k) := by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed.union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
  let Z_ext (x : Idx) : Set M := Z_forS1 x.1 ∪ Z_loc ∪ Z_col x.1
  have hZ_ext_cl (x : Idx) : IsClosed (Z_ext x) := ((hZ_forS1_cl x.1).union hZ_loc_cl).union (hZ_col_cl x.1)
  have hBdy_Zext (x : Idx) : Disjoint (Set.range (bOf x).map) (Z_ext x) := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact disjoint_iUnion_right.mpr fun l => (S1.stage1_pw l.2.symm).mono_left (hb_sub x)
    · refine disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun j₂ => ?_
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩
      · have h := sp.par_disj_localFill k₁ a h₁ k₂ j₂
        cases hk : S1.kind k₂ j₂ with
        | parallelTorus => exact Set.disjoint_empty _
        | localFill => simp only [hk] at h ⊢; exact h.2.2.1
      · have h := sp.par_disj_localFill k₁ a h₁ k₂ j₂
        cases hk : S1.kind k₂ j₂ with
        | parallelTorus => exact Set.disjoint_empty _
        | localFill => simp only [hk] at h ⊢; exact h.2.2.2
    · refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun l => (S1.stage1_foreign x.1 l.1 l.2.symm).mono_left (hb_sub x))
      obtain ⟨hG, -, hA_eq, hB_eq⟩ := S1.stage1_basis_props x.1
      rcases x with ⟨k, ⟨a | a, h⟩⟩
      · let j0 : Fin (S1.C k).g := a.cast hG
        refine (S1.torus_own_collar k j0).mono_left ?_
        rintro _ ⟨p, rfl⟩
        have heq := hA_eq j0 p; rw [show j0.cast hG.symm = a from Fin.ext rfl] at heq
        exact ⟨torusBasisAMap p, v5geom_torusBasisAMap_mem p, heq.symm⟩
      · let j0 : Fin (S1.C k).g := a.cast hG
        refine (S1.torus_own_collar k j0).mono_left ?_
        rintro _ ⟨p, rfl⟩
        have heq := hB_eq j0 p; rw [show j0.cast hG.symm = a from Fin.ext rfl] at heq
        exact ⟨torusBasisBMap p, v5geom_torusBasisBMap_mem p, heq.symm⟩
  have hCore_Zext (x : Idx) : Disjoint ((chOf x).puncturedCore ∪ (chOf x).tubesHollowEnv) (Z_ext x) := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · refine disjoint_iUnion_right.mpr fun l => ?_
      rcases x with ⟨k, ⟨a | a, h⟩⟩
      · exact (sp.parBody_disj_foreign_stage1 k l.1 l.2.symm a h).1
      · exact (sp.parBody_disj_foreign_stage1 k l.1 l.2.symm a h).2
    · refine disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun j₂ => ?_
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩
      · have h := sp.par_disj_localFill k₁ a h₁ k₂ j₂
        cases hk : S1.kind k₂ j₂ with
        | parallelTorus => exact Set.disjoint_empty _
        | localFill => simp only [hk] at h ⊢; exact h.1.mono_left subset_union_left
      · have h := sp.par_disj_localFill k₁ a h₁ k₂ j₂
        cases hk : S1.kind k₂ j₂ with
        | parallelTorus => exact Set.disjoint_empty _
        | localFill => simp only [hk] at h ⊢; exact h.2.1.mono_left subset_union_left
    · refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun l => ?_)
      · rcases x with ⟨k, ⟨a | a, h⟩⟩
        · exact (sp.parOwnCollar k a h).1.mono_left subset_union_left
        · exact (sp.parOwnCollar k a h).2.mono_left subset_union_left
      · rcases x with ⟨k, ⟨a | a, h⟩⟩
        · exact (sp.parForeignCollar k l.1 l.2.symm a h).1.mono_left subset_union_left
        · exact (sp.parForeignCollar k l.1 l.2.symm a h).2.mono_left subset_union_left
  have hch_coarse_lf : LocallyFinite (fun x : Idx => (chOf x).coarseBodyEnv) := by
    convert sp.coarse_lf using 1; funext x; rcases x with ⟨_, ⟨_ | _, _⟩⟩ <;> rfl
  have hBdy_pw_ch : ∀ {x y : Idx}, x ≠ y → Disjoint (Set.range (bOf x).map) (Set.range (bOf y).map) := by
    intro x y hxy
    have h := v5geom_stage1_basis_pw_disjoint S1 sp.hG_eq hxy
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
  let K_box (x : Idx) : Set M := Set.range (chOf x).baseCap.disc.framing ∪ W_shell x
  have hKbox_cpt (x : Idx) : IsCompact (K_box x) :=
    (isCompact_range (chOf x).baseCap.disc.framing.continuous).union (hW_cpt x)
  have hKbox_sub (x : Idx) : K_box x ⊆ (chOf x).coarseBodyEnv := union_subset_union_right _ (hW_hol x)
  have hKbox_lf : LocallyFinite K_box := hch_coarse_lf.subset hKbox_sub
  let N_set (x : Idx) : Set Idx := {y : Idx | y ≠ x ∧ (K_box x ∩ K_box y).Nonempty}
  have hN_fin (x : Idx) : (N_set x).Finite :=
    (v5geom_lf_finite_inter_compact hKbox_lf (hKbox_cpt x)).subset fun y hy =>
      ⟨hy.2.choose, hy.2.choose_spec.2, hy.2.choose_spec.1⟩
  let N_fin (x : Idx) : Finset Idx := (hN_fin x).toFinset
  have hN_mem {x y : Idx} : y ∈ N_fin x ↔ y ≠ x ∧ (K_box x ∩ K_box y).Nonempty :=
    Set.Finite.mem_toFinset (hN_fin x)
  have hN_symm {x y : Idx} (h : y ∈ N_fin x) : x ∈ N_fin y := by
    rw [hN_mem] at h ⊢; exact ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩
  have hExtCol (x : Idx) := geom2B_exists_collar_disj_closed (chOf x).baseCap (hZ_ext_cl x) (hBdy_Zext x)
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
        geom2B_exists_collar_pair_disj (chOf x).baseCap (chOf y).baseCap (hBdy_pw_ch hxy)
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
    ((v5geom_finset_fold_max (N_fin x) (r_req x) (1 / 2)).1.2 y hy).trans (le_max_right _ _)
  have hr0_lt1 (x : Idx) : r₀ x < 1 :=
    max_lt (max_lt (hrs1 x) (hr_ext1 x))
      ((v5geom_finset_fold_max (N_fin x) (r_req x) (1 / 2)).2 (by norm_num) fun y _ =>
        max_lt (max_lt (hr_bb1 x y) (hr_bb1 y x)) (max_lt (hr_bc1 x y) (hr_bw1 x y)))
  let Col (x : Idx) : Set M := (chOf x).baseCap.disc.framing '' {p : StandardHandle | r₀ x ≤ ‖(p.1 : Euc 2)‖}
  have hCol_cl (x : Idx) : IsClosed (Col x) :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (chOf x).baseCap.disc.framing.continuous).isClosed
  have hCol_disj_Zext (x : Idx) : Disjoint (Col x) (Z_ext x) :=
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
  have hExtNorm (x : Idx) :=
    geom2B_exists_thinNormal_disj_closed (chOf x).baseCap (hK_cl x) (hZ_ext_cl x)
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
      ((v5geom_finset_fold_min (N_fin x) (ρ_req x) 1).2 zero_lt_one fun y _ =>
        lt_min (lt_min (hρ_cc0 x y) (hρ_cc0 y x)) (lt_min (hρ_cb0 x y) (hρ_cw0 x y)))
  have hρ'_le_self (x : Idx) : ρ' x ≤ ρ_self x := (min_le_left _ _).trans (min_le_left _ _)
  have hρ'_le1 (x : Idx) : ρ' x ≤ 1 := (hρ'_le_self x).trans (hρs1 x)
  have hρ'_le_ext (x : Idx) : ρ' x ≤ ρ_ext x := (min_le_left _ _).trans (min_le_right _ _)
  have hρ'_le_req {x y : Idx} (hy : y ∈ N_fin x) : ρ' x ≤ ρ_req x y :=
    (min_le_right _ _).trans ((v5geom_finset_fold_min (N_fin x) (ρ_req x) 1).1.2 y hy)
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
        rw [v5geom_thinNormal_framing_eq_of_le (chOf x).baseCap (hρ'_pos x) (hρ'_le1 x) (hr0_pos x) (hr0_lt1 x) hle]
        let q : StandardHandle := (p.1, ⟨ρ' x • (p.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ'_pos x).le]
          exact (mul_le_of_le_one_right (hρ'_pos x).le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le1 x)⟩)
        refine ⟨q, ⟨hpK, ?_⟩, rfl⟩
        change ‖ρ' x • (p.2 : Euc 2)‖ ≤ ρ' x
        rw [norm_smul, Real.norm_of_nonneg (hρ'_pos x).le]
        exact mul_le_of_le_one_right (hρ'_pos x).le (mem_closedBall_zero_iff.mp p.2.2)
      · left; right
        exact v5geom_thinNormal_mem_collar (chOf x).baseCap (hρ'_pos x) (hρ'_le1 x) (hr0_pos x) (hr0_lt1 x)
          (le_of_not_ge hle)
    · right; exact hW
  have hB_in_Kbox (x : Idx) : (B x).bodyEnv ⊆ K_box x :=
    (hB_decomp x).trans (union_subset (union_subset (Set.image_subset_range _ _ |>.trans subset_union_left)
      (Set.image_subset_range _ _ |>.trans subset_union_left)) subset_union_right)
  have hB_in_coarse (x : Idx) : (B x).bodyEnv ⊆ (chOf x).coarseBodyEnv := (hB_in_Kbox x).trans (hKbox_sub x)
  have hIn_mono {x : Idx} {ρ_t : ℝ} (hρ : ρ' x ≤ ρ_t) :
      In_x x ⊆ (chOf x).baseCap.disc.framing '' {p : StandardHandle | p.1 ∈ K_dom x ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_t} :=
    Set.image_mono (by exact fun _ hp => ⟨hp.1, hp.2.trans hρ⟩)
  have hB_disj_Zext (x : Idx) : Disjoint (B x).bodyEnv (Z_ext x) := by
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
  refine ⟨{
    hG_eq := sp.hG_eq
    branchA := fun k j h => B ⟨k, ⟨.inl j, h⟩⟩
    branchB := fun k j h => B ⟨k, ⟨.inr j, h⟩⟩
    parBodies_pw := fun x y hxy => by
      have h := hB_pw hxy
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩ <;> exact h
    parBody_disj_foreign_stage1 := fun k l hkl j h =>
      ⟨(hB_disj_Zext ⟨k, ⟨.inl j, h⟩⟩).mono_right ((subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          (S1.T m.1).stage.toThickened.thickening) ⟨l, hkl.symm⟩).trans (subset_union_left.trans subset_union_left)),
       (hB_disj_Zext ⟨k, ⟨.inr j, h⟩⟩).mono_right ((subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
          (S1.T m.1).stage.toThickened.thickening) ⟨l, hkl.symm⟩).trans (subset_union_left.trans subset_union_left))⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ => by
      have h := sp.par_disj_localFill k₁ j₁ h₁ k₂ j₂
      cases hk : S1.kind k₂ j₂ with
      | parallelTorus => trivial
      | localFill =>
        simp only [hk] at h
        have hLB_sub : (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
            (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂}) :=
          Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
        have hLB_in_Zloc : (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂}) ⊆ Z_loc := fun z hz =>
          mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, by simp only [hk]; exact hz⟩⟩
        refine ⟨Disjoint.union_left
            ((hB_disj_Zext ⟨k₁, ⟨.inl j₁, h₁⟩⟩).mono_right
              (hLB_sub.trans (hLB_in_Zloc.trans (subset_union_right.trans subset_union_left))))
            (h.1.mono ((hB_open ⟨k₁, ⟨.inl j₁, h₁⟩⟩).trans subset_union_right) hLB_sub),
          Disjoint.union_left
            ((hB_disj_Zext ⟨k₁, ⟨.inr j₁, h₁⟩⟩).mono_right
              (hLB_sub.trans (hLB_in_Zloc.trans (subset_union_right.trans subset_union_left))))
            (h.2.1.mono ((hB_open ⟨k₁, ⟨.inr j₁, h₁⟩⟩).trans subset_union_right) hLB_sub)⟩
    parOpenCaps_disj_stage1 := fun k l j h =>
      ⟨(sp.parOpenCaps_disj_stage1 k l j h).1.mono_left (hB_open ⟨k, ⟨.inl j, h⟩⟩),
       (sp.parOpenCaps_disj_stage1 k l j h).2.mono_left (hB_open ⟨k, ⟨.inr j, h⟩⟩)⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have h := sp.parOpenCaps_disj_otherParBodies x y hxy
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩
      · exact h.mono (hB_open ⟨k₁, ⟨.inl a, h₁⟩⟩) (hB_in_coarse ⟨k₂, ⟨.inl b, h₂⟩⟩)
      · exact h.mono (hB_open ⟨k₁, ⟨.inl a, h₁⟩⟩) (hB_in_coarse ⟨k₂, ⟨.inr b, h₂⟩⟩)
      · exact h.mono (hB_open ⟨k₁, ⟨.inr a, h₁⟩⟩) (hB_in_coarse ⟨k₂, ⟨.inl b, h₂⟩⟩)
      · exact h.mono (hB_open ⟨k₁, ⟨.inr a, h₁⟩⟩) (hB_in_coarse ⟨k₂, ⟨.inr b, h₂⟩⟩)
    parOwnCollar := fun k j h =>
      ⟨Disjoint.union_left
          ((hB_disj_Zext ⟨k, ⟨.inl j, h⟩⟩).mono_right (subset_union_left.trans subset_union_right))
          ((sp.parOwnCollar k j h).1.mono_left ((hB_open ⟨k, ⟨.inl j, h⟩⟩).trans subset_union_right)),
       Disjoint.union_left
          ((hB_disj_Zext ⟨k, ⟨.inr j, h⟩⟩).mono_right (subset_union_left.trans subset_union_right))
          ((sp.parOwnCollar k j h).2.mono_left ((hB_open ⟨k, ⟨.inr j, h⟩⟩).trans subset_union_right))⟩
    parForeignCollar := fun k l hkl j h =>
      ⟨Disjoint.union_left
          ((hB_disj_Zext ⟨k, ⟨.inl j, h⟩⟩).mono_right ((subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
            Set.range (Qv.Q.S.outerCollar m.1).collarMap) ⟨l, hkl.symm⟩).trans (subset_union_right.trans subset_union_right)))
          ((sp.parForeignCollar k l hkl j h).1.mono_left ((hB_open ⟨k, ⟨.inl j, h⟩⟩).trans subset_union_right)),
       Disjoint.union_left
          ((hB_disj_Zext ⟨k, ⟨.inr j, h⟩⟩).mono_right ((subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ k} =>
            Set.range (Qv.Q.S.outerCollar m.1).collarMap) ⟨l, hkl.symm⟩).trans (subset_union_right.trans subset_union_right)))
          ((sp.parForeignCollar k l hkl j h).2.mono_left ((hB_open ⟨k, ⟨.inr j, h⟩⟩).trans subset_union_right))⟩
    parSmall := fun k j h => ⟨hB_sm ⟨k, ⟨.inl j, h⟩⟩, hB_sm ⟨k, ⟨.inr j, h⟩⟩⟩ },
    fun k j h => ⟨hB_in_coarse ⟨k, ⟨.inl j, h⟩⟩, hB_open ⟨k, ⟨.inl j, h⟩⟩⟩,
    fun k j h => ⟨hB_in_coarse ⟨k, ⟨.inr j, h⟩⟩, hB_open ⟨k, ⟨.inr j, h⟩⟩⟩⟩

omit [SecondCountableTopology M] in
private lemma v5geom_height1_childCore_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1) :
    (∀ r, Set.range (G.childA r).disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier) ∧
    (∀ r, Set.range (G.childB r).disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier) := by
  have hOne : ∀ {b' : FramedDiskBoundary M K_obs} (C : SmoothCap4D b'),
      Set.range b'.map ⊆ G.bodyCarrier →
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ G.openCapsCarrier →
      Set.range C.disc.core ⊆ G.bodyCarrier ∪ G.openCapsCarrier := by
    intro b' C hb hopen; rintro _ ⟨u, rfl⟩
    by_cases hu : (u : Euc 2) ∈ OpenD2
    · exact Or.inr (hopen ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩)
    · have hnorm : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
      exact Or.inl (hb ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnorm⟩,
        (C.disc.agrees_boundary _).symm⟩)
  exact ⟨fun r => hOne (G.childA r) (fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩)))
      (fun _ hy => Or.inl (Set.mem_iUnion.mpr ⟨r, hy⟩)),
    fun r => hOne (G.childB r) (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))
      (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨r, hy⟩))⟩

/-- **One-Shot `SwarmV5TorusResidual` Inner Conclusion Closer (`v5geom_stage2_and_round2_of_wideShell_and_capB`)**:
Given an Obstruction-6-free `sp : V5GeomWideShellSpec S1 (swarmGuidePieceRadius η_fill)` AND
Round-2 B-caps `M_B k` whose exact dual cores `swarmRound2ExactDualCore Qv k (M_B k)` avoid
Stage-1 tori, `.localFill` balls, and every branch's `coarseBodyEnv ∪ openCapsEnv`, immediately
emits `R : SwarmOblig2BBranchResolution` together with `∀ S2_r1, ... → Nonempty (SwarmRound2ExactCoreUpdateData S2_r1)`! -/
theorem v5geom_stage2_and_round2_of_wideShell_and_capB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : V5GeomWideShellSpec S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_small : ∀ k, HasControlDiameter r
      (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      (Set.range (M_B k).disc.framing))
    (hMB_collar_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
      Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core))
    (hTor_clear : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hLoc_clear : ∀ k l (j : Fin (S1.C l).g),
      match S1.kind l j with
      | .localFill .. =>
          Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
            (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
      | .parallelTorus .. => True)
    (hPar_clear : ∀ k l (j : Fin (S1.T l).stage.toThickened.genus) (h : S1.isParTorus l (j.cast (sp.hG_eq l))),
      Disjoint ((sp.choiceA l j h).coarseBodyEnv ∪ (sp.choiceA l j h).openCapsEnv)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint ((sp.choiceB l j h).coarseBodyEnv ∪ (sp.choiceB l j h).openCapsEnv)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))) :
    ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
        (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
        (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
        (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
        Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
          (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
          (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
          S2_r1) := by
  classical
  obtain ⟨R, hA_sub, hB_sub⟩ := v5geom_branchResolution_of_wideShellSpec sp
  refine ⟨R, fun S2_r1 hBA hBB hOA hOB => ?_⟩
  have hEnvDisj : ∀ k l j,
      Disjoint (R.totalBodyEnv l (.inl j) ∪ R.totalOpenCapsEnv l (.inl j))
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (R.totalBodyEnv l (.inr j) ∪ R.totalOpenCapsEnv l (.inr j))
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) := by
    intro k l j
    unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv
      SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv
    dsimp only
    by_cases hpar : S1.isParTorus l (j.cast (R.hG_eq l))
    · simp only [hpar, ↓reduceDIte]
      exact ⟨(hPar_clear k l j hpar).1.mono_left (union_subset_union (hA_sub l j hpar).1 (hA_sub l j hpar).2),
             (hPar_clear k l j hpar).2.mono_left (union_subset_union (hB_sub l j hpar).1 (hB_sub l j hpar).2)⟩
    · simp only [hpar, ↓reduceDIte, union_self]
      have hloc := hLoc_clear k l (j.cast (R.hG_eq l))
      cases hk : S1.kind l (j.cast (R.hG_eq l)) with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill => simp only [hk] at hloc; exact ⟨hloc, hloc⟩
  have hS2A (k l j) : Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) :=
    (hEnvDisj k l j).1.mono_left (union_subset_union (hBA l j) (hOA l j))
  have hS2B (k l j) : Disjoint ((S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) :=
    (hEnvDisj k l j).2.mono_left (union_subset_union (hBB l j) (hOB l j))
  exact ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B hMB_collar hMB_small
    hMB_collar_core hMB_whitney_core hTor_clear
    (fun k l j => ⟨(hS2A k l j).mono_left subset_union_left, (hS2B k l j).mono_left subset_union_left⟩)
    (fun k l j =>
      ⟨fun r' => (hS2A k l j).mono_left ((v5geom_height1_childCore_sub (S2_r1.GA l j)).1 r'),
       fun r' => (hS2A k l j).mono_left ((v5geom_height1_childCore_sub (S2_r1.GA l j)).2 r'),
       fun r' => (hS2B k l j).mono_left ((v5geom_height1_childCore_sub (S2_r1.GB l j)).1 r'),
       fun r' => (hS2B k l j).mono_left ((v5geom_height1_childCore_sub (S2_r1.GB l j)).2 r')⟩)⟩

end WideShellSpecV5

end SwarmV5Geom

end Poincare4DModern.Core
