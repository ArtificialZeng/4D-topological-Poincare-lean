import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_27_ExteriorAndPunctureClear4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The remaining normal-face contact test has only retained bases and the low-angle
parallel-torus region. The angular restriction includes precisely the allowed model
punctured domain, not values of the chart outside its Stage-1 body. -/
def Cdx24LowAngleFaceClear (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  (∀ l j, ¬ S1.isParTorus l j →
    Disjoint (cdx24LocalNormalFace S1 l j) (S1.B.swarmRetainedBase S1.ρ l)) ∧
  (∀ l j m, ¬ S1.isParTorus l j → m ≠ l →
    Disjoint (cdx24LocalNormalFace S1 l j) (S1.B.swarmRetainedBase S1.ρ m)) ∧
  (∀ l i k j, ¬ S1.isParTorus l i → S1.isParTorus k j →
    ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2 →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ cdx24LocalNormalFace S1 l i)

lemma cdx24_normalFace_sub_closedBall
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    cdx24LocalNormalFace S1 l j ⊆ s24cPunctureClosedBall S1 l j :=
  Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))

/-- Every local-fill torus is contained in its corresponding full closed puncture ball,
so the kept-base probe already removes all contacts between distinct local-fill tori
and local normal faces. -/
lemma cdx24_localFill_torus_sub_closedBall
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hn : ¬ S1.isParTorus l j) :
    (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cPunctureClosedBall S1 l j := by
  cases hk : S1.kind l j with
  | parallelTorus =>
    exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  | localFill _ fill heq _ _ _ _ _ =>
    rw [heq]; exact fill.htor_sub

theorem cdx24_lowAngleFaceClear_of_normalFaceClear
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (h : Cdx24NormalFaceClear S1) : Cdx24LowAngleFaceClear S1 := by
  refine ⟨h.1, ?_, ?_⟩
  · intro l j m hn hml
    refine (h.2.1 l j m hn hml).mono_right ?_
    rw [S1.stage1_thickening_eq m]
    exact Set.subset_union_left
  · intro l i k j hn hp θ φ v hlo _ hy
    have hz : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), v), ⟨hlo, Set.mem_univ _⟩, rfl⟩
    have ht : (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
        (S1.t k).torusMap j '' modelPuncturedTorus4D := ⟨_, hz, rfl⟩
    by_cases he : k = l
    · subst k
      exact Set.disjoint_left.mp (h.2.2 l i j hn hp) hy ht
    · apply Set.disjoint_left.mp (h.2.1 l i k hn he) hy
      rw [S1.stage1_thickening_eq k]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, ht⟩)

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The predeclared punctured-shell guard and kept-base probe eliminate every
high-angle parallel-torus or distinct local-fill normal-face collision. -/
theorem cdx24_normalFaceClear_of_lowAngle
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra Z : Set M}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) kp.Z_kept)
    (hCover : Cdx24PuncturedShellCover Qv hLift Z) (hsub : Z ⊆ Z_extra)
    (h : Cdx24LowAngleFaceClear S1) : Cdx24NormalFaceClear S1 := by
  have hPar (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
      (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j) :
      Disjoint (cdx24LocalNormalFace S1 l i) ((S1.t k).torusMap j '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨z, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hlo, -⟩, rfl⟩, rfl⟩
    have hHi := cdx24_localFill_parContact_lowAngle S1 hClear hCover hsub l i hn k j hp θ φ v
      (cdx24_normalFace_sub_closedBall S1 l i hy)
    exact h.2.2 l i k j hn hp θ φ v hlo hHi hy
  refine ⟨h.1, ?_, fun l i j hn hp => hPar l i hn l j hp⟩
  intro l i k hn hkl
  rw [S1.stage1_thickening_eq k]
  refine (h.2.1 l i k hn hkl).union_right (disjoint_iUnion_right.mpr fun j => ?_)
  by_cases hp : S1.isParTorus k j
  · exact hPar l i hn k j hp
  · have hne : (⟨l, i⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ≠ ⟨k, j⟩ :=
      fun he => hkl (congrArg Sigma.fst he).symm
    exact (kp.hLoc_pw S1 hProbe l i k j hn hp hne).mono
      (cdx24_normalFace_sub_closedBall S1 l i) (cdx24_localFill_torus_sub_closedBall S1 k j hp)

end

/-- A strictly localized sufficient input repair: for arbitrary V3 inputs only
retained-base and low-angle normal-face contacts remain to be excluded. -/
def Cdx24Stage1LowAngleFaceForce : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ Z : Set M, IsClosed Z ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) ∧
      ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε Z S1 → Cdx24LowAngleFaceClear S1

/-- The low-angle repair is equivalent to the previous universal normal-face repair.
The predeclared guard has the correct quantifier order and is installed before S1. -/
theorem cdx24_normalFaceForce_iff_lowAngleForce :
    Cdx24Stage1NormalFaceForce ↔ Cdx24Stage1LowAngleFaceForce := by
  constructor
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull
    obtain ⟨Z, hc, hw, hcol, hf⟩ := h η_fill Qv hLift hFull
    exact ⟨Z, hc, hw, hcol, fun ε S1 hClear => cdx24_lowAngleFaceClear_of_normalFaceClear S1 (hf ε S1 hClear)⟩
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull
    obtain ⟨Z, hc, hw, hcol, hf⟩ := h η_fill Qv hLift hFull
    obtain ⟨Zp, hpc, _, hpw, hpcol, hpcover⟩ := cdx24_exists_admissible_punctured_shell Qv hLift hFull
    obtain ⟨kp⟩ := r2b_exists_keptBaseProbe Qv hLift
    refine ⟨Z ∪ Zp ∪ kp.Z_kept, (hc.union hpc).union kp.hClosed,
      fun k => ((hw k).union_right (hpw k)).union_right (kp.hDisj_whitney k),
      fun k => ((hcol k).union_right (hpcol k)).union_right (kp.hDisj_collar k), ?_⟩
    intro ε S1 hClear
    have hZ : Z ⊆ Z ∪ Zp ∪ kp.Z_kept := Set.subset_union_left.trans Set.subset_union_left
    have hZp : Zp ⊆ Z ∪ Zp ∪ kp.Z_kept := Set.subset_union_right.trans Set.subset_union_left
    exact cdx24_normalFaceClear_of_lowAngle S1 hClear kp
      (fun l => (hClear.1.2.2.2.2.1 l).mono_right Set.subset_union_right)
      hpcover hZp (hf ε S1 (v0Stage1ClearV3_mono_Z hZ hClear))

theorem cdx24_sub24_v3_of_lowAngleFaces_and_restore
    (hFace : Cdx24Stage1LowAngleFaceForce) (hRestore : Cdx24RestoreSeparatedCaps) :
    V0Sub2_4_Round1CapSeparation_V3 :=
  cdx24_sub24_v3_of_normalFaces_and_restore
    (cdx24_normalFaceForce_iff_lowAngleForce.mpr hFace) hRestore

#print axioms cdx24_normalFace_sub_closedBall
#print axioms cdx24_localFill_torus_sub_closedBall
#print axioms cdx24_lowAngleFaceClear_of_normalFaceClear
#print axioms cdx24_normalFaceClear_of_lowAngle
#print axioms cdx24_normalFaceForce_iff_lowAngleForce
#print axioms cdx24_sub24_v3_of_lowAngleFaces_and_restore
end Poincare4DModern.Core
