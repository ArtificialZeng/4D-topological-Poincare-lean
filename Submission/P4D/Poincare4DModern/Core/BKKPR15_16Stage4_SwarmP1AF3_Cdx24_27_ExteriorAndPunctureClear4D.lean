import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_26_PredeclaredPuncturedShell4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The exact shell-cover specification is independent of the Stage-1 handoff. -/
def Cdx24PuncturedShellCover
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (Z : Set M) : Prop :=
  ∀ l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0
      (extra05_rho_le_32_of_le hα hρ)).torusMap '' modelPuncturedTorus4D) ⊆ Z

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {Z_extra Z : Set M}

/-- Closed local-fill puncture balls and all retained bases avoid the whole predeclared
punctured model torus family. This uses the exact original V3 clearance predicate,
not the strengthened closed-local-fill handoff. -/
theorem cdx24_native_clear_punctured_shell
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hsub : Z ⊆ Z_extra) (hClear : V0Stage1ClearV3 ε Z_extra S1) :
    (∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z) ∧
    (∀ l j, ¬ S1.isParTorus l j → Disjoint (s24cPunctureClosedBall S1 l j) Z) := by
  refine ⟨fun l => (hClear.1.2.2.2.2.1 l).mono_right hsub, ?_⟩
  intro l j hn
  have hEx := hClear.1.2.2.2.1 l j
  cases hk : S1.kind l j with
  | parallelTorus =>
    exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  | localFill =>
    rw [hk] at hEx
    exact hEx.1.mono_right (hsub.trans (Set.subset_union_left.trans Set.subset_union_left))

/-- The actual Stage-1 high-angle exterior is in the predeclared admissible guard:
the V3 exterior equality identifies it exactly with a punctured model torus. -/
theorem cdx24_stage1_exact_exterior_sub_puncturedShell
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (hCover : Cdx24PuncturedShellCover Qv hLift Z)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j)
    (θ φ : BoundaryS1) (v : ClosedD2)
    (hAngle : (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 +
      ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) :
    (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ Z := by
  have hExt := hClear.2.1 k j
  have hKind := hClear.1.2.2.1 k j
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hExt hKind
    obtain ⟨e, he, hEq⟩ := hExt
    have hv : ‖(v : Euc 2)‖ < 1 + e := by linarith [mem_closedBall_zero_iff.mp v.2]
    have hz : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D := by
      refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
      linarith
    rw [(hEq θ φ v.1 hAngle hv).2]
    exact hCover l sgn hKind.1 hKind.2.1 hρ0 hKind.2.2.1 ⟨_, hz, rfl⟩

/-- Any closed local-fill/parallel-torus contact has to occur in the low-angle neck
or transition part of the actual Stage-1 chart. The entire high-angle exterior is
excluded for every Stage-1 handoff satisfying the untouched V3 predicate. -/
theorem cdx24_localFill_parContact_lowAngle
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (hCover : Cdx24PuncturedShellCover Qv hLift Z) (hsub : Z ⊆ Z_extra)
    (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j)
    (θ φ : BoundaryS1) (v : ClosedD2)
    (hit : (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ s24cPunctureClosedBall S1 l i) :
    ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by
  by_contra h
  exact Set.disjoint_left.mp ((cdx24_native_clear_punctured_shell S1 hsub hClear).2 l i hn) hit
    (cdx24_stage1_exact_exterior_sub_puncturedShell S1 hClear hCover k j hp θ φ v (lt_of_not_ge h))

variable {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- If moved B-cap points avoid the predeclared punctured shell, exact packaging
requires only clearance of the omitted model puncture, not the whole full torus.
The other B-cap points inherit protection from the original outward cap. -/
theorem cdx24_restore_sep_of_puncture_clear
    (sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1)
    (hCover : Cdx24PuncturedShellCover Qv hLift Z)
    (hMoved : ∀ k (u : ClosedD2),
      (sep.M_B1 k).disc.core u = (oc.toF3S2.clean.capB k).disc.core u ∨
        ((sep.M_B1 k).disc.core u ∉ Z ∧
          ∀ l (sgn : Bool) {α ρ : ℝ}
            (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
            (sep.M_B1 k).disc.core u ∉
              (SwarmV5.swarmLiftParTorus Qv hLift l sgn
                (extra05_abs_le_16_of_le hα0 hα) hρ0
                (extra05_rho_le_32_of_le hα hρ)).torusMap ''
                (swarmFullThickTorus4D \ modelPuncturedTorus4D))) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  refine ⟨sep.toSeparatedCapsV2 ?_⟩
  intro k l sgn α ρ hα0 hα hρ0 hρ
  rw [Set.disjoint_left]
  rintro y ⟨u, rfl⟩ hy
  rcases hMoved k u with heq | ⟨hZ, hPunc⟩
  · exact Set.disjoint_left.mp (oc.toF3S2.validB.hCoreDisjPar k l sgn hα0 hα hρ0 hρ)
      ⟨u, heq.symm⟩ hy
  · rcases hy with ⟨w, hw, he⟩
    by_cases hp : w ∈ modelPuncturedTorus4D
    · exact hZ (hCover l sgn hα0 hα hρ0 hρ ⟨w, hp, he⟩)
    · exact hPunc l sgn hα0 hα hρ0 hρ ⟨w, ⟨hw, hp⟩, he⟩

end
#print axioms cdx24_native_clear_punctured_shell
#print axioms cdx24_stage1_exact_exterior_sub_puncturedShell
#print axioms cdx24_localFill_parContact_lowAngle
#print axioms cdx24_restore_sep_of_puncture_clear
end Poincare4DModern.Core
