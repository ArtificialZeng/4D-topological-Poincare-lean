import H3XStatementsR5
import H3XMasterR3Audit
import H3XMinimum
import H3XProbeSelectedIdent

/-! Literal restrictions on a positive anchored R5 witness. The rank-one
incidence reference is separate from the anchored geometry. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5PortBridge H3 H345
open FiniteBranchingPlumbingTower Consumers Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}

theorem old_R3_checks_impossible_at_active_R5 (p : PackageAtR5 I T)
    (hp : ActiveSuccessorB I T) : ¬ H345.R3.ExportChecks I.draft := by
  intro h
  exact (no_active_H3_export_R3 I.read I.draft h).false ⟨p.toR3 I T, hp⟩

theorem active_B_target_is_level (p : PackageAtR5 I T) (i : ℕ)
    (j : Fin (T.Bconstructed i).count) (x y : T.N i 7) :
    I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val := by
  have h := ((p.towers.J.Bmorse i j).target_level x).trans
    ((p.towers.J.Bmorse i j).target_level y).symm
  rwa [p.towers.d.base.B_flow i j] at h

theorem active_B_source_is_level (p : PackageAtR5 I T) (i : ℕ)
    (j : Fin (T.Bconstructed i).count) (x y : T.BthreadLevel i) :
    I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val := by
  have h := ((p.towers.J.Bmorse i j).source_level x).trans
    ((p.towers.J.Bmorse i j).source_level y).symm
  rwa [p.towers.d.base.B_flow i j] at h

/-- R5 D4 rules out a target containing both ends of a positive, noncritical
flow segment. The contradiction is already at H3d and uses no IDENT. -/
theorem no_package_of_B_target_segment (i : ℕ) (j : Fin (T.Bconstructed i).count)
    (x : T.N i 7) (t : ℝ) (ht : 0 < t)
    (hdomain : (t,x.val) ∈ I.draft.flow.flow.domain)
    (hc : x.val ∉ criticalSet I.read.blueprint)
    (hy : I.draft.flow.flow.map t x.val ∈ T.N i 7) :
    IsEmpty (PackageAtR5 I T) := by
  refine ⟨fun p => ?_⟩
  exact (I.draft.flow.strict x.val t hdomain ht hc).ne
    (active_B_target_is_level p i j x ⟨_, hy⟩)

theorem minimal_B_profile_requires_two_rows (p : PackageAtR5 I T)
    (j : Fin (T.Bconstructed 1).count) :
    Nonempty (Fin (I.read.blueprint.core.raw.Bhandles 1).two) ∧
    Nonempty (Fin (I.read.blueprint.core.raw.Bhandles 1).three) ∧
    Nonempty (Fin (I.read.blueprint.core.raw.Xhandles 0).three) ∧
    Nonempty (Fin (I.read.blueprint.core.raw.Xhandles 1).three) :=
  active_B_supports_two_X_rows (p.toR3 I T) 0 j

theorem no_elementary_slide_at_one_row (i : ℕ)
    (hi : (I.read.blueprint.core.raw.Xhandles i).three = 1) :
    IsEmpty (TransvectionStruct (Fin (I.read.blueprint.core.raw.Xhandles i).three) ℤ) :=
  ⟨fun e => e.hij (Fin.ext (show (Fin.cast hi e.i).val = (Fin.cast hi e.j).val from
    congrArg Fin.val (Subsingleton.elim _ _)))⟩

/-- An inhabited local reference for the height obstruction: translating a
segment in its own level violates the isolevel equation. -/
theorem unit_translation_not_isolevel :
    (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ((0 : ℝ) + 1) ∈ Icc (0 : ℝ) 1 ∧
      ¬ ∃ h : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, x = h := by
  refine ⟨by constructor <;> norm_num, by constructor <;> norm_num, ?_⟩
  rintro ⟨h, hh⟩
  have h0 := hh 0 (by constructor <;> norm_num)
  have h1 := hh 1 (by constructor <;> norm_num)
  linarith

#print axioms old_R3_checks_impossible_at_active_R5
#print axioms no_package_of_B_target_segment
#print axioms minimal_B_profile_requires_two_rows
#print axioms no_elementary_slide_at_one_row
#print axioms unit_translation_not_isolevel
end Poincare4D.H3X
