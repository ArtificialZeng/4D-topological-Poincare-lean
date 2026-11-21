import R10FClosedEmbeddingR42
import R10FPortFrontierR42
import R10FBetaWitnessR42
import R10FChartShrinkR42
import R10FSanity

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (PortIndex childCount)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualAlphaDesign
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open R4NonVacuity (unary_nonterminal)

theorem unary_next_ports_nonempty (m : ℕ) : (R10F.nextOpenPorts unary m).Nonempty := by
  let a : PortIndex unary m := ⟨(0 : Fin 1),(0 : Fin 1)⟩
  let R := outerRadius (childCount unary m a)
  have hR : 0 < R := outerRadius_pos _
  let u : OpenTorus (childCount unary m a) :=
    (⟨(R : ℂ),by rw [mem_sphere_zero_iff_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]⟩,
     ⟨0,mem_ball_self (by norm_num [normalRadius])⟩)
  exact ⟨_,mem_iUnion.mpr ⟨a,mem_range_self u⟩⟩

theorem unary_positive_finite_nonempty (m : ℕ) :
    ((finiteInKR4 (ActualStableStage.definingData unary unary_nonterminal) m) ⁻¹'
      (ActualStableStage.definingData unary unary_nonterminal).positiveFrontier).Nonempty := by
  let R := outerRadius (CoreCassonTarget.rootKinks unary)
  have hR : 0 < R := outerRadius_pos _
  let a : RootTorus unary :=
    (⟨(R : ℂ),by rw [mem_sphere_zero_iff_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]⟩,
     ⟨(normalRadius : ℂ),mem_closedBall_zero_iff.mpr (by norm_num [normalRadius])⟩)
  refine ⟨rootMark unary m a,(finite_positive_iff_norm unary_nonterminal m _).2 ?_⟩
  have hr := (ActualStableStage.definingData unary unary_nonterminal).finite_root m a
  rw [ActualStableStage.finiteModel_val unary_nonterminal] at hr
  rw [hr]
  norm_num [standardMark,a,normalRadius]

theorem unary_closed_design_embedding :
    IsOpenEmbedding (includeDesign unaryOrdered.readout) ∧
    DenseRange (includeDesign unaryOrdered.readout) ∧
    (closedRim unaryOrdered.readout).Nonempty := by
  obtain ⟨θ,hθ,_⟩ := R10F.unaryAlphaInput
  exact ⟨includeDesign_openEmbedding _ hθ.1,includeDesign_dense _,closedRim_nonempty _⟩

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

theorem four_dimensional_dilation_moves :
    ∃ (f : E₄ ≃ₘ[ℝ] E₄) (S : Set E₄),
      IsCompact S ∧ S ⊆ ball 0 2 ∧ EqOn f id Sᶜ ∧
      f (EuclideanSpace.single 0 1) ≠ EuclideanSpace.single 0 1 := by
  obtain ⟨f,S,hS,hSB,hmove,hfix⟩ := exists_supported_dilation (E := E₄)
    (r := 1) (R := 2) (d := 1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f,S,hS,hSB,hfix,?_⟩
  let x : E₄ := EuclideanSpace.single 0 1
  have hx : x ∈ closedBall (0 : E₄) 1 := by simp [x]
  intro he
  have h := congrArg (fun p : E₄ => p (0 : Fin 4)) ((hmove hx).symm.trans he)
  norm_num [x] at h

end Poincare4D.R10F.R42
