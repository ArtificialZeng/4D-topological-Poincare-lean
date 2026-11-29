import R10FJointR45
import R10FProperProofR44

/-!
# Compiled Probes for `SURVIVES` Leaves (`P`, `U`, `M`, `SphereSource`, `B8`)

Tests degenerate inputs (unary negative, unary positive, binary mixed-sign, AND
`mixedOneChildTree` which branches at depth 0 with both kink signs and has vertices
of 1 child at every depth ≥ 1), quantifier order, choice-invariance of `SphereSource`
and `B8`, and input inhabitance across all four trees.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Poincare4D.R10X.SurvivesProbes

open Set Metric Topology TopologicalSpace Function
open scoped ContinuousMap OnePoint
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 PlacementContractR4 ActualMitosis
open JointAssociation (unary OrderedAssociation)
open R4NonVacuity (unary_nonterminal)
open ActualBetaDesign ActualBetaDesignR4
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-! ### 1. Fourth test tree: `mixedOneChildTree` (root has 2 children, depth ≥ 1 vertices have 1 child) -/

def mixedWidth (d : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) d 1 (fun _ => 2)

def mixedKink (d : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) d 2 (fun _ => 1)

def mixedSign (d : ℕ) (k : Fin (mixedKink d)) : Bool :=
  Nat.casesOn (motive := fun n => Fin (mixedKink n) → Bool) d
    (fun k => decide (k.val = 1))
    (fun d' _ => decide (d' % 2 = 1))
    k

def mixedChildren (d : ℕ) :
    Fin (mixedWidth (d + 1)) ≃ Σ _v : Fin (mixedWidth d), Fin (mixedKink d) :=
  Nat.casesOn (motive := fun n =>
      Fin (mixedWidth (n + 1)) ≃ Σ _v : Fin (mixedWidth n), Fin (mixedKink n)) d
    { toFun := fun i => ⟨(0 : Fin 1), i⟩
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨v, _k⟩ => Sigma.ext (Fin.eq_zero v).symm HEq.rfl }
    (fun _ =>
      { toFun := fun i => ⟨i, (0 : Fin 1)⟩
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_v, k⟩ => Sigma.ext rfl (heq_of_eq (Fin.eq_zero k).symm) })

/-- Tree branching at the root (width 2, both signs) with 1-child vertices at every depth ≥ 1. -/
def mixedOneChildTree : LevelTree where
  width := mixedWidth
  width_zero := rfl
  kinkCount d _ := mixedKink d
  sign d _ := mixedSign d
  children := mixedChildren

theorem mixedOneChildTree_nonterminal : NoTerminalVertices mixedOneChildTree := fun d _ =>
  Nat.casesOn (motive := fun n => 0 < mixedKink n) d (Nat.zero_lt_succ 1) (fun _ => Nat.zero_lt_succ 0)

theorem mixedOneChildTree_shape :
    mixedOneChildTree.kinkCount 0 (0 : Fin 1) = 2 ∧
    mixedOneChildTree.sign 0 (0 : Fin 1) (0 : Fin 2) = false ∧
    mixedOneChildTree.sign 0 (0 : Fin 1) (1 : Fin 2) = true ∧
    mixedOneChildTree.kinkCount 1 (0 : Fin 2) = 1 ∧
    mixedOneChildTree.kinkCount 1 (1 : Fin 2) = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Probes for `P` (Row 8 external) and `U` (`ProtectedUpperChartLeaf P`) -/

def probePU (Q : LevelTree) (hQ : NoTerminalVertices Q) (P : PlacementFamilyLeaf) : Prop :=
  let G := sourceHost Q hQ
  let pin := sourceHostPin Q hQ
  let pl := placed P G pin
  Nonempty (PlacementThirteen G) ∧
  (∃ Ucov : Vertex pl.tree 6 → Opens (Stage Q 5),
    (∀ v, placedBranchTwelve pl v ⊆ Ucov v) ∧
    (∀ v, (Ucov v : Set (Stage Q 5)) ⊆ (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
    Pairwise (fun v w => Disjoint (Ucov v : Set (Stage Q 5)) (Ucov w))) ∧
  ∀ (U : ProtectedUpperChartLeaf P) (ε : ℝ) (_hε : 0 < ε),
    EngulfingBallsInInterior (protectedEngulfingR45 U) ∧
    EngulfingBallsProtectedR45 (protectedEngulfingR45 U) ∧
    StrictUpperInterior (protectedEngulfingR45 U)

theorem probePU_holds (Q : LevelTree) (hQ : NoTerminalVertices Q) (P : PlacementFamilyLeaf) :
    probePU Q hQ P := by
  let G := sourceHost Q hQ
  let pin := sourceHostPin Q hQ
  let pl := placed P G pin
  obtain ⟨Ucov, hbr, hprot, hdisj, _, _⟩ := finite_protected_nullity_smooth_cover pl
  exact ⟨⟨pl⟩, ⟨Ucov, hbr, hprot, hdisj⟩, fun U _ _ =>
    ⟨protectedEngulfingR45_interior U, protectedEngulfingR45_protected U, protectedEngulfingR45_strict U⟩⟩

theorem probePU_all_four_trees (P : PlacementFamilyLeaf) :
    probePU unary unary_nonterminal P ∧
    probePU unaryPos unaryPos_nonterminal P ∧
    probePU binaryMixed binaryMixed_nonterminal P ∧
    probePU mixedOneChildTree mixedOneChildTree_nonterminal P :=
  ⟨probePU_holds unary unary_nonterminal P,
   probePU_holds unaryPos unaryPos_nonterminal P,
   probePU_holds binaryMixed binaryMixed_nonterminal P,
   probePU_holds mixedOneChildTree mixedOneChildTree_nonterminal P⟩

/-! ### 3. Probes for `M` (`MeetingChoice`), `SphereSource`, and `B8` (`SphereResidualOn`) -/

/-- `SphereResidualOn B s t` is invariant under changing the target sphere homeomorphism `t`. -/
theorem sphereResidualOn_invariant_t {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (s : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t₁ t₂ : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s t₁ ↔ SphereResidualOn B s t₂ := by
  have hcomp (t₁ t₂ : B.SphereQuotient ≃ₜ DiagramSphere) :
      SphereResidualOn B s t₁ → SphereResidualOn B s t₂ := by
    intro ⟨hL, hN⟩
    let φ : DiagramSphere ≃ₜ DiagramSphere := t₁.symm.trans t₂
    have hmap : ∀ x, betaSphereMapR4 B s t₂ x = φ (betaSphereMapR4 B s t₁ x) := fun x => by
      change t₂ (B.sphereQ (s.symm x)) = t₂ (t₁.symm (t₁ (B.sphereQ (s.symm x))))
      rw [t₁.symm_apply_apply]
    constructor
    · intro δ hδ
      have hsub : LargeFiberValues (betaSphereMapR4 B s t₂) δ ⊆
          φ '' LargeFiberValues (betaSphereMapR4 B s t₁) δ := by
        rintro y ⟨x, x', hx, hx', hd⟩
        refine ⟨betaSphereMapR4 B s t₁ x, ⟨x, x', rfl, ?_, hd⟩, (hmap x).symm.trans hx⟩
        exact φ.injective ((hmap x').symm.trans (hx'.trans (hx.symm.trans (hmap x))))
      exact ((hL δ hδ).image φ).subset hsub
    · have hsing : SingularValues (betaSphereMapR4 B s t₂) =
          φ '' SingularValues (betaSphereMapR4 B s t₁) := by
        ext y
        constructor
        · rintro ⟨x, x', hne, hx, hx'⟩
          refine ⟨betaSphereMapR4 B s t₁ x, ⟨x, x', hne, rfl, ?_⟩, (hmap x).symm.trans hx⟩
          exact φ.injective ((hmap x').symm.trans (hx'.trans (hx.symm.trans (hmap x))))
        · rintro ⟨z, ⟨x, x', hne, rfl, hz'⟩, rfl⟩
          exact ⟨x, x', hne, hmap x, (hmap x').trans (congrArg φ hz')⟩
      rw [hsing]
      change interior (closure (φ '' SingularValues (betaSphereMapR4 B s t₁))) = ∅
      rw [← φ.image_closure, ← φ.image_interior]
      have : interior (closure (SingularValues (betaSphereMapR4 B s t₁))) = ∅ := hN
      rw [this, image_empty]
  exact ⟨hcomp t₁ t₂, hcomp t₂ t₁⟩

/-- `SphereResidualOn B s t` is invariant under changing the source sphere homeomorphism `s`. -/
theorem sphereResidualOn_invariant_s {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s₁ t ↔ SphereResidualOn B s₂ t := by
  have hcomp (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere) :
      SphereResidualOn B s₁ t → SphereResidualOn B s₂ t := by
    intro ⟨hL, hN⟩
    let ψ : DiagramSphere ≃ₜ DiagramSphere := s₂.symm.trans s₁
    have hmap : ∀ x, betaSphereMapR4 B s₂ t x = betaSphereMapR4 B s₁ t (ψ x) := fun x => by
      change t (B.sphereQ (s₂.symm x)) = t (B.sphereQ (s₁.symm (s₁ (s₂.symm x))))
      rw [s₁.symm_apply_apply]
    constructor
    · intro δ hδ
      haveI : CompactSpace DiagramSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      have huc : UniformContinuous ψ.symm := CompactSpace.uniformContinuous_of_continuous ψ.symm.continuous
      obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
      refine (hL η hη).subset ?_
      rintro y ⟨x, x', hx, hx', hd⟩
      refine ⟨ψ x, ψ x', (hmap x).symm.trans hx, (hmap x').symm.trans hx', ?_⟩
      by_contra hlt
      push Not at hlt
      have := hη_dist hlt
      rw [ψ.symm_apply_apply, ψ.symm_apply_apply] at this
      linarith
    · have hsing : SingularValues (betaSphereMapR4 B s₂ t) =
          SingularValues (betaSphereMapR4 B s₁ t) := by
        ext y
        constructor
        · rintro ⟨x, x', hne, hx, hx'⟩
          exact ⟨ψ x, ψ x', fun h => hne (ψ.injective h), (hmap x).symm.trans hx, (hmap x').symm.trans hx'⟩
        · rintro ⟨u, v, hne, hu, hv⟩
          exact ⟨ψ.symm u, ψ.symm v, fun h => hne (ψ.symm.injective h),
            (hmap _).trans (by rw [ψ.apply_symm_apply]; exact hu),
            (hmap _).trans (by rw [ψ.apply_symm_apply]; exact hv)⟩
      rwa [hsing]
  exact ⟨hcomp s₁ s₂, hcomp s₂ s₁⟩

/-- Inputs to `M`, `SphereSource`, and `B8` are non-vacuous on all four test trees, and
`M` implies `IsProperMap B.q`, `betaCollarSeparationTargetR4 B`, and countable singular values. -/
theorem probeMSB8_on (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    let D := ActualStableStage.definingData Q hQ
    R10F.DefinesActual D ∧
    Nonempty (BetaPresentationR4 D) ∧
    Nonempty (RetainedGeometryR4 D) ∧
    (∀ (O : OrderedAssociation Q) (M : R10F.MeetingChoice O D),
      letI := M.metric
      IsProperMap M.meeting.B.q ∧
      betaCollarSeparationTargetR4 M.meeting.B ∧
      Nonempty (BetaInteriorGeometryR4 M.meeting.B)) := by
  refine ⟨rfl, (R10F.actualRetainedSeed Q hQ).2.2, ⟨explicitRetainedGeometryR4 Q hQ⟩, fun O M => ?_⟩
  letI := M.metric
  have hp := proper_of_meeting M.meeting rfl
  have hs := sep_of_meeting M.meeting
  exact ⟨hp, hs, ⟨geometryOfProperSep M.meeting.B hp hs⟩⟩

theorem probeMSB8_all_four_trees :
    (let D := ActualStableStage.definingData unary unary_nonterminal; R10F.DefinesActual D ∧ Nonempty (BetaPresentationR4 D)) ∧
    (let D := ActualStableStage.definingData unaryPos unaryPos_nonterminal; R10F.DefinesActual D ∧ Nonempty (BetaPresentationR4 D)) ∧
    (let D := ActualStableStage.definingData binaryMixed binaryMixed_nonterminal; R10F.DefinesActual D ∧ Nonempty (BetaPresentationR4 D)) ∧
    (let D := ActualStableStage.definingData mixedOneChildTree mixedOneChildTree_nonterminal; R10F.DefinesActual D ∧ Nonempty (BetaPresentationR4 D)) :=
  ⟨⟨rfl, (R10F.actualRetainedSeed unary unary_nonterminal).2.2⟩,
   ⟨rfl, (R10F.actualRetainedSeed unaryPos unaryPos_nonterminal).2.2⟩,
   ⟨rfl, (R10F.actualRetainedSeed binaryMixed binaryMixed_nonterminal).2.2⟩,
   ⟨rfl, (R10F.actualRetainedSeed mixedOneChildTree mixedOneChildTree_nonterminal).2.2⟩⟩

#check @probePU_all_four_trees
#check @sphereResidualOn_invariant_s
#check @sphereResidualOn_invariant_t
#check @probeMSB8_on
#check @probeMSB8_all_four_trees

end Poincare4D.R10X.SurvivesProbes
