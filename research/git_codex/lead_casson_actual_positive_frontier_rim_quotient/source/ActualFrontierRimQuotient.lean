import ActualFrontierRimFiber

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (FullHandle)
open CorrectedPresentation
open ActualStableStage (definingData region_eq)
open CassonDesignRealization.ArbitraryTree

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem defining_q_eq_iff_related (x y : FullHandle T) :
    (definingData T hT).q x = (definingData T hT).q y ↔ (actualRegions T).Related x y := by
  let E := definingDataQuotientComparison _ (region_eq hT)
  rw [← E.injective.eq_iff]
  change definingDataQuotientComparison _ (region_eq hT) ((definingData T hT).q x) =
    definingDataQuotientComparison _ (region_eq hT) ((definingData T hT).q y) ↔ _
  rw [definingDataQuotientComparison_q, definingDataQuotientComparison_q]
  exact quotientMap_eq_iff T x y

theorem defining_q_branchFiber_iff (b : CassonGeometricControl.End T) (x : FullHandle T) :
    (definingData T hT).q ((actualRegions T).branchPoint b) = (definingData T hT).q x ↔
      x ∈ (actualRegions T).branchFiber b :=
  (defining_q_eq_iff_related hT _ _).trans ((actualRegions T).related_branchPoint_iff b x)

/-- Restriction of the exact original relation to the closed product rim. -/
def rimRelation (x y : normalRim T) : Prop := (definingData T hT).relation x.val y.val

abbrev RimQuotient := Quot (rimRelation hT)

private def rimToFrontier (x : normalRim T) : (definingData T hT).positiveFrontier :=
  ⟨(definingData T hT).q x.val, ⟨x.val, Or.inl x.property, rfl⟩⟩

private theorem rimToFrontier_respects (x y : normalRim T) (h : rimRelation hT x y) :
    rimToFrontier hT x = rimToFrontier hT y :=
  Subtype.ext (Quot.sound h)

/-- The literal quotient map of the rim, factored through its restricted relation. -/
def rimComparison : C(RimQuotient hT,(definingData T hT).positiveFrontier) :=
  ⟨Quot.lift (rimToFrontier hT) (rimToFrontier_respects hT),
    continuous_quot_lift _ (((definingData T hT).q.continuous.comp continuous_subtype_val).subtype_mk _)⟩

theorem rimComparison_read (x : normalRim T) :
    (rimComparison hT (Quot.mk (rimRelation hT) x)).val = (definingData T hT).q x.val :=
  rfl

theorem rimComparison_bijective : Function.Bijective (rimComparison hT) := by
  constructor
  · intro x y
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y =>
        intro h
        have he := (defining_q_eq_iff_related hT x.val y.val).mp (congrArg Subtype.val h)
        apply Quot.sound
        change (definingData T hT).relation x.val y.val
        rw [definingData_relation_eq _ (region_eq hT)]
        exact (relation_iff T _ _).mp he
  · intro y
    have hy := (Set.ext_iff.mp (positiveFrontier_eq_q_normalRim hT) y.val).mp y.property
    obtain ⟨x,hx,he⟩ := hy
    exact ⟨Quot.mk (rimRelation hT) ⟨x,hx⟩,Subtype.ext he⟩

/-- The full positive frontier is homeomorphic to the restricted quotient of
the same original normal rim. The comparison is pointwise on representatives. -/
def rimFrontierHomeomorph : RimQuotient hT ≃ₜ (definingData T hT).positiveFrontier := by
  let : T2Space (definingData T hT).K := definingQuotientT2 _ (region_eq hT)
  let : CompactSpace (normalRim T) :=
    isCompact_iff_compactSpace.mp (isClosed_normalRim T).isCompact
  let : CompactSpace (RimQuotient hT) :=
    (Quot.mk_surjective (r := rimRelation hT)).compactSpace continuous_quot_mk
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (rimComparison hT) (rimComparison_bijective hT))
    (rimComparison hT).continuous

theorem rimFrontierHomeomorph_read (x : normalRim T) :
    (rimFrontierHomeomorph hT (Quot.mk (rimRelation hT) x)).val = (definingData T hT).q x.val :=
  rfl

end Poincare4D.ActualFrontier
