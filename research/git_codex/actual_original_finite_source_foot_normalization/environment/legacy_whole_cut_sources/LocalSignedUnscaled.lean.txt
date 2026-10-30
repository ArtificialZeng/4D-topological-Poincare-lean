import LocalSignedKernel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open DifferentialGeometry.Topology KinkyPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
variable (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) (ha : CutRadius G a)

theorem physical_mem (σ : Bool) (p : LocalDomain G i a r) :
    physical G i a r ha σ p ∈ closedCrossSet (r/2) a := by
  obtain ⟨s,rfl⟩ := (parameterHomeomorph G i a r ha).surjective p
  cases s with
  | inl z =>
    change physical G i a r ha σ (leftParameter G i a r ha z) ∈ _
    rw [physical_left]
    exact Or.inl z.property
  | inr z =>
    change physical G i a r ha σ (rightParameter G i a r ha z) ∈ _
    rw [physical_right]
    exact Or.inr ⟨by simpa [signedSwap_apply,norm_planeTwist] using z.property.2,
      by simpa [signedSwap_apply,norm_planeTwist] using z.property.1⟩

theorem physical_surjective (σ : Bool) (y : ℂ × ℂ) (hy : y ∈ closedCrossSet (r/2) a) :
    ∃ p : LocalDomain G i a r, physical G i a r ha σ p = y := by
  rcases hy with hL | hR
  · exact ⟨leftParameter G i a r ha ⟨y,hL⟩,physical_left G i a r ha σ _⟩
  · let z : Tube a r := ⟨signedSwap σ y,
      ⟨by simpa [signedSwap_apply,norm_planeTwist] using hR.2,
        by simpa [signedSwap_apply,norm_planeTwist] using hR.1⟩⟩
    refine ⟨rightParameter G i a r ha z,?_⟩
    rw [physical_right]
    exact signedSwap_involutive σ y

def quotientCross (σ : Bool)
    (hσ : plumbingTransition (G.jets.left i).change (G.jets.right i).change = signedSwap σ) :
    LocalPiece G i a r → closedCrossSet (r/2) a :=
  Quotient.lift (fun p => ⟨physical G i a r ha σ p,physical_mem G i a r ha σ p⟩)
    (fun p q hpq => Subtype.ext ((physical_kernel G i a r ha σ hσ p q).mp hpq))

theorem quotientCross_continuous (σ : Bool)
    (hσ : plumbingTransition (G.jets.left i).change (G.jets.right i).change = signedSwap σ) :
    Continuous (quotientCross G i a r ha σ hσ) :=
  ((physical_continuous G i a r ha σ).subtype_mk _).quotient_lift _

theorem quotientCross_bijective (σ : Bool)
    (hσ : plumbingTransition (G.jets.left i).change (G.jets.right i).change = signedSwap σ) :
    Bijective (quotientCross G i a r ha σ hσ) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q he
    apply Quotient.sound
    exact (physical_kernel G i a r ha σ hσ p q).mpr (congrArg Subtype.val he)
  · intro y
    obtain ⟨p,hp⟩ := physical_surjective G i a r ha σ y.val y.property
    exact ⟨Quotient.mk _ p,Subtype.ext hp⟩

def quotientCrossHomeomorph (σ : Bool)
    (hσ : plumbingTransition (G.jets.left i).change (G.jets.right i).change = signedSwap σ) :
    LocalPiece G i a r ≃ₜ closedCrossSet (r/2) a := by
  letI := local_compact G i a r ha
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (quotientCross G i a r ha σ hσ)
      (quotientCross_bijective G i a r ha σ hσ))
    (quotientCross_continuous G i a r ha σ hσ)

/-- CP1: original local quotient, EXACT kernel, and both unscaled generator laws. -/
theorem unscaledLocalSignedTarget_holds : unscaledLocalSignedTarget := by
  intro X _ _ _ _ d S P G i a r ha hr hba σ hσ
  let H := (quotientCrossHomeomorph G i a r ha σ hσ).trans
    (closedPlumbingHomeomorph σ hba.le).symm
  refine ⟨{ equiv := H, left_eq := ?_,right_eq := ?_ }⟩
  · intro z
    apply (closedPlumbingHomeomorph σ hba.le).injective
    change closedPlumbingHomeomorph σ hba.le
      ((closedPlumbingHomeomorph σ hba.le).symm _) = _
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change physical G i a r ha σ (leftParameter G i a r ha z) = _
    rw [physical_left]
    rfl
  · intro z
    apply (closedPlumbingHomeomorph σ hba.le).injective
    change closedPlumbingHomeomorph σ hba.le
      ((closedPlumbingHomeomorph σ hba.le).symm _) = _
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change physical G i a r ha σ (rightParameter G i a r ha z) = _
    rw [physical_right]
    rfl

end Poincare4D.ActualLocalSignedQuotient
