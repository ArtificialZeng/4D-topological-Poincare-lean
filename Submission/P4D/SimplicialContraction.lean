import Submission.P4D.Port436
import Submission.P4D.AmbientContractionNaturality
import Submission.P4D.FormalGermSSet
import Submission.P4D.SimplexIntervalTime
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A genuine simplicial-interval homotopy on the original formal point
germ simplicial set, obtained from the actual natural ambient contraction. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofAmbientFormalContraction
open LashofRegularGermSSet (Parameter parameterMap)

namespace LashofPointSimplicialContraction

universe u

/-- The same original coordinate parameter, paired with the affine time
specified by an actual simplex of the simplicial interval. -/
def timeGraph {n : SimplexCategory} (θ : (Δ[1] : SSet.{u}).obj (op n)) :
    C(Parameter n,Parameter n × unitInterval) :=
  ⟨fun x => (x,simplexTime θ x),continuous_id.prodMk (simplexTime θ).continuous⟩

theorem timeGraph_natural {m n : SimplexCategory} (f : m ⟶ n)
    (θ : (Δ[1] : SSet.{u}).obj (op n)) :
    (parameterWithTime (parameterMap f)).comp (timeGraph ((Δ[1]).map f.op θ)) =
      (timeGraph θ).comp (parameterMap f) := by
  apply ContinuousMap.ext
  intro x
  change (parameterMap f x,simplexTime ((Δ[1]).map f.op θ) x) =
    (parameterMap f x,simplexTime θ (parameterMap f x))
  exact Prod.ext rfl
    (congrArg (fun k : C(Parameter m,unitInterval) => k x) (simplexTime_natural f θ))

@[simp] theorem timeGraph_ι₀ {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n)) :
    timeGraph ((SSet.ι₀.app (op n) x).2) = atTime 0 := by
  apply ContinuousMap.ext
  intro y
  change (y,simplexTime ((SSet.ι₀.app (op n) x).2) y) = (y,(0 : unitInterval))
  rw [simplexTime_ι₀]
  rfl

@[simp] theorem timeGraph_ι₁ {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n)) :
    timeGraph ((SSet.ι₁.app (op n) x).2) = atTime 1 := by
  apply ContinuousMap.ext
  intro y
  change (y,simplexTime ((SSet.ι₁.app (op n) x).2) y) = (y,(1 : unitInterval))
  rw [simplexTime_ι₁]
  rfl

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q]

/-- The actual final-time germ of the ambient contraction. -/
def normalizedGerm {A : Type*} [TopologicalSpace A]
    (F : FormalGerm (E := E) A E Q ({0} : Set E)) :
    FormalGerm (E := E) A E Q ({0} : Set E) :=
  reparam (contractGerm F) (atTime 1)

theorem normalizedGerm_reparam {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (F : FormalGerm (E := E) A E Q ({0} : Set E)) (q : C(B,A)) :
    normalizedGerm (reparam F q) = reparam (normalizedGerm F) q := by
  unfold normalizedGerm
  rw [contractGerm_reparam,reparam_comp,reparam_comp]
  rfl

/-- The final-time contraction is a map of the ORIGINAL formal simplicial set. -/
def normalizer :
    LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) ⟶
      LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) where
  app _ := ↾fun F => normalizedGerm F
  naturality _ _ f := by
    ext F
    exact normalizedGerm_reparam F (parameterMap f.unop)

@[simp] theorem normalizer_app {n : SimplexCategoryᵒᵖ}
    (F : (LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E)).obj n) :
    (normalizer (E := E) (Q := Q)).app n F =
      reparam (contractGerm F) (atTime 1) := rfl

/-- The actual map out of the simplicial cylinder. Its naturality covers
every simplex-category map, including all faces and degeneracies. -/
def cylinderMap :
    LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) ⊗ Δ[1] ⟶
      LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) where
  app _ := ↾fun z => reparam (contractGerm z.1) (timeGraph z.2)
  naturality a _ f := by
    ext z
    rcases z with ⟨F,θ⟩
    change FormalGerm (E := E) (Parameter a.unop) E Q ({0} : Set E) at F
    change reparam (contractGerm (reparam F (parameterMap f.unop)))
        (timeGraph ((Δ[1]).map f θ)) =
      reparam (reparam (contractGerm F) (timeGraph θ)) (parameterMap f.unop)
    rw [contractGerm_reparam,reparam_comp,reparam_comp]
    exact congrArg (reparam (contractGerm F)) (timeGraph_natural f.unop θ)

/-- Genuine `SSet.Homotopy` with the literal original identity and the actual
normalizer as endpoints, not merely a family of unrelated parameter paths. -/
def contractionHomotopy :
    SSet.Homotopy (𝟙 (LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E)))
      (normalizer (E := E) (Q := Q)) where
  h := cylinderMap
  h₀ := by
    ext n F
    change reparam (contractGerm F) (timeGraph ((SSet.ι₀.app n F).2)) = F
    rw [timeGraph_ι₀]
    exact contractGerm_zero F
  h₁ := by
    ext n F
    change reparam (contractGerm F) (timeGraph ((SSet.ι₁.app n F).2)) = normalizedGerm F
    rw [timeGraph_ι₁]
    rfl
  rel := by
    ext n x
    exact (show False from x.1.property).elim

end LashofPointSimplicialContraction

#print axioms LashofPointSimplicialContraction.normalizer
#print axioms LashofPointSimplicialContraction.cylinderMap
#print axioms LashofPointSimplicialContraction.contractionHomotopy
