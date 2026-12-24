import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.StandardCappedCylinder

noncomputable section

/-! Both end inclusions of the repaired Euclidean model have actual proper
inverses and uniform proper inverse homotopies. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology
open scoped ContinuousMap

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

def slideTime (c : unitInterval) (z : unitInterval × unitInterval) : unitInterval :=
  ⟨(1 - (z.1 : ℝ)) * (z.2 : ℝ) + (z.1 : ℝ) * (c : ℝ), by
    have hs0 := z.1.property.1
    have hs1 := z.1.property.2
    have ht0 := z.2.property.1
    have ht1 := z.2.property.2
    have hc0 := c.property.1
    have hc1 := c.property.2
    constructor <;> nlinarith⟩

/-- Uniform properness follows from the unchanged spatial coordinate and
two compact interval factors, without taking time-slice limits. -/
theorem proper_product_slide (c : unitInterval) :
    IsProperMap (fun z : unitInterval × (X × unitInterval) =>
      (z.2.1, slideTime c (z.1, z.2.2))) := by
  apply isProperMap_of_comp_of_t2 (g := (Prod.fst : X × unitInterval → X))
    (by dsimp [slideTime];fun_prop) continuous_fst
  change IsProperMap (fun z : unitInterval × (X × unitInterval) => z.2.1)
  exact (isProperMap_fst_of_compactSpace : IsProperMap (Prod.fst : X × unitInterval → X)).comp
    (isProperMap_snd_of_compactSpace : IsProperMap (Prod.snd : unitInterval × (X × unitInterval) → X × unitInterval))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def capEndMap (c : unitInterval) : C(StandardCap E, StandardCap E) :=
  ⟨fun z => standardCapEquiv.symm (capRadial z, c),
    standardCapEquiv.symm.continuous.comp
      (continuous_capRadial.prodMk continuous_const)⟩

def capEndHomotopy (c : unitInterval) :
    (ContinuousMap.id (StandardCap E)).Homotopy (capEndMap c) where
  toFun z := standardCapEquiv.symm
    (capRadial z.2, slideTime c (z.1, z.2.val.2))
  continuous_toFun := standardCapEquiv.symm.continuous.comp
    ((continuous_capRadial.comp continuous_snd).prodMk (by dsimp [slideTime];fun_prop))
  map_zero_left z := by
    have ht : slideTime c (0, z.val.2) = z.val.2 := Subtype.ext (by simp [slideTime])
    rw [ht]
    exact standardCapEquiv.symm_apply_apply z
  map_one_left z := by
    have ht : slideTime c (1, z.val.2) = c := Subtype.ext (by simp [slideTime])
    rw [ht]
    rfl

/-- The entire closed-time homotopy is a composition of proper maps. -/
theorem proper_capEndHomotopy (c : unitInterval) : IsProperMap (capEndHomotopy (E := E) c) := by
  have hp := (standardCapEquiv (E := E)).symm.isProperMap.comp
    ((proper_product_slide (X := E) c).comp
      (isProperMap_id.prodMap (standardCapEquiv (E := E)).isProperMap))
  exact hp

theorem proper_capEndMap (c : unitInterval) : IsProperMap (capEndMap (E := E) c) := by
  apply (standardCapEquiv (E := E)).symm.isProperMap.comp
  apply isProperMap_of_comp_of_t2 (g := (Prod.fst : E × unitInterval → E))
    (continuous_capRadial.prodMk continuous_const) continuous_fst
  change IsProperMap (capRadial : StandardCap E → E)
  exact (isProperMap_fst_of_compactSpace : IsProperMap (Prod.fst : E × unitInterval → E)).comp
    (standardCapEquiv (E := E)).isProperMap

/-- Actual proper inverse to the bottom inclusion in the standard model. -/
def capBottomInverse : C(StandardCap E, E) := ⟨capRadial, continuous_capRadial⟩

theorem capBottomInverse_bottom (x : E) : capBottomInverse (bottom (UnitCap E) x) = x := by
  simp [capBottomInverse, capRadial, capDen, bottom]

theorem capEndMap_zero (z : StandardCap E) :
    capEndMap 0 z = bottom (UnitCap E) (capBottomInverse z) := by
  apply (standardCapEquiv (E := E)).injective
  change standardCapEquiv (standardCapEquiv.symm _) = standardCapEquiv (bottom _ _)
  rw [standardCapEquiv.apply_symm_apply]
  apply Prod.ext
  · exact (capBottomInverse_bottom _).symm
  · rfl

/-- The cap inverse is recovered at the included top face from the explicit
radial product coordinate, rather than from the nonproper projection. -/
def capTopInverse : C(StandardCap E, UnitCap E) :=
  ⟨fun z => ⟨(capEndMap 1 z).val.1, by
    have hz := (capEndMap 1 z).property
    have ht : (capEndMap 1 z).val.2 = 1 := rfl
    rcases hz with hlt | hx
    · exact False.elim ((not_lt_of_ge (by rw [ht])) hlt)
    · exact hx⟩, by fun_prop⟩

theorem top_capTopInverse (z : StandardCap E) :
    top (UnitCap E) (capTopInverse z) = capEndMap 1 z := by
  apply Subtype.ext
  exact Prod.ext rfl rfl

theorem capTopInverse_top (x : UnitCap E) : capTopInverse (top (UnitCap E) x) = x := by
  apply Subtype.ext
  change (standardCapEquiv.symm (capRadial (top _ x), 1)).val.1 = x.val
  have he : (capRadial (top (UnitCap E) x), (1 : unitInterval)) =
      standardCapEquiv (top (UnitCap E) x) := rfl
  rw [he, standardCapEquiv.symm_apply_apply]
  rfl

theorem proper_capBottomInverse : IsProperMap (capBottomInverse (E := E)) :=
  isProperMap_fst_of_compactSpace.comp (standardCapEquiv (E := E)).isProperMap

theorem proper_capTopInverse : IsProperMap (capTopInverse (E := E)) := by
  apply isProperMap_of_comp_of_t2 (capTopInverse.continuous) (top (UnitCap E)).continuous
  simpa only [Function.comp_def, top_capTopInverse] using proper_capEndMap (E := E) 1

/-- First completed proper end theorem for the standard capped space. -/
theorem standard_bottom_proper_equivalence :
    IsProperMap (bottom (UnitCap E)) ∧ IsProperMap (capBottomInverse (E := E)) ∧
      (∀ x, capBottomInverse (bottom (UnitCap E) x) = x) ∧
      ∃ H : (ContinuousMap.id (StandardCap E)).Homotopy
        ((bottom (UnitCap E)).comp capBottomInverse), IsProperMap H := by
  have hi : IsProperMap (bottom (UnitCap E)) := by
    apply isProperMap_of_comp_of_t2 (bottom _).continuous capBottomInverse.continuous
    convert (isProperMap_id : IsProperMap (id : E → E)) using 1
    ext x
    exact capBottomInverse_bottom x
  refine ⟨hi, proper_capBottomInverse, capBottomInverse_bottom, ?_⟩
  exact ⟨(capEndHomotopy 0).cast rfl (by apply ContinuousMap.ext;intro z;exact capEndMap_zero z), proper_capEndHomotopy 0⟩

/-- Both the inverse and its complete time homotopy are proper at the top. -/
theorem standard_top_proper_equivalence :
    IsProperMap (top (UnitCap E)) ∧ IsProperMap (capTopInverse (E := E)) ∧
      (∀ x, capTopInverse (top (UnitCap E) x) = x) ∧
      ∃ H : (ContinuousMap.id (StandardCap E)).Homotopy
        ((top (UnitCap E)).comp capTopInverse), IsProperMap H := by
  have hi : IsProperMap (top (UnitCap E)) := by
    apply isProperMap_of_comp_of_t2 (top _).continuous capTopInverse.continuous
    convert (isProperMap_id : IsProperMap (id : UnitCap E → UnitCap E)) using 1
    funext x
    exact capTopInverse_top x
  refine ⟨hi, proper_capTopInverse, capTopInverse_top, ?_⟩
  exact ⟨(capEndHomotopy 1).cast rfl (by apply ContinuousMap.ext;intro z;exact (top_capTopInverse z).symm), proper_capEndHomotopy 1⟩

end Poincare4D.ProperCobordism
