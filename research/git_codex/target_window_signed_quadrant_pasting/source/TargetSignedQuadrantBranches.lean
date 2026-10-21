import TargetSignedQuadrantLemmas

/-! The four genuine reflected products agree pointwise on their closed
source overlaps, using exactly the two original cut-preservation laws. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct

abbrev Signs := Bool × Bool

def floorValue (s : Bool) (m : torSurf) : ℝ × ℂ :=
  (floorSurfHomeo (xor s true)).symm m

theorem continuous_floorValue (s : Bool) : Continuous (floorValue s) := by
  unfold floorValue
  fun_prop

theorem floorValue_injective (s : Bool) : Function.Injective (floorValue s) := by
  intro m n h
  exact (floorSurfHomeo (xor s true)).symm.injective (Subtype.ext h)

theorem floorValue_reflect (s a b : Bool) (m : torSurf) :
    floorValue s (reflectSurf a b m) = physicalReflect a b (floorValue s m) :=
  floorSurfHomeo_symm_reflect (xor s true) a b m

def sourceSlab (s : Bool) (i : Signs) : Set (torSurf × unitInterval) :=
  {p | p.1 ∈ floorDomain s i.1 i.2}

theorem sourceSlabs_cover (s : Bool) : ⋃ i : Signs, sourceSlab s i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨a,b,h⟩ := quadrant_exists (floorValue s p.1)
  exact Set.mem_iUnion.mpr ⟨(a,b),h⟩

theorem sourceSlab_isClosed (s : Bool) (i : Signs) : IsClosed (sourceSlab s i) := by
  change IsClosed {p : torSurf × unitInterval |
    0 ≤ sgn i.1 * (floorValue s p.1).2.re ∧
    0 ≤ sgn i.2 * (floorValue s p.1).2.im}
  have hf : Continuous (fun p : torSurf × unitInterval => floorValue s p.1) :=
    (continuous_floorValue s).comp continuous_fst
  exact (isClosed_le continuous_const (continuous_const.mul
    (Complex.continuous_re.comp (continuous_snd.comp hf)))).inter
    (isClosed_le continuous_const (continuous_const.mul
      (Complex.continuous_im.comp (continuous_snd.comp hf))))

/-- The original source parameter normalized by the chosen valid reflection. -/
def positiveSource (s : Bool) (i : Signs) (p : sourceSlab s i) :
    floorDomain s false false × unitInterval :=
  ((signedFloorDomainHomeomorph s i.1 i.2).symm ⟨p.val.1,p.property⟩,p.val.2)

theorem positiveSource_floor (s : Bool) (i : Signs) (p : sourceSlab s i) :
    floorValue s (positiveSource s i p).1.val =
      physicalReflect i.1 i.2 (floorValue s p.val.1) :=
  floorValue_reflect s i.1 i.2 p.val.1

theorem positiveSource_time (s : Bool) (i : Signs) (p : sourceSlab s i) :
    (positiveSource s i p).2 = p.val.2 := rfl

theorem continuous_positiveSource (s : Bool) (i : Signs) : Continuous (positiveSource s i) := by
  unfold positiveSource
  apply Continuous.prodMk
  · exact (signedFloorDomainHomeomorph s i.1 i.2).symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  · exact continuous_snd.comp continuous_subtype_val

/-- A real signed-cell homeomorphism, using the same one positive product. -/
def signedProduct (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false) (i : Signs) :
    (floorDomain s i.1 i.2 × unitInterval) ≃ₜ cell s i.1 i.2 :=
  ((signedFloorDomainHomeomorph s i.1 i.2).symm.prodCongr (Homeomorph.refl unitInterval)).trans
    (H.trans (signedCellHomeomorph s i.1 i.2))

/-- Read this signed product as a continuous map into the original whole target. -/
def branch (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false) (i : Signs) :
    C(sourceSlab s i,targetWindowCoord s) where
  toFun p := ⟨physicalReflect i.1 i.2 (H (positiveSource s i p)).val,
    (physicalReflect_target_iff s i.1 i.2 _).mpr (H (positiveSource s i p)).property.1⟩
  continuous_toFun := ((continuous_physicalReflect i.1 i.2).comp
    (continuous_subtype_val.comp (H.continuous.comp (continuous_positiveSource s i)))).subtype_mk _

theorem branch_val (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (i : Signs) (p : sourceSlab s i) :
    (branch s H i p).val = physicalReflect i.1 i.2 (H (positiveSource s i p)).val := rfl

theorem branch_quadrant (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (i : Signs) (p : sourceSlab s i) : (branch s H i p).val ∈ quadrant i.1 i.2 :=
  (physicalReflect_positive_quadrant_iff i.1 i.2 _).mpr (H (positiveSource s i p)).property.2

/-- The entire original product maps agree on every actual signed source overlap. -/
theorem branch_overlap (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) (i j : Signs) (p : torSurf × unitInterval)
    (hi : p ∈ sourceSlab s i) (hj : p ∈ sourceSlab s j) :
    branch s H i ⟨p,hi⟩ = branch s H j ⟨p,hj⟩ := by
  have hp : positiveSource s i ⟨p,hi⟩ = positiveSource s j ⟨p,hj⟩ := by
    apply Prod.ext
    · apply Subtype.ext
      apply floorValue_injective s
      rw [positiveSource_floor,positiveSource_floor]
      exact physicalReflect_overlap i.1 i.2 j.1 j.2 (floorValue s p.1)
        (floorValue s p.1) hi hj (fun h => h) (fun h => h)
    · rfl
  apply Subtype.ext
  rw [branch_val,branch_val,← hp]
  apply physicalReflect_overlap i.1 i.2 j.1 j.2 (floorValue s p.1)
    (H (positiveSource s i ⟨p,hi⟩)).val hi hj
  · intro hr
    apply (laws.real_cut _ _).mpr
    change (floorValue s (positiveSource s i ⟨p,hi⟩).1.val).2.re = 0
    rw [positiveSource_floor]
    simp [physicalReflect,refl_re,hr]
  · intro him
    apply (laws.imag_cut _ _).mpr
    change (floorValue s (positiveSource s i ⟨p,hi⟩).1.val).2.im = 0
    rw [positiveSource_floor]
    simp [physicalReflect,refl_im,him]

end Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
