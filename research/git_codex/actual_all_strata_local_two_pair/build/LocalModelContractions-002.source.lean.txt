import AllStrataLocalTwoPairTarget
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace ContinuousMap
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

def negativeBoundary (k : ℕ) : Set (ClosedCell k) := {q | ‖q.val‖=1}
def handleFace (k l : ℕ) : Set (StandardHandle k l) := {q | ‖q.1.val‖=1}
def halfHandleFace (k l : ℕ) : Set (StandardHandle k l × unitInterval) :=
  {q | ‖q.1.1.val‖=1}

def diskZero (k : ℕ) : ClosedCell k := ⟨0,by simp⟩

/-- The actual positive-disk contraction, with the original closed radius. -/
def contractPositiveDisk (k : ℕ) (t : unitInterval) (q : ClosedCell k) : ClosedCell k :=
  ⟨t.val • q.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_left q.property t.property.1).trans (by simpa using t.property.2)⟩

theorem continuous_contractPositiveDisk (k : ℕ) :
    Continuous (fun p : unitInterval × ClosedCell k => contractPositiveDisk k p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)

/-- The actual inward-time contraction on the SAME physical [0,1] factor. -/
def contractPhysicalTime (t τ : unitInterval) : unitInterval :=
  ⟨t.val*τ.val,⟨mul_nonneg t.property.1 τ.property.1,
    (mul_le_mul_of_nonneg_left τ.property.2 t.property.1).trans (by simpa using t.property.2)⟩⟩

theorem continuous_contractPhysicalTime :
    Continuous (fun p : unitInterval × unitInterval => contractPhysicalTime p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

def handleCore (k l : ℕ) : C(ClosedCell k,StandardHandle k l) :=
  ⟨fun q => (q,diskZero l),continuous_id.prodMk continuous_const⟩
def handleProjection (k l : ℕ) : C(StandardHandle k l,ClosedCell k) :=
  ⟨Prod.fst,continuous_fst⟩

theorem handleCore_maps (k l : ℕ) : MapsTo (handleCore k l) (negativeBoundary k) (handleFace k l) :=
  fun _ h => h

def handleContraction (k l : ℕ) :
    ((handleCore k l).comp (handleProjection k l)).Homotopy
      (ContinuousMap.id (StandardHandle k l)) where
  toFun p := (p.2.1,contractPositiveDisk l p.1 p.2.2)
  continuous_toFun := continuous_snd.fst.prodMk
    ((continuous_contractPositiveDisk l).comp (continuous_fst.prodMk continuous_snd.snd))
  map_zero_left q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (0 : ℝ) • q.2.val = 0
      exact zero_smul ℝ _
  map_one_left q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 : ℝ) • q.2.val = q.2.val
      exact one_smul ℝ _

theorem handleContraction_negative_fixed (k l : ℕ) (t : unitInterval) (q : StandardHandle k l) :
    (handleContraction k l (t,q)).1=q.1 := rfl

theorem handleContraction_onFace (k l : ℕ) (t : unitInterval) (q : StandardHandle k l)
    (hq : q∈handleFace k l) : handleContraction k l (t,q)∈handleFace k l := hq

def halfHandleCore (k l : ℕ) : C(ClosedCell k,StandardHandle k l × unitInterval) :=
  ⟨fun q => ((q,diskZero l),0),(continuous_id.prodMk continuous_const).prodMk continuous_const⟩
def halfHandleProjection (k l : ℕ) : C(StandardHandle k l × unitInterval,ClosedCell k) :=
  ⟨fun q => q.1.1,continuous_fst.fst⟩

theorem halfHandleCore_maps (k l : ℕ) :
    MapsTo (halfHandleCore k l) (negativeBoundary k) (halfHandleFace k l) := fun _ h => h

def halfHandleContraction (k l : ℕ) :
    ((halfHandleCore k l).comp (halfHandleProjection k l)).Homotopy
      (ContinuousMap.id (StandardHandle k l × unitInterval)) where
  toFun p := ((p.2.1.1,contractPositiveDisk l p.1 p.2.1.2),contractPhysicalTime p.1 p.2.2)
  continuous_toFun :=
    (continuous_snd.fst.fst.prodMk ((continuous_contractPositiveDisk l).comp
      (continuous_fst.prodMk continuous_snd.fst.snd))).prodMk
      (continuous_contractPhysicalTime.comp (continuous_fst.prodMk continuous_snd.snd))
  map_zero_left q := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (0 : ℝ) • q.1.2.val = 0
        exact zero_smul ℝ _
    · apply Subtype.ext
      change (0 : ℝ) * q.2.val = 0
      exact zero_mul _
  map_one_left q := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (1 : ℝ) • q.1.2.val = q.1.2.val
        exact one_smul ℝ _
    · apply Subtype.ext
      change (1 : ℝ) * q.2.val = q.2.val
      exact one_mul _

theorem halfHandleContraction_negative_fixed (k l : ℕ) (t : unitInterval)
    (q : StandardHandle k l × unitInterval) : (halfHandleContraction k l (t,q)).1.1=q.1.1 := rfl

theorem halfHandleContraction_onFace (k l : ℕ) (t : unitInterval)
    (q : StandardHandle k l × unitInterval) (hq : q∈halfHandleFace k l) :
    halfHandleContraction k l (t,q)∈halfHandleFace k l := hq

#print axioms contractPositiveDisk
#print axioms handleContraction
#print axioms halfHandleContraction
#print axioms handleContraction_onFace
#print axioms halfHandleContraction_onFace
end Poincare4D.ActualAllStrataLocalTwoPair
