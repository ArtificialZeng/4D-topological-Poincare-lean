import SplitCriticalComplement

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {n k : ℕ} (hk : k ≤ n)
abbrev SplitModel {n k : ℕ} (_hk : k ≤ n) :=
  EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k))

def splitCoordinates (y : MorseModel n) : SplitModel hk := (negPart hk y,posPart hk y)

def splitRecombine (p : SplitModel hk) : MorseModel n := recombine hk p.1 p.2

@[simp] theorem splitCoordinates_recombine (p : SplitModel hk) :
    splitCoordinates hk (splitRecombine hk p) = p := by
  exact Prod.ext (negPart_recombine hk p.1 p.2) (posPart_recombine hk p.1 p.2)

@[simp] theorem splitRecombine_coordinates (y : MorseModel n) :
    splitRecombine hk (splitCoordinates hk y) = y := recombine_decompose hk y

theorem continuous_splitCoordinates : Continuous (splitCoordinates hk) :=
  (continuous_negPart hk).prodMk (continuous_posPart hk)

theorem continuous_splitRecombine : Continuous (splitRecombine hk) := continuous_recombine hk

theorem morseNorm_splitRecombine_sq (p : SplitModel hk) :
    morseNorm n (splitRecombine hk p)^2 = ‖p.1‖^2+‖p.2‖^2 := by
  rw [morseNorm_sq_eq_negPart_add_posPart hk]
  simp only [splitRecombine,negPart_recombine,posPart_recombine]

variable {hk} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- Region specified by the ORIGINAL inverse chart in a literal physical
level, independently of any crossing map or desired image. -/
def actualChartRegion (D : MorseChart n k hk c I f) (d : ℝ) (S : Set (SplitModel hk)) :
    Set {x : X // f x = d} :=
  {x | x.val ∈ D.χ.target ∧ splitCoordinates hk (D.χ.symm x.val) ∈ S}

variable (D : MorseChart n k hk c I f) {d : ℝ} {S : Set (SplitModel hk)}
  (hS : ∀p ∈ S,morseNorm n (splitRecombine hk p) ≤ D.R)
  (hvalue : ∀p ∈ S,morseNormalForm hk c (splitRecombine hk p) = d)

def coordinatesToActual (p : S) : actualChartRegion D d S := by
  have hs := D.closedBall_subset_source _ (hS p.val p.property)
  refine ⟨⟨D.χ (splitRecombine hk p.val),?_⟩,D.χ.map_source hs,?_⟩
  · exact (D.normalForm_on _ (hS p.val p.property)).trans (hvalue p.val p.property)
  · rw [D.χ.left_inv hs,splitCoordinates_recombine]
    exact p.property

def actualToCoordinates (x : actualChartRegion D d S) : S :=
  ⟨splitCoordinates hk (D.χ.symm x.val.val),x.property.2⟩

theorem actualToCoordinates_toActual (p : S) :
    actualToCoordinates D (coordinatesToActual D hS hvalue p) = p := by
  apply Subtype.ext
  change splitCoordinates hk (D.χ.symm (D.χ (splitRecombine hk p.val))) = p.val
  rw [D.χ.left_inv (D.closedBall_subset_source _ (hS p.val p.property)),
    splitCoordinates_recombine]

theorem coordinatesToActual_toCoordinates (x : actualChartRegion D d S) :
    coordinatesToActual D hS hvalue (actualToCoordinates D x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change D.χ (splitRecombine hk (splitCoordinates hk (D.χ.symm x.val.val))) = x.val.val
  rw [splitRecombine_coordinates,D.χ.right_inv x.property.1]

theorem continuous_coordinatesToActual : Continuous (coordinatesToActual D hS hvalue) := by
  have hm : Continuous (fun p : S => splitRecombine hk p.val) :=
    (continuous_splitRecombine hk).comp continuous_subtype_val
  have hc : Continuous (fun p : S => D.χ (splitRecombine hk p.val)) := by
    apply continuousOn_univ.mp
    exact D.χ.continuousOn_toFun.comp hm.continuousOn
      (fun p _ => D.closedBall_subset_source _ (hS p.val p.property))
  exact (hc.subtype_mk _).subtype_mk _

theorem continuous_actualToCoordinates : Continuous (actualToCoordinates D (d:=d) (S:=S)) := by
  have hv : Continuous (fun x : actualChartRegion D d S => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc : Continuous (fun x : actualChartRegion D d S => D.χ.symm x.val.val) := by
    apply continuousOn_univ.mp
    exact D.χ.symm.continuousOn_toFun.comp hv.continuousOn (fun x _ => x.property.1)
  exact ((continuous_splitCoordinates hk).comp hc).subtype_mk _

/-- Actual SAME-D chart identification. Its hypotheses are direct model
value/radius facts, discharged by the concrete critical complement below. -/
def sameChartRegionHomeomorph : S ≃ₜ actualChartRegion D d S where
  toFun := coordinatesToActual D hS hvalue
  invFun := actualToCoordinates D
  left_inv := actualToCoordinates_toActual D hS hvalue
  right_inv := coordinatesToActual_toCoordinates D hS hvalue
  continuous_toFun := continuous_coordinatesToActual D hS hvalue
  continuous_invFun := continuous_actualToCoordinates D

@[simp] theorem sameChartRegionHomeomorph_apply_val (p : S) :
    (sameChartRegionHomeomorph D hS hvalue p).val.val = D.χ (splitRecombine hk p.val) := rfl

@[simp] theorem sameChartRegionHomeomorph_symm_apply (x : actualChartRegion D d S) :
    (sameChartRegionHomeomorph D hS hvalue).symm x = actualToCoordinates D x := rfl

end Poincare4D.ActualCriticalSurgeryComplement
