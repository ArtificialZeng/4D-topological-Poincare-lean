import BoundarySquareCoordinates
import BentHalfHandle

/-! Full parameter read of the ALREADY constructed bent half-handle in the
linear-normal model. The old disk×interval normal block is contained in a
specified round half-handle; it is not silently identified with that ball. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseFullSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing
variable {k:ℕ} {hk:k≤4} {c:ℝ}
  {H X:Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I:ModelWithCorners ℝ (MorseModel 4) H} {f:X→ℝ}

private theorem height_positive (D:MorseChart 4 k hk c I f) : 0<handleHeight D := by
  have h:=lt_min D.radius_pos D.smoothRadius_pos
  dsimp [handleHeight];positivity
private theorem thickness_nonnegative (D:MorseChart 4 k hk c I f) (e:unitInterval) :
    0≤halfThickness D e := le_min e.property.1 (height_positive D).le

/-- Literal chart coordinates and physical inward height of the entire old
bent box, with all core/normal/time parameters retained. -/
def bentModelPoint (D:MorseChart 4 k hk c I f) (e:unitInterval)
    (q:StandardHandle k (4-k)×unitInterval) : BoundaryPlane :=
  (modelHandleMap hk (handleHeight D) (handleRadius D) (bentParameters D e q).1,
    ⟨(e:ℝ)*((bentParameters D e q).2:ℝ)/2,by
      exact div_nonneg (mul_nonneg e.property.1 (bentParameters D e q).2.property.1) (by norm_num)⟩)

/-- Whole original chart/time marking, not only the attaching sphere. -/
theorem bentModelPoint_actual (D:MorseChart 4 k hk c I f) (e:unitInterval)
    (q:StandardHandle k (4-k)×unitInterval) :
    (D.χ (bentModelPoint D e q).1,((bentModelPoint D e q).2:ℝ))=
      (closedHandle D (bentParameters D e q).1,(e:ℝ)*((bentParameters D e q).2:ℝ)/2) := rfl

theorem bentModelPoint_value (D:MorseChart 4 k hk c I f) (e:unitInterval)
    (he:0<(e:ℝ)) (q:StandardHandle k (4-k)×unitInterval) :
    boundaryValue hk c (bentModelPoint D e q)=halfNormalForm D e q := by
  have hm := modelHandleMap_f_value hk c (handleHeight D) (handleRadius D)
    (height_positive D).le (bentParameters D e q).1
  have hc := closedHandle_value D (bentParameters D e q).1
  have hx : morseNormalForm hk c (modelHandleMap hk (handleHeight D) (handleRadius D)
      (bentParameters D e q).1)=f (closedHandle D (bentParameters D e q).1) := hm.trans hc.symm
  change morseNormalForm hk c (modelHandleMap hk (handleHeight D) (handleRadius D)
    (bentParameters D e q).1)+(e:ℝ)*((bentParameters D e q).2:ℝ)/2=halfNormalForm D e q
  rw [hx]
  exact bent_value D e he q

/-- Full lower attaching-face equation for the SAME old closed parameters. -/
theorem bentModelPoint_lower_iff (D:MorseChart 4 k hk c I f) (e:unitInterval)
    (he:0<(e:ℝ)) (q:StandardHandle k (4-k)×unitInterval) :
    boundaryValue hk c (bentModelPoint D e q)≤c-handleHeight D/2 ↔
      ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖=1 := by
  rw [bentModelPoint_value D e he]
  simpa only [bent_value D e he q,halfNormalForm] using bent_lower_iff D e he q

/-- The complete OLD bent half-handle lies in this SPECIFIED round half-handle.
This is containment, not an unjustified equality of cylinder and half-ball. -/
theorem bentModelPoint_mem_round (D:MorseChart 4 k hk c I f) (e:unitInterval)
    (he:0<(e:ℝ)) (q:StandardHandle k (4-k)×unitInterval) :
    bentModelPoint D e q∈physicalHalfHandle hk (handleHeight D/2)
      (Real.sqrt (handleRadius D^2+halfThickness D e)) := by
  let p := bentModelPoint D e q
  have hE := height_positive D
  have hd := thickness_nonnegative D e
  have ht : (e:ℝ)*((bentParameters D e q).2:ℝ)=halfThickness D e*(q.2:ℝ) := by
    change (e:ℝ)*(halfThickness D e/(e:ℝ)*(q.2:ℝ))=_
    field_simp
  have hp : ‖posPart hk p.1‖^2=handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (4-k)))‖^2 := by
    rw [show p.1=modelHandleMap hk (handleHeight D) (handleRadius D) (bentParameters D e q).1 from rfl,
      modelHandleMap_posPart]
    change ‖handleRadius D • (q.1.2:EuclideanSpace ℝ (Fin (4-k)))‖^2=_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have htime : 2*(p.2:ℝ)=halfThickness D e*(q.2:ℝ) := by
    change 2*((e:ℝ)*((bentParameters D e q).2:ℝ)/2)=_
    linarith [ht]
  have hv : ‖(q.1.2:EuclideanSpace ℝ (Fin (4-k)))‖^2≤1 := by
    nlinarith [q.1.2.property,norm_nonneg (q.1.2:EuclideanSpace ℝ (Fin (4-k)))]
  have hu : ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2≤1 := by
    nlinarith [q.1.1.property,norm_nonneg (q.1.1:EuclideanSpace ℝ (Fin k))]
  have hlow : c-handleHeight D/2≤boundaryValue hk c p := by
    rw [bentModelPoint_value D e he]
    unfold halfNormalForm
    have hnon : 0≤handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (4-k)))‖^2+
        halfThickness D e*(q.2:ℝ) :=
      add_nonneg (add_nonneg hE.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hd q.2.property.1)
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hu)]
  rw [physicalHalfHandle_iff]
  constructor
  · rw [Real.sq_sqrt (by positivity),hp,htime]
    have h1 := mul_le_of_le_one_right hd q.2.property.2
    have h2 := mul_le_mul_of_nonneg_left hv (sq_nonneg (handleRadius D))
    nlinarith
  · have hh : boundaryValue hk c p=c+(1/2)*(‖posPart hk p.1‖^2-‖negPart hk p.1‖^2)+(p.2:ℝ) := by
      unfold boundaryValue
      rw [morseNormalForm_split]
    rw [hh] at hlow
    change ‖negPart hk p.1‖^2≤‖posPart hk p.1‖^2+2*(p.2:ℝ)+2*(handleHeight D/2)
    linarith
end Poincare4D.ProperMorseFullSlab
