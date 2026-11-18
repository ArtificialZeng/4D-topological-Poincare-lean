import B7OutsideMarkedPaths
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
open Set Metric Topology
open scoped unitInterval
namespace Poincare4D.B7PositiveRoot
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open PlacementContract (PositiveBoundary)

private theorem scale_phase_norm {r : ℝ} (hr : 0 ≤ r) (z : Phase) : ‖r • (z : Plane)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mem_sphere_zero_iff_norm.mp z.2, mul_one]

private def phaseToRim (q : TorusPhases) : RimPort :=
  (⟨portRadius • (q.1 : Plane), mem_sphere_zero_iff_norm.mpr
      (scale_phase_norm (by norm_num [portRadius]) q.1)⟩,
   ⟨normalRadius • (q.2 : Plane), mem_sphere_zero_iff_norm.mpr
      (scale_phase_norm (by norm_num [normalRadius]) q.2)⟩)

private theorem continuous_phaseToRim : Continuous phaseToRim := by
  have h₁ : Continuous (fun q : TorusPhases => portRadius • (q.1 : Plane)) :=
    (continuous_subtype_val.comp continuous_fst).const_smul portRadius
  have h₂ : Continuous (fun q : TorusPhases => normalRadius • (q.2 : Plane)) :=
    (continuous_subtype_val.comp continuous_snd).const_smul normalRadius
  exact (h₁.subtype_mk _).prodMk (h₂.subtype_mk _)

private theorem first_phaseToRim (q : TorusPhases) : firstPortPhase (phaseToRim q) = q.1 := by
  have hr : 0 < portRadius := by norm_num [portRadius]
  apply Subtype.ext
  change ‖portRadius • (q.1 : Plane)‖⁻¹ • (portRadius • (q.1 : Plane)) = _
  rw [scale_phase_norm hr.le, inv_smul_smul₀ hr.ne']

private theorem second_phaseToRim (q : TorusPhases) : secondPortPhase (phaseToRim q) = q.2 := by
  have hr : 0 < normalRadius := by norm_num [normalRadius]
  apply Subtype.ext
  change ‖normalRadius • (q.2 : Plane)‖⁻¹ • (normalRadius • (q.2 : Plane)) = _
  rw [scale_phase_norm hr.le, inv_smul_smul₀ hr.ne']

private theorem twist_twist (b : Bool) (z : Phase) : twistPhase b (twistPhase b z) = z :=
  Subtype.ext (KinkyPlumbing.planeTwist_involutive b z.val)

private theorem continuous_twist (b : Bool) : Continuous (twistPhase b) :=
  ((KinkyPlumbing.planeTwist b).continuous.comp continuous_subtype_val).subtype_mk _

/-- The original port coordinates read from a constant cylinder phase.
The true port uses the inverse signed interchange, which is that same interchange. -/
def verticalEndPort (b e : Bool) (q : TorusPhases) : RimPort :=
  if e then phaseToRim (twistPhase b q.2, twistPhase b q.1) else phaseToRim q

theorem verticalEndPort_false_coordinates (b : Bool) (q : TorusPhases) :
    (((verticalEndPort b false q).1 : Plane), ((verticalEndPort b false q).2 : Plane)) =
      (portRadius • (q.1 : Plane), normalRadius • (q.2 : Plane)) := rfl

theorem verticalEndPort_true_coordinates (b : Bool) (q : TorusPhases) :
    (((verticalEndPort b true q).1 : Plane), ((verticalEndPort b true q).2 : Plane)) =
      (portRadius • KinkyPlumbing.planeTwist b (q.2 : Plane),
        normalRadius • KinkyPlumbing.planeTwist b (q.1 : Plane)) := rfl

theorem continuous_verticalEndPort (b e : Bool) : Continuous (verticalEndPort b e) := by
  cases e
  · exact continuous_phaseToRim
  · exact continuous_phaseToRim.comp (((continuous_twist b).comp continuous_snd).prodMk
      ((continuous_twist b).comp continuous_fst))

theorem cylinderEnd_verticalEndPort (b e : Bool) (q : TorusPhases) :
    cylinderEnd b e (verticalEndPort b e q) = (q, endTime e) := by
  cases e
  · change ((firstPortPhase (phaseToRim q), secondPortPhase (phaseToRim q)), (0 : I)) = _
    rw [first_phaseToRim, second_phaseToRim]
    rfl
  · let r : TorusPhases := (twistPhase b q.2, twistPhase b q.1)
    change ((twistPhase b (secondPortPhase (phaseToRim r)),
      twistPhase b (firstPortPhase (phaseToRim r))), (1 : I)) = _
    rw [second_phaseToRim, first_phaseToRim]
    exact Prod.ext (Prod.ext (twist_twist b q.1) (twist_twist b q.2)) rfl

/-- These cylinder phases have the same literal port-disk and normal coordinates at both ends. -/
def matchingVerticalPhase (b : Bool) (z : Phase) : TorusPhases :=
  (z, twistPhase b z)

theorem verticalEndPort_matching (b : Bool) (z : Phase) :
    verticalEndPort b true (matchingVerticalPhase b z) =
      verticalEndPort b false (matchingVerticalPhase b z) := by
  change phaseToRim (twistPhase b (twistPhase b z), twistPhase b z) =
    phaseToRim (z, twistPhase b z)
  rw [twist_twist]

def verticalOutsidePoint {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool)
    (q : TorusPhases) : OutsideRim n :=
  attachOutside ⟨(k,e),verticalEndPort (s k) e q⟩

private theorem continuous_verticalOutsidePoint {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (e : Bool) : Continuous (verticalOutsidePoint s k e) := by
  let p := verticalEndPort (s k) e
  have hp : Continuous p := continuous_verticalEndPort (s k) e
  have htrace : Continuous (fun q => (⟨(k,e),rimPortToTorus (p q)⟩ : FiniteKinkPorts.Trace n)) :=
    (continuous_sigmaMk (i := (k,e))).comp (continuous_rimPortToTorus.comp hp)
  have hbase : Continuous (fun q => (FiniteKinkPorts.outsidePort
      (⟨(k,e),rimPortToTorus (p q)⟩ : FiniteKinkPorts.Trace n)).1) :=
    continuous_fst.comp ((FiniteKinkPorts.continuous_outsidePort n).comp htrace)
  exact hbase.prodMk (continuous_snd.comp hp)

/-- Each original end map uses the actual outside inclusion at its original labelled port. -/
def verticalEndMap {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool) :
    C(TorusPhases, PositiveBoundary s) :=
  ⟨fun q => outsideToPositive s (verticalOutsidePoint s k e q),
    (continuous_outsideToPositive s).comp (continuous_verticalOutsidePoint s k e)⟩

theorem verticalEndMap_eq_cell {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool)
    (q : TorusPhases) :
    verticalEndMap s k e q = cellToPositive s ⟨k,(q,endTime e)⟩ := by
  have h := boundary_coherence s (⟨(k,e),verticalEndPort (s k) e q⟩ : BoundaryTrace n)
  change cellToPositive s ⟨k,cylinderEnd (s k) e (verticalEndPort (s k) e q)⟩ =
    verticalEndMap s k e q at h
  rw [cylinderEnd_verticalEndPort] at h
  exact h.symm

/-- Run the same cylinder coordinates in the vertical parameter with the literal
outside gluing maps as endpoints. -/
def verticalEndHomotopy {n : ℕ} (s : Fin n → Bool) (k : Fin n) :
    (verticalEndMap s k false).Homotopy (verticalEndMap s k true) where
  toFun p := cellToPositive s ⟨k,(p.2,p.1)⟩
  continuous_toFun := (continuous_cellToPositive s).comp
    ((continuous_sigmaMk (i := k)).comp (continuous_snd.prodMk continuous_fst))
  map_zero_left q := (verticalEndMap_eq_cell s k false q).symm
  map_one_left q := (verticalEndMap_eq_cell s k true q).symm

def actualVerticalEndPath {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : TorusPhases) :
    Path (verticalEndMap s k false q) (verticalEndMap s k true q) :=
  (verticalEndHomotopy s k).evalAt q

theorem actualVerticalEndPath_apply {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (q : TorusPhases) (t : I) :
    actualVerticalEndPath s k q t = cellToPositive s ⟨k,(q,t)⟩ := rfl

end Poincare4D.B7PositiveRoot
