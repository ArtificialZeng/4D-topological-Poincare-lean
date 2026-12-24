import Submission.P4D.Port436
import Submission.P4D.PositiveCenterGeometry

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set Classical
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (v : E)

noncomputable def otherMaximum (x : E) : ℝ :=
  (insert v (simplicialComplexVertices L)).sup' (Finset.insert_nonempty _ _)
    (fun w => if w = v then 0 else barycentricCoordinate L w x)

theorem otherMaximum_nonneg (x : E) : 0 ≤ otherMaximum L v x := by
  unfold otherMaximum
  simpa only [ite_true] using
    (Finset.le_sup' (fun w => if w = v then (0 : ℝ) else barycentricCoordinate L w x)
      (Finset.mem_insert_self v (simplicialComplexVertices L)))

theorem coordinate_le_otherMaximum {x : E} (hx : x ∈ L.space) {w : E} (hw : w ≠ v) :
    barycentricCoordinate L w x ≤ otherMaximum L v x := by
  by_cases hwL : w ∈ L.vertices
  · have hwI : w ∈ insert v (simplicialComplexVertices L) :=
      Finset.mem_insert_of_mem ((mem_simplicialComplexVertices L).mpr hwL)
    have h := Finset.le_sup' (fun u => if u = v then (0 : ℝ) else barycentricCoordinate L u x) hwI
    simpa only [otherMaximum, ite_eq_right hw] using h
  · have hz : barycentricCoordinate L w x = 0 :=
      coordinate_zero_of_not_vertex (K := L) (A := L) subset_rfl hx hwL
    rw [hz]
    exact otherMaximum_nonneg L v x

theorem otherMaximum_le_iff {x : E} {a : ℝ} (ha : 0 ≤ a) :
    otherMaximum L v x ≤ a ↔ ∀ w ∈ L.vertices, w ≠ v → barycentricCoordinate L w x ≤ a := by
  constructor
  · intro h w hw hwv
    have hwI : w ∈ insert v (simplicialComplexVertices L) :=
      Finset.mem_insert_of_mem ((mem_simplicialComplexVertices L).mpr hw)
    have h' := Finset.le_sup' (fun u => if u = v then (0 : ℝ) else barycentricCoordinate L u x) hwI
    have h'' : barycentricCoordinate L w x ≤ otherMaximum L v x := by
      simpa only [otherMaximum, ite_eq_right hwv] using h'
    exact h''.trans h
  · intro h
    apply Finset.sup'_le
    intro w hw
    by_cases hwv : w = v
    · simpa only [ite_eq_left hwv] using ha
    · rw [ite_eq_right hwv]
      exact h w ((mem_simplicialComplexVertices L).mp ((Finset.mem_insert.mp hw).resolve_left hwv)) hwv

theorem otherMaximum_le_center_iff {x : E} (hx : x ∈ L.space) :
    otherMaximum L v x ≤ barycentricCoordinate L v x ↔
      ∀ w, barycentricCoordinate L w x ≤ barycentricCoordinate L v x := by
  constructor
  · intro hm w
    by_cases hw : w = v
    · rw [hw]
    · exact (coordinate_le_otherMaximum L v hx hw).trans hm
  · intro h
    exact (otherMaximum_le_iff L v (barycentricCoordinate_nonneg L hx v)).mpr fun w _ _ => h w

theorem otherMaximum_eq_center_iff_tie {x : E} (hx : x ∈ positiveCenter L v) :
    otherMaximum L v x = barycentricCoordinate L v x ↔
      (otherMaximum L v x ≤ barycentricCoordinate L v x ∧
        ∃ w, w ≠ v ∧ barycentricCoordinate L w x = barycentricCoordinate L v x) := by
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := (insert v (simplicialComplexVertices L)).exists_mem_eq_sup'
      (Finset.insert_nonempty _ _) (fun w => if w = v then (0 : ℝ) else barycentricCoordinate L w x)
    change otherMaximum L v x = _ at heq
    have hwv : w ≠ v := by
      intro hwv
      rw [hwv, ite_eq_left rfl, h] at heq
      exact hx.2.ne' heq
    rw [ite_eq_right hwv] at heq
    exact ⟨h.le, w, hwv, heq.symm.trans h⟩
  · rintro ⟨hle, w, hwv, hweq⟩
    exact le_antisymm hle (hweq ▸ coordinate_le_otherMaximum L v hx.1 hwv)

theorem mem_dualVertex_iff_otherMaximum {x : E} (hv : {v} ∈ L.faces) :
    x ∈ (dualCell L {v} hv).space ↔
      x ∈ positiveCenter L v ∧ otherMaximum L v x ≤ barycentricCoordinate L v x := by
  rw [mem_dualVertex_iff_dominates]
  constructor
  · rintro ⟨hx, hdom⟩
    exact ⟨⟨hx, coordinate_pos_of_dominates hx hdom⟩,
      (otherMaximum_le_center_iff L v hx).mpr hdom⟩
  · rintro ⟨hx, hle⟩
    exact ⟨hx.1, (otherMaximum_le_center_iff L v hx.1).mp hle⟩

theorem mem_dualVertex_base_iff_otherMaximum {x : E} (hv : {v} ∈ L.faces) :
    x ∈ (upperLink L {v}).space ↔
      x ∈ positiveCenter L v ∧ otherMaximum L v x = barycentricCoordinate L v x := by
  rw [mem_dualVertex_base_iff_tie L hv, mem_dualVertex_iff_otherMaximum L v hv]
  constructor
  · rintro ⟨⟨hx, hle⟩, htie⟩
    exact ⟨hx, (otherMaximum_eq_center_iff_tie L v hx).mpr ⟨hle, htie⟩⟩
  · rintro ⟨hx, heq⟩
    obtain ⟨hle, htie⟩ := (otherMaximum_eq_center_iff_tie L v hx).mp heq
    exact ⟨⟨hx, hle⟩, htie⟩

theorem continuousOn_otherMaximum [FiniteDimensional ℝ E] :
    ContinuousOn (otherMaximum L v) L.space := by
  apply ContinuousOn.finset_sup'_apply
  intro w _
  by_cases hw : w = v
  · simpa only [ite_eq_left hw] using (continuousOn_const : ContinuousOn (fun _ : E => (0 : ℝ)) L.space)
  · simpa only [ite_eq_right hw] using continuousOn_barycentricCoordinate L w

end EdwardsKirbyExpandedDerivedChart
