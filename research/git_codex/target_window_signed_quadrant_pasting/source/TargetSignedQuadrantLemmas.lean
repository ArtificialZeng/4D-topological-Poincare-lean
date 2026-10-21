import TargetSignedMarkingReflection
import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Set.UnionLift

/-! Literal finite signed quadrants and their original reflection identifications. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct

/-- Every point has an actual signed spatial quadrant. -/
theorem quadrant_exists (x : ℝ × ℂ) : ∃ a b : Bool, x ∈ quadrant a b := by
  by_cases hr : 0 ≤ x.2.re <;> by_cases hi : 0 ≤ x.2.im
  · exact ⟨false,false,by simpa [quadrant,sgn] using And.intro hr hi⟩
  · exact ⟨false,true,by simp only [quadrant,Set.mem_ofPred_eq,sgn,Bool.false_eq_true,
      ite_false,ite_true,one_mul,neg_one_mul]; constructor <;> linarith⟩
  · exact ⟨true,false,by simp only [quadrant,Set.mem_ofPred_eq,sgn,Bool.false_eq_true,
      ite_false,ite_true,one_mul,neg_one_mul]; constructor <;> linarith⟩
  · refine ⟨true,true,?_⟩
    simp only [quadrant,Set.mem_ofPred_eq,sgn,ite_true,neg_one_mul]
    constructor <;> linarith

/-- Two valid signs can differ only on zero coordinates; any map preserving
those zero coordinates has identical reflected values there. -/
theorem physicalReflect_overlap (a b u v : Bool) (x y : ℝ × ℂ)
    (h1 : x ∈ quadrant a b) (h2 : x ∈ quadrant u v)
    (hr : x.2.re = 0 → y.2.re = 0) (hi : x.2.im = 0 → y.2.im = 0) :
    physicalReflect a b y = physicalReflect u v y := by
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · cases a <;> cases u <;>
        simp only [quadrant,Set.mem_ofPred_eq,sgn,Bool.false_eq_true,ite_false,
          ite_true,one_mul,neg_one_mul] at h1 h2
      all_goals simp only [physicalReflect,refl_re,sgn,Bool.false_eq_true,ite_false,
        ite_true,one_mul,neg_one_mul]
      all_goals have hz : x.2.re = 0 := by linarith [h1.1,h2.1]
      all_goals simp [hr hz]
    · cases b <;> cases v <;>
        simp only [quadrant,Set.mem_ofPred_eq,sgn,Bool.false_eq_true,ite_false,
          ite_true,one_mul,neg_one_mul] at h1 h2
      all_goals simp only [physicalReflect,refl_im,sgn,Bool.false_eq_true,ite_false,
        ite_true,one_mul,neg_one_mul]
      all_goals have hz : x.2.im = 0 := by linarith [h1.2,h2.2]
      all_goals simp [hi hz]

/-- Equality after two reflections transfers backwards through genuine cut preservation. -/
theorem physicalReflect_zero_transfer (a b u v : Bool) (x y : ℝ × ℂ)
    (hr : y.2.re = 0 → x.2.re = 0) (hi : y.2.im = 0 → x.2.im = 0)
    (he : physicalReflect a b y = physicalReflect u v y) :
    physicalReflect a b x = physicalReflect u v x := by
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · have h := congrArg (fun z : ℝ × ℂ => z.2.re) he
      cases a <;> cases u <;>
        simp only [physicalReflect,refl_re,sgn,Bool.false_eq_true,ite_false,
          ite_true,one_mul,neg_one_mul] at h ⊢
      all_goals have hz : y.2.re = 0 := by linarith
      all_goals simp [hr hz]
    · have h := congrArg (fun z : ℝ × ℂ => z.2.im) he
      cases b <;> cases v <;>
        simp only [physicalReflect,refl_im,sgn,Bool.false_eq_true,ite_false,
          ite_true,one_mul,neg_one_mul] at h ⊢
      all_goals have hz : y.2.im = 0 := by linarith
      all_goals simp [hi hz]

theorem continuous_reflectSurf (a b : Bool) : Continuous (reflectSurf a b) := by
  apply Continuous.subtype_mk
  change Continuous (fun m : torSurf => reflectTor a b (m : Tor))
  cases a <;> cases b <;> simp only [reflectTor,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

/-- This reflection acts on the actual whole floor domain, including its band. -/
def signedFloorDomainHomeomorph (s a b : Bool) : floorDomain s false false ≃ₜ floorDomain s a b where
  toFun m := ⟨reflectSurf a b m.val,(reflectSurf_floorDomain_iff s a b m.val).mpr m.property⟩
  invFun m := ⟨reflectSurf a b m.val,by
    apply (reflectSurf_floorDomain_iff s a b (reflectSurf a b m.val)).mp
    simpa only [reflectSurf_involutive] using m.property⟩
  left_inv m := Subtype.ext (reflectSurf_involutive a b m.val)
  right_inv m := Subtype.ext (reflectSurf_involutive a b m.val)
  continuous_toFun := ((continuous_reflectSurf a b).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_reflectSurf a b).comp continuous_subtype_val).subtype_mk _

/-- The exact five original laws to be produced by the positive-cell author.
This is an explicit conditional interface, not an axiom or a claim that such H exists. -/
structure PositiveProductLaws (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false) : Prop where
  floor : ∀ m, (H (m,0)).val =
    ((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ)
  ceiling : ∀ m, (H (m,1)).val = windowR s
    ((floorSurfHomeo (xor s true)).symm (rhoSurf s m.val) : ℝ × ℂ)
  outer : ∀ m, ‖((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2‖ = 8 →
    ∀ t, (H (m,t)).val =
      (thF'+(t : ℝ)/2,((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2)
  real_cut : ∀ m t, (H (m,t)).val.2.re = 0 ↔
    ((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2.re = 0
  imag_cut : ∀ m t, (H (m,t)).val.2.im = 0 ↔
    ((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2.im = 0

end Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
