import ActualMarkedQuadrantFlattening

/-! Actual planar floor-chart reflection, including all quadrant seams. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening

def reflectTor (a b : Bool) (t : Tor) : Tor :=
  (if a then -t.1 else t.1, if b then -t.2 else t.2)

theorem reflectTor_pi (a b : Bool) (z : ℂ) :
    reflectTor a b (π z) = π (refl a b z) := by
  cases a <;> cases b <;> simp [reflectTor, π_apply, refl_re, refl_im, sgn]

theorem refl_comp (a b a' b' : Bool) (z : ℂ) :
    refl a b (refl a' b' z) = refl (xor a a') (xor b b') z := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [TorusCore.refl, sgn]

theorem floorChart_on_reflected_page (a b : Bool) {p : ℂ} (hp : p ∈ pageQ) :
    floorChart (refl a b p) = π (refl a b (quadLift p)) := by
  have hq : refl a b p ∈ floorQ a b := refl_mem_floorQ hp
  simpa only [refl_refl] using floorChart_eq hq

theorem floorChart_reflect_pageQ (a b u v : Bool) {p : ℂ} (hp : p ∈ pageQ) :
    floorChart (refl a b (refl u v p)) = reflectTor a b (floorChart (refl u v p)) := by
  rw [refl_comp, floorChart_on_reflected_page _ _ hp, floorChart_on_reflected_page _ _ hp,
    reflectTor_pi, refl_comp]

theorem reflect_mem_floorPage (a b : Bool) {q : ℂ} (hq : q ∈ floorPage) :
    refl a b q ∈ floorPage := by
  let p := refl (qa q) (qb q) q
  have hp : p ∈ pageQ := refl_mem_pageQ (mem_floorQ_self hq)
  have h : refl a b (refl (qa q) (qb q) p) ∈ floorPage := by
    rw [refl_comp]
    exact (refl_mem_floorQ hp).1
  dsimp [p] at h
  simpa only [refl_refl] using h

theorem floorChart_reflect (a b : Bool) {q : ℂ} (hq : q ∈ floorPage) :
    floorChart (refl a b q) = reflectTor a b (floorChart q) := by
  let p := refl (qa q) (qb q) q
  have hp : p ∈ pageQ := refl_mem_pageQ (mem_floorQ_self hq)
  have h := floorChart_reflect_pageQ a b (qa q) (qb q) hp
  dsimp [p] at h
  simpa only [refl_refl] using h

def physicalReflect (a b : Bool) (z : ℝ × ℂ) : ℝ × ℂ := (z.1, refl a b z.2)

theorem physicalReflect_involutive (a b : Bool) (z : ℝ × ℂ) :
    physicalReflect a b (physicalReflect a b z) = z := by
  apply Prod.ext
  · rfl
  · exact refl_refl a b z.2

theorem continuous_physicalReflect (a b : Bool) : Continuous (physicalReflect a b) := by
  exact continuous_fst.prodMk ((continuous_refl a b).comp continuous_snd)

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
