import ActualQuarterFloorImage
import ActualPuncturedTorusOuterMarking
import ActualBoundaryPsi

/-! The original radius-eight floor marking is exactly the actual inner
circle of the punctured torus. The converse uses the original positive
floor quadrant, excludes the original tube band by its geometric norm
bound, and uses the already proved injectivity of the literal quotient
map on the literal quarter lift. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace

open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualPuncturedTorusOuterMarking
open Poincare4D.BingShrinking.Whitehead

/-- The actual inverse floor chart has spatial norm eight precisely on the
original inner-circle boundary of the literal quarter lift. -/
theorem quarterFloor_norm8_iff (s : Bool) (w : quarterLift) :
    ‖(((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ).2)‖ = 8 ↔
      ‖(w : ℂ)‖ = (1 / 40 : ℝ) := by
  constructor
  · intro hn
    let x := (floorSurfHomeo (xor s true)).symm (quarterMap w)
    have hn' : ‖(x : ℝ × ℂ).2‖ = 8 := hn
    have hpos : (x : ℝ × ℂ) ∈ quadrant false false := quarterMap_mem_floorDomain s w
    have hpage : (x : ℝ × ℂ) ∈ pagePart := by
      rcases x.property with hx | ⟨p, hp, he⟩
      · exact hx
      · have hbound := Poincare4D.ActualBoundaryPsi.norm_tubeChart_le_half
          (u := ((p.1 : ℝ) : Real.Angle)) hp.2.2.le
        have hnBand : ‖(bandPt (xor s true) p).2‖ ≤ 2 := by
          simp only [bandPt, norm_mul, norm_ofNat, norm_bconj]
          linarith
        rw [he] at hnBand
        linarith
    have hqf : (x : ℝ × ℂ).2 ∈ floorQ false false := ⟨hpage.2, hpos⟩
    have hqp : (x : ℝ × ℂ).2 ∈ pageQ := pageQ_eq_floorQ.symm ▸ hqf
    have hqr : (x : ℝ × ℂ).2 ∈ ringQ :=
      ⟨hqp.1, hqp.2.1, by rw [hn']; norm_num, by rw [hn']⟩
    have hchart : surfChart (xor s true) x = π (w : ℂ) :=
      congrArg Subtype.val ((floorSurfHomeo (xor s true)).apply_symm_apply (quarterMap w))
    have hπ : π (quadLift (x : ℝ × ℂ).2) = π (w : ℂ) := by
      rw [surfChart_page hpage, floorChart_eq hqf, refl_ff, refl_ff] at hchart
      exact hchart
    have hlift : quadLift (x : ℝ × ℂ).2 = (w : ℂ) :=
      injOn_π_quarterLift (liftQ_subset_quarterLift (mapsTo_quadLift hqp)) w.property hπ
    rw [← hlift, quadLift_ring hqr, norm_ringLift, hn']
    norm_num
  · exact floor_inv_inner_circle_norm8 s w

end Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace
