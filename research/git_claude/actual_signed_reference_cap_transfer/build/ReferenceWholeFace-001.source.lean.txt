import OriginalReferenceCapsTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSignedReferencePairNextSpec
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ActualSmoothMorseNormalProducts (E2)
open Geometric23Cancellation

/-- Whole old disk, including its rim; this is the literal fixed cylinder cap. -/
theorem cylinderCap_inclusion (w : ClosedCell 2) :
    cellBoundaryInclusion 3 (cylinderCap w) =
      ReferencePair.cylBall ⟨(0,(w:E2)),le_rfl,by norm_num,w.property⟩ := by
  apply Subtype.ext
  rfl

theorem coneCap_inclusion (N : ClosedCell 2) :
    cellBoundaryInclusion 3 (coneCap N) =
      ReferencePair.coneBall ⟨((N:E2),1-‖(N:E2)‖),sub_nonneg.mpr N.property,by linarith⟩ := by
  apply Subtype.ext
  rfl

theorem cylinderCap_eq_iff (y : CellBoundary 3) (w : ClosedCell 2) :
    y=cylinderCap w ↔
      ((ReferencePair.cylBall.symm (cellBoundaryInclusion 3 y) : ReferencePair.cyl) : ℝ×E2)=(0,(w:E2)) := by
  constructor
  · rintro rfl
    rw [cylinderCap_inclusion,ReferencePair.cylBall.symm_apply_apply]
  · intro h
    have he : ReferencePair.cylBall.symm (cellBoundaryInclusion 3 y) =
        (⟨(0,(w:E2)),le_rfl,by norm_num,w.property⟩ : ReferencePair.cyl) := Subtype.ext h
    have hh := congrArg ReferencePair.cylBall he
    rw [ReferencePair.cylBall.apply_symm_apply,← cylinderCap_inclusion] at hh
    exact Subtype.ext (congrArg (fun z : ClosedCell 3 => (z : ReferencePair.E3)) hh)

theorem coneCap_eq_iff (m : CellBoundary 3) (N : ClosedCell 2) :
    m=coneCap N ↔
      ((ReferencePair.coneBall.symm (cellBoundaryInclusion 3 m) : StandardPair.cone3) : E2×ℝ)=
        ((N:E2),1-‖(N:E2)‖) := by
  constructor
  · rintro rfl
    rw [coneCap_inclusion,ReferencePair.coneBall.symm_apply_apply]
  · intro h
    have he : ReferencePair.coneBall.symm (cellBoundaryInclusion 3 m) =
        (⟨((N:E2),1-‖(N:E2)‖),sub_nonneg.mpr N.property,by linarith⟩ : StandardPair.cone3) := Subtype.ext h
    have hh := congrArg ReferencePair.coneBall he
    rw [ReferencePair.coneBall.apply_symm_apply,← coneCap_inclusion] at hh
    exact Subtype.ext (congrArg (fun z : ClosedCell 3 => (z : ReferencePair.E3)) hh)

/-- The fixed reference handles' ENTIRE common face has these exact two cap parameters. -/
theorem reference_whole_face (N w : ClosedCell 2) (y m : CellBoundary 3) :
    (ReferencePair.φ2 (N,cellBoundaryInclusion 3 y) : StandardPair.Pt)=
      (ReferencePair.φ3 (cellBoundaryInclusion 3 m,w) : StandardPair.Pt) ↔
      y=cylinderCap w ∧ m=coneCap N := by
  rw [cylinderCap_eq_iff,coneCap_eq_iff,ReferencePair.φ2_apply,ReferencePair.φ3_apply]
  let c := ReferencePair.cylBall.symm (cellBoundaryInclusion 3 y)
  let d := ReferencePair.coneBall.symm (cellBoundaryInclusion 3 m)
  change StandardPair.chart2 ((N:E2),((c:ReferencePair.cyl):ℝ×E2)) =
      StandardPair.chart3 (((d:StandardPair.cone3):E2×ℝ),(w:E2)) ↔
      (c:ℝ×E2)=(0,(w:E2)) ∧ (d:E2×ℝ)=((N:E2),1-‖(N:E2)‖)
  constructor
  · intro h
    have hn := congrArg (fun p:StandardPair.Pt=>p.1.1) h
    have hv := congrArg (fun p:StandardPair.Pt=>p.1.2) h
    have ht := congrArg (fun p:StandardPair.Pt=>p.2) h
    change (1+(c:ℝ×E2).1) • (N:E2)=(d:E2×ℝ).1 at hn
    change (1-‖(N:E2)‖)*(1+(c:ℝ×E2).1)=(d:E2×ℝ).2 at ht
    change (2-(1-‖(N:E2)‖)*(1+(c:ℝ×E2).1)/2) • (c:ℝ×E2).2=
      (2-(d:E2×ℝ).2/2) • (w:E2) at hv
    have hs0 : 0≤(c:ℝ×E2).1 := c.property.1
    have hs : (c:ℝ×E2).1=0 := by
      have hb := d.property.2
      rw [← hn,← ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1+(c:ℝ×E2).1)] at hb
      nlinarith
    have hd1 : (d:E2×ℝ).1=(N:E2) := by simpa [hs] using hn.symm
    have hd2 : (d:E2×ℝ).2=1-‖(N:E2)‖ := by simpa [hs] using ht.symm
    have ha : (2-(1-‖(N:E2)‖)/2)≠0 := by have := norm_nonneg (N:E2); linarith
    have hz : (c:ℝ×E2).2=(w:E2) := by
      simp only [hs,add_zero,mul_one,hd2] at hv
      have he := congrArg (fun x:E2=>(2-(1-‖(N:E2)‖)/2)⁻¹ • x) hv
      simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using he
    exact ⟨Prod.ext hs hz,Prod.ext hd1 hd2⟩
  · rintro ⟨hc,hd⟩
    change (((1+(c:ℝ×E2).1) • (N:E2),
      (2-(1-‖(N:E2)‖)*(1+(c:ℝ×E2).1)/2) • (c:ℝ×E2).2),
      (1-‖(N:E2)‖)*(1+(c:ℝ×E2).1)) =
      (((d:E2×ℝ).1,(2-(d:E2×ℝ).2/2) • (w:E2)),(d:E2×ℝ).2)
    rw [hc,hd]
    simp

end Poincare4D.ActualSignedReferencePairNextSpec
#print axioms Poincare4D.ActualSignedReferencePairNextSpec.reference_whole_face
