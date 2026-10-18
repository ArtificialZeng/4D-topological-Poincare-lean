import MarkedAuxiliaryDisk
import Mathlib.Analysis.Convex.GaugeRescale

/-! The marked rectangle is a genuine closed two-disk, with its geometric
interior identified. This connects the explicit intersection calculation to
the usual disk, rather than treating an arbitrary parameter space as a disk. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.MarkedDiskGeometry
open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos)
open MarkedAuxiliaryDisk

def rectangle : Set Plane :=
  {z | z.re ∈ Icc (-b / 16) (b / 16) ∧ z.im ∈ Icc (0 : ℝ) (3 * a)}

def planeCoordinates : Disk ≃ₜ rectangle where
  toFun p := ⟨⟨p.1, p.2⟩, p.1.property, p.2.property⟩
  invFun p := (⟨p.1.re, p.2.1⟩, ⟨p.1.im, p.2.2⟩)
  left_inv p := rfl
  right_inv p := by apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd')
  continuous_invFun := by fun_prop

theorem convex_rectangle : Convex ℝ rectangle := by
  change Convex ℝ (Complex.equivRealProdCLM.toLinearMap ⁻¹'
    (Icc (-b / 16) (b / 16) ×ˢ Icc (0 : ℝ) (3 * a)))
  exact ((convex_Icc (-b / 16) (b / 16)).prod (convex_Icc (0 : ℝ) (3 * a))).linear_preimage
    Complex.equivRealProdCLM.toLinearMap

theorem compact_rectangle : IsCompact rectangle := by
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem interior_rectangle : interior rectangle =
    {z : Plane | -b / 16 < z.re ∧ z.re < b / 16 ∧ 0 < z.im ∧ z.im < 3 * a} := by
  change interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (Icc (-b / 16) (b / 16) ×ˢ Icc (0 : ℝ) (3 * a))) = _
  rw [← Homeomorph.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  ext z
  exact and_assoc

theorem interior_nonempty : (interior rectangle).Nonempty := by
  rw [interior_rectangle]
  refine ⟨⟨0, a⟩, ?_⟩
  change -b / 16 < 0 ∧ 0 < b / 16 ∧ 0 < a ∧ a < 3 * a
  exact ⟨by linarith [b_pos], by linarith [b_pos], a_pos, by linarith [a_pos]⟩

theorem exists_straightening : ∃ H : Plane ≃ₜ Plane,
    H '' interior rectangle = ball 0 1 ∧ H '' rectangle = closedBall 0 1 ∧
      H '' frontier rectangle = sphere 0 1 := by
  obtain ⟨H, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_rectangle interior_nonempty compact_rectangle.isBounded
  exact ⟨H, hi, compact_rectangle.isClosed.closure_eq ▸ hc, hf⟩

def diskCoordinates : Disk ≃ₜ closedBall (0 : Plane) 1 :=
  planeCoordinates.trans ((exists_straightening.choose.image rectangle).trans
    (Homeomorph.setCongr exists_straightening.choose_spec.2.1))

theorem interior_iff (p : Disk) :
    (planeCoordinates p : Plane) ∈ interior rectangle ↔
      -b / 16 < (p.1 : ℝ) ∧ (p.1 : ℝ) < b / 16 ∧
        0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 3 * a := by
  rw [interior_rectangle]
  rfl

end Poincare4D.CoreReembedding.MarkedDiskGeometry
