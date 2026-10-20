import ActualTargetBandFrontier
import ActualBandRadialCoordinates

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowFrontier

open Complex Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.BingShrinking.Whitehead

theorem radial_transverse_norm {p : ℝ × ℂ} (hp : p ∈ Bpar) (t : unitInterval) :
    ‖(t : ℝ) • p.2‖ = (t : ℝ) * 2 := by
  rw [norm_smul, Real.norm_of_nonneg t.property.1, hp.2.2]

/-- Radial approximants lie in the original deleted coface interior, not a replacement groove. -/
theorem radialBand_not_mem_targetWindowCoord (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar)
    {t : unitInterval} (ht : (t : ℝ) < 1) : radialBand s p t ∉ targetWindowCoord s := by
  have hstrict : ‖(t : ℝ) • p.2‖ < 2 := by rw [radial_transverse_norm hp]; linarith
  let ζ := (t : ℝ) • p.2
  let a := tubeBoundaryParam ((p.1 : ℝ) : Real.Angle) ζ hstrict.le
  have hnorm : ‖(a.2 : ℂ)‖ < 2 := by
    dsimp only [a, tubeBoundaryParam]
    rw [norm_untwistDisk]
    exact hstrict
  obtain ⟨hq, hv⟩ := target_tubeBoundaryParam s ((p.1 : ℝ) : Real.Angle) ζ hstrict.le
  rw [tubeChart_band_fst_all hp.1 hp.2.1, Real.Angle.toCircle_coe] at hv
  intro hmem
  exact hmem.2.2 ⟨a, hnorm, hq, hv⟩

/-- Every point of the entire literal floor band is on the exterior frontier. -/
theorem bandPt_mem_frontier_targetWindowCoord (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    bandPt (xor s true) p ∈ frontier (targetWindowCoord s) := by
  have hkeep : radialBand s p 1 ∈ targetWindowCoord s := by
    rw [radialBand_one]
    exact floorSurf_subset_targetWindowCoord s (Or.inr ⟨p, hp, rfl⟩)
  have hf := mem_frontier_of_radial_curve (radialBand s p) (continuous_radialBand s hp)
    hkeep (fun t ht => radialBand_not_mem_targetWindowCoord s hp ht)
  simpa only [radialBand_one] using hf

theorem continuous_windowR (s : Bool) : Continuous (windowR s) := by
  unfold windowR
  fun_prop

/-- The symmetric radial curve uses the original tube-B interior via tubeChart_sym. -/
theorem windowR_radialBand_not_mem_targetWindowCoord (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar)
    {t : unitInterval} (ht : (t : ℝ) < 1) : windowR s (radialBand s p t) ∉ targetWindowCoord s := by
  have hstrict : ‖(t : ℝ) • p.2‖ < 2 := by rw [radial_transverse_norm hp]; linarith
  let ζ := (t : ℝ) • p.2
  let u : Real.Angle := ((cA + cB - p.1 : ℝ) : Real.Angle)
  let a := tubeBoundaryParam u ζ hstrict.le
  have hnorm : ‖(a.2 : ℂ)‖ < 2 := by
    dsimp only [a, tubeBoundaryParam]
    rw [norm_untwistDisk]
    exact hstrict
  obtain ⟨hq, hv⟩ := target_tubeBoundaryParam s u ζ hstrict.le
  have htube := tubeChart_sym hp.1 hp.2.1 ζ
  have hbase : ((target s true false a).1 : ℂ) = (windowR s (radialBand s p t)).2 := by
    rw [hq, htube]
    dsimp only [windowR, radialBand, bandPt]
    rw [bconj_mul]
    ring
  have hnormal : ((target s true false a).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (windowR s (radialBand s p t)).1 : Circle) : ℂ) := by
    rw [hv, htube, tubeChart_band_fst_all hp.1 hp.2.1, ← Real.Angle.coe_neg, Real.Angle.toCircle_coe]
    simp only [windowR, radialBand, bandPt, exp_four_pi_sub]
    rfl
  intro hmem
  exact hmem.2.2 ⟨a, hnorm, hbase, hnormal⟩

/-- The entire actual ceiling band is also frontier, with its original cross-section. -/
theorem windowR_bandPt_mem_frontier_targetWindowCoord (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    windowR s (bandPt (xor s true) p) ∈ frontier (targetWindowCoord s) := by
  let f : unitInterval → ℝ × ℂ := fun t => windowR s (radialBand s p t)
  have hf : Continuous f := (continuous_windowR s).comp (continuous_radialBand s hp)
  have hkeep : f 1 ∈ targetWindowCoord s := by
    dsimp only [f]
    rw [radialBand_one]
    exact ceilingSurf_subset_targetWindowCoord s ⟨bandPt (xor s true) p, Or.inr ⟨p, hp, rfl⟩⟩
  have hfront := mem_frontier_of_radial_curve f hf hkeep
    (fun t ht => windowR_radialBand_not_mem_targetWindowCoord s hp ht)
  simpa only [f, radialBand_one] using hfront

end Poincare4D.ActualBoundaryPsi.TargetWindowFrontier
