import ActualTargetWindowEndpoints

/-!
The original corrected coface lateral boundary is a genuine frontier of the literal
actual target exterior. Radial approximants use the same target, in every gauge.
No target-cell, face-disk, or product homeomorphism is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowFrontier

open Complex Set Metric Topology Filter
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.BingShrinking.Whitehead

/-- A retained endpoint of a continuous curve of deleted points is on the frontier. -/
theorem mem_frontier_of_radial_curve {X : Type*} [TopologicalSpace X] {S : Set X}
    (f : unitInterval → X) (hf : Continuous f) (hkeep : f 1 ∈ S)
    (hdelete : ∀ t : unitInterval, (t : ℝ) < 1 → f t ∉ S) : f 1 ∈ frontier S := by
  have h1 : (1 : unitInterval) ∈ closure (Iio 1 : Set unitInterval) := by
    rw [closure_Iio' (a := (1 : unitInterval)) ⟨0, by norm_num⟩]
    exact (show (1 : unitInterval) ≤ (1 : unitInterval) from le_rfl)
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hkeep, ?_⟩
  exact hf.continuousAt.continuousWithinAt.mem_closure h1
    (fun t ht => hdelete t ht)

/-- Original closed transverse radial parameter, with longitude unchanged. -/
def cofaceRadialParameter (a : Parameters) (t : unitInterval) : Parameters :=
  (a.1, ⟨(t : ℝ) • (a.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp a.2.property) t.property.1).trans
      (by nlinarith [t.property.2])⟩)

theorem cofaceRadialParameter_one (a : Parameters) : cofaceRadialParameter a 1 = a := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [cofaceRadialParameter]

theorem continuous_cofaceRadialParameter (a : Parameters) : Continuous (cofaceRadialParameter a) := by
  apply Continuous.prodMk continuous_const
  apply Continuous.subtype_mk
  exact continuous_subtype_val.smul continuous_const

theorem cofaceRadialParameter_strict {a : Parameters} (ha : ‖(a.2 : ℂ)‖ = 2)
    {t : unitInterval} (ht : (t : ℝ) < 1) : ‖((cofaceRadialParameter a t).2 : ℂ)‖ < 2 := by
  change ‖(t : ℝ) • (a.2 : ℂ)‖ < 2
  rw [norm_smul, Real.norm_of_nonneg t.property.1, ha]
  linarith

/-- The original corrected coface point, in the original literal boundary sphere. -/
def originalCofacePoint (s rL rN : Bool) (a : Parameters) : BoundarySphere 1 :=
  ⟨target s rL rN a, target_mem_boundary s rL rN a⟩

theorem continuous_originalCofacePoint (s rL rN : Bool) : Continuous (originalCofacePoint s rL rN) :=
  (continuous_target s rL rN).subtype_mk _

/-- All gauge pairs have the same genuine lateral frontier; no replacement disk is used. -/
theorem original_coface_boundary_mem_frontier (s rL rN : Bool) (a : Parameters)
    (ha : ‖(a.2 : ℂ)‖ = 2) (hbox : originalCofacePoint s rL rN a ∈ actualBox) :
    originalCofacePoint s rL rN a ∈ frontier (targetWindowActual s) := by
  let f : unitInterval → BoundarySphere 1 :=
    fun t => originalCofacePoint s rL rN (cofaceRadialParameter a t)
  have hf : Continuous f :=
    (continuous_originalCofacePoint s rL rN).comp (continuous_cofaceRadialParameter a)
  have hend : f 1 = originalCofacePoint s rL rN a := by
    dsimp only [f]
    rw [cofaceRadialParameter_one]
  have hkeep : f 1 ∈ targetWindowActual s := by
    rw [hend, targetWindowActual_gauge s rL rN]
    refine ⟨hbox, ?_⟩
    rintro ⟨b, hb, he⟩
    have he' : b = a := injective_target s rL rN he
    rw [he', ha] at hb
    exact lt_irrefl _ hb
  have hdelete : ∀ t : unitInterval, (t : ℝ) < 1 → f t ∉ targetWindowActual s := by
    intro t ht hmem
    rw [targetWindowActual_gauge s rL rN] at hmem
    exact hmem.2 ⟨cofaceRadialParameter a t, cofaceRadialParameter_strict ha ht, rfl⟩
  rw [← hend]
  exact mem_frontier_of_radial_curve f hf hkeep hdelete

/-- The actual floor-band point, using the frozen proved coordinate realization. -/
def actualBandPoint (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) : BoundarySphere 1 :=
  (actualWindowHomeo s ⟨bandPt (xor s true) p,
    floorSurf_subset_targetWindowCoord s (Or.inr ⟨p, hp, rfl⟩)⟩).val

theorem actualBandPoint_eq_original (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    actualBandPoint s hp = originalCofacePoint s true false
      (tubeBoundaryParam ((p.1 : ℝ) : Real.Angle) p.2 hp.2.2.le) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact (target_tubeBoundaryParam s ((p.1 : ℝ) : Real.Angle) p.2 hp.2.2.le).1.symm
  · apply Subtype.ext
    have hv := (target_tubeBoundaryParam s ((p.1 : ℝ) : Real.Angle) p.2 hp.2.2.le).2
    rw [tubeChart_band_fst hp, Real.Angle.toCircle_coe] at hv
    exact hv.symm

/-- The entire actual floor band is genuine frontier, including its two flat seams. -/
theorem actualBandPoint_mem_frontier (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    actualBandPoint s hp ∈ frontier (targetWindowActual s) := by
  have hbox : actualBandPoint s hp ∈ actualBox :=
    (actualWindowHomeo s ⟨bandPt (xor s true) p,
      floorSurf_subset_targetWindowCoord s (Or.inr ⟨p, hp, rfl⟩)⟩).property.1
  rw [actualBandPoint_eq_original s hp] at hbox ⊢
  exact original_coface_boundary_mem_frontier s true false _
    ((norm_untwistDisk ((p.1 : ℝ) : Real.Angle) p.2 hp.2.2.le).trans hp.2.2) hbox

end Poincare4D.ActualBoundaryPsi.TargetWindowFrontier
