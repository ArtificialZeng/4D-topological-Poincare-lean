import ActualTargetWindowRealization
import ActualBoundaryPsiTubeSym
import ActualBoundaryPsiTargetLevels
import ActualBoundaryPsiSlabMap

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowProduct

open Complex Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.BingShrinking.Whitehead

def windowR (s : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  (4 * Real.pi - x.1, bconj (xor s true) Complex.I * x.2)

def rhoSurf (s : Bool) (m : torSurf) : torSurf :=
  ⟨qrotTor (xor s true) (m : Tor), by
    exact (qrotTor_torSurf (xor s true)).subset
      (mem_image_of_mem (qrotTor (xor s true)) m.property)⟩

theorem norm_bandPt_base (c : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    ‖(bandPt c p).2‖ ≤ 2 := by
  rw [bandPt, norm_mul, norm_bconj]
  have hn := norm_tubeChart_le_half (u := ((p.1 : ℝ) : Real.Angle)) hp.2.2.le
  norm_num only [Complex.norm_ofNat] at *
  linarith

theorem floorSurf_outer_level (c : Bool) (f : floorSurf c) (hq : ‖(f : ℝ × ℂ).2‖ = 8) :
    (f : ℝ × ℂ).1 = thF' := by
  rcases f.property with hpage | ⟨p, hp, he⟩
  · exact hpage.1
  · have hn := norm_bandPt_base c hp
    rw [he, hq] at hn
    norm_num at hn

/-- The actual outer cylinder marking uses the original parentOuter parameters. -/
theorem actualWindowHomeo_outer (s : Bool) {θ : ℝ} (hθ : θ ∈ windowInterval)
    {q : ℂ} (hq : ‖q‖ = 8) :
    (actualWindowHomeo s ⟨(θ, q), outer_mem_targetWindowCoord s hθ hq⟩ : BoundarySphere 1) =
      parentOuter (outerParam θ hq) := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem bconj_I_sq (c : Bool) : bconj c Complex.I * bconj c Complex.I = -1 := by
  cases c <;> norm_num [bconj, Complex.I_mul_I]

theorem norm_bconj_I_mul (c : Bool) (q : ℂ) : ‖bconj c Complex.I * q‖ = ‖q‖ := by
  rw [norm_mul, norm_bconj, Complex.norm_I, one_mul]

theorem qrot_ringChart (c : Bool) (q : ℂ) :
    qrotTor c (ringChart q) = ringChart (-(bconj c Complex.I) * q) := by
  rw [ringChart, qrotTor_π, ringChart]
  congr 1
  cases c <;> simp [qrot, bconj, ringLift, mul_inv_rev, Complex.inv_I,
    mul_comm, mul_left_comm, mul_assoc]

theorem floorSurf_outer_rotated (s : Bool) (f : floorSurf (xor s true))
    (hq : ‖(f : ℝ × ℂ).2‖ = 8) :
    ((floorSurfHomeo (xor s true)).symm
      (rhoSurf s (floorSurfHomeo (xor s true) f)) : ℝ × ℂ) =
      (thF', -(bconj (xor s true) Complex.I) * (f : ℝ × ℂ).2) := by
  let q := (f : ℝ × ℂ).2
  have hq' : ‖-(bconj (xor s true) Complex.I) * q‖ = 8 := by
    rw [neg_mul, norm_neg, norm_bconj_I_mul]
    exact hq
  have hmem : (thF', -(bconj (xor s true) Complex.I) * q) ∈ floorSurf (xor s true) :=
    Or.inl ⟨rfl, mem_floorPage_of_ring (by rw [hq']; norm_num) hq'.le⟩
  let f' : floorSurf (xor s true) := ⟨_, hmem⟩
  have hθ := floorSurf_outer_level (xor s true) f hq
  have he : floorSurfHomeo (xor s true) f' = rhoSurf s (floorSurfHomeo (xor s true) f) := by
    apply Subtype.ext
    change surfChart (xor s true) (thF', -(bconj (xor s true) Complex.I) * q) =
      qrotTor (xor s true) (surfChart (xor s true) (f : ℝ × ℂ))
    rw [surfChart, ite_eq_left rfl, surfChart, ite_eq_left hθ]
    rw [floorChart_ring (by rw [hq']; norm_num) hq'.le,
      floorChart_ring (by rw [hq]; norm_num) hq.le, qrot_ringChart]
  have hinv := congrArg (floorSurfHomeo (xor s true)).symm he
  rw [Homeomorph.symm_apply_apply] at hinv
  exact congrArg Subtype.val hinv.symm

/-- The prescribed ceiling marking agrees exactly with the fixed outer base point. -/
theorem floorSurf_outer_compatibility (s : Bool) (f : floorSurf (xor s true))
    (hq : ‖(f : ℝ × ℂ).2‖ = 8) :
    windowR s ((floorSurfHomeo (xor s true)).symm
      (rhoSurf s (floorSurfHomeo (xor s true) f)) : ℝ × ℂ) =
      (2 * Real.pi + 1 / 4, (f : ℝ × ℂ).2) := by
  rw [floorSurf_outer_rotated s f hq]
  apply Prod.ext
  · dsimp [windowR, thF']; ring
  · dsimp [windowR]
    rw [← mul_assoc, mul_neg, bconj_I_sq]
    ring

end Poincare4D.ActualBoundaryPsi.TargetWindowProduct
