import TargetFloorReflection

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening

/-- The actual reflection in the diagonal of the lifted fourth quadrant. -/
def swapLift (z : ℂ) : ℂ := (-z.im : ℂ) + (-z.re : ℂ)*I
def swapTor (m : Tor) : Tor := (-m.2, -m.1)

theorem swapLift_involutive (z : ℂ) : swapLift (swapLift z) = z := by
  apply Complex.ext <;> simp [swapLift]

theorem swapTor_involutive (m : Tor) : swapTor (swapTor m) = m := by simp [swapTor]

theorem swapTor_pi (z : ℂ) : swapTor (π z) = π (swapLift z) := by
  simp [swapTor, swapLift, π_apply]

theorem norm_swapLift (z : ℂ) : ‖swapLift z‖ = ‖z‖ := by
  have h : swapLift z = -I * (starRingEnd ℂ) z := by
    apply Complex.ext <;> simp [swapLift, Complex.mul_re, Complex.mul_im]
  rw [h, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_conj]

theorem swapTor_mem_torSurf (m : torSurf) : swapTor (m : Tor) ∈ torSurf := by
  apply (congrArg (fun T : Set Tor => swapTor (m : Tor) ∈ T) torSurf_eq).mpr
  intro hm
  obtain ⟨z, hz, he⟩ := hm
  have hn : (m : Tor) ∈ cornerDiskᶜ := by simpa only [torSurf_eq] using m.property
  apply hn
  refine ⟨swapLift z, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_swapLift]
    exact mem_ball_zero_iff.mp hz
  · have hh := congrArg swapTor he
    rw [swapTor_pi, swapTor_involutive] at hh
    exact hh

def swapSurf (m : torSurf) : torSurf := ⟨swapTor (m : Tor), swapTor_mem_torSurf m⟩

theorem swapSurf_involutive (m : torSurf) : swapSurf (swapSurf m) = m := by
  apply Subtype.ext
  exact swapTor_involutive (m : Tor)

theorem qrot_eq_reflect_swap (c : Bool) (z : ℂ) :
    qrot c z = refl c (!c) (swapLift z) := by
  cases c <;> apply Complex.ext <;> simp [qrot, swapLift, refl_re, refl_im, sgn,
    Complex.mul_re, Complex.mul_im]

theorem qrotTor_eq_reflect_swap (c : Bool) (m : Tor) :
    qrotTor c m = reflectTor c (!c) (swapTor m) := by
  obtain ⟨z, rfl⟩ := π_surjective m
  rw [qrotTor_π, swapTor_pi, reflectTor_pi, qrot_eq_reflect_swap]

theorem rotate_reflect (c : Bool) (q : ℂ) :
    bconj c I * refl c (!c) q = (q.im : ℂ) + (q.re : ℂ)*I := by
  cases c <;> apply Complex.ext <;>
    simp [bconj, refl_re, refl_im, sgn, Complex.mul_re, Complex.mul_im]

@[simp] theorem swapLift_re (z : ℂ) : (swapLift z).re = -z.im := by simp [swapLift]
@[simp] theorem swapLift_im (z : ℂ) : (swapLift z).im = -z.re := by simp [swapLift]

/-- The four genuine lifted cuts are exchanged, not fixed individually. -/
theorem swapLift_cuts (z : ℂ) :
    ((swapLift z).re = 0 ↔ z.im = 0) ∧
    ((swapLift z).re = 1/2 ↔ z.im = -(1/2)) ∧
    ((swapLift z).im = 0 ↔ z.re = 0) ∧
    ((swapLift z).im = -(1/2) ↔ z.re = 1/2) := by
  simp only [swapLift_re, swapLift_im]
  constructor
  · exact neg_eq_zero
  · constructor
    · constructor <;> intro h <;> linarith
    · constructor
      · exact neg_eq_zero
      · constructor <;> intro h <;> linarith

theorem swapSurf_pi (m : torSurf) (z : ℂ) (hm : (m : Tor) = π z) :
    (swapSurf m : Tor) = π (swapLift z) := by
  change swapTor (m : Tor) = _
  rw [hm, swapTor_pi]

/-- Formula for the prescribed ceiling point, using the original fully glued floor chart. -/
theorem prescribed_ceiling_eq_mirror (s : Bool) (m : torSurf) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ) =
      mirror ((floorSurfHomeo (xor s true)).symm (swapSurf m) : ℝ × ℂ) := by
  let c := xor s true
  let f : floorSurf c := (floorSurfHomeo c).symm (swapSurf m)
  have hm : ((rhoSurf s m : torSurf) : Tor) =
      reflectTor c (!c) ((floorSurfHomeo c f : torSurf) : Tor) := by
    dsimp [f]
    rw [Homeomorph.apply_symm_apply]
    exact qrotTor_eq_reflect_swap c m
  rw [floorSurfHomeo_symm_reflected c c f (rhoSurf s m) hm]
  apply Prod.ext
  · rfl
  · change bconj c I * refl c (!c) (f : ℝ × ℂ).2 =
        (((f : ℝ × ℂ).2.im : ℝ) : ℂ) + (((f : ℝ × ℂ).2.re : ℝ) : ℂ)*I
    exact rotate_reflect c (f : ℝ × ℂ).2

/-- Positive-cell membership is exactly the swapped original floor-domain condition. -/
theorem prescribed_ceiling_quadrant_iff (s : Bool) (m : torSurf) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ) ∈
        quadrant false false ↔ swapSurf m ∈ floorDomain s false false := by
  rw [prescribed_ceiling_eq_mirror]
  simp only [quadrant, floorDomain, Set.mem_ofPred_eq, sgn, Bool.false_eq_true,
    ite_false, one_mul, mirror_re, mirror_im]
  exact and_comm

theorem prescribed_ceiling_cell_iff (s : Bool) (m : torSurf) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ) ∈
        cell s false false ↔ swapSurf m ∈ floorDomain s false false := by
  have ht := ceilingSurf_subset_targetWindowCoord s
    ((floorSurfHomeo (xor s true)).symm (rhoSurf s m))
  change (_ ∈ targetWindowCoord s ∧ _ ∈ quadrant false false) ↔ _
  rw [and_iff_right ht]
  exact prescribed_ceiling_quadrant_iff s m

/-- The prescribed outer marking fixes the physical base, not its quadrant reflection. -/
theorem prescribed_ceiling_outer (s : Bool) (m : torSurf)
    (hn : ‖((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ).2‖ = 8) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ) =
      (2*Real.pi+1/4, ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ).2) := by
  have h := floorSurf_outer_compatibility s ((floorSurfHomeo (xor s true)).symm m) hn
  simpa only [Homeomorph.apply_symm_apply] using h

/-- The two physical cut planes are exchanged by the explicit mirror formula. -/
theorem prescribed_ceiling_cut_coordinates (s : Bool) (m : torSurf) :
    (windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ)).2.re =
      ((floorSurfHomeo (xor s true)).symm (swapSurf m) : ℝ × ℂ).2.im ∧
    (windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ)).2.im =
      ((floorSurfHomeo (xor s true)).symm (swapSurf m) : ℝ × ℂ).2.re := by
  rw [prescribed_ceiling_eq_mirror]
  exact ⟨mirror_re _, mirror_im _⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
