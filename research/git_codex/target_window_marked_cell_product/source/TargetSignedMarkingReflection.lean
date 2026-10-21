import TargetCeilingSwapFormula

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening

theorem physicalReflect_comp (a b u v : Bool) (z : ℝ × ℂ) :
    physicalReflect a b (physicalReflect u v z) = physicalReflect (xor a u) (xor b v) z := by
  apply Prod.ext
  · rfl
  · exact refl_comp a b u v z.2

theorem reflectTor_comp (a b u v : Bool) (m : Tor) :
    reflectTor a b (reflectTor u v m) = reflectTor (xor a u) (xor b v) m := by
  cases a <;> cases b <;> cases u <;> cases v <;> simp [reflectTor]

theorem physicalReflect_ff (z : ℝ × ℂ) : physicalReflect false false z = z := by
  apply Prod.ext
  · rfl
  · exact refl_ff z.2

theorem reflectTor_ff (m : Tor) : reflectTor false false m = m := by simp [reflectTor]

theorem floor_reflect (c a b : Bool) {x : ℝ × ℂ} (hx : x ∈ floorSurf c) :
    physicalReflect a b x ∈ floorSurf c ∧
      surfChart c (physicalReflect a b x) = reflectTor a b (surfChart c x) := by
  cases a <;> cases b
  · simpa only [physicalReflect_ff, reflectTor_ff] using And.intro hx (rfl : surfChart c x = surfChart c x)
  · exact floor_reflect_im c hx
  · exact floor_reflect_re c hx
  · have hi := floor_reflect_im c hx
    have hr := floor_reflect_re c hi.1
    have he : physicalReflect true false (physicalReflect false true x) =
        physicalReflect true true x := physicalReflect_comp true false false true x
    refine ⟨he ▸ hr.1, ?_⟩
    rw [← he, hr.2, hi.2, reflectTor_comp]
    rfl

theorem reflectTor_involutive (a b : Bool) (m : Tor) :
    reflectTor a b (reflectTor a b m) = m := by
  cases a <;> cases b <;> simp [reflectTor]

theorem reflectTor_mem_torSurf (a b : Bool) (m : torSurf) : reflectTor a b (m : Tor) ∈ torSurf := by
  apply (congrArg (fun T : Set Tor => reflectTor a b (m : Tor) ∈ T) torSurf_eq).mpr
  intro hm
  obtain ⟨z, hz, he⟩ := hm
  have hn : (m : Tor) ∈ cornerDiskᶜ := by simpa only [torSurf_eq] using m.property
  apply hn
  refine ⟨refl a b z, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_refl]
    exact mem_ball_zero_iff.mp hz
  · have hh := congrArg (reflectTor a b) he
    rw [reflectTor_pi, reflectTor_involutive] at hh
    exact hh

def reflectSurf (a b : Bool) (m : torSurf) : torSurf :=
  ⟨reflectTor a b (m : Tor), reflectTor_mem_torSurf a b m⟩

theorem reflectSurf_involutive (a b : Bool) (m : torSurf) :
    reflectSurf a b (reflectSurf a b m) = m := by
  apply Subtype.ext
  exact reflectTor_involutive a b m

theorem floorSurfHomeo_symm_reflect (c a b : Bool) (m : torSurf) :
    ((floorSurfHomeo c).symm (reflectSurf a b m) : ℝ × ℂ) =
      physicalReflect a b ((floorSurfHomeo c).symm m : ℝ × ℂ) := by
  let f := (floorSurfHomeo c).symm m
  have h := floor_reflect c a b f.property
  let g : floorSurf c := ⟨physicalReflect a b f, h.1⟩
  have he : floorSurfHomeo c g = reflectSurf a b m := by
    apply Subtype.ext
    change surfChart c (physicalReflect a b f) = reflectTor a b (m : Tor)
    rw [h.2]
    have hf : surfChart c f = (m : Tor) :=
      congrArg Subtype.val ((floorSurfHomeo c).apply_symm_apply m)
    rw [hf]
  have hh := congrArg (fun n => (floorSurfHomeo c).symm n) he
  have hh' : g = (floorSurfHomeo c).symm (reflectSurf a b m) := by simpa using hh
  exact congrArg Subtype.val hh'.symm

theorem qrot_reflect (c a b : Bool) (z : ℂ) :
    qrot c (refl a b z) = refl b a (qrot c z) := by
  cases c <;> cases a <;> cases b <;> apply Complex.ext <;>
    simp [qrot, refl_re, refl_im, sgn, Complex.mul_re, Complex.mul_im]

theorem rhoSurf_reflect (s a b : Bool) (m : torSurf) :
    rhoSurf s (reflectSurf a b m) = reflectSurf b a (rhoSurf s m) := by
  apply Subtype.ext
  change qrotTor (xor s true) (reflectTor a b (m : Tor)) =
    reflectTor b a (qrotTor (xor s true) (m : Tor))
  obtain ⟨z, hz⟩ := π_surjective (m : Tor)
  rw [← hz, reflectTor_pi, qrotTor_π, qrotTor_π, reflectTor_pi, qrot_reflect]

theorem windowR_reflect (s a b : Bool) (z : ℝ × ℂ) :
    windowR s (physicalReflect b a z) = physicalReflect a b (windowR s z) := by
  apply Prod.ext
  · rfl
  · cases s <;> cases a <;> cases b <;> apply Complex.ext <;>
      simp [windowR, physicalReflect, bconj, refl_re, refl_im, sgn,
        Complex.mul_re, Complex.mul_im]

/-- All signed markings use the original rho; the cut permutation is derived internally. -/
theorem prescribed_ceiling_reflect (s a b : Bool) (m : torSurf) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (reflectSurf a b m)) : ℝ × ℂ) =
      physicalReflect a b
        (windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ)) := by
  rw [rhoSurf_reflect, floorSurfHomeo_symm_reflect, windowR_reflect]

theorem physicalReflect_target_iff (s a b : Bool) (z : ℝ × ℂ) :
    physicalReflect a b z ∈ targetWindowCoord s ↔ z ∈ targetWindowCoord s := by
  rw [targetWindowCoord_iff_two_grooves, targetWindowCoord_iff_two_grooves]
  cases a <;> cases b <;>
    simp [physicalReflect, norm_refl, archARadius, archBRadius, refl_re, refl_im, sgn]

theorem physicalReflect_positive_quadrant_iff (a b : Bool) (z : ℝ × ℂ) :
    physicalReflect a b z ∈ quadrant a b ↔ z ∈ quadrant false false := by
  cases a <;> cases b <;> simp [physicalReflect, quadrant, refl_re, refl_im, sgn]

theorem physicalReflect_positive_cell_iff (s a b : Bool) (z : ℝ × ℂ) :
    physicalReflect a b z ∈ cell s a b ↔ z ∈ cell s false false := by
  change (_ ∈ targetWindowCoord s ∧ _ ∈ quadrant a b) ↔ _
  rw [physicalReflect_target_iff, physicalReflect_positive_quadrant_iff]
  rfl

/-- All four literal cells, with the actual coordinate reflection and inverse. -/
def signedCellHomeomorph (s a b : Bool) : cell s false false ≃ₜ cell s a b where
  toFun z := ⟨physicalReflect a b z, (physicalReflect_positive_cell_iff s a b z).mpr z.property⟩
  invFun z := ⟨physicalReflect a b z, (physicalReflect_positive_cell_iff s a b (physicalReflect a b z)).mp
    (by simpa only [physicalReflect_involutive] using z.property)⟩
  left_inv z := by apply Subtype.ext; exact physicalReflect_involutive a b z
  right_inv z := by apply Subtype.ext; exact physicalReflect_involutive a b z
  continuous_toFun := ((continuous_physicalReflect a b).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_physicalReflect a b).comp continuous_subtype_val).subtype_mk _

theorem reflectSurf_floorDomain_iff (s a b : Bool) (m : torSurf) :
    reflectSurf a b m ∈ floorDomain s a b ↔ m ∈ floorDomain s false false := by
  change ((floorSurfHomeo (xor s true)).symm (reflectSurf a b m) : ℝ × ℂ) ∈ quadrant a b ↔ _
  rw [floorSurfHomeo_symm_reflect, physicalReflect_positive_quadrant_iff]
  rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
