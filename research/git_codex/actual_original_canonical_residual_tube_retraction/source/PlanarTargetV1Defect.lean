import PlanarResidualCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval

private def emptyHoles : PlanarHoles 1 Empty where
  finite_index := inferInstance
  outer_pos := by norm_num
  center := Empty.elim
  radius := Empty.elim
  radius_pos := by intro i; exact i.elim
  closed_disjoint := by intro i; exact i.elim
  closed_inside := by intro i; exact i.elim

/-- Actual counterexample to the OLD parsing, not a new mathematical axiom.
The EMPTY-hole unit disk must keep1 fixed, whereas the OLD radial formula gives0. -/
theorem old_planar_target_false : ¬planarStrongCollarTarget := by
  intro h
  obtain ⟨C⟩ := h 1 Empty emptyHoles univ isOpen_univ (subset_univ _)
  have hmem : (1:ℂ)∈planarResidual emptyHoles := by
    simp [planarResidual,emptyHoles]
  have hv := C.retract_value ⟨1,C.residual_in hmem⟩
  have hf := C.retract_fixed ⟨1,hmem⟩
  have he : radialRetraction emptyHoles 1=(0:ℂ) := by
    simp [radialRetraction,outerProjection]
  rw [he] at hv
  have hzero : (0:ℂ)=1 := hv.symm.trans hf
  exact zero_ne_one hzero

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.old_planar_target_false
