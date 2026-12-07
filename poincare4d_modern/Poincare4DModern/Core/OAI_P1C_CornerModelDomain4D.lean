import OAI.DifferentialTopology.Handles.PuncturedDomain
import OAI.DifferentialTopology.Handles.DualSheets
import OAI.DifferentialTopology.Handles.DiskSystems

/-! The standard open corner domain, obtained by deleting two nonnegative
real coordinate rays. The complement has disk extensions of all loops by
the codimension-three avoidance theorem. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff

/-- The two closed coordinate rays bounding the positive real quadrant. -/
def p1cCornerRays : Set complexTwoSpace :=
  {z | z.2 = 0 ∧ z.1.im = 0 ∧ 0 ≤ z.1.re} ∪
    {z | z.1 = 0 ∧ z.2.im = 0 ∧ 0 ≤ z.2.re}

/-- The complement of the two rays is the standard model ambient region. -/
def p1cCornerRegion : Set complexTwoSpace := p1cCornerRaysᶜ

theorem p1cCornerRays_isClosed : IsClosed p1cCornerRays := by
  have h₁ : IsClosed {z : complexTwoSpace | z.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  have h₂ : IsClosed {z : complexTwoSpace | z.1.im = 0} :=
    isClosed_eq (Complex.continuous_im.comp continuous_fst) continuous_const
  have h₃ : IsClosed {z : complexTwoSpace | 0 ≤ z.1.re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_fst)
  have h₄ : IsClosed {z : complexTwoSpace | z.1 = 0} :=
    isClosed_eq continuous_fst continuous_const
  have h₅ : IsClosed {z : complexTwoSpace | z.2.im = 0} :=
    isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const
  have h₆ : IsClosed {z : complexTwoSpace | 0 ≤ z.2.re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)
  exact (h₁.inter (h₂.inter h₃)).union (h₄.inter (h₅.inter h₆))

theorem p1cCornerRegion_isOpen : IsOpen p1cCornerRegion :=
  p1cCornerRays_isClosed.isOpen_compl

theorem p1cCornerRays_countablyParametrized :
    CountablyParametrized 1 p1cCornerRays := by
  unfold p1cCornerRays
  apply CountablyParametrized.union
  · refine (countablyParametrized_source (n := 1) (R := (univ : Set ℝ))
      (fun t => ((t : ℂ), (0 : ℂ))) (by fun_prop)
      (by intro t _; simp [localDim_eq_finrank])).subset ?_
    intro z hz
    refine ⟨z.1.re, trivial, Prod.ext ?_ hz.1.symm⟩
    exact Complex.ext (by simp) (by simp [hz.2.1])
  · refine (countablyParametrized_source (n := 1) (R := (univ : Set ℝ))
      (fun t => ((0 : ℂ), (t : ℂ))) (by fun_prop)
      (by intro t _; simp [localDim_eq_finrank])).subset ?_
    intro z hz
    refine ⟨z.2.re, trivial, Prod.ext hz.1.symm ?_⟩
    exact Complex.ext (by simp) (by simp [hz.2.1])

private theorem p1c_corner_ambient_fill :
    SphereExtensionProperty complexTwoSpace 2 := by
  intro f hf
  refine HasDiskExtension.edges ?_ (HasDiskExtension.const (0 : complexTwoSpace))
  refine homotopicOn_of_unitInterval
    (a := fun p : timeParameter × unitEuclideanSphere 2 => (1 - p.1.val) • f p.2)
    ?_ ?_ ?_
  · fun_prop
  · intro x
    simp
  · intro x
    simp

theorem p1cCornerRegion_inessential :
    InessentialIn p1cCornerRegion p1cCornerRegion := by
  apply inessential_iff_fill.mpr
  exact p1c_corner_ambient_fill.extend_in_complement
    p1cCornerRays_countablyParametrized p1cCornerRays_isClosed
    dimension_complexTwoSpace (by decide)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1cCornerRays_isClosed
#print axioms Poincare4DModern.Core.p1cCornerRegion_isOpen
#print axioms Poincare4DModern.Core.p1cCornerRays_countablyParametrized
#print axioms Poincare4DModern.Core.p1cCornerRegion_inessential
