import SBA5R4BoundaryCases
import SBA5R4BoundaryLocal
import SBA5R4BoundaryOutside
import SBA5R4BoundaryCone
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead

theorem parentCompatibilityTargetR4_of_boundary_cases
    (hLocal : BoundaryLocalCaseTargetR4) (hOutside : BoundaryOutsideCaseTargetR4)
    (hCone : BoundaryConeCaseTargetR4) : ParentCompatibilityTargetR4 := by
  apply parentCompatibilityTargetR4_of_shape_compat
  · intro n sign k N P hP τ b
    exact rawParentChart_canonical_compat P τ b
  · intro n sign k N P hP τ e he
    apply parent_compat_of_canonical_and_boundary P τ e (shape_good he) (rawParentChart_canonical_compat P τ)
    intro x hx hxe hxb
    rw [rawParentChart_source] at hx
    obtain ⟨q,hq,hqx⟩ := hx
    have hxraw : x ∈ (rawParentChart P τ).source := by rw [rawParentChart_source]; exact ⟨q,hq,hqx⟩
    have hz : q.1.im = 0 := (P.boundary q ⟨hq.1.1,RevPC.parentPiece_im hq.1⟩).mp (by rw [hqx]; exact hxb)
    obtain ⟨q',hq',hmap,him,_,hphase⟩ := normalized_parent_representatives P hq.1
    have heqx : P.G q' = x := hmap.trans hqx
    have hz' : q'.1.im = 0 := him.trans hz
    have hs : P.G q' ∈ (rawParentChart P τ).source := by rw [heqx]; exact hxraw
    have ht : P.G q' ∈ e.source := by rw [heqx]; exact hxe
    change HasCommonBoundaryChart P τ e x
    rcases hphase with hl | ho | ⟨j,hj0,hj1⟩
    · have h := hLocal n sign k N P hP τ e he q' hq' hz' hl.1 hl.2 hs ht
      simpa only [heqx] using h
    · have h := hOutside n sign k N P hP τ e he q' hq' hz' ho.1 ho.2 hs ht
      simpa only [heqx] using h
    · have h := hCone n sign k N P hP τ e he q' j hq' hz' hj0 hj1 hs ht
      simpa only [heqx] using h
end Poincare4D.SBA5.R4
