import H2FOrderedBenchmarkR31

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F.SidedCarrier
open B2S H2R5

/-- Exact ambient centre matching forbids reusing a label for two distinct
native critical values. Any chosen positive benchmark has at least two
of each canonical handle index. -/
theorem sided_ordered_requires_two_each_R31 (M : ChosenB3PresentationR31 sidedOrderedStateR31) :
    2 ≤ M.core.canonical.triad.filtration.two ∧ 2 ≤ M.core.canonical.triad.filtration.three := by
  obtain ⟨p,r,s,q,_,hp,hr,hs,hq,hpr,_,hsq⟩ := sided_ordered_state_R31
  constructor
  · by_contra ht
    let a := M.twoLabel p hp
    let b := M.twoLabel r hr
    have he : a = b := Fin.ext (by
      have ha := a.isLt
      have hb := b.isLt
      omega)
    have hpr' : p.val = r.val := (M.two_centre p hp).symm.trans
      ((congrArg (fun j => M.core.canonical.final (M.core.canonical.twoCenter j)) he).trans (M.two_centre r hr))
    exact hpr.ne (congrArg sidedOrderedStateR31.f hpr')
  · by_contra ht
    let a := M.threeLabel s hs
    let b := M.threeLabel q hq
    have he : a = b := Fin.ext (by
      have ha := a.isLt
      have hb := b.isLt
      omega)
    have hsq' : s.val = q.val := (M.three_centre s hs).symm.trans
      ((congrArg (fun j => M.core.canonical.final (M.core.canonical.threeCenter j)) he).trans (M.three_centre q hq))
    exact hsq.ne (congrArg sidedOrderedStateR31.f hsq')

end Poincare4D.H2F.SidedCarrier
