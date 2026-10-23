import OutsideSheetMain
import ConcaveCoverage

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteBoundaryRegularCover
open Set Metric Topology GlobalSelfPlumbing
variable {n : ℕ}

/-- These are the literal already-proved regular charts on the original finite
quotient; the only remaining alternative is an original closed port. -/
def Covered (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign) : Prop :=
  (∃ (k : Fin n) (c d : ℝ) (p : ActualFiniteConcaveCollarPS.domain),
    ActualFiniteConcaveCollarPS.chart sign k c d p = x) ∨
  (∃ (b : Bool) (c : ℝ) (p : ActualFiniteOutsideSheetPS.domain n b),
    ActualFiniteOutsideSheetPS.chart sign b c p = x) ∨
  (∃ (c d : ℝ) (p : ActualFiniteOuterCornerPS.domain),
    ActualFiniteOuterCornerPS.chart sign c d p = x) ∨
  (∃ a : FiniteKinkPorts.Trace n, ‖(a.2.2:ℂ)‖ = normalRadius ∧
    FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort a) = x)

theorem base_dist_ge (q : FiniteKinkPorts.Outside n) (a : FiniteKinkPorts.Label n) :
    portRadius ≤ dist (q.1:ℂ) (FiniteKinkPorts.center a) := by
  by_contra h
  have hlt := lt_of_not_ge h
  exact q.1.property.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr hlt⟩)

theorem outside_covered (sign : Fin n → Bool) (q : FiniteKinkPorts.Outside n)
    (hq : FiniteKinkPlumbing.outsideInclusion sign q ∈ FiniteKinkBoundary.boundarySet sign) :
    Covered sign (FiniteKinkPlumbing.outsideInclusion sign q) := by
  have hb := (FiniteKinkBoundary.outsideBoundary_iff q).mp
    ((FiniteKinkBoundary.outsideInclusion_mem_iff sign q).mp hq)
  by_cases hbase : ‖(q.1:ℂ)‖ = FiniteKinkPorts.outerRadius n
  · by_cases hn : ‖(q.2:ℂ)‖ < normalRadius
    · obtain ⟨c,p,hp,_⟩ := ActualFiniteOutsideSheetPS.sheet_coverage sign true q ⟨hbase,hn⟩
      exact Or.inr (Or.inl ⟨true,c,p,hp⟩)
    · have hn' : ‖(q.2:ℂ)‖ = normalRadius :=
        le_antisymm (mem_closedBall_zero_iff.mp q.2.property) (le_of_not_gt hn)
      obtain ⟨c,d,hcd⟩ := ActualFiniteOuterCornerPS.every_original_outer_rim_point sign
        ⟨q.1.val,mem_sphere_zero_iff_norm.mpr hbase⟩ ⟨q.2.val,mem_sphere_zero_iff_norm.mpr hn'⟩
      exact Or.inr (Or.inr (Or.inl ⟨c,d,ActualFiniteOuterCornerPS.center,hcd⟩))
  · have hn : ‖(q.2:ℂ)‖ = normalRadius := hb.resolve_left hbase
    have hlt : ‖(q.1:ℂ)‖ < FiniteKinkPorts.outerRadius n :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.property.1) hbase
    by_cases hports : ∀ a : FiniteKinkPorts.Label n, portRadius < dist (q.1:ℂ) (FiniteKinkPorts.center a)
    · obtain ⟨c,p,hp,_⟩ := ActualFiniteOutsideSheetPS.sheet_coverage sign false q ⟨⟨hlt,hports⟩,hn⟩
      exact Or.inr (Or.inl ⟨false,c,p,hp⟩)
    · push Not at hports
      obtain ⟨a,ha⟩ := hports
      have he : dist (q.1:ℂ) (FiniteKinkPorts.center a) = portRadius := le_antisymm ha (base_dist_ge q a)
      let z : sphere (0:ℂ) portRadius := ⟨q.1.val-FiniteKinkPorts.center a,
        mem_sphere_zero_iff_norm.mpr (by simpa [dist_eq_norm] using he)⟩
      let port : FiniteKinkPorts.Trace n := ⟨a,z,q.2⟩
      refine Or.inr (Or.inr (Or.inr ⟨port,hn,?_⟩))
      apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
      refine Prod.ext (Subtype.ext ?_) rfl
      simp [FiniteKinkPorts.outsidePort,port,z]

/-- Every original physical boundary point belongs to one of the existing
regular chart images or the exact closed-port locus, with no missing-region input. -/
theorem every_original_boundary_point (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign)
    (hx : x ∈ FiniteKinkBoundary.boundarySet sign) : Covered sign x := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl q =>
      rcases q with ⟨k,q⟩
      rcases ActualConcaveCollarCoverage.complete_local_boundary_cover n sign k q hx with h | h
      · obtain ⟨c,d,p,hp,_⟩ := h
        exact Or.inl ⟨k,c,d,p,hp⟩
      · obtain ⟨b,a,hn,he⟩ := h
        refine Or.inr (Or.inr (Or.inr ⟨⟨(k,b),a⟩,hn,?_⟩))
        exact (FiniteKinkPlumbing.port_coherence sign ⟨(k,b),a⟩).symm.trans
          (congrArg (FiniteKinkPlumbing.localInclusion sign k) he)
    | inr q => exact outside_covered sign q hx

end Poincare4D.ActualFiniteBoundaryRegularCover
