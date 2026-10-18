import ActualOutsidePage

/-! Immediate consumer: gluing the actual outside graph to this complete
local annulus, then pulling the parent page back through the boundary shrink.
The actual quotient and physical port equations are retained. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualLocalPage
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GlobalPlumbingBoundaryLoop Round4ActualOutsidePage

abbrev Annulus := Icc (-gap) gap × Circle

def normalPhase (negative : Bool) (a : Circle) : Circle :=
  Circle.exp (phaseConstant negative)*unitPower negative a

private def physical (negative : Bool) (p : Annulus) : PhysicalBoundary :=
  ⟨(LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane),
    LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)), by
    have h := closed_radii p.1.property
    have h1 : ‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ =
        LocalPlumbingBoundary.firstRadius normalRadius p.1 := by
      rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.1),
        Circle.norm_coe,mul_one]
    have h2 : ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 •
        (normalPhase negative p.2:Plane)‖ = LocalPlumbingBoundary.secondRadius normalRadius p.1 := by
      rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.2.1),
        Circle.norm_coe,mul_one]
    change ((‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ ≤ portRadius ∧
      ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖ ≤ normalRadius) ∨
      (‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ ≤ normalRadius ∧
      ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖ ≤ portRadius)) ∧
      normalRadius ≤ ‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ ∧
      normalRadius ≤ ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖
    rw [h1,h2]
    refine ⟨?_,h.1,h.2.1⟩
    exact h.2.2.2.2.elim (fun he => Or.inr ⟨he.le,h.2.2.2.1⟩)
      (fun he => Or.inl ⟨h.2.2.1,he.le⟩)⟩

private theorem continuous_physical (negative : Bool) : Continuous (physical negative) := by
  apply Continuous.subtype_mk
  cases negative <;>
    unfold normalPhase unitPower phaseConstant LocalPlumbingBoundary.firstRadius
      LocalPlumbingBoundary.secondRadius <;> fun_prop

private theorem physical_norms (negative : Bool) (p : Annulus) :
    ‖(physical negative p:Ambient).1‖ = LocalPlumbingBoundary.firstRadius normalRadius p.1 ∧
      ‖(physical negative p:Ambient).2‖ = LocalPlumbingBoundary.secondRadius normalRadius p.1 := by
  have h := closed_radii p.1.property
  constructor
  · change ‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ = _
    rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.1),
      Circle.norm_coe,mul_one]
  · change ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖ = _
    rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.2.1),
      Circle.norm_coe,mul_one]

/- Immediate consumers: the actual whole-annulus gluing and tube-page equation. -/
def localPage (negative : Bool) : C(Annulus,BoundarySpace negative) :=
  ⟨localBoundaryMap negative ∘ physical negative,
    (continuous_localBoundaryMap negative).comp (continuous_physical negative)⟩

theorem localPage_isClosedEmbedding (negative : Bool) : IsClosedEmbedding (localPage negative) := by
  apply (localPage negative).continuous.isClosedEmbedding
  intro p q he
  have h := injective_localBoundaryMap negative he
  have hn := congrArg (fun x : PhysicalBoundary => ‖(x:Ambient).1‖-‖(x:Ambient).2‖) h
  rw [(physical_norms negative p).1,(physical_norms negative p).2,
    (physical_norms negative q).1,(physical_norms negative q).2,
    LocalPlumbingBoundary.radius_difference,LocalPlumbingBoundary.radius_difference] at hn
  have ht : p.1=q.1 := Subtype.ext hn
  refine Prod.ext ht (Subtype.ext ?_)
  have hc := congrArg (fun x : PhysicalBoundary => (x:Ambient).1) h
  change LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane) =
    LocalPlumbingBoundary.firstRadius normalRadius q.1 • (q.2:Plane) at hc
  rw [ht] at hc
  exact smul_right_injective Plane
    ((by norm_num : (0:ℝ)<normalRadius).trans_le (closed_radii q.1.property).1).ne' hc

/- Immediate consumer: identifying the ENTIRE local real-diameter strip in
this annulus. This is a full physical equation, not a core-circle diagram. -/
theorem local_real_strip (negative : Bool) (t : I) (u : Ioo (-gap) gap) :
    ∃ p : Annulus, localPage negative p = closedArcPoint negative t (u,0) := by
  let c := localCoordinates negative (longitudinal negative t,(u:ℝ),0)
  have hc : c.1 ∈ Icc (-gap) gap := sigma_mem_of_between negative _ _ _
    (longitudinal_mem negative t) (abs_lt.mpr u.property)
  refine ⟨(⟨c.1,hc⟩,Circle.exp c.2.1),?_⟩
  apply congrArg (localBoundaryMap negative)
  apply Subtype.ext
  change (LocalPlumbingBoundary.firstRadius normalRadius c.1 • (Circle.exp c.2.1:Plane),
    LocalPlumbingBoundary.secondRadius normalRadius c.1 •
      (normalPhase negative (Circle.exp c.2.1):Plane)) = polarMap c
  have ha : c.2.2 + epsilon negative*c.2.1 = phaseConstant negative := by
    cases negative <;> dsimp [c,localCoordinates,angleHomeomorph,angleMap,
      liftedBaseHomeomorph,epsilon,phaseConstant] <;> ring
  have hb : normalPhase negative (Circle.exp c.2.1) = Circle.exp c.2.2 := by
    cases negative
    · change Circle.exp Real.pi * (Circle.exp c.2.1)⁻¹ = Circle.exp c.2.2
      rw [← Circle.exp_neg,← Circle.exp_add]
      congr 1
      dsimp [epsilon,phaseConstant] at ha
      linarith
    · change Circle.exp 0 * Circle.exp c.2.1 = Circle.exp c.2.2
      rw [Circle.exp_zero,one_mul]
      congr 1
      dsimp [epsilon,phaseConstant] at ha
      linarith
  rw [hb]
  rfl

end Poincare4D.Round4ActualLocalPage
