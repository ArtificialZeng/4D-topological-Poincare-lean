import Poincare4D.GlobalPlumbingBoundaryDefs
import Poincare4D.BoundaryPeriodicFamily

/-! The genuine outside imaginary-axis co-core candidate in the actual one-kink quotient.
The entire closed three-dimensional product, its boundary and its full
quotient preimage are explicit. A cut-open four-ball or Kirby equivalence
is not asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParentKirbyBridge
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingInterior GlobalPlumbingBoundaryDefs

abbrev Cocore := Icc (-3 : ℝ) 3 × closedBall (0 : Plane) normalRadius

def imaginaryPoint (y : ℝ) : Plane := Complex.I * (y : Plane)

theorem norm_imaginaryPoint (y : ℝ) : ‖imaginaryPoint y‖ = |y| := by
  simp [imaginaryPoint, Complex.norm_real, Real.norm_eq_abs]

theorem imaginaryPoint_re (y : ℝ) : (imaginaryPoint y).re = 0 := by
  simp [imaginaryPoint]

theorem imaginaryPoint_im (y : ℝ) : (imaginaryPoint y).im = y := by
  simp [imaginaryPoint]

theorem one_le_dist_center (y : ℝ) (b : Bool) : 1 ≤ dist (imaginaryPoint y) (GlobalSelfPlumbing.center b) := by
  have h := Complex.abs_re_le_norm (imaginaryPoint y - GlobalSelfPlumbing.center b)
  cases b <;> simpa [dist_eq_norm, imaginaryPoint, GlobalSelfPlumbing.center] using h

theorem imaginaryPoint_mem_outside (y : Icc (-3 : ℝ) 3) : imaginaryPoint y ∈ outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · rw [norm_imaginaryPoint, abs_le]
    exact y.property
  · rintro (h | h)
    · exact (not_lt_of_ge ((by norm_num : portRadius ≤ (1:ℝ)).trans
        (one_le_dist_center y false))) (by simpa [GlobalSelfPlumbing.center] using h)
    · exact (not_lt_of_ge ((by norm_num : portRadius ≤ (1:ℝ)).trans
        (one_le_dist_center y true))) (by simpa [GlobalSelfPlumbing.center] using h)

def cocoreOutside : C(Cocore, Outside) where
  toFun p := (⟨imaginaryPoint p.1, imaginaryPoint_mem_outside p.1⟩, p.2)
  continuous_toFun := by unfold imaginaryPoint; fun_prop

theorem cocoreOutside_base (p : Cocore) :
    ((cocoreOutside p).1 : Plane) = imaginaryPoint p.1 := rfl

theorem cocoreOutside_normal (p : Cocore) : (cocoreOutside p).2 = p.2 := rfl

theorem injective_cocoreOutside : Function.Injective cocoreOutside := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    have hi := congrArg (fun x : Outside => ((x.1 : Plane).im)) h
    simpa only [cocoreOutside, coe_mk, imaginaryPoint_im] using hi
  · exact congrArg (fun x : Outside => x.2) h

def cocore (negative : Bool) : C(Cocore, Space negative) :=
  ⟨outsideInclusion negative ∘ cocoreOutside,
    (isClosedEmbedding_outsideInclusion negative).continuous.comp cocoreOutside.continuous⟩

theorem isClosedEmbedding_cocore (negative : Bool) : IsClosedEmbedding (cocore negative) :=
  (cocore negative).continuous.isClosedEmbedding
    ((isClosedEmbedding_outsideInclusion negative).injective.comp injective_cocoreOutside)

def cutSet (negative : Bool) : Set (Space negative) := range (cocore negative)

theorem isClosed_cutSet (negative : Bool) : IsClosed (cutSet negative) :=
  (isClosedEmbedding_cocore negative).isClosed_range

theorem range_cocoreOutside : range cocoreOutside = {p : Outside | (p.1 : Plane).re = 0} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact imaginaryPoint_re _
  · intro hp
    change (p.1 : Plane).re = 0 at hp
    have hnorm : ‖(p.1 : Plane)‖ ≤ 3 := mem_closedBall_zero_iff.mp p.1.property.1
    have him : |(p.1 : Plane).im| ≤ 3 := (Complex.abs_im_le_norm _).trans hnorm
    refine ⟨(⟨(p.1 : Plane).im, abs_le.mp him⟩, p.2), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Complex.ext <;> simp [cocoreOutside, imaginaryPoint, hp]
    · rfl

theorem outsideInclusion_mem_cutSet_iff (negative : Bool) (p : Outside) :
    outsideInclusion negative p ∈ cutSet negative ↔ (p.1 : Plane).re = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have h := (isClosedEmbedding_outsideInclusion negative).injective hq
    rw [← h]
    exact imaginaryPoint_re _
  · intro hp
    have hp' : p ∈ range cocoreOutside := by rw [range_cocoreOutside]; exact hp
    obtain ⟨q,hq⟩ := hp'
    exact ⟨q,congrArg (outsideInclusion negative) hq⟩

theorem outsidePort_re_ne_zero (a : Ports) : ((outsidePorts a).1 : Plane).re ≠ 0 := by
  have hz := Complex.abs_re_le_norm (a.2.1 : Plane)
  rw [mem_sphere_zero_iff_norm.mp a.2.1.property] at hz
  intro h
  change (GlobalSelfPlumbing.center a.1 + (a.2.1 : Plane)).re = 0 at h
  rcases a with ⟨b,z,w⟩
  cases b <;> norm_num [GlobalSelfPlumbing.center] at h <;>
    norm_num [portRadius, abs_le] at hz <;> linarith

theorem localInclusion_not_mem_cutSet (negative : Bool) (p : LocalPatch negative) :
    localInclusion negative p ∉ cutSet negative := by
  rintro ⟨q,hq⟩
  obtain ⟨a,_,ha⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts
    injective_outsidePorts p (cocoreOutside q)).mp hq.symm
  exact outsidePort_re_ne_zero a (by rw [ha]; exact imaginaryPoint_re _)

/-- The complete saturated preimage; the co-core meets none of the local
plumbing piece or any attaching port. -/
theorem preimage_cutSet (negative : Bool) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹' cutSet negative =
      Sum.inr '' {p : Outside | (p.1 : Plane).re = 0} := by
  ext p
  cases p with
  | inl p =>
    change localInclusion negative p ∈ cutSet negative ↔
      Sum.inl p ∈ Sum.inr '' {p : Outside | (p.1 : Plane).re = 0}
    simp [localInclusion_not_mem_cutSet negative p]
  | inr p =>
    change outsideInclusion negative p ∈ cutSet negative ↔
      Sum.inr p ∈ Sum.inr '' {p : Outside | (p.1 : Plane).re = 0}
    simpa using outsideInclusion_mem_cutSet_iff negative p

/-- The full relative boundary of the actual co-core product. -/
theorem cocore_mem_boundary_iff (negative : Bool) (p : Cocore) :
    cocore negative p ∈ boundarySet negative ↔
      (p.1 : ℝ) = -3 ∨ (p.1 : ℝ) = 3 ∨ ‖(p.2 : Plane)‖ = normalRadius := by
  rw [cocore, coe_mk, Function.comp_apply, GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
  change ¬ (‖imaginaryPoint p.1‖ < 3 ∧ ‖(p.2 : Plane)‖ < normalRadius) ↔ _
  rw [norm_imaginaryPoint]
  have hy := p.1.property
  have hw := mem_closedBall_zero_iff.mp p.2.property
  constructor
  · intro h
    by_cases hr : ‖(p.2 : Plane)‖ = normalRadius
    · exact Or.inr (Or.inr hr)
    have hwr : ‖(p.2 : Plane)‖ < normalRadius := lt_of_le_of_ne hw hr
    have hy3 : 3 ≤ |(p.1 : ℝ)| := le_of_not_gt (fun ht => h ⟨ht,hwr⟩)
    rcases le_total 0 (p.1 : ℝ) with hp | hp
    · rw [abs_of_nonneg hp] at hy3
      exact Or.inr (Or.inl (by linarith [hy.2]))
    · rw [abs_of_nonpos hp] at hy3
      exact Or.inl (by linarith [hy.1])
  · rintro (h | h | h) ⟨hy3,hw3⟩
    · rw [h] at hy3; norm_num at hy3
    · rw [h] at hy3; norm_num at hy3
    · exact (ne_of_lt hw3) h

end Poincare4D.ActualParentKirbyBridge
