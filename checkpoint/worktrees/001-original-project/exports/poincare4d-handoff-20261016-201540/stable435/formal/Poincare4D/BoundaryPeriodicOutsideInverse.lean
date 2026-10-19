import Poincare4D.BoundaryPeriodicOutside
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Actual local inverses of the concrete outside Bezier base at every central
point, including the two port endpoints. The four actual partial derivatives
and their proved nonzero Jacobian produce the invertible Frechet derivative;
local injectivity is a consequence of the inverse function theorem.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.BoundaryPeriodicOutsideInverse

open GlobalSelfPlumbing BoundaryPeriodicOutside

abbrev PlanarSource := ℝ × ℝ

def planarMap (p : PlanarSource) : Plane := gamma p.1 p.2

def planarDerivative (t : ℝ) : PlanarSource →L[ℝ] Plane :=
  fderiv ℝ planarMap (t, 0)

theorem hasFDerivAt_planarMap (t : ℝ) :
    HasFDerivAt planarMap (planarDerivative t) (t, 0) :=
  (contDiff_gamma.differentiable (by simp) (t, 0)).hasFDerivAt

theorem hasStrictFDerivAt_planarMap (t : ℝ) :
    HasStrictFDerivAt planarMap (planarDerivative t) (t, 0) :=
  contDiff_gamma.hasStrictFDerivAt (by simp)

theorem planarDerivative_first (t : ℝ) :
    (planarDerivative t (1, 0)).re = -12*hump t ∧
      (planarDerivative t (1, 0)).im = 3*portRadius*(1-2*t) := by
  have h := (hasFDerivAt_planarMap t).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).unique (hasDerivAt_core_x t),
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).unique (hasDerivAt_core_y t)⟩

theorem planarDerivative_second (t : ℝ) :
    (planarDerivative t (0, 1)).re = -(1-2*t)*(portRadius+5*portRadius*hump t)/2 ∧
      (planarDerivative t (0, 1)).im = -4*(hump t)^2 := by
  have h := (hasFDerivAt_planarMap t).comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).unique (hasDerivAt_transverse_x t),
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).unique (hasDerivAt_transverse_y t)⟩

theorem injective_planarDerivative {t : ℝ} (ht : t ∈ Icc 0 1) :
    Function.Injective (planarDerivative t) := by
  have hdet : coreJacobian t ≠ 0 := (coreJacobian_pos ht).ne'
  have hker (p : PlanarSource) (hp : planarDerivative t p = 0) : p = 0 := by
    have he : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    rw [he, map_add, map_smul, map_smul] at hp
    have hx := congrArg Complex.re hp
    have hy := congrArg Complex.im hp
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.zero_re, Complex.zero_im, smul_eq_mul] at hx hy
    rw [(planarDerivative_first t).1, (planarDerivative_second t).1] at hx
    rw [(planarDerivative_first t).2, (planarDerivative_second t).2] at hy
    have h1 : coreJacobian t * p.1 = 0 := by
      dsimp [coreJacobian]
      linear_combination (-4*(hump t)^2)*hx -
        (-(1-2*t)*(portRadius+5*portRadius*hump t)/2)*hy
    have h2 : coreJacobian t * p.2 = 0 := by
      dsimp [coreJacobian]
      linear_combination (-12*hump t)*hy - (3*portRadius*(1-2*t))*hx
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hdet) ((mul_eq_zero.mp h2).resolve_left hdet)
  intro p q hpq
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hpq, sub_self]

theorem bijective_planarDerivative {t : ℝ} (ht : t ∈ Icc 0 1) :
    Function.Bijective (planarDerivative t) := by
  have hi := injective_planarDerivative ht
  have hd : Module.finrank ℝ PlanarSource = Module.finrank ℝ Plane := by
    simp [PlanarSource, Complex.finrank_real_complex]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def planarDerivativeEquiv (t : ℝ) (ht : t ∈ Icc 0 1) : PlanarSource ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofBijective (planarDerivative t)
    (LinearMap.ker_eq_bot.mpr (bijective_planarDerivative ht).1)
    (LinearMap.range_eq_top.mpr (bijective_planarDerivative ht).2)

@[simp] theorem planarDerivativeEquiv_apply (t : ℝ) (ht : t ∈ Icc 0 1) (p : PlanarSource) :
    planarDerivativeEquiv t ht p = planarDerivative t p := rfl

def planarLocalChart (t : ℝ) (ht : t ∈ Icc 0 1) : OpenPartialHomeomorph PlanarSource Plane :=
  (hasStrictFDerivAt_planarMap t).toOpenPartialHomeomorph planarMap
    (f' := planarDerivativeEquiv t ht)

@[simp] theorem planarLocalChart_apply (t : ℝ) (ht : t ∈ Icc 0 1) (p : PlanarSource) :
    planarLocalChart t ht p = gamma p.1 p.2 := rfl

theorem center_mem_planarLocalChart_source (t : ℝ) (ht : t ∈ Icc 0 1) :
    (t, 0) ∈ (planarLocalChart t ht).source :=
  (hasStrictFDerivAt_planarMap t).mem_toOpenPartialHomeomorph_source
    (f' := planarDerivativeEquiv t ht)

theorem isOpenEmbedding_planarLocalChart (t : ℝ) (ht : t ∈ Icc 0 1) :
    IsOpenEmbedding (fun p : (planarLocalChart t ht).source => gamma p.1.1 p.1.2) :=
  (planarLocalChart t ht).isOpenEmbedding_restrict

/-- The original actual Bezier map itself is openly embedded on a produced
open neighborhood. This includes the two endpoints of its central arc. -/
theorem exists_planar_openEmbedding (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ U : Set PlanarSource, IsOpen U ∧ (t, 0) ∈ U ∧
      IsOpenEmbedding (fun p : U => gamma p.1.1 p.1.2) :=
  ⟨(planarLocalChart t ht).source, (planarLocalChart t ht).open_source,
    center_mem_planarLocalChart_source t ht, isOpenEmbedding_planarLocalChart t ht⟩


open GlobalPlumbingBoundaryDefs BoundaryPhaseCoordinates

abbrev SpatialSource := PlanarSource × ℝ

def phaseSign (negative : Bool) : ℝ := if negative then -1 else 1

def phaseOffset (negative : Bool) (p : SpatialSource) : ℝ :=
  p.2 + phaseSign negative * p.1.2 * (smoothstep p.1.1 - 1/2)

/-- The actual cubic phase interpolation is a global triangular coordinate
homeomorphism. It has zero longitudinal phase derivative at both port faces. -/
def phaseShear (negative : Bool) : SpatialSource ≃ₜ SpatialSource where
  toFun p := (p.1, phaseOffset negative p)
  invFun p := (p.1, p.2 - phaseSign negative * p.1.2 * (smoothstep p.1.1 - 1/2))
  left_inv p := by apply Prod.ext; rfl; dsimp [phaseOffset]; ring
  right_inv p := by apply Prod.ext; rfl; dsimp [phaseOffset]; ring
  continuous_toFun := by unfold phaseOffset smoothstep; fun_prop
  continuous_invFun := by unfold smoothstep; fun_prop

def planarInteriorDomain (t : ℝ) (ht : t ∈ Icc 0 1) : Set PlanarSource :=
  (planarLocalChart t ht).source ∩ planarMap ⁻¹' BoundaryOutsideFlowbox.baseSet

theorem isOpen_planarInteriorDomain (t : ℝ) (ht : t ∈ Icc 0 1) :
    IsOpen (planarInteriorDomain t ht) :=
  (planarLocalChart t ht).open_source.inter
    (BoundaryOutsideFlowbox.isOpen_baseSet.preimage continuous_gamma)

def planarInteriorMap (t : ℝ) (ht : t ∈ Icc 0 1) :
    planarInteriorDomain t ht → BoundaryOutsideFlowbox.baseSet :=
  fun p => ⟨planarMap p, p.2.2⟩

theorem isOpenEmbedding_planarInteriorMap (t : ℝ) (ht : t ∈ Icc 0 1) :
    IsOpenEmbedding (planarInteriorMap t ht) := by
  have hi : IsOpenEmbedding
      (Set.inclusion inter_subset_left : planarInteriorDomain t ht → (planarLocalChart t ht).source) :=
    .of_comp _ (planarLocalChart t ht).open_source.isOpenEmbedding_subtypeVal
      (isOpen_planarInteriorDomain t ht).isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding (fun p : planarInteriorDomain t ht => planarMap p) :=
    (isOpenEmbedding_planarLocalChart t ht).comp hi
  exact .of_comp _ BoundaryOutsideFlowbox.isOpen_baseSet.isOpenEmbedding_subtypeVal hg

def outsideDomain (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) : Set SpatialSource :=
  phaseShear negative ⁻¹' (planarInteriorDomain t ht ×ˢ Ioo (-Real.pi) Real.pi)

theorem isOpen_outsideDomain (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) :
    IsOpen (outsideDomain negative t ht) :=
  ((isOpen_planarInteriorDomain t ht).prod isOpen_Ioo).preimage (phaseShear negative).continuous

def outsideDomainHomeomorph (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) :
    outsideDomain negative t ht ≃ₜ (planarInteriorDomain t ht × AngleWindow) :=
  ((phaseShear negative).sets rfl).trans (Homeomorph.Set.prod _ _)

def outsideCoordinates (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) :
    outsideDomain negative t ht → BoundaryOutsideFlowbox.Source :=
  Prod.map (planarInteriorMap t ht) (radiusWindow normalRadius (by norm_num) (Real.pi / 2)) ∘
    outsideDomainHomeomorph negative t ht

theorem isOpenEmbedding_outsideCoordinates (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) :
    IsOpenEmbedding (outsideCoordinates negative t ht) :=
  ((isOpenEmbedding_planarInteriorMap t ht).prodMap
    (isOpenEmbedding_radiusWindow normalRadius (by norm_num) (Real.pi / 2))).comp
      (outsideDomainHomeomorph negative t ht).isOpenEmbedding

/-- A real three-dimensional local map into the actual boundary, using the
actual Bezier base and actual cubic-interpolated normal phase. -/
def actualOutsideLocalMap (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) :
    outsideDomain negative t ht → BoundarySpace negative :=
  BoundaryOutsideFlowbox.boundaryChart negative ∘ outsideCoordinates negative t ht

theorem isOpenEmbedding_actualOutsideLocalMap (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) :
    IsOpenEmbedding (actualOutsideLocalMap negative t ht) :=
  (BoundaryOutsideFlowbox.isOpenEmbedding_boundaryChart negative).comp
    (isOpenEmbedding_outsideCoordinates negative t ht)

theorem outsideCoordinates_base (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1)
    (p : outsideDomain negative t ht) :
    ((outsideCoordinates negative t ht p).1 : Plane) = gamma p.1.1.1 p.1.1.2 := rfl

theorem outsideCoordinates_normal (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1)
    (p : outsideDomain negative t ht) :
    ((outsideCoordinates negative t ht p).2 : Plane) =
      normalRadius • (Circle.exp (Real.pi / 2 + phaseOffset negative p.1) : ℂ) := rfl

theorem core_mem_outside_baseSet {t : ℝ} (ht : t ∈ Ioo 0 1) :
    gamma t 0 ∈ BoundaryOutsideFlowbox.baseSet := by
  obtain ⟨δ, hδ, _, hstrict⟩ := exists_uniform_strip_strict
  exact hstrict t ht 0 (by simpa using hδ)

/-- At every interior time, the actual local chart's open domain contains
the prescribed central point. No outside-chart assertion is made at a port. -/
theorem center_mem_outsideDomain (negative : Bool) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    ((t, 0), 0) ∈ outsideDomain negative t ⟨ht.1.le, ht.2.le⟩ := by
  refine ⟨⟨center_mem_planarLocalChart_source t _, core_mem_outside_baseSet ht⟩, ?_⟩
  change phaseOffset negative ((t, 0), 0) ∈ Ioo (-Real.pi) Real.pi
  simp only [phaseOffset, mul_zero, zero_mul, zero_add]
  exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩


theorem actualOutsideLocalMap_val (negative : Bool) (t : ℝ) (ht : t ∈ Icc 0 1)
    (p : outsideDomain negative t ht) :
    (actualOutsideLocalMap negative t ht p : Space negative) =
      outsideInclusion negative (BoundaryOutsideFlowbox.outsideLift (outsideCoordinates negative t ht p)) := rfl

end Poincare4D.BoundaryPeriodicOutsideInverse
