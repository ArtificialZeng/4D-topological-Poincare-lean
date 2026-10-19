import Poincare4D.ExplicitKinkCore
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
Actual differential verification for the explicit double-point core. The
polynomial derivative is computed, its restriction to the sphere tangent plane
is proved injective, and the manifold immersion criterion is applied. These
are proved properties of the actual map, not constructor fields of a handle.
-/

noncomputable section

namespace Poincare4D.ExplicitKinkCore

open Set Metric Topology Manifold
open scoped ContDiff Manifold InnerProductSpace

theorem polynomial_fderiv_apply (s : ℝ) (x v : E3) :
    fderiv ℝ (polynomial s) x v =
      WithLp.toLp 2 ![v 0, v 1, v 0 * x 2 + x 0 * v 2,
        s * v 1 * x 2 + s * x 1 * v 2] := by
  have hd : HasFDerivAt (polynomial s) (fderiv ℝ (polynomial s) x) x :=
    ((polynomial_contDiff s).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hi (i : Fin 3) : HasFDerivAt (𝕜 := ℝ) (fun y : E3 => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    PiLp.hasFDerivAt_apply 2 x i
  have ho (i : Fin 4) : HasFDerivAt (𝕜 := ℝ) (fun y : E4 => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) (polynomial s x) :=
    PiLp.hasFDerivAt_apply 2 (polynomial s x) i
  have h0 := ((ho 0).comp x hd).unique (hi 0)
  have h1 := ((ho 1).comp x hd).unique (hi 1)
  have h2 := ((ho 2).comp x hd).unique
    ((hi 0).mul (hi 2))
  have h3 := ((ho 3).comp x hd).unique
    (((hi 1).const_mul s).mul (hi 2))
  have hc0 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h0
  have hc1 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h1
  have hc2 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h2
  have hc3 := congrArg (fun L : E3 →L[ℝ] ℝ => L v) h3
  ext i
  fin_cases i
  · simpa using hc0
  · simpa using hc1
  · simpa [add_comm, mul_comm] using hc2
  · simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using hc3

/-- The ambient differential has no kernel in the actual sphere tangent
plane, stated first in explicit coordinates. -/
theorem polynomial_tangent_kernel_eq_zero (s : ℝ) (hs : s ≠ 0)
    (x : S2) (v : E3)
    (htangent : x.1 0 * v 0 + x.1 1 * v 1 + x.1 2 * v 2 = 0)
    (hzero : fderiv ℝ (polynomial s) x.1 v = 0) : v = 0 := by
  have hvector := (polynomial_fderiv_apply s x.1 v).symm.trans hzero
  have h0 := congrArg (fun y : E4 => y 0) hvector
  have h1 := congrArg (fun y : E4 => y 1) hvector
  have h2 := congrArg (fun y : E4 => y 2) hvector
  have h3 := congrArg (fun y : E4 => y 3) hvector
  change v 0 = 0 at h0
  change v 1 = 0 at h1
  change v 0 * x.1 2 + x.1 0 * v 2 = 0 at h2
  change s * v 1 * x.1 2 + s * x.1 1 * v 2 = 0 at h3
  have h20 : x.1 0 * v 2 = 0 := by simpa only [h0, zero_mul, zero_add] using h2
  have h21 : x.1 1 * v 2 = 0 := by
    have h : s * (x.1 1 * v 2) = 0 := by
      simpa only [h1, mul_zero, zero_mul, zero_add, mul_assoc] using h3
    exact (mul_eq_zero.mp h).resolve_left hs
  have h22 : x.1 2 * v 2 = 0 := by simpa only [h0, h1, mul_zero, zero_add] using htangent
  have hv2 : v 2 = 0 := by
    by_contra hv2
    have hx0 := (mul_eq_zero.mp h20).resolve_right hv2
    have hx1 := (mul_eq_zero.mp h21).resolve_right hv2
    have hx2 := (mul_eq_zero.mp h22).resolve_right hv2
    have hxzero : x.1 = 0 := by ext i; fin_cases i <;> assumption
    have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    simp only [hxzero, norm_zero, zero_ne_one] at hn
  ext i
  fin_cases i <;> assumption

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

theorem core_contMDiff (s : ℝ) : ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ (core s) :=
  (polynomial_contDiff s).contMDiff.comp contMDiff_coe_sphere

def inclusionDerivative (x : S2) : TangentSpace (𝓡 2) x →L[ℝ] E3 :=
  mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x

def coreDerivative (s : ℝ) (x : S2) : TangentSpace (𝓡 2) x →L[ℝ] E4 :=
  mvfderiv (𝓡 2) (core s) x

theorem coreDerivative_apply (s : ℝ) (x : S2) (v : TangentSpace (𝓡 2) x) :
    coreDerivative s x v = fderiv ℝ (polynomial s) x.1 (inclusionDerivative x v) := by
  have hco : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere
  change mvfderiv (𝓡 2) (polynomial s ∘ (Subtype.val : S2 → E3)) x v =
    fderiv ℝ (polynomial s) x.1 (mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x v)
  rw [mvfderiv_comp_apply x
    ((polynomial_contDiff s).contMDiff.mdifferentiableAt (by simp))
    (hco.mdifferentiableAt (by simp)) v, mvfderiv_eq_fderiv]
  rfl

/-- Injectivity is proved on the actual manifold tangent space, using the
proved range of the sphere inclusion derivative and the computed polynomial. -/
theorem coreDerivative_injective (s : ℝ) (hs : s ≠ 0) (x : S2) :
    Function.Injective (coreDerivative s x) := by
  have hker (v : TangentSpace (𝓡 2) x) (hv : coreDerivative s x v = 0) : v = 0 := by
    have hw : inclusionDerivative x v ∈ (ℝ ∙ x.1)ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 2) x]
      exact ⟨v, rfl⟩
    have hinter := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    have htangent : x.1 0 * (inclusionDerivative x v) 0 +
        x.1 1 * (inclusionDerivative x v) 1 + x.1 2 * (inclusionDerivative x v) 2 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_succ, real_inner_comm, add_assoc, mul_comm] using hinter
    have hz := polynomial_tangent_kernel_eq_zero s hs x (inclusionDerivative x v)
      htangent ((coreDerivative_apply s x v).symm.trans hv)
    exact (injective_mvfderiv_subtypeVal_sphere (n := 2) x)
      (by simpa only [inclusionDerivative, map_zero] using hz)
  intro v w hvw
  have hz : coreDerivative s x (v - w) = 0 := by simp only [map_sub, hvw, sub_self]
  exact sub_eq_zero.mp (hker (v - w) hz)

/-- The global sphere core is an actual smooth immersion; its one double
fiber was established separately in `core_eq_iff`. -/
theorem core_isImmersionAt (s : ℝ) (hs : s ≠ 0) (x : S2) :
    IsImmersionAt (𝓡 2) 𝓘(ℝ, E4) ∞ (core s) x := by
  apply DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by simp) (core_contMDiff s) x
  exact coreDerivative_injective s hs x

/-- The actual sphere inclusion derivative lifts each first-two-coordinate
vector at the north pole. -/
theorem exists_north_tangent_lift (a b : ℝ) :
    ∃ v : TangentSpace (𝓡 2) north,
      inclusionDerivative north v = WithLp.toLp 2 ![a, b, 0] := by
  have hmem : (WithLp.toLp 2 ![a, b, (0 : ℝ)] : E3) ∈ (ℝ ∙ north.1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [north, PiLp.inner_apply]
  rw [← range_mvfderiv_subtypeVal (n := 2) north] at hmem
  exact hmem

/-- The analogous lift at the other actual double-point preimage. -/
theorem exists_south_tangent_lift (a b : ℝ) :
    ∃ v : TangentSpace (𝓡 2) south,
      inclusionDerivative south v = WithLp.toLp 2 ![a, b, 0] := by
  have hmem : (WithLp.toLp 2 ![a, b, (0 : ℝ)] : E3) ∈ (ℝ ∙ south.1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [south, PiLp.inner_apply]
  rw [← range_mvfderiv_subtypeVal (n := 2) south] at hmem
  exact hmem

/-- The two genuine manifold tangent maps at the unique double fiber are
transverse. The required tangent vectors are explicitly lifted from the
computed north/south inclusion planes and solve the four coordinate equations. -/
theorem core_double_point_transverse (s : ℝ) (hs : s ≠ 0) :
    Function.Surjective ((coreDerivative s north).coprod (-(coreDerivative s south))) := by
  intro y
  obtain ⟨u, hu⟩ := exists_north_tangent_lift
    ((y 0 + y 2) / 2) ((y 1 + y 3 / s) / 2)
  obtain ⟨v, hv⟩ := exists_south_tangent_lift
    ((y 2 - y 0) / 2) ((y 3 / s - y 1) / 2)
  refine ⟨(u, v), ?_⟩
  change coreDerivative s north u - coreDerivative s south v = y
  rw [coreDerivative_apply, coreDerivative_apply, hu, hv,
    polynomial_fderiv_apply, polynomial_fderiv_apply]
  ext i
  fin_cases i <;> simp [north, south] <;> field_simp [hs] <;> ring

end Poincare4D.ExplicitKinkCore
