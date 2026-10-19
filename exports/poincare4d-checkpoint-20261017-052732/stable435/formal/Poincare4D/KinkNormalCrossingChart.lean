import Poincare4D.ExplicitKinkDifferential
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
An explicit smooth ambient crossing chart for the actual polynomial sphere
immersion. The positive square root is used only on its strict open domain.
Both the map and its inverse are explicit; on the two coordinate axes they
are exactly the actual northern and southern hemisphere branches.
-/

noncomputable section

namespace Poincare4D.KinkNormalCrossingChart

open Set Metric Topology Manifold
open scoped ContDiff Manifold
open ExplicitKinkCore

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def radiusSq (u : E2) : ℝ := (u 0) ^ 2 + (u 1) ^ 2
def height (u : E2) : ℝ := Real.sqrt (1 - radiusSq u)
def planeDomain : Set E2 := {u | radiusSq u < 1}
def base (y : E4) : E2 := WithLp.toLp 2 ![y 0, y 1]
def source : Set (E2 × E2) := {p | p.1 + p.2 ∈ planeDomain}
def target : Set E4 := {y | base y ∈ planeDomain}

theorem radiusSq_contDiff : ContDiff ℝ ∞ radiusSq :=
  ((contDiff_piLp_apply 2).pow 2).add ((contDiff_piLp_apply 2).pow 2)

theorem base_contDiff : ContDiff ℝ ∞ base := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> exact contDiff_piLp_apply 2

theorem isOpen_planeDomain : IsOpen planeDomain :=
  isOpen_lt radiusSq_contDiff.continuous continuous_const

theorem isOpen_source : IsOpen source :=
  isOpen_planeDomain.preimage (continuous_fst.add continuous_snd)

theorem isOpen_target : IsOpen target := isOpen_planeDomain.preimage base_contDiff.continuous

theorem height_pos {u : E2} (hu : u ∈ planeDomain) : 0 < height u :=
  Real.sqrt_pos.mpr (sub_pos.mpr hu)

theorem height_sq {u : E2} (hu : u ∈ planeDomain) : height u ^ 2 = 1 - radiusSq u :=
  Real.sq_sqrt (sub_nonneg.mpr hu.le)

theorem height_contDiffOn : ContDiffOn ℝ ∞ height planeDomain :=
  (contDiff_const.sub radiusSq_contDiff).contDiffOn.sqrt
    (fun _ hu => ne_of_gt (sub_pos.mpr hu))

/-- The actual simultaneous crossing chart. Its source is open and contains
the origin; its axes use the exact hemisphere height, not tangent planes. -/
def crossingMap (s : ℝ) (p : E2 × E2) : E4 :=
  WithLp.toLp 2 ![(p.1 + p.2) 0, (p.1 + p.2) 1,
    height (p.1 + p.2) * (p.1 0 - p.2 0),
    s * height (p.1 + p.2) * (p.1 1 - p.2 1)]

def crossingInverse (s : ℝ) (y : E4) : E2 × E2 :=
  (WithLp.toLp 2 ![(y 0 + y 2 / height (base y)) / 2,
      (y 1 + y 3 / (s * height (base y))) / 2],
    WithLp.toLp 2 ![(y 0 - y 2 / height (base y)) / 2,
      (y 1 - y 3 / (s * height (base y))) / 2])

@[simp] theorem base_zero_coord (y : E4) : base y 0 = y 0 := rfl
@[simp] theorem base_one_coord (y : E4) : base y 1 = y 1 := rfl
@[simp] theorem crossingMap_zero_coord (s : ℝ) (p : E2 × E2) :
    crossingMap s p 0 = (p.1 + p.2) 0 := rfl
@[simp] theorem crossingMap_one_coord (s : ℝ) (p : E2 × E2) :
    crossingMap s p 1 = (p.1 + p.2) 1 := rfl
@[simp] theorem crossingMap_two_coord (s : ℝ) (p : E2 × E2) :
    crossingMap s p 2 = height (p.1 + p.2) * (p.1 0 - p.2 0) := rfl
@[simp] theorem crossingMap_three_coord (s : ℝ) (p : E2 × E2) :
    crossingMap s p 3 = s * height (p.1 + p.2) * (p.1 1 - p.2 1) := rfl

@[simp] theorem base_crossingMap (s : ℝ) (p : E2 × E2) :
    base (crossingMap s p) = p.1 + p.2 := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem sum_crossingInverse (s : ℝ) (y : E4) :
    (crossingInverse s y).1 + (crossingInverse s y).2 = base y := by
  ext i
  fin_cases i <;> simp [crossingInverse, base] <;> ring

theorem crossing_left_inv (s : ℝ) (hs : s ≠ 0) {p : E2 × E2} (hp : p ∈ source) :
    crossingInverse s (crossingMap s p) = p := by
  have hh : height (p.1 + p.2) ≠ 0 := ne_of_gt (height_pos hp)
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [crossingInverse, hh, hs]

theorem crossing_right_inv (s : ℝ) (hs : s ≠ 0) {y : E4} (hy : y ∈ target) :
    crossingMap s (crossingInverse s y) = y := by
  have hh : height (base y) ≠ 0 := ne_of_gt (height_pos hy)
  ext i
  fin_cases i
  · exact congrArg (fun u : E2 => u 0) (sum_crossingInverse s y)
  · exact congrArg (fun u : E2 => u 1) (sum_crossingInverse s y)
  · change crossingMap s (crossingInverse s y) 2 = y 2
    rw [crossingMap_two_coord, sum_crossingInverse]
    change height (base y) * ((y 0 + y 2 / height (base y)) / 2 -
      (y 0 - y 2 / height (base y)) / 2) = y 2
    field_simp [hh]
    ring
  · change crossingMap s (crossingInverse s y) 3 = y 3
    rw [crossingMap_three_coord, sum_crossingInverse]
    change s * height (base y) * ((y 1 + y 3 / (s * height (base y))) / 2 -
      (y 1 - y 3 / (s * height (base y))) / 2) = y 3
    field_simp [hh, hs]
    ring

theorem crossingMap_contDiffOn (s : ℝ) : ContDiffOn ℝ ∞ (crossingMap s) source := by
  have hH : ContDiffOn ℝ ∞ (fun p : E2 × E2 => height (p.1 + p.2)) source :=
    height_contDiffOn.comp (contDiff_fst.add contDiff_snd).contDiffOn (fun _ hp => hp)
  have hL (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : E2 × E2 => p.1 i) source :=
    ((contDiff_piLp_apply 2).comp contDiff_fst).contDiffOn
  have hR (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : E2 × E2 => p.2 i) source :=
    ((contDiff_piLp_apply 2).comp contDiff_snd).contDiffOn
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact (hL 0).add (hR 0)
  · exact (hL 1).add (hR 1)
  · exact hH.mul ((hL 0).sub (hR 0))
  · exact (contDiffOn_const.mul hH).mul ((hL 1).sub (hR 1))

theorem crossingInverse_contDiffOn (s : ℝ) (hs : s ≠ 0) :
    ContDiffOn ℝ ∞ (crossingInverse s) target := by
  have hH : ContDiffOn ℝ ∞ (fun y : E4 => height (base y)) target :=
    height_contDiffOn.comp base_contDiff.contDiffOn (fun _ hy => hy)
  have hh (y : E4) (hy : y ∈ target) : height (base y) ≠ 0 := ne_of_gt (height_pos hy)
  have hc (i : Fin 4) : ContDiffOn ℝ ∞ (fun y : E4 => y i) target :=
    (contDiff_piLp_apply 2).contDiffOn
  have hp := (hc 2).div hH hh
  have hq := (hc 3).div (contDiffOn_const.mul hH)
    (fun y hy => mul_ne_zero hs (hh y hy))
  apply ContDiffOn.prodMk
  · apply (contDiffOn_piLp 2).mpr
    intro i
    fin_cases i
    · exact ((hc 0).add hp).div_const 2
    · exact ((hc 1).add hq).div_const 2
  · apply (contDiffOn_piLp 2).mpr
    intro i
    fin_cases i
    · exact ((hc 0).sub hp).div_const 2
    · exact ((hc 1).sub hq).div_const 2

/-- An actual smooth partial diffeomorphism, with both explicit inverse
identities and both strict open domains proved. -/
def crossingChart (s : ℝ) (hs : s ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E4) (E2 × E2) E4 ∞ where
  toFun := crossingMap s
  invFun := crossingInverse s
  source := source
  target := target
  map_source' p hp := by change base (crossingMap s p) ∈ planeDomain; rwa [base_crossingMap]
  map_target' y hy := by change _ + _ ∈ planeDomain; rwa [sum_crossingInverse]
  left_inv' _ hp := crossing_left_inv s hs hp
  right_inv' _ hy := crossing_right_inv s hs hy
  open_source := isOpen_source
  open_target := isOpen_target
  contMDiffOn_toFun := (crossingMap_contDiffOn s).contMDiffOn
  contMDiffOn_invFun := (crossingInverse_contDiffOn s hs).contMDiffOn

theorem zero_mem_source : (0 : E2 × E2) ∈ source := by simp [source, planeDomain, radiusSq]
theorem zero_mem_target : (0 : E4) ∈ target := by simp [target, base, planeDomain, radiusSq]

@[simp] theorem crossingMap_zero (s : ℝ) : crossingMap s 0 = 0 := by
  ext i
  fin_cases i <;> simp [crossingMap]

def northVector (u : E2) : E3 := WithLp.toLp 2 ![u 0, u 1, height u]
def southVector (u : E2) : E3 := WithLp.toLp 2 ![u 0, u 1, -height u]

theorem northVector_contDiffOn : ContDiffOn ℝ ∞ northVector planeDomain := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact (contDiff_piLp_apply 2).contDiffOn
  · exact (contDiff_piLp_apply 2).contDiffOn
  · exact height_contDiffOn

theorem southVector_contDiffOn : ContDiffOn ℝ ∞ southVector planeDomain := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact (contDiff_piLp_apply 2).contDiffOn
  · exact (contDiff_piLp_apply 2).contDiffOn
  · exact height_contDiffOn.neg

theorem northVector_mem_sphere {u : E2} (hu : u ∈ planeDomain) : northVector u ∈ sphere (0 : E3) 1 := by
  have hnorm : ‖northVector u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + height u ^ 2 := by
    simpa [Fin.sum_univ_succ, northVector, add_assoc] using
      EuclideanSpace.real_norm_sq_eq (northVector u)
  have hsqrt := height_sq hu
  dsimp [radiusSq] at hsqrt
  apply mem_sphere_zero_iff_norm.mpr
  nlinarith [norm_nonneg (northVector u)]

theorem southVector_mem_sphere {u : E2} (hu : u ∈ planeDomain) : southVector u ∈ sphere (0 : E3) 1 := by
  have hnorm : ‖southVector u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + height u ^ 2 := by
    simpa [Fin.sum_univ_succ, southVector, add_assoc] using
      EuclideanSpace.real_norm_sq_eq (southVector u)
  have hsqrt := height_sq hu
  dsimp [radiusSq] at hsqrt
  apply mem_sphere_zero_iff_norm.mpr
  nlinarith [norm_nonneg (southVector u)]

def northSphere (u : planeDomain) : S2 := ⟨northVector u.1, northVector_mem_sphere u.2⟩
def southSphere (u : planeDomain) : S2 := ⟨southVector u.1, southVector_mem_sphere u.2⟩

theorem northSphere_continuous : Continuous northSphere :=
  northVector_contDiffOn.continuousOn.domRestrict.subtype_mk _

theorem southSphere_continuous : Continuous southSphere :=
  southVector_contDiffOn.continuousOn.domRestrict.subtype_mk _

def spherePlaneProjection (x : S2) : E2 := WithLp.toLp 2 ![x.1 0, x.1 1]

theorem spherePlaneProjection_radius (x : S2) :
    radiusSq (spherePlaneProjection x) + (x.1 2) ^ 2 = 1 := by
  have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  simpa [radiusSq, spherePlaneProjection, Fin.sum_univ_succ, hn, add_assoc] using
    (EuclideanSpace.real_norm_sq_eq x.1).symm

/-- These are the full actual open hemispheres, not merely formal tangent
plane parametrizations. The inverse is projection to the first coordinates. -/
theorem range_northSphere : Set.range northSphere = {x : S2 | 0 < x.1 2} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact height_pos u.2
  · intro hx
    change 0 < x.1 2 at hx
    have hu : spherePlaneProjection x ∈ planeDomain := by
      change radiusSq (spherePlaneProjection x) < 1
      nlinarith [spherePlaneProjection_radius x, sq_pos_of_pos hx]
    have hh : height (spherePlaneProjection x) = x.1 2 := by
      apply (sq_eq_sq₀ (height_pos hu).le hx.le).mp
      rw [height_sq hu]
      linarith [spherePlaneProjection_radius x]
    refine ⟨⟨spherePlaneProjection x, hu⟩, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hh

theorem range_southSphere : Set.range southSphere = {x : S2 | x.1 2 < 0} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact neg_neg_of_pos (height_pos u.2)
  · intro hx
    change x.1 2 < 0 at hx
    have hu : spherePlaneProjection x ∈ planeDomain := by
      change radiusSq (spherePlaneProjection x) < 1
      have hz : 0 < (x.1 2) ^ 2 := sq_pos_of_neg hx
      linarith [spherePlaneProjection_radius x]
    have hh : height (spherePlaneProjection x) = -x.1 2 := by
      apply (sq_eq_sq₀ (height_pos hu).le (neg_pos.mpr hx).le).mp
      rw [height_sq hu, neg_sq]
      linarith [spherePlaneProjection_radius x]
    refine ⟨⟨spherePlaneProjection x, hu⟩, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · change -height (spherePlaneProjection x) = x.1 2
      rw [hh, neg_neg]

theorem crossingMap_north_axis (s : ℝ) (u : planeDomain) :
    crossingMap s (u.1, 0) = core s (northSphere u) := by
  ext i
  fin_cases i <;> simp [crossingMap, core, polynomial, northSphere, northVector] <;> ring

theorem crossingMap_south_axis (s : ℝ) (u : planeDomain) :
    crossingMap s (0, u.1) = core s (southSphere u) := by
  ext i
  fin_cases i <;> simp [crossingMap, core, polynomial, southSphere, southVector] <;> ring

@[simp] theorem base_core (s : ℝ) (x : S2) : base (core s x) = spherePlaneProjection x := by
  ext i
  fin_cases i <;> rfl

/-- Every actual sphere point above the strict base disk belongs to precisely
one of the two hemisphere branches. No other global branch enters this chart. -/
theorem sphere_cap_coverage (x : S2) (hx : spherePlaneProjection x ∈ planeDomain) :
    ∃ u : planeDomain, x = northSphere u ∨ x = southSphere u := by
  have hz : x.1 2 ≠ 0 := by
    intro hz
    have hr := spherePlaneProjection_radius x
    change radiusSq (spherePlaneProjection x) < 1 at hx
    rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at hr
    linarith
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hm : x ∈ Set.range southSphere := by rw [range_southSphere]; exact hneg
    obtain ⟨u, hu⟩ := hm
    exact ⟨u, Or.inr hu.symm⟩
  · have hm : x ∈ Set.range northSphere := by rw [range_northSphere]; exact hpos
    obtain ⟨u, hu⟩ := hm
    exact ⟨u, Or.inl hu.symm⟩

/-- The complete actual global core image in the target cylinder consists
exactly of the two straightened coordinate axes in this ambient chart. -/
theorem core_image_in_target (s : ℝ) :
    Set.range (core s) ∩ target = crossingMap s ''
      ((planeDomain ×ˢ ({0} : Set E2)) ∪ (({0} : Set E2) ×ˢ planeDomain)) := by
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have hdom : spherePlaneProjection x ∈ planeDomain := by
      change base (core s x) ∈ planeDomain at hx
      rwa [base_core] at hx
    obtain ⟨u, hn | hs⟩ := sphere_cap_coverage x hdom
    · refine ⟨(u.1, 0), Or.inl ⟨u.2, rfl⟩, ?_⟩
      rw [hn]
      exact crossingMap_north_axis s u
    · refine ⟨(0, u.1), Or.inr ⟨rfl, u.2⟩, ?_⟩
      rw [hs]
      exact crossingMap_south_axis s u
  · rintro ⟨⟨u, v⟩, haxis, rfl⟩
    rcases haxis with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hv0 : v = 0 := hv
      subst v
      refine ⟨⟨northSphere ⟨u, hu⟩, (crossingMap_north_axis s ⟨u, hu⟩).symm⟩, ?_⟩
      change base (crossingMap s (u, 0)) ∈ planeDomain
      rwa [base_crossingMap, add_zero]
    · have hu0 : u = 0 := hu
      subst u
      refine ⟨⟨southSphere ⟨v, hv⟩, (crossingMap_south_axis s ⟨v, hv⟩).symm⟩, ?_⟩
      change base (crossingMap s (0, v)) ∈ planeDomain
      rwa [base_crossingMap, zero_add]

end Poincare4D.KinkNormalCrossingChart
