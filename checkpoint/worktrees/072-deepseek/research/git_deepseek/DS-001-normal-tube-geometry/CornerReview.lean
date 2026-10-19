import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Module

/-! An actual ambient straightening of a noncollinear polygonal corner in E4.
The nonlinear shear fixes a whole negative halfspace relative to the selected
linear chart. No arbitrary existing frame or compact support is assumed. -/
noncomputable section
set_option autoImplicit false
open Set

namespace LashofPolygonalCorner

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def e0 : E4 := EuclideanSpace.single 0 1
def e1 : E4 := EuclideanSpace.single 1 1

theorem standard_pair_independent : LinearIndependent ℝ ![e0,e1] := by
  apply LinearIndependent.pair_iffₛ.mpr
  intro s t s' t' heq
  have h0 := congrArg (fun x : E4 => x 0) heq
  have h1 := congrArg (fun x : E4 => x 1) heq
  exact ⟨by simpa [e0,e1] using h0,by simpa [e0,e1] using h1⟩

/-- Native span-isomorphism extension supplies an actual full ambient linear
change of coordinates, with both specified vector values. -/
theorem exists_linear_pair (u v : E4) (huv : LinearIndependent ℝ ![u,v]) :
    ∃ L : E4 ≃ₗ[ℝ] E4, L e0 = u ∧ L e1 = v := by
  let f := standard_pair_independent.linearCombinationEquiv.symm.trans huv.linearCombinationEquiv
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have h0 := hL (standard_pair_independent.linearCombinationEquiv (Finsupp.single 0 1))
  have h1 := hL (standard_pair_independent.linearCombinationEquiv (Finsupp.single 1 1))
  refine ⟨L,?_,?_⟩
  · simpa [f] using h0.symm
  · simpa [f] using h1.symm

theorem corner_pair_independent (u v : E4) (huv : LinearIndependent ℝ ![u,v]) :
    LinearIndependent ℝ ![-u,v+u] := by
  apply LinearIndependent.pair_iffₛ.mpr
  intro a b c d heq
  have h : (b-a) • u + b • v = (d-c) • u + d • v := by
    calc
      _ = a • (-u) + b • (v+u) := by module
      _ = c • (-u) + d • (v+u) := heq
      _ = _ := by module
  have hc := huv.eq_of_pair h
  exact ⟨by linarith [hc.1,hc.2],hc.2⟩

/-- A true global nonlinear triangular shear; inversion subtracts the SAME
coefficient because the first coordinate is unchanged. -/
def positiveShear : E4 ≃ₜ E4 where
  toFun x := x + max (x 0) 0 • e1
  invFun x := x - max (x 0) 0 • e1
  left_inv x := by simp [e1]
  right_inv x := by simp [e1]
  continuous_toFun := continuous_id.add
    (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).max continuous_const).smul continuous_const)
  continuous_invFun := continuous_id.sub
    (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).max continuous_const).smul continuous_const)

@[simp] theorem positiveShear_zero : positiveShear 0 = 0 := by simp [positiveShear]

theorem positiveShear_eq_self {x : E4} (hx : x 0 ≤ 0) : positiveShear x = x := by
  change x + max (x 0) 0 • e1 = x
  simp [max_eq_right hx]

theorem positiveShear_axis (t : ℝ) :
    positiveShear (t • e0) = t • e0 + max t 0 • e1 := by simp [positiveShear,e0]

def axis : Set E4 := range (fun t : ℝ => t • e0)
def ray (u : E4) : Set E4 := {x | ∃ s : ℝ, 0 ≤ s ∧ x = s • u}

/-- Genuine constructed ambient homeomorphism with exact parametrization,
whole pair image, and a relative incoming HALFSPACE (not a bend neighbourhood). -/
theorem exists_corner_straightening (u v : E4) (huv : LinearIndependent ℝ ![u,v]) :
    ∃ (B : E4 ≃L[ℝ] E4) (H : E4 ≃ₜ E4),
      B e0 = -u ∧ B e1 = v+u ∧ H 0 = 0 ∧
      (∀ t : ℝ, t ≤ 0 → H (t • e0) = (-t) • u) ∧
      (∀ t : ℝ, 0 ≤ t → H (t • e0) = t • v) ∧
      H '' axis = ray u ∪ ray v ∧
      ∀ x : E4, x 0 ≤ 0 → H x = B x := by
  obtain ⟨L,hL0,hL1⟩ := exists_linear_pair (-u) (v+u) (corner_pair_independent u v huv)
  let B := L.toContinuousLinearEquiv
  let H := positiveShear.trans B.toHomeomorph
  have hB0 : B e0 = -u := hL0
  have hB1 : B e1 = v+u := hL1
  have hneg (t : ℝ) (ht : t ≤ 0) : H (t • e0) = (-t) • u := by
    change B (positiveShear (t • e0)) = _
    rw [positiveShear_axis,max_eq_right ht,zero_smul,add_zero,map_smul,hB0]
    simp
  have hpos (t : ℝ) (ht : 0 ≤ t) : H (t • e0) = t • v := by
    change B (positiveShear (t • e0)) = _
    rw [positiveShear_axis,max_eq_left ht,map_add,map_smul,map_smul,hB0,hB1]
    module
  refine ⟨B,H,hB0,hB1,?_,hneg,hpos,?_,?_⟩
  · change B (positiveShear 0) = 0
    simp
  · ext x
    constructor
    · rintro ⟨y,⟨t,rfl⟩,rfl⟩
      rcases le_total t 0 with ht | ht
      · exact Or.inl ⟨-t,neg_nonneg.mpr ht,hneg t ht⟩
      · exact Or.inr ⟨t,ht,hpos t ht⟩
    · rintro (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
      · refine ⟨(-s) • e0,⟨-s,rfl⟩,?_⟩
        simpa using hneg (-s) (neg_nonpos.mpr hs)
      · exact ⟨s • e0,⟨s,rfl⟩,hpos s hs⟩
  · intro x hx
    change B (positiveShear x) = B x
    rw [positiveShear_eq_self hx]

/-- The actual two physical rays meeting at the ORIGINAL vertex z. -/
def corner (z u v : E4) : Set E4 := (fun x : E4 => z+x) '' (ray u ∪ ray v)

/-- Translating the constructed ambient chart preserves the original vertex and
both whole rays. The displayed local pair equality holds for EVERY physical
neighbourhood O (indeed every set), with the same H. -/
theorem exists_translated_corner (z u v : E4) (huv : LinearIndependent ℝ ![u,v]) :
    ∃ (B : E4 ≃L[ℝ] E4) (H : E4 ≃ₜ E4),
      H 0 = z ∧
      (∀ t : ℝ, t ≤ 0 → H (t • e0) = z + (-t) • u) ∧
      (∀ t : ℝ, 0 ≤ t → H (t • e0) = z + t • v) ∧
      H '' axis = corner z u v ∧
      (∀ O : Set E4, H '' (H ⁻¹' O ∩ axis) = O ∩ corner z u v) ∧
      ∀ x : E4, x 0 ≤ 0 → H x = z + B x := by
  obtain ⟨B,H,hB0,hB1,hzero,hneg,hpos,himage,hfix⟩ := exists_corner_straightening u v huv
  let K := H.trans (Homeomorph.addLeft z)
  have hK (x : E4) : K x = z + H x := rfl
  have himageK : K '' axis = corner z u v := by
    change ((fun x : E4 => z+x) ∘ H) '' axis = _
    rw [Set.image_comp,himage]
    rfl
  refine ⟨B,K,?_,?_,?_,himageK,?_,?_⟩
  · rw [hK,hzero,add_zero]
  · intro t ht
    rw [hK,hneg t ht]
  · intro t ht
    rw [hK,hpos t ht]
  · intro O
    rw [Set.image_preimage_inter,himageK]
  · intro x hx
    rw [hK,hfix x hx]

/-- The finite two-segment arc with original endpoints a,b and bend z. -/
def cornerArc (a z b : E4) : Set E4 :=
  {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = z + s • (a-z)} ∪
  {x | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = z + s • (b-z)}

/-- A genuine original two-segment arc is the exact image of the closed axis
interval. In particular, no extra branches in the chart image are allowed. -/
theorem exists_corner_arc_chart (a z b : E4)
    (hab : LinearIndependent ℝ ![a-z,b-z]) :
    ∃ H : E4 ≃ₜ E4, H 0 = z ∧ H ((-1 : ℝ) • e0) = a ∧ H e0 = b ∧
      H '' ((fun t : ℝ => t • e0) '' Icc (-1 : ℝ) 1) = cornerArc a z b := by
  obtain ⟨B,H,hzero,hneg,hpos,himage,hlocal,hfix⟩ := exists_translated_corner z (a-z) (b-z) hab
  refine ⟨H,hzero,?_,?_,?_⟩
  · rw [hneg (-1) (by norm_num)]
    simp
  · simpa using hpos 1 (by norm_num)
  · ext x
    constructor
    · rintro ⟨y,⟨t,ht,rfl⟩,rfl⟩
      rcases le_total t 0 with h | h
      · exact Or.inl ⟨-t,neg_nonneg.mpr h,by linarith [ht.1],hneg t h⟩
      · exact Or.inr ⟨t,h,ht.2,hpos t h⟩
    · rintro (⟨s,hs,hs1,rfl⟩ | ⟨s,hs,hs1,rfl⟩)
      · refine ⟨(-s) • e0,⟨-s,⟨by linarith,by linarith⟩,rfl⟩,?_⟩
        simpa using hneg (-s) (neg_nonpos.mpr hs)
      · exact ⟨s • e0,⟨s,⟨by linarith,hs1⟩,rfl⟩,hpos s hs⟩

end LashofPolygonalCorner
