import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-! # DS-005: original-cell non-vacuity calibration (part 1: the old cell)

`M = E4`, the original old cell `u = Subtype.val ∘ Homeomorph.unitBall` is an open embedding
with range the open unit ball; the protected set `B = {0}` is compact and inside the range; the
unit vector `e0` gives the separated new-spine points `2e0`, `3e0` with `2e0 ∉ range u`.
The finite edge complex with vertices `2e0`, `3e0` and the non-identity consequence are the
second part (next commit). -/

open Set Metric
open scoped Topology

namespace DSCalibration

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The first standard unit vector. -/
noncomputable def e0 : E4 := EuclideanSpace.single 0 1

theorem norm_e0 : ‖e0‖ = 1 := by
  have h := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)
  simpa [e0] using h.1 0

/-- The original old cell map: the unit ball as an open cell of `E4`. -/
noncomputable def u : E4 → E4 := fun x => (Homeomorph.unitBall x : E4)

theorem u_openEmbedding : Topology.IsOpenEmbedding u := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_subtype_val.comp (Homeomorph.unitBall (E := E4)).continuous
  · exact Subtype.val_injective.comp (Homeomorph.unitBall (E := E4)).injective
  · exact ((Metric.isOpen_ball (x := (0 : E4)) (ε := 1)).isOpenEmbedding_subtypeVal).isOpenMap.comp
      (Homeomorph.unitBall (E := E4)).isOpenMap

theorem u_range : Set.range u = Metric.ball (0 : E4) 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (Homeomorph.unitBall y).2
  · intro hx
    refine ⟨(Homeomorph.unitBall (E := E4)).symm ⟨x, hx⟩, ?_⟩
    have h : (Homeomorph.unitBall (E := E4)) ((Homeomorph.unitBall (E := E4)).symm ⟨x, hx⟩) =
        ⟨x, hx⟩ := Homeomorph.apply_symm_apply _ _
    exact congrArg Subtype.val h

/-- The protected set is the origin. -/
def B : Set E4 := {0}

theorem B_compact : IsCompact B := isCompact_singleton

theorem B_subset_range : B ⊆ Set.range u := by
  rw [u_range]
  intro x hx
  obtain rfl : x = 0 := by simpa [B] using hx
  exact by simp [Metric.mem_ball]

theorem two_e0_not_mem_range : (2 : ℝ) • e0 ∉ Set.range u := by
  rw [u_range, Metric.mem_ball, dist_zero_right]
  intro h
  have h2 : ‖(2 : ℝ) • e0‖ = 2 := by rw [norm_smul, norm_e0, Real.norm_ofNat]; norm_num
  linarith

theorem three_e0_ne_two_e0 : (3 : ℝ) • e0 ≠ (2 : ℝ) • e0 := by
  intro h
  have := congrArg (fun v : E4 => v 0) h
  simp [e0, EuclideanSpace.single, PiLp.single_apply] at this

/-- Two distinct points of `E4` are affinely independent (the pinned Mathlib has no
`affineIndependent_pair`). -/
theorem affineIndependent_pair_of_ne {a b : E4} (h : a ≠ b) :
    AffineIndependent ℝ (fun x : ↥({a, b} : Set E4) => x.val) := by
  rw [affineIndependent_set_iff_linearIndependent_vsub ℝ (by simp : a ∈ ({a, b} : Set E4))]
  have himg : (fun p : E4 => p -ᵥ a) '' (({a, b} : Set E4) \ {a}) = ({b -ᵥ a} : Set E4) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp1 : p = a ∨ p = b := by simpa using hp.1
      have hp2 : p ≠ a := by
        intro hpa
        exact hp.2 (by simpa [hpa])
      rcases hp1 with hpa | hpb
      · exact absurd hpa hp2
      · rw [hpb]; simp
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨b, ⟨by simp, by simpa using h.symm⟩, rfl⟩
  rw [himg]
  haveI : Unique ↥({b -ᵥ a} : Set E4) :=
    { default := ⟨b -ᵥ a, by simp⟩
      uniq := fun x => by
        have hx : (x : E4) = b -ᵥ a := by
          have := x.2
          rwa [Set.mem_singleton_iff] at this
        exact Subtype.ext hx }
  rw [linearIndependent_unique_iff]
  intro h0
  have hval : ((default : ↥({b -ᵥ a} : Set E4)) : E4) = 0 := h0
  have hdef : ((default : ↥({b -ᵥ a} : Set E4)) : E4) = b -ᵥ a := by
    have := (default : ↥({b -ᵥ a} : Set E4)).2
    rwa [Set.mem_singleton_iff] at this
  have hb : b -ᵥ a = 0 := hdef.symm.trans hval
  exact h (vsub_eq_zero_iff_eq.mp hb).symm

/-- **The non-identity test (logical core)**: for any complex whose space contains `2e0`, any `H`
satisfying the retained engulfing inclusion `id '' K.space ⊆ H '' range u` is not the identity:
`2e0` is outside `range u` (part 1) but inside `K.space`. -/
theorem any_H_ne_id_of_mem {K : Geometry.SimplicialComplex ℝ E4}
    (hmem : (2 : ℝ) • e0 ∈ K.space) (H : E4 ≃ₜ E4)
    (hincl : id '' K.space ⊆ H '' Set.range u) : H ≠ Homeomorph.refl E4 := by
  intro hid
  have h2 : (2 : ℝ) • e0 ∈ id '' K.space := ⟨_, hmem, rfl⟩
  have h3 : (2 : ℝ) • e0 ∈ H '' Set.range u := hincl h2
  rw [hid] at h3
  exact two_e0_not_mem_range (by simpa using h3)

/-- The same test from a face containing `2e0`. -/
theorem any_H_ne_id_of_face {K : Geometry.SimplicialComplex ℝ E4}
    {s : Finset E4} (hs : s ∈ K.faces) (h2 : (2 : ℝ) • e0 ∈ s)
    (H : E4 ≃ₜ E4) (hincl : id '' K.space ⊆ H '' Set.range u) : H ≠ Homeomorph.refl E4 := by
  refine any_H_ne_id_of_mem ?_ H hincl
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, ?_⟩⟩
  exact subset_convexHull ℝ (↑s : Set E4) h2

end DSCalibration
