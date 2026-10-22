import RelativeNormalTarget
import DifferentialGeometry.Bundle.Section

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.RelativeNormalApproximation

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (V : ℂ → Type*) [∀ z, AddCommGroup (V z)] [∀ z, TopologicalSpace (V z)]
  [∀ z, Module ℝ (V z)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]

/-- Approximate prescribed continuous linear-coordinate data on a CLOSED subset
by a genuine smooth section, with a continuous positive SOURCE-VARYING radius. Only linearity, surjectivity and coordinate
continuity are inputs; local smooth sections are produced internally and glued
by the existing vector-bundle partition-of-unity theorem. No global norm or
global vector-bundle trivialization is assumed. -/
theorem exists_smooth_section_variable_coordinate_approx
    (S : Set ℂ) (hS : IsClosed S)
    (L : ∀ z : S, V z →ₗ[ℝ] G)
    (hL : ∀ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯,
      Continuous (fun z : S => L z (s z)))
    (hsurj : ∀ z : S, Surjective (L z))
    (a : S → G) (ha : Continuous a) (ε : S → ℝ) (hεc : Continuous ε) (hε : ∀z,0 < ε z) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯,
      ∀ z : S, dist (L z (s z)) (a z) < ε z := by
  let t : ∀ z : ℂ, Set (V z) :=
    fun z => {v | ∀ hz : z ∈ S, dist (L ⟨z,hz⟩ v) (a ⟨z,hz⟩) < ε ⟨z,hz⟩}
  have ht : ∀ z, Convex ℝ (t z) := by
    intro z
    by_cases hz : z ∈ S
    · convert (convex_ball (a ⟨z,hz⟩) (ε ⟨z,hz⟩)).linear_preimage (L ⟨z,hz⟩) using 1
      ext v
      simp [t, hz]
    · simpa [t, hz] using (convex_univ : Convex ℝ (univ : Set (V z)))
  suffices h : ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, ∀ x, s x ∈ t x by
    obtain ⟨s,hs⟩ := h
    exact ⟨s,fun z => hs z z.property⟩
  apply exists_contMDiffSection_forall_mem_convex_of_local
    𝓘(ℝ, ℂ) V t ht (n := (⊤ : ℕ∞)) (F_fiber := F)
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨v,hv⟩ := hsurj ⟨x,hx⟩ (a ⟨x,hx⟩)
    obtain ⟨s,hs⟩ := ContMDiffSection.exists_eq_at
      (I := 𝓘(ℝ, ℂ)) (F := F) (V := V) (n := (⊤ : ℕ∞)) x v
    let W : Set S := {z | dist (L z (s z)) (a z) < ε z}
    have hW : IsOpen W := isOpen_lt ((hL s).dist ha) hεc
    obtain ⟨U,hU,hUW⟩ := isOpen_induced_iff.mp hW
    have hxW : (⟨x,hx⟩ : S) ∈ W := by
      dsimp [W]
      rw [hs,hv,dist_self]
      exact hε ⟨x,hx⟩
    have hxU : x ∈ U := by
      change (⟨x,hx⟩ : S) ∈ Subtype.val ⁻¹' U
      rwa [hUW]
    refine ⟨U,hU.mem_nhds hxU,s,s.contMDiff.contMDiffOn,?_⟩
    intro y hy hyS
    have hyW : (⟨y,hyS⟩ : S) ∈ W := by
      rw [← hUW]
      exact hy
    exact hyW
  · refine ⟨Sᶜ,hS.isOpen_compl.mem_nhds hx,fun _ => 0,?_,?_⟩
    · exact (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (F := F) (E := V)
        (IB := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffOn
    · intro y hy hyS
      exact (hy hyS).elim

end Poincare4D.RelativeNormalApproximation
