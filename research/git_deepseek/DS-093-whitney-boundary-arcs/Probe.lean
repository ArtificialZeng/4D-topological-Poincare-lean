import ComplexFiniteArc
import DifferentialGeometry.Topology.Attachment.Defs
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
open DifferentialGeometry.Topology Set Metric

example : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ CellBoundary 3 :=
  Homeomorph.setCongr (by
    ext x
    change dist x 0 = 1 ↔ ‖x‖ = 1
    rw [dist_eq_norm, sub_zero])

example (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ CellBoundary 3)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Infinite (CellBoundary 3) := by
  letI := WhitneyArcHints.infinite_unitSphere3 v
  exact Infinite.of_injective h h.injective

example (x pole0 : CellBoundary 3) (hx : x ≠ pole0) : True := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ CellBoundary 3 :=
    Homeomorph.setCongr (by
      ext y
      change dist y 0 = 1 ↔ ‖y‖ = 1
      rw [dist_eq_norm, sub_zero])
  let poleS : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := h.symm pole0
  let e := stereographic' 2 poleS
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hxS : h.symm x ∈ e.source := by
    rw [show e.source = {poleS}ᶜ by simp [e]]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hh
    apply hx
    have := congrArg h hh
    simpa [poleS] using this
  have hsymm_cont : Continuous e.symm := by
    have hc := e.continuousOn_symm
    rwa [show e.target = univ by simp [e], continuousOn_univ] at hc
  let φ : ℂ → CellBoundary 3 := fun z => h (e.symm (L z))
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    exact h.continuous.comp (hsymm_cont.comp L.continuous)
  have hφ_inj : Function.Injective φ := by
    intro z w hzw
    have h1 : e.symm (L z) = e.symm (L w) := h.injective hzw
    have h2 : L z = L w := by
      have hz : L z ∈ e.target := by simp [e]
      have hw : L w ∈ e.target := by simp [e]
      have hh := congrArg e h1
      rwa [e.right_inv hz, e.right_inv hw] at hh
    exact L.injective h2
  have hφ_zx : φ (L.symm (e (h.symm x))) = x := by
    dsimp [φ]
    rw [LinearIsometryEquiv.apply_symm_apply, e.left_inv hxS, Homeomorph.apply_symm_apply]
  trivial

end
