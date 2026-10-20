import ComplexFiniteArc
import DifferentialGeometry.Topology.Attachment.Defs
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Embedded arcs in the actual cell boundary avoiding a finite set

This module supplies the source-domain step for Whitney boundary arcs.  The
`CellBoundary 3` used by the actual Morse sphere maps is the unit sphere in
`EuclideanSpace ℝ (Fin 3)`.  Stereographic projection from a pole outside the
finite forbidden set and the two endpoints identifies the punctured sphere
with the complex plane.  The already compiled parabolic-arc construction in
`ComplexFiniteArc` then gives an injective planar path avoiding the projected
finite set, and the globally continuous injective inverse of stereographic
projection pulls it back to the sphere.
-/

noncomputable section
open DifferentialGeometry.Topology Set Metric

namespace Poincare4D.WhitneyBoundaryArcs

/-- Every finite forbidden set in the actual `CellBoundary 3` can be avoided by
an embedded path between two distinct admissible endpoints. -/
theorem exists_injective_path_avoiding_finset
    (F : Finset (CellBoundary 3)) (x y : CellBoundary 3)
    (hxy : x ≠ y) (hx : x ∉ F) (hy : y ∉ F) :
    ∃ γ : Path x y, Function.Injective γ ∧
      ∀ t, γ t ∉ (F : Set (CellBoundary 3)) := by
  classical
  -- Identify the metric unit sphere with the subtype used by the Morse maps.
  let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ CellBoundary 3 :=
    Homeomorph.setCongr (by
      ext z
      change dist z 0 = 1 ↔ ‖z‖ = 1
      rw [dist_eq_norm, sub_zero])
  -- The unit sphere, and therefore its homeomorphic copy `CellBoundary 3`, is infinite.
  have hinfSphere : Infinite (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    WhitneyArcHints.infinite_unitSphere3
      ⟨x, by simpa [Metric.sphere, dist_eq_norm] using x.2⟩
  letI : Infinite (CellBoundary 3) :=
    Infinite.of_injective (fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => h s) h.injective
  -- Choose a stereographic pole outside the forbidden set and both endpoints.
  obtain ⟨pole, hpole⟩ := Finset.exists_notMem (F ∪ {x, y})
  have hpoleF : pole ∉ F := fun hp => hpole (by simp [hp])
  have hxP : x ≠ pole := fun hp => hpole (by simp [hp])
  have hyP : y ≠ pole := fun hp => hpole (by simp [hp])
  -- Stereographic projection from that pole.
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let poleS : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := h.symm pole
  let e := stereographic' 2 poleS
  have hsource : e.source = {poleS}ᶜ := by simp [e]
  have htarget : e.target = univ := by simp [e]
  have hxS : h.symm x ∈ e.source := by
    rw [hsource]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hh
    exact hxP (by simpa [poleS] using congrArg h hh)
  have hyS : h.symm y ∈ e.source := by
    rw [hsource]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hh
    exact hyP (by simpa [poleS] using congrArg h hh)
  -- Identify the stereographic plane with the complex plane.
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let φ : ℂ → CellBoundary 3 := fun z => h (e.symm (L z))
  have hsymm_cont : Continuous e.symm := by
    have hc := e.continuousOn_symm
    rwa [htarget, continuousOn_univ] at hc
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    exact h.continuous.comp (hsymm_cont.comp L.continuous)
  have hφ_inj : Function.Injective φ := by
    intro z w hzw
    have h1 : e.symm (L z) = e.symm (L w) := h.injective hzw
    have h2 : L z = L w := by
      have hz : L z ∈ e.target := by simp [htarget]
      have hw : L w ∈ e.target := by simp [htarget]
      have hh := congrArg e h1
      rwa [e.right_inv hz, e.right_inv hw] at hh
    exact L.injective h2
  -- Complex coordinates of the two endpoints.
  let zx : ℂ := L.symm (e (h.symm x))
  let zy : ℂ := L.symm (e (h.symm y))
  have hφ_zx : φ zx = x := by
    dsimp [φ, zx]
    rw [LinearIsometryEquiv.apply_symm_apply, e.left_inv hxS, Homeomorph.apply_symm_apply]
  have hφ_zy : φ zy = y := by
    dsimp [φ, zy]
    rw [LinearIsometryEquiv.apply_symm_apply, e.left_inv hyS, Homeomorph.apply_symm_apply]
  -- Project the finite forbidden set into the plane.
  let proj : CellBoundary 3 → ℂ := fun a => L.symm (e (h.symm a))
  let B : Set ℂ := proj '' (F : Set (CellBoundary 3))
  have hB : B.Finite := (F.finite_toSet).image proj
  have hsource_F : ∀ a ∈ F, h.symm a ∈ e.source := by
    intro a ha
    rw [hsource]
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hh
    have hpa : a = pole := by simpa [poleS] using congrArg h hh
    exact hpoleF (hpa ▸ ha)
  have hprojφ : ∀ z : ℂ, proj (φ z) = z := by
    intro z
    dsimp [proj, φ]
    rw [Homeomorph.symm_apply_apply]
    have hz : L z ∈ e.target := by simp [htarget]
    rw [e.right_inv hz, LinearIsometryEquiv.symm_apply_apply]
  have hzxB : zx ∉ B := by
    rintro ⟨a, ha, hza⟩
    have hφa : φ (proj a) = a := by
      dsimp [proj, φ]
      rw [LinearIsometryEquiv.apply_symm_apply, e.left_inv (hsource_F a ha),
        Homeomorph.apply_symm_apply]
    have hxa : x = a := by
      rw [← hφ_zx, ← hza, hφa]
    rw [← hxa] at ha
    exact hx ha
  have hzyB : zy ∉ B := by
    rintro ⟨a, ha, hza⟩
    have hφa : φ (proj a) = a := by
      dsimp [proj, φ]
      rw [LinearIsometryEquiv.apply_symm_apply, e.left_inv (hsource_F a ha),
        Homeomorph.apply_symm_apply]
    have hya : y = a := by
      rw [← hφ_zy, ← hza, hφa]
    rw [← hya] at ha
    exact hy ha
  have hzxzy : zx ≠ zy := by
    intro hz
    apply hxy
    rw [← hφ_zx, ← hφ_zy, hz]
  -- The compiled planar construction gives an embedded path avoiding `B`.
  obtain ⟨γ, hγinj, hγavoid⟩ :=
    WhitneyArcHints.exists_injective_path_avoiding_finite B hB hzxB hzyB hzxzy
  -- Pull the whole path back through the globally continuous inverse.
  let δ : Path x y := (γ.map hφ_cont).cast hφ_zx.symm hφ_zy.symm
  have hδinj : Function.Injective δ := by
    intro s t hst
    change φ (γ s) = φ (γ t) at hst
    exact hγinj (hφ_inj hst)
  have hδavoid : ∀ t, δ t ∉ (F : Set (CellBoundary 3)) := by
    intro t ht
    apply hγavoid t
    have hmem : proj (δ t) ∈ B := ⟨δ t, ht, rfl⟩
    have hproj_eq : proj (δ t) = γ t := by
      simpa [δ, φ] using hprojφ (γ t)
    rwa [hproj_eq] at hmem
  exact ⟨δ, hδinj, hδavoid⟩

end Poincare4D.WhitneyBoundaryArcs
