import RegularPlanarArcs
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

/-! This strengthens external DeepSeek DS093 (ad1971b05f0b531097135f49f9d43a1b72a9210d),
reusing its actual pole selection, coordinates, endpoint and finite-set bookkeeping.
The new conclusions concern ambient smoothness and everywhere nonzero derivative.
It supplies source arcs only, with no Whitney-circle corner-rounding or disk claim. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open DifferentialGeometry.Topology Set Metric
open scoped ContDiff

namespace Poincare4D.RegularSphereArcsTakeover

/-- Every finite forbidden set in the actual `CellBoundary 3` can be avoided by
an embedded path between two distinct admissible endpoints. -/
theorem exists_regular_smooth_sphere_arc_avoiding_finset
    (F : Finset (CellBoundary 3)) (x y : CellBoundary 3)
    (hxy : x ≠ y) (hx : x ∉ F) (hy : y ∉ F) :
    ∃ Γ : ℝ → CellBoundary 3,
      Γ 0 = x ∧ Γ 1 = y ∧ Function.Injective Γ ∧
      ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∉ F := by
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
      ⟨x, by simp [Metric.sphere, dist_eq_norm]⟩
  let : Infinite (CellBoundary 3) :=
    Infinite.of_injective (fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => h s) h.injective
  -- Choose a stereographic pole outside the forbidden set and both endpoints.
  obtain ⟨pole, hpole⟩ := Finset.exists_notMem (F ∪ {x, y})
  have hpoleF : pole ∉ F := fun hp => hpole (by simp [hp])
  have hxP : x ≠ pole := fun hp => hpole (by simp [hp])
  have hyP : y ≠ pole := fun hp => hpole (by simp [hp])
  -- Stereographic projection from that pole.
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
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
  let U : (ℝ ∙ (poleS : EuclideanSpace ℝ (Fin 3)))ᗮ ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere poleS)).repr
  let φ : ℂ → CellBoundary 3 := fun z => h (e.symm (L z))
  have hφsmooth : ContDiff ℝ ∞ (fun z => (φ z : EuclideanSpace ℝ (Fin 3))) := by
    change ContDiff ℝ ∞ (fun z => stereoInvFunAux (poleS : EuclideanSpace ℝ (Fin 3))
      (U.symm (L z) : EuclideanSpace ℝ (Fin 3)))
    exact (((contDiff_stereoInvFunAux.comp
      (ℝ ∙ (poleS : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.contDiff).comp U.symm.contDiff).comp
        L.contDiff)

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
  -- Reuse the polynomial with its proved global smooth regularity.
  obtain ⟨γ, hγ0, hγ1, hγinj, hγsmooth, hγregular, hγavoid⟩ :=
    exists_regular_smooth_planar_arc_avoiding_finite B hB hzxB hzyB hzxzy
  let Γ : ℝ → CellBoundary 3 := fun t => φ (γ t)
  have hΓsmooth : ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) :=
    hφsmooth.comp hγsmooth
  -- The ambient forward projection is smooth away from its actual pole.
  let ψ : EuclideanSpace ℝ (Fin 3) → ℂ := fun w =>
    L.symm (U (stereoToFun (poleS : EuclideanSpace ℝ (Fin 3)) w))
  have hψφ : ∀ z : ℂ, ψ (φ z : EuclideanSpace ℝ (Fin 3)) = z := by
    intro z
    exact hprojφ z
  have hψdiff : ∀ z : ℂ, DifferentiableAt ℝ ψ (φ z : EuclideanSpace ℝ (Fin 3)) := by
    intro z
    have haway : innerSL ℝ (poleS : EuclideanSpace ℝ (Fin 3))
        (φ z : EuclideanSpace ℝ (Fin 3)) ≠ (1 : ℝ) := by
      intro heq
      have hnp : e.symm (L z) ≠ poleS := by
        have hh := e.map_target (show L z ∈ e.target by simp [htarget])
        simpa [hsource] using hh
      apply hnp
      apply (sphere_ext_iff (e.symm (L z)) poleS).mpr
      change inner ℝ (poleS : EuclideanSpace ℝ (Fin 3))
        (e.symm (L z) : EuclideanSpace ℝ (Fin 3)) = 1 at heq
      rw [real_inner_comm]
      exact heq
    have hST : ContDiffAt ℝ ∞ (stereoToFun (poleS : EuclideanSpace ℝ (Fin 3)))
        (φ z : EuclideanSpace ℝ (Fin 3)) :=
      (contDiffOn_stereoToFun (n := ∞)).contDiffAt
        ((isOpen_ne_fun (innerSL ℝ (poleS : EuclideanSpace ℝ (Fin 3))).continuous
          continuous_const).mem_nhds haway)
    exact (L.symm.contDiff.contDiffAt.comp _
      (U.contDiff.contDiffAt.comp _ hST)).differentiableAt (by simp)
  have hΓregular : ∀ t : ℝ,
      deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
    intro t hzero
    have hΓdiff := hΓsmooth.differentiable (by simp) t
    have hchain := ((hψdiff (γ t)).hasFDerivAt.comp_hasDerivAt t hΓdiff.hasDerivAt).deriv
    have hcomp : ψ ∘ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) = γ := by
      funext t
      exact hψφ (γ t)
    rw [hcomp, hzero, map_zero] at hchain
    exact hγregular t hchain
  refine ⟨Γ, ?_, ?_, hφ_inj.comp hγinj, hΓsmooth, hΓregular, ?_⟩
  · change φ (γ 0) = x
    rw [hγ0, hφ_zx]
  · change φ (γ 1) = y
    rw [hγ1, hφ_zy]
  · intro t ht hmem
    apply hγavoid t ht
    have hb : proj (Γ t) ∈ B := ⟨Γ t, hmem, rfl⟩
    have heq : proj (Γ t) = γ t := hprojφ (γ t)
    rwa [heq] at hb

end Poincare4D.RegularSphereArcsTakeover
