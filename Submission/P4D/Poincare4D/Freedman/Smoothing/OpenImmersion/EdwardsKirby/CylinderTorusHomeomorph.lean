import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderInteriorOpen
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderQuotient
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderIdentity

noncomputable section

/-! Actual torus homeomorphisms obtained from the quantitative cylinder map.
The original map supplies all data: source-interior openness is derived,
quotient injection is already proved, and compact manifold IoD gives onto.
No homeomorphism, surjectivity or inverse certificate is an input. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function
open scoped ContinuousMap

local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

abbrev TorusBase (m : ℕ) := Fin m → PeriodCircle
abbrev FullTorus (m : ℕ) := PeriodCircle × TorusBase m

variable {P : Type*} [TopologicalSpace P]
  (m : ℕ) (h : C(P × Cylinder (TorusBase m), ℝ × TorusBase m))
  (hh : ∀ p, Injective (fun q => h (p, q)))

include hh in
private theorem torus_fibre_open :
    ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior (TorusBase m)) := by
  intro p
  let f : C(Cylinder (TorusBase m), ℝ × TorusBase m) :=
    ⟨fun q => h (p, q), h.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact CylinderInteriorOpen.isOpen_image_sourceInterior_torus m f (hh p)

variable [T2Space P] {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
  (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)

/-- This is the same actual native quotient descent, with its geometric
openness premise supplied by the original injective map and torus charts. -/
def cylinderTorusMap : C(P × FullTorus m, FullTorus m) :=
  cylinderDescended h hh hδ hδsmall (torus_fibre_open m h hh) hclose

theorem injective_cylinderTorusMap (p : P) :
    Injective (fun z => cylinderTorusMap m h hh hδ hδsmall hclose (p, z)) :=
  injective_cylinderDescended h hh hδ hδsmall (torus_fibre_open m h hh) hclose p

/-- The actual descended self-map is onto the entire original torus. -/
theorem surjective_cylinderTorusMap (p : P) :
    Surjective (fun z => cylinderTorusMap m h hh hδ hδsmall hclose (p, z)) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let E₂ := Fin m → E₁
  let eCircle : PeriodCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace E₁ PeriodCircle := eCircle.symm.chartedSpace
  let : ChartedSpace E₂ (TorusBase m) :=
    inferInstanceAs <| ChartedSpace (ModelPi (fun _ : Fin m => E₁)) (TorusBase m)
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ (E₁ × E₂)))
  let e₀ : (E₁ × E₂) ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let e : ModelProd E₁ E₂ ≃ₜ H := e₀.toHomeomorph
  let : ChartedSpace H (FullTorus m) :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := FullTorus m) e
  exact DifferentialGeometry.Topology.surjective_of_continuous_injective (E := H)
    ((cylinderTorusMap m h hh hδ hδsmall hclose).continuous.comp
      (continuous_const.prodMk continuous_id))
    (injective_cylinderTorusMap m h hh hδ hδsmall hclose p)

/-- The homeomorphism has exactly the original descended function. -/
def cylinderTorusHomeomorph (p : P) : FullTorus m ≃ₜ FullTorus m :=
  (Equiv.ofBijective (fun z => cylinderTorusMap m h hh hδ hδsmall hclose (p, z))
    ⟨injective_cylinderTorusMap m h hh hδ hδsmall hclose p,
      surjective_cylinderTorusMap m h hh hδ hδsmall hclose p⟩).toHomeomorphOfContinuousClosed
    ((cylinderTorusMap m h hh hδ hδsmall hclose).continuous.comp
      (continuous_const.prodMk continuous_id))
    ((cylinderTorusMap m h hh hδ hδsmall hclose).continuous.comp
      (continuous_const.prodMk continuous_id)).isClosedMap

@[simp] theorem cylinderTorusHomeomorph_apply (p : P) (z : FullTorus m) :
    cylinderTorusHomeomorph m h hh hδ hδsmall hclose p z =
      cylinderTorusMap m h hh hδ hδsmall hclose (p, z) := rfl

/-- Exact formula at every point of the entire original closed cylinder,
including both complete identified endpoint faces. -/
theorem cylinderTorusHomeomorph_on_cylinder (p : P)
    (u : CylinderOrbitFibers.Short × TorusBase m) :
    cylinderTorusHomeomorph m h hh hδ hδsmall hclose p (shortProjection u) =
      circleProjection (cylinderPasted h hh (p, CylinderOrbitFibers.toLong u)) :=
  cylinderDescended_on_cylinder h hh hδ hδsmall (torus_fibre_open m h hh) hclose p u

private theorem total_torus_image (z : P × FullTorus m) :
    z ∈ CompactEmbeddingFamily.Image (cylinderTorusMap m h hh hδ hδsmall hclose) := by
  obtain ⟨q, hq⟩ := surjective_cylinderTorusMap m h hh hδ hδsmall hclose z.1 z.2
  exact ⟨(z.1, q), Prod.ext rfl hq⟩

/-- The inverses of the actual whole-torus homeomorphisms are jointly
continuous in the same, possibly noncompact, parameter. -/
def cylinderTorusInverse : C(P × FullTorus m, FullTorus m) :=
  (CompactEmbeddingFamily.inverse (cylinderTorusMap m h hh hδ hδsmall hclose)
    (injective_cylinderTorusMap m h hh hδ hδsmall hclose)).comp
    ⟨fun z => ⟨z, total_torus_image m h hh hδ hδsmall hclose z⟩,
      continuous_id.subtype_mk _⟩

@[simp] theorem cylinderTorusMap_apply_inverse (p : P) (z : FullTorus m) :
    cylinderTorusMap m h hh hδ hδsmall hclose
      (p, cylinderTorusInverse m h hh hδ hδsmall hclose (p, z)) = z := by
  exact CompactEmbeddingFamily.apply_inverse
    (cylinderTorusMap m h hh hδ hδsmall hclose)
    (injective_cylinderTorusMap m h hh hδ hδsmall hclose)
    ⟨(p, z), total_torus_image m h hh hδ hδsmall hclose (p, z)⟩

theorem cylinderTorusInverse_eq_symm (p : P) (z : FullTorus m) :
    cylinderTorusInverse m h hh hδ hδsmall hclose (p, z) =
      (cylinderTorusHomeomorph m h hh hδ hδsmall hclose p).symm z := by
  apply (cylinderTorusHomeomorph m h hh hδ hδsmall hclose p).injective
  rw [Homeomorph.apply_symm_apply]
  exact cylinderTorusMap_apply_inverse m h hh hδ hδsmall hclose p z

@[simp] theorem cylinderTorusInverse_apply_map (p : P) (z : FullTorus m) :
    cylinderTorusInverse m h hh hδ hδsmall hclose
      (p, cylinderTorusMap m h hh hδ hδsmall hclose (p, z)) = z := by
  rw [cylinderTorusInverse_eq_symm]
  exact (cylinderTorusHomeomorph m h hh hδ hδsmall hclose p).symm_apply_apply z

/-- A parameter where the original cylinder map is exactly the inclusion
is fixed by the actual whole-torus homeomorphism. -/
theorem cylinderTorusHomeomorph_eq_refl_at (p : P)
    (hid : ∀ q : Cylinder (TorusBase m), h (p, q) = ((q.1 : ℝ), q.2)) :
    cylinderTorusHomeomorph m h hh hδ hδsmall hclose p = Homeomorph.refl (FullTorus m) := by
  apply Homeomorph.ext
  intro y
  exact cylinderDescended_eq_identity_at h hh hδ hδsmall
    (torus_fibre_open m h hh) hclose p hid y

@[simp] theorem cylinderTorusInverse_eq_identity_at (p : P)
    (hid : ∀ q : Cylinder (TorusBase m), h (p, q) = ((q.1 : ℝ), q.2))
    (z : FullTorus m) : cylinderTorusInverse m h hh hδ hδsmall hclose (p, z) = z := by
  rw [cylinderTorusInverse_eq_symm, cylinderTorusHomeomorph_eq_refl_at m h hh hδ hδsmall hclose p hid]
  rfl

end EdwardsKirbyPeriodization
