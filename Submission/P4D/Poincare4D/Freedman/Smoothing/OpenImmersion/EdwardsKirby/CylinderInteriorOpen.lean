import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderImageStrip
import Submission.P4D.DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Submission.P4D.DifferentialGeometry.Topology.Manifold.ModelTransport
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

/-! The actual source-interior image of a continuous injective compact-cylinder
map is open, by the existing manifold invariance-of-domain theorem.
The model of X is a finite-dimensional normed real vector space itself,
not a half-space or a manifold-with-boundary model. -/

noncomputable section
set_option autoImplicit false

namespace CylinderInteriorOpen
open Set Topology Function
open CylinderImageStrip

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X]

include E

/-- Restrict the actual map to the open cylinder and apply equal-dimensional
manifold invariance of domain. No openness conclusion is supplied as an input. -/
theorem isOpen_image_sourceInterior (h : C(Segment × X, ℝ × X))
    (hinj : Injective h) : IsOpen (h '' sourceInterior X) := by
  let U : TopologicalSpace.Opens ℝ := ⟨Ioo (-4 : ℝ) 5, isOpen_Ioo⟩
  let j : U × X → Segment × X := fun p =>
    (⟨p.1, le_of_lt p.1.property.1, le_of_lt p.1.property.2⟩, p.2)
  have hj : Continuous j :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have hjinj : Injective j := by
    intro p q hpq
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : Segment × X => (z.1 : ℝ)) hpq
    · exact congrArg (fun z : Segment × X => z.2) hpq
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ × E)))
  let e₀ : (ℝ × E) ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let e : ModelProd ℝ E ≃ₜ H := e₀.toHomeomorph
  let : ChartedSpace H (U × X) :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := U × X) e
  let : ChartedSpace H (ℝ × X) :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := ℝ × X) e
  have hopen : IsOpen (range (h ∘ j)) := by
    rw [← image_univ]
    exact DifferentialGeometry.Topology.isOpenMap_of_continuous_injective
      (E := H) (h.continuous.comp hj) (hinj.comp hjinj) univ isOpen_univ
  have heq : range (h ∘ j) = h '' sourceInterior X := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨j p, p.1.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(⟨(p.1 : ℝ), hp⟩, p.2), rfl⟩
  rwa [heq] at hopen

/-- Actual embedding and manifold data now supply the geometric openness
premise of the compact strip producer. -/
theorem strip_subset_range [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : C(Segment × X, ℝ × X)) (hinj : Injective h)
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hclose : ∀ p, |(h p).1 - (p.1 : ℝ)| ≤ δ) :
    strip X δ ⊆ range h :=
  CylinderImageStrip.strip_subset_range h hδ hδsmall
    (isOpen_image_sourceInterior (E := E) h hinj) hclose

/-- The whole uniform parameter-times-strip lies in the actual total image,
without a geometric openness premise or any restriction on the parameter space. -/
theorem parameter_strip_subset_total_image
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {P : Type*} [TopologicalSpace P]
    (f : C(P × (Segment × X), ℝ × X)) (hinj : ∀ p, Injective (fun q => f (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hclose : ∀ p q, |(f (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    (univ : Set P) ×ˢ strip X δ ⊆
      range (fun z : P × (Segment × X) => (z.1, f z)) := by
  apply CylinderImageStrip.parameter_strip_subset_total_image f hδ hδsmall _ hclose
  intro p
  let h : C(Segment × X, ℝ × X) :=
    ⟨fun q => f (p, q), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact isOpen_image_sourceInterior (E := E) h (hinj p)

omit E

/-- The paper's actual period-eight torus has the required boundaryless
finite-dimensional charts, derived from the existing circle charts. -/
theorem isOpen_image_sourceInterior_torus (m : ℕ)
    (h : C(Segment × (Fin m → AddCircle (8 : ℝ)), ℝ × (Fin m → AddCircle (8 : ℝ))))
    (hinj : Injective h) : IsOpen (h '' sourceInterior (Fin m → AddCircle (8 : ℝ))) := by
  let e : AddCircle (8 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (AddCircle (8 : ℝ)) :=
    e.symm.chartedSpace
  let : ChartedSpace (Fin m → EuclideanSpace ℝ (Fin 1)) (Fin m → AddCircle (8 : ℝ)) :=
    inferInstanceAs <| ChartedSpace (ModelPi (fun _ : Fin m => EuclideanSpace ℝ (Fin 1)))
      (Fin m → AddCircle (8 : ℝ))
  exact isOpen_image_sourceInterior (E := Fin m → EuclideanSpace ℝ (Fin 1)) h hinj

end CylinderInteriorOpen
