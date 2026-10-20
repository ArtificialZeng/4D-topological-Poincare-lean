import FourDimensionalArcAvoidance

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.FiniteDisjointRegularArcFamily

/-- The actual image of the closed unit parameter interval. -/
def arcImage {M : Type*} (γ : ℝ → M) : Set M := γ '' Icc (0 : ℝ) 1

/-- The literal union of the interval images in an arbitrary indexed family. -/
def curveObstacles {ι M : Type*} (c : ι → ℝ → M) : Set M := ⋃ i, arcImage (c i)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  (I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H) [ChartedSpace H M]

/-- The full regular embedded interval-arc conclusion, on the original model and region. -/
structure RegularArcIn (D : Set M) (p q : M) (γ : ℝ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ
  source : γ 0 = p
  target : γ 1 = q
  stays : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D
  injOn : InjOn γ (Icc (0 : ℝ) 1)
  velocity : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ) ≠ 0

variable {I4}

/-- Enlargement of the allowed region preserves the entire regular arc package. -/
theorem RegularArcIn.mono {D E : Set M} {p q : M} {γ : ℝ → M}
    (hγ : RegularArcIn I4 D p q γ) (hDE : D ⊆ E) : RegularArcIn I4 E p q γ :=
  ⟨hγ.smooth, hγ.source, hγ.target, fun t ht => hDE (hγ.stays t ht), hγ.injOn, hγ.velocity⟩

/-- An explicit conjunction interface for consumers of the original arc producer. -/
theorem RegularArcIn.as_conjunction {D : Set M} {p q : M} {γ : ℝ → M}
    (hγ : RegularArcIn I4 D p q γ) :
    ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) ∧ InjOn γ (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ) ≠ 0 :=
  ⟨hγ.smooth, hγ.source, hγ.target, hγ.stays, hγ.injOn, hγ.velocity⟩

variable (I4) [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]

/-- The finite-obstacle producer on an arbitrary finite index type. Reindexing
uses a genuine equivalence, so the removed set is exactly the original union. -/
theorem exists_regular_arc_avoiding_finite {ι : Type*} [Fintype ι]
    (c : ι → ℝ → M) (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ (c i))
    {D : Set M} (hD : IsOpen D) {p q : M} (hpq : p ≠ q)
    (hp : p ∈ D \ curveObstacles c) (hq : q ∈ D \ curveObstacles c)
    (hjoin : JoinedIn D p q) :
    ∃ γ : ℝ → M, RegularArcIn I4 (D \ curveObstacles c) p q γ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let cFin : Fin (Fintype.card ι) → ℝ → M := fun j => c (e j)
  have hobs : FourDimensionalArcAvoidance.obstacles cFin = curveObstacles c := by
    ext x
    simp only [FourDimensionalArcAvoidance.obstacles, curveObstacles, arcImage, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e j, hj⟩
    · rintro ⟨i, hi⟩
      refine ⟨e.symm i, ?_⟩
      change x ∈ c (e (e.symm i)) '' Icc (0 : ℝ) 1
      rwa [e.apply_symm_apply]
  obtain ⟨γ, hsm, hsource, htarget, hstays, hinj, hvelocity⟩ :=
    FourDimensionalArcAvoidance.exists_regular_embedded_arc_avoiding I4 cFin
      (fun j => hc (e j)) hD hpq
      (by simpa only [hobs] using hp) (by simpa only [hobs] using hq) hjoin
  refine ⟨γ, hsm, hsource, htarget, ?_, hinj, hvelocity⟩
  simpa only [hobs] using hstays

end Poincare4D.FiniteDisjointRegularArcFamily
