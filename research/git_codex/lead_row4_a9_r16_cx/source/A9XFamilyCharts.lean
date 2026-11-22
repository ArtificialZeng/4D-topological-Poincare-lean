import R34IntersectionDefs

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34.R2

abbrev SheetFamily (I : Type*) := Σ _ : I, Plane

variable {I : Type*}

private def familyIn (i : I) : OpenPartialHomeomorph Plane (SheetFamily I) :=
  IsOpenEmbedding.toOpenPartialHomeomorph (fun x : Plane => (⟨i,x⟩ : SheetFamily I))
    (IsOpenEmbedding.sigmaMk (σ := fun _ : I => Plane) (i := i))

private theorem familyIn_inverse (i : I) (x : Plane) :
    (familyIn i).symm ⟨i,x⟩ = x :=
  (familyIn i).left_inv (x := x) (by simp [familyIn])

private def familyChart (C : I → OrientedCharts Plane Plane) (p : SheetFamily I) :
    OpenPartialHomeomorph (SheetFamily I) Plane :=
  (familyIn p.1).symm.trans ((C p.1).chart p.2)

private theorem familyChart_tag {C : I → OrientedCharts Plane Plane} {p q : SheetFamily I}
    (h : q ∈ (familyChart C p).source) : q.1 = p.1 := by
  have hi : q ∈ (familyIn p.1).target := h.1
  rw [familyIn, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hi
  obtain ⟨x,hx⟩ := hi
  exact (congrArg Sigma.fst hx).symm

private theorem familyChart_source (C : I → OrientedCharts Plane Plane) (i : I) (p q : Plane) :
    (⟨i,q⟩ : SheetFamily I) ∈ (familyChart C ⟨i,p⟩).source ↔ q ∈ ((C i).chart p).source := by
  change (⟨i,q⟩ : SheetFamily I) ∈ (familyIn i).target ∧
    (familyIn i).symm ⟨i,q⟩ ∈ ((C i).chart p).source ↔ _
  rw [familyIn_inverse]
  exact and_iff_right ((familyIn i).map_source (x := q) (by simp [familyIn]))

private theorem familyChart_target (C : I → OrientedCharts Plane Plane) (i : I) (p : Plane) :
    (familyChart C ⟨i,p⟩).target = ((C i).chart p).target := by
  simp [familyChart,familyIn]

private theorem familyChart_apply (C : I → OrientedCharts Plane Plane) (i : I) (p q : Plane) :
    familyChart C ⟨i,p⟩ ⟨i,q⟩ = (C i).chart p q := by
  change (C i).chart p ((familyIn i).symm ⟨i,q⟩) = _
  rw [familyIn_inverse]

private theorem familyChart_symm_apply (C : I → OrientedCharts Plane Plane)
    (i : I) (p q : Plane) :
    (familyChart C ⟨i,p⟩).symm q = ⟨i,((C i).chart p).symm q⟩ := rfl

private theorem familyTransition (C : I → OrientedCharts Plane Plane) (i : I) (p q : Plane) :
    familyChart C ⟨i,q⟩ ∘ (familyChart C ⟨i,p⟩).symm =
      (C i).chart q ∘ ((C i).chart p).symm := by
  funext x
  simp only [Function.comp_apply,familyChart_symm_apply,familyChart_apply]

/-- Disjoint source summands preserve each core chart and orientation exactly. -/
def familyCharts (C : I → OrientedCharts Plane Plane) : OrientedCharts Plane (SheetFamily I) where
  regular := {p | p.2 ∈ (C p.1).regular}
  open_regular := isOpen_sigma_iff.mpr (fun i => (C i).open_regular)
  chart := familyChart C
  source_subset := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have he : j = i := familyChart_tag h
    subst j
    exact (C i).source_subset p ((familyChart_source C i p q).mp h)
  mem_source := by
    rintro ⟨i,p⟩ h
    exact (familyChart_source C i p p).mpr ((C i).mem_source p h)
  smooth_transition := by
    rintro ⟨i,p⟩ ⟨j,q⟩
    by_cases h : i = j
    · subst j
      rw [familyTransition]
      apply ((C i).smooth_transition p q).mono
      intro x hx
      refine ⟨?_,?_⟩
      · simpa only [familyChart_target] using hx.1
      · have ha := hx.2
        change (familyChart C ⟨i,p⟩).symm x ∈ (familyChart C ⟨i,q⟩).source at ha
        rw [familyChart_symm_apply] at ha
        exact (familyChart_source C i q _).mp ha
    · intro x hx
      have ha := hx.2
      change (familyChart C ⟨i,p⟩).symm x ∈ (familyChart C ⟨j,q⟩).source at ha
      rw [familyChart_symm_apply] at ha
      exact (h (familyChart_tag ha)).elim
  positive_transition := by
    rintro ⟨i,p⟩ ⟨j,q⟩ z hp hq
    have he : i = j := (familyChart_tag hp).symm.trans (familyChart_tag hq)
    subst j
    rcases z with ⟨k,z⟩
    have he : k = i := familyChart_tag hp
    subst k
    rw [familyTransition,familyChart_apply]
    exact (C i).positive_transition p q z ((familyChart_source C i p z).mp hp)
      ((familyChart_source C i q z).mp hq)

variable {X : Type*} [TopologicalSpace X] {M : IntersectionAmbient X}

def familyMap (f : I → C(Plane,X)) : C(SheetFamily I,X) :=
  ⟨fun p => f p.1 p.2, continuous_sigma_iff.mpr (fun i => (f i).continuous)⟩

def familyImmersion (f : I → C(Plane,X)) (S : ∀ i, ImmersedSurface M (f i)) :
    ImmersedSurface M (familyMap f) where
  source := familyCharts (fun i => (S i).source)
  image_regular := by rintro ⟨i,p⟩ hp; exact (S i).image_regular p hp
  smooth := by
    rintro ⟨i,p⟩ hp
    have he : sheetCoordinates M (familyCharts (fun i => (S i).source)) (familyMap f) ⟨i,p⟩
        (f i p) = sheetCoordinates M (S i).source (f i) p (f i p) := rfl
    change ContDiffAt ℝ ∞ (sheetCoordinates M (familyCharts (fun i => (S i).source))
      (familyMap f) ⟨i,p⟩ (f i p)) (familyChart (fun i => (S i).source) ⟨i,p⟩ ⟨i,p⟩)
    rw [he,familyChart_apply]
    exact (S i).smooth p hp
  rank_two := by
    rintro ⟨i,p⟩ hp
    have he : sheetCoordinates M (familyCharts (fun i => (S i).source)) (familyMap f) ⟨i,p⟩
        (f i p) = sheetCoordinates M (S i).source (f i) p (f i p) := rfl
    change Function.Injective (fderiv ℝ (sheetCoordinates M (familyCharts (fun i => (S i).source))
      (familyMap f) ⟨i,p⟩ (f i p)) (familyChart (fun i => (S i).source) ⟨i,p⟩ ⟨i,p⟩))
    rw [he,familyChart_apply]
    exact (S i).rank_two p hp

theorem familyTransverseAt_iff {A : Type*} [TopologicalSpace A]
    {g : C(A,X)} (F : ImmersedSurface M g)
    (f : I → C(Plane,X)) (S : ∀ i, ImmersedSurface M (f i))
    (p : A) (i : I) (q : Plane) :
    TransverseAt F (familyImmersion f S) p ⟨i,q⟩ ↔ TransverseAt F (S i) p q := by
  have h : intersectionDerivative F (familyImmersion f S) p ⟨i,q⟩ =
      intersectionDerivative F (S i) p q := by
    unfold intersectionDerivative
    have he : sheetCoordinates M (familyCharts (fun i => (S i).source)) (familyMap f) ⟨i,q⟩
        (g p) = sheetCoordinates M (S i).source (f i) q (g p) := rfl
    change _ = (fderiv ℝ (sheetCoordinates M F.source g p (g p)) (F.source.chart p p)).coprod
      (fderiv ℝ _ _)
    rw [← he]
    congr 2
    exact familyChart_apply _ _ _ _
  constructor
  · intro v
    exact ⟨v.first_regular,v.second_regular,v.incidence,h ▸ v.determinant_ne⟩
  · intro v
    exact ⟨v.first_regular,v.second_regular,v.incidence,h.symm ▸ v.determinant_ne⟩

end Poincare4D.A9X
