import I3UHalfSurvivors
import I3UContourCount

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

abbrev ContoursOf {Z : Type} [TopologicalSpace Z] (A : Set Z) :=
  {C : Set Z // ∃ p ∈ A, C = connectedComponentIn A p}

/-- When a half exchange leaves the other disks unchanged, an injection
of the changed disk's contours into its old contours suffices for the
full family to have finite and nonincreasing complexity. -/
theorem indexed_contours_le_of_one_replacement {Z ι : Type} [TopologicalSpace Z]
    {old new : ι → Set Z} {i : ι}
    (hFinite : Finite (IndexedContours old))
    (j : ContoursOf (new i) → ContoursOf (old i)) (hj : Injective j)
    (hOther : ∀ k, k ≠ i → new k = old k) :
    Finite (IndexedContours new) ∧ Nat.card (IndexedContours new) ≤ Nat.card (IndexedContours old) := by
  classical
  have hLocal (k : ι) : ∃ g : ContoursOf (new k) → ContoursOf (old k), Injective g := by
    by_cases h : k = i
    · subst k
      exact ⟨j,hj⟩
    · rw [hOther k h]
      exact ⟨id,injective_id⟩
  choose g hg using hLocal
  let f : IndexedContours new → IndexedContours old := fun a => ⟨a.1,g a.1 a.2⟩
  have hf : Injective f := by
    rintro ⟨k,a⟩ ⟨l,b⟩ h
    have he : k = l := congrArg Sigma.fst h
    subst l
    have he' : g k a = g k b := by
      change ((⟨k,g k a⟩ : IndexedContours old) = ⟨k,g k b⟩) at h
      simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
    exact congrArg (Sigma.mk k) (hg k he')
  letI : Finite (IndexedContours old) := hFinite
  letI : Finite (IndexedContours new) := Finite.of_injective f hf
  letI : Fintype (IndexedContours old) := Fintype.ofFinite _
  letI : Fintype (IndexedContours new) := Fintype.ofFinite _
  exact ⟨inferInstance,by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf⟩

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The total contour bound after the half move is determined by the
changed disk once the other observed reads avoid the support. -/
theorem half_patch_contours_finite_and_le {B X : Set (W U)} {N : NeatFrontier U X}
    {n : ℕ} (S : ExchangeState B n N) (C : BoundaryCut S.geometry)
    (M : HalfExchange B N) (r : M.Result) (patch : Disk 2 → W U)
    (hOther : ∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window))
    (e : contourComponents r.neat patch → contourComponents N (S.geometry.disk C.i).read)
    (he : Injective e) :
    let F := IndexedContours (fun j => diskFrontierPreimage r.neat
      (if j = C.i then patch else (S.geometry.disk j).read))
    Finite F ∧ Nat.card F ≤ S.complexity := by
  let old := fun j => diskFrontierPreimage N (S.geometry.disk j).read
  let new := fun j => diskFrontierPreimage r.neat (if j = C.i then patch else (S.geometry.disk j).read)
  have hAt : new C.i = diskFrontierPreimage r.neat patch := by simp [new]
  have hRest (j : Fin S.geometry.presentation.count) (hj : j ≠ C.i) : new j = old j := by
    simpa only [new,old,if_neg hj] using
      (disk_survives_off_exchange r.outside (S.geometry.disk j) (hOther j hj)).1
  have hF : Finite (IndexedContours old) := S.finite_contours
  have hLoc : ∃ g : ContoursOf (new C.i) → ContoursOf (old C.i), Injective g := by
    rw [hAt]
    exact ⟨e,he⟩
  obtain ⟨g,hg⟩ := hLoc
  exact indexed_contours_le_of_one_replacement hF g hg hRest

end Poincare4D.H1.Handle.I3U
