import FiniteCompactOpenSeparation
import NativeArcTargetRestriction

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualDisjointNativeHalfhandleTargets
open NativeArcNormalLift NativeSmoothEndCollar

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) X]
  {I : Type*}

/-- Open target data produced around the *same* compact images. Each target
lies in the original native chart and in a prescribed common open protection set. -/
structure RestrictedNativeTargetFamily
    (A : I → PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞)
    (K : I → Set X) (B : Set X) where
  neighborhood : I → Set X
  isOpen : ∀ i, IsOpen (neighborhood i)
  contains : ∀ i, K i ⊆ neighborhood i
  subset_target : ∀ i, neighborhood i ⊆ (A i).target
  subset_protected : ∀ i, neighborhood i ⊆ B
  pairwiseDisjoint : Pairwise fun i j => Disjoint (neighborhood i) (neighborhood j)

/-- The neighborhoods and genuine restricted native partial diffeomorphisms
are internally constructed, also for an empty family; no desired-neighborhood
or inverse certificate is supplied. -/
theorem exists_restricted_native_target_family [T2Space X] [Finite I]
    (A : I → PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞)
    (K : I → Set X) (hK : ∀ i, IsCompact (K i))
    (hdis : Pairwise fun i j => Disjoint (K i) (K j))
    (hKA : ∀ i, K i ⊆ (A i).target)
    (B : Set X) (hB : IsOpen B) (hKB : ∀ i, K i ⊆ B) :
    Nonempty (RestrictedNativeTargetFamily A K B) := by
  obtain ⟨V, hV, hKV, hVO, hVV⟩ :=
    FiniteCompactOpenSeparation.exists_pairwise_disjoint_open K
      (fun i => (A i).target ∩ B) hK hdis
      (fun i => (A i).open_target.inter hB)
      (fun i x hx => ⟨hKA i hx, hKB i hx⟩)
  exact ⟨⟨V, hV, hKV, fun i x hx => (hVO i hx).1,
    fun i x hx => (hVO i hx).2, hVV⟩⟩

namespace RestrictedNativeTargetFamily
variable {A : I → PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞}
  {K : I → Set X} {B : Set X}

/-- Restriction uses the true inverse and never changes the original forward map. -/
def chart (N : RestrictedNativeTargetFamily A K B) (i : I) :
    PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞ :=
  restrictArcNativeTarget (A i) (N.neighborhood i) (N.isOpen i)

@[simp] theorem chart_apply (N : RestrictedNativeTargetFamily A K B)
    (i : I) (q : ArcEndParameters) : N.chart i q = A i q := rfl

@[simp] theorem chart_source (N : RestrictedNativeTargetFamily A K B)
    (i : I) (q : ArcEndParameters) :
    q ∈ (N.chart i).source ↔ q ∈ (A i).source ∧ A i q ∈ N.neighborhood i := Iff.rfl

@[simp] theorem chart_target (N : RestrictedNativeTargetFamily A K B) (i : I) :
    (N.chart i).target = N.neighborhood i := by
  change (A i).target ∩ N.neighborhood i = N.neighborhood i
  exact inter_eq_right.mpr (N.subset_target i)

theorem targets_pairwiseDisjoint (N : RestrictedNativeTargetFamily A K B) :
    Pairwise fun i j => Disjoint (N.chart i).target (N.chart j).target := by
  simpa only [N.chart_target] using N.pairwiseDisjoint

theorem target_subset_protected (N : RestrictedNativeTargetFamily A K B) (i : I) :
    (N.chart i).target ⊆ B := by
  rw [N.chart_target]
  exact N.subset_protected i

/-- Every old source point mapping into its compact whole image remains in the
restricted source. This includes all roofs, lateral faces, feet and corners
whenever the entire original closed parameter domain mapped into `K i`. -/
theorem source_of_image_mem (N : RestrictedNativeTargetFamily A K B)
    (i : I) (q : ArcEndParameters) (hq : q ∈ (A i).source) (hKq : A i q ∈ K i) :
    q ∈ (N.chart i).source :=
  ⟨hq, N.contains i hKq⟩

end RestrictedNativeTargetFamily
end Poincare4D.ActualDisjointNativeHalfhandleTargets
