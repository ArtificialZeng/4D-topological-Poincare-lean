import H3SelectedSphereTopology

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2 inc)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open DifferentialGeometry.Topology (Disk)

namespace Poincare4D.H3.OriginalImmersedLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

theorem original_middle_subset_first : (Bc.raw.Bhandles i).middle ⊆ T.N i 1 := by
  rw [← T.Nfirst i]
  exact T.Nnested i 0

theorem original_first_subset_seventh : T.N i 1 ⊆ T.N i 7 :=
  calc
    T.N i 1 ⊆ T.N i 2 := T.Nnested i 1
    _ ⊆ T.N i 3 := T.Nnested i 2
    _ ⊆ T.N i 4 := T.Nnested i 3
    _ ⊆ T.N i 5 := T.Nnested i 4
    _ ⊆ T.N i 6 := T.Nnested i 5
    _ ⊆ T.N i 7 := T.Nnested i 6

/-- Literal relative inclusions. They use the original nested sets. -/
def originalMiddleIntoFirst : C((Bc.raw.Bhandles i).middle, T.N i 1) :=
  inc _ _ (original_middle_subset_first (T := T) (i := i))

def originalFirstIntoSeventh : C(T.N i 1, T.N i 7) :=
  inc _ _ (original_first_subset_seventh (T := T) (i := i))

local notation "middleIntoFirst" => (originalMiddleIntoFirst (T := T) (i := i))
local notation "firstIntoSeventh" => (originalFirstIntoSeventh (T := T) (i := i))

/-- The restriction of the fixed Casson map to its actual preserved level. -/
def originalCassonOnFirst (B : BSystem T i) (t : unitInterval) : C(T.N i 1, T.N i 1) where
  toFun x := ⟨B.casson.map t x.val,
    (le_of_eq (B.casson_level t)) ⟨x.val,x.property,rfl⟩⟩
  continuous_toFun := ((B.casson.map t).continuous.comp continuous_subtype_val).subtype_mk _

theorem originalCassonOnFirst_injective (B : BSystem T i) (t : unitInterval) :
    Injective (originalCassonOnFirst B t) := fun _ _ h =>
  Subtype.ext ((B.casson.map t).injective (congrArg (fun x : T.N i 1 => x.val) h))

theorem original_ascending_eq (B : BSystem T i) (j : Fin (Bc.raw.Bhandles i).two) :
    ⇑(B.a j) = firstIntoSeventh ∘ middleIntoFirst ∘ (Bc.raw.Bhandles i).ascending j :=
  funext fun s => Subtype.ext (B.a_eq j s)

theorem original_descending_eq (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three) :
    ⇑(B.d k) = firstIntoSeventh ∘ originalCassonOnFirst B 1 ∘
      middleIntoFirst ∘ (Bc.raw.Bhandles i).descending k :=
  funext fun s => Subtype.ext (B.d_eq k s)

theorem original_first_interior_into_seventh (x : T.N i 1) :
    (letI := (T.Nsmooth i 1).charts; JFour.IsInteriorPoint x) →
      (letI := (T.Nsmooth i 7).charts; JFour.IsInteriorPoint (firstIntoSeventh x)) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 1) := (T.Nsmooth i 1).charts
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  exact interior_of_equal_dim_injection JFour JFour rfl (firstIntoSeventh).continuous
    (fun _ _ h => Subtype.ext (congrArg (fun y : T.N i 7 => y.val) h))

theorem original_Casson_preserves_first_interior (B : BSystem T i) (t : unitInterval) (x : T.N i 1) :
    let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 1) := (T.Nsmooth i 1).charts
    JFour.IsInteriorPoint x → JFour.IsInteriorPoint (originalCassonOnFirst B t x) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 1) := (T.Nsmooth i 1).charts
  exact interior_of_equal_dim_injection JFour JFour rfl (originalCassonOnFirst B t).continuous
    (originalCassonOnFirst_injective B t)

private theorem middle_tube_core_isInterior_in_first
    {q : C(Sphere2 × Disk 2, (Bc.raw.Bhandles i).middle)} (hq : Injective q) (s : Sphere2) :
    let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 1) := (T.Nsmooth i 1).charts
    JFour.IsInteriorPoint (middleIntoFirst (q (s, ⟨0, by simp⟩))) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 1) := (T.Nsmooth i 1).charts
  have hinc : Injective (middleIntoFirst) :=
    fun _ _ h => Subtype.ext (congrArg (fun y : T.N i 1 => y.val) h)
  exact tube_zero_isInterior
    ((middleIntoFirst).continuous.comp q.continuous) (hinc.comp hq) s

theorem original_ascending_interior (B : BSystem T i) (j : Fin (Bc.raw.Bhandles i).two) (s : Sphere2) :
    letI := (T.Nsmooth i 7).charts; JFour.IsInteriorPoint (B.a j s) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  have h := middle_tube_core_isInterior_in_first (T := T)
    ((Bc.raw.Bhandles i).ascending_tube_emb j).isEmbedding.injective s
  rw [(Bc.raw.Bhandles i).ascending_core j s _ rfl] at h
  change JFour.IsInteriorPoint ((⇑(B.a j)) s)
  rw [original_ascending_eq B j]
  exact original_first_interior_into_seventh _ h

theorem original_descending_interior (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three) (s : Sphere2) :
    letI := (T.Nsmooth i 7).charts; JFour.IsInteriorPoint (B.d k s) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  have h := middle_tube_core_isInterior_in_first (T := T)
    ((Bc.raw.Bhandles i).descending_tube_emb k).isEmbedding.injective s
  rw [(Bc.raw.Bhandles i).descending_core k s _ rfl] at h
  change JFour.IsInteriorPoint ((⇑(B.d k)) s)
  rw [original_descending_eq B k]
  exact original_first_interior_into_seventh _
    (original_Casson_preserves_first_interior B 1 _ h)

theorem original_selected_spheres_interior (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three)
    (j : Fin (Bc.raw.Bhandles i).two) :
    let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
    ∀ b y, JFour.IsInteriorPoint (selectedOriginalSheet B k j b y) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  change ∀ b y, JFour.IsInteriorPoint (selectedOriginalSheet B k j b y)
  intro b y
  cases b
  · exact original_descending_interior B k y
  · exact original_ascending_interior B j y

end Poincare4D.H3.OriginalImmersedLens
