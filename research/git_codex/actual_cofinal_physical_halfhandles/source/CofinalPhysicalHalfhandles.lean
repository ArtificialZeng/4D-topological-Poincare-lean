import CofinalFiniteAugmentation
import OriginalPhysicalStageRefinement
import ActualProperHalfhandleHomotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualCofinalPhysicalHalfhandles
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualCofinalFiniteAugmentation OriginalFinitePi0Augmentation
  ActualPhysicalStageRefinement ActualPhysicalForestConnectivity
  ActualHalfhandleAdjunction ActualCompactProperHalfhandleHomotopy
  ActualFiniteSmoothRetainedHalfhandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable (F : CofinalFamily R)

/-- The NEW physical refinement of each very same original selected D.
This is not identified with the old whole-image augmentation. -/
def physicalTail (n : ℕ) : Set (CappedCylinder (U:Set P)) := Aphys (F.stage n)

theorem physicalTail_closed (n : ℕ) : IsClosed (physicalTail F n) :=
  Aphys_closed (F.stage n)

theorem physicalTail_subset_old (n : ℕ) : physicalTail F n ⊆ F.tail n :=
  Aphys_subset_original (F.stage n)

theorem middle_subset_physicalTail (n : ℕ) : retainedSet R (F.k n) ⊆ physicalTail F n :=
  middle_subset_Aphys (F.stage n)

theorem deep_subset_physicalTail (n : ℕ) :
    retainedSet R (F.j (n+1)) ⊆ physicalTail F n :=
  deep_subset_Aphys (F.stage n)

theorem physicalTail_subset_lower (n : ℕ) : physicalTail F n ⊆ retainedSet R (F.j n) :=
  (physicalTail_subset_old F n).trans (F.lower_subset n)

/-- Genuine nesting uses the SAME original interleaved levels, not a new
choice of physical families or an equality of the two enlargements. -/
theorem physicalTail_next_subset (n : ℕ) : physicalTail F (n+1) ⊆ physicalTail F n :=
  (physicalTail_subset_lower F (n+1)).trans (deep_subset_physicalTail F n)

theorem physicalTail_antitone : Antitone (physicalTail F) :=
  antitone_nat_of_succ_le (physicalTail_next_subset F)

theorem physicalTail_cofinal (m : ℕ) : ∃ n : ℕ, physicalTail F n ⊆ retainedSet R m := by
  obtain ⟨n,hn⟩ := F.cofinal_original m
  exact ⟨n,(physicalTail_subset_old F n).trans hn⟩

theorem physicalTail_nonempty (n : ℕ) : (physicalTail F n).Nonempty :=
  (retainedSet_nonempty R (F.j (n+1))).mono (deep_subset_physicalTail F n)

theorem physicalTail_compact_complement (n : ℕ) :
    IsCompact (closure ((physicalTail F n)ᶜ)) :=
  (isCompact_closure_retained_compl R (F.k n)).of_isClosed_subset isClosed_closure
    (closure_mono (compl_subset_compl.mpr (middle_subset_physicalTail F n)))

/-- EVERY compact set escapes the physical family. The already proved
filled-hole argument for the old family is used in its valid subset direction. -/
theorem physicalTail_escapes_compact (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K) :
    ∃ n : ℕ, Disjoint K (physicalTail F n) := by
  obtain ⟨n,hn⟩ := F.eventually_disjoint_compact K hK
  exact ⟨n,hn.mono_right (physicalTail_subset_old F n)⟩

/-- Both literal physical traces are preserved, although the whole tails
are generally different sets. -/
theorem bottom_trace_eq (n : ℕ) :
    bottom (U:Set P) ⁻¹' physicalTail F n = F.endTrace (bottom (U:Set P)) n :=
  Aphys_bottom_trace (F.stage n)

theorem top_trace_eq (n : ℕ) :
    top (U:Set P) ⁻¹' physicalTail F n = F.endTrace (top (U:Set P)) n :=
  Aphys_top_trace (F.stage n)

variable {X : Type} [TopologicalSpace X]

def endTrace (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) : Set X :=
  e ⁻¹' physicalTail F n

def endToTail (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) :
    C(endTrace F e n,physicalTail F n) where
  toFun x := ⟨e x.val,x.property⟩
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _

def toOriginal (n : ℕ) : C(physicalTail F n,retainedSet R (F.j n)) where
  toFun x := ⟨x.val,physicalTail_subset_lower F n x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def endToPrevious (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) :
    C(endTrace F e (n+1),endTrace F e n) where
  toFun x := ⟨x.val,physicalTail_next_subset F n x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Equality is pushed covariantly to the TRUE ORIGINAL deep tail.
No equality in the middle tail is reflected into a smaller set. -/
theorem next_component_to_original (e : C(X,CappedCylinder (U:Set P))) (n : ℕ)
    (x y : endTrace F e (n+1))
    (hxy : componentMap (endToTail F e (n+1)) (ConnectedComponents.mk x) =
      componentMap (endToTail F e (n+1)) (ConnectedComponents.mk y)) :
    physicalComponentToW R e (F.j (n+1))
      (ConnectedComponents.mk ⟨x.val,physicalTail_subset_lower F (n+1) x.property⟩) =
    physicalComponentToW R e (F.j (n+1))
      (ConnectedComponents.mk ⟨y.val,physicalTail_subset_lower F (n+1) y.property⟩) := by
  have h := congrArg (componentMap (toOriginal F (n+1))) hxy
  simp only [componentMap_mk] at h
  exact h

theorem bottom_next_kernel_joined (n : ℕ)
    (x y : endTrace F (bottom (U:Set P)) (n+1))
    (hxy : componentMap (endToTail F (bottom (U:Set P)) (n+1)) (ConnectedComponents.mk x) =
      componentMap (endToTail F (bottom (U:Set P)) (n+1)) (ConnectedComponents.mk y)) :
    JoinedIn (endTrace F (bottom (U:Set P)) n) x.val y.val :=
  Aphys_bottom_uniform_connectivity (F.stage n)
    ⟨x.val,physicalTail_subset_lower F (n+1) x.property⟩
    ⟨y.val,physicalTail_subset_lower F (n+1) y.property⟩
    (next_component_to_original F _ n x y hxy)

theorem top_next_kernel_joined (n : ℕ)
    (x y : endTrace F (top (U:Set P)) (n+1))
    (hxy : componentMap (endToTail F (top (U:Set P)) (n+1)) (ConnectedComponents.mk x) =
      componentMap (endToTail F (top (U:Set P)) (n+1)) (ConnectedComponents.mk y)) :
    JoinedIn (endTrace F (top (U:Set P)) n) x.val y.val :=
  Aphys_top_uniform_connectivity (F.stage n)
    ⟨x.val,physicalTail_subset_lower F (n+1) x.property⟩
    ⟨y.val,physicalTail_subset_lower F (n+1) y.property⟩
    (next_component_to_original F _ n x y hxy)

def OneStepKernelControl (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) : Prop :=
  ∀ c d : ConnectedComponents (endTrace F e (n+1)),
    componentMap (endToTail F e (n+1)) c = componentMap (endToTail F e (n+1)) d →
    componentMap (endToPrevious F e n) c = componentMap (endToPrevious F e n) d

theorem bottom_one_step_kernel (n : ℕ) : OneStepKernelControl F (bottom (U:Set P)) n := by
  intro c d hcd
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
  exact CofinalFamily.component_eq_of_joinedIn _ _ (bottom_next_kernel_joined F n x y hcd)

theorem top_one_step_kernel (n : ℕ) : OneStepKernelControl F (top (U:Set P)) n := by
  intro c d hcd
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
  exact CofinalFamily.component_eq_of_joinedIn _ _ (top_next_kernel_joined F n x y hcd)

/-- This is the actual collapse of the NEW physical G family; no old
homotopy is restricted or extended across its free boundary. -/
def physicalCollapse (n : ℕ) : C(I × physicalTail F n,physicalTail F n) :=
  actualCollapse (physicalFamily (F.stage n))

def physicalCore (n : ℕ) : Set (physicalTail F n) :=
  {y | y.val ∈ retainedSet R (F.k n) ∨
    y.val ∈ range (bottom (U:Set P)) ∨ y.val ∈ range (top (U:Set P))}

def CompactProperCollapseControl (n : ℕ) : Prop :=
  ∃ K : Set (physicalTail F n), IsCompact K ∧
    (∀ (u : I) (y : physicalTail F n), y ∉ K → physicalCollapse F n (u,y) = y) ∧
    (∀ u : I, MapsTo (fun y : physicalTail F n => physicalCollapse F n (u,y)) K K) ∧
    IsProperMap (physicalCollapse F n) ∧
    (∀ C : Set (physicalTail F n), IsCompact C → IsCompact ((physicalCollapse F n) ⁻¹' C)) ∧
    (∀ u : I, IsProperMap (fun y : physicalTail F n => physicalCollapse F n (u,y))) ∧
    (∀ (u : I) (y : physicalTail F n), y ∈ physicalCore F n → physicalCollapse F n (u,y) = y) ∧
    (∀ y : physicalTail F n, physicalCollapse F n (0,y) = y) ∧
    (∀ y : physicalTail F n, physicalCollapse F n (1,y) ∈ physicalCore F n)

theorem physical_compact_proper_collapse (n : ℕ) : CompactProperCollapseControl F n :=
  exists_actual_compact_proper_relative_collapse (physicalFamily (F.stage n))

/-- ONLY the original R supplies the SAME selected cofinal system of physical
refinements, genuine nesting/escape and two physical pro-kernel controls,
together with the actual proper relative collapse of each NEW family.
This is not levelwise pi0 injectivity, a boundary bicollar/rounding,
relative handle exchange, Whitney/DET, or a global proper product. -/
theorem exists_original_cofinal_physical_control (R : OriginalRealization U) :
    ∃ F : CofinalFamily R, Antitone (physicalTail F) ∧
      (∀ n : ℕ, IsClosed (physicalTail F n) ∧ (physicalTail F n).Nonempty ∧
        IsCompact (closure ((physicalTail F n)ᶜ))) ∧
      (∀ K : Set (CappedCylinder (U:Set P)), IsCompact K →
        ∃ n : ℕ, Disjoint K (physicalTail F n)) ∧
      (∀ n : ℕ,
        bottom (U:Set P) ⁻¹' physicalTail F n = F.endTrace (bottom (U:Set P)) n ∧
        top (U:Set P) ⁻¹' physicalTail F n = F.endTrace (top (U:Set P)) n) ∧
      ∀ n : ℕ, OneStepKernelControl F (bottom (U:Set P)) n ∧
        OneStepKernelControl F (top (U:Set P)) n ∧ CompactProperCollapseControl F n := by
  obtain ⟨F⟩ := exists_cofinal_family R
  exact ⟨F,physicalTail_antitone F,
    fun n => ⟨physicalTail_closed F n,physicalTail_nonempty F n,physicalTail_compact_complement F n⟩,
    physicalTail_escapes_compact F,fun n => ⟨bottom_trace_eq F n,top_trace_eq F n⟩,
    fun n => ⟨bottom_one_step_kernel F n,top_one_step_kernel F n,physical_compact_proper_collapse F n⟩⟩

end Poincare4D.ActualCofinalPhysicalHalfhandles
