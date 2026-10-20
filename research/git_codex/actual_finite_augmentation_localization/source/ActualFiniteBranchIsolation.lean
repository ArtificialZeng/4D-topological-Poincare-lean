import ActualStandardCalibratedHalfhandle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualFiniteAugmentationLocalization
open ActualRelativeHalfhandlePairQuotient
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


/-- Literal SAME actual finite enlarged tail. -/
abbrev enlarged := Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated)

/-- All OTHER original whole images, excluding just the selected label. -/
def otherImages (s : Sum Ib Jt) : Set (CappedCylinder (U:Set P)) :=
  ⋃ t, ⋃ (_h : t≠s), handleRange F t

/-- This is one genuine open neighborhood of the ENTIRE selected whole
image; no pointwise or chart-dependent separation certificate is supplied. -/
def isolation (s : Sum Ib Jt) : Set (CappedCylinder (U:Set P)) := (otherImages F s)ᶜ

theorem handleRange_closed (s : Sum Ib Jt) : IsClosed (handleRange F s) := by
  rw [← range_handle F s]
  exact (handleClosedEmbedding F s).isClosed_range

theorem otherImages_closed (s : Sum Ib Jt) : IsClosed (otherImages F s) := by
  apply isClosed_iUnion_of_finite
  intro t
  exact isClosed_iUnion_of_finite (fun _ => handleRange_closed F t)

theorem own_disjoint_other (s : Sum Ib Jt) : Disjoint (handleRange F s) (otherImages F s) := by
  apply Set.disjoint_left.mpr
  intro x hx ho
  obtain ⟨t,ht⟩ := mem_iUnion.mp ho
  obtain ⟨ht,hxt⟩ := mem_iUnion.mp ht
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_handleRange F (mem_univ s) (mem_univ t) ht.symm) hx hxt

theorem isolation_open (s : Sum Ib Jt) : IsOpen (isolation F s) :=
  (otherImages_closed F s).isOpen_compl

theorem own_subset_isolation (s : Sum Ib Jt) : handleRange F s ⊆ isolation F s := by
  intro x hx ho
  exact Set.disjoint_left.mp (own_disjoint_other F s) hx ho

/-- Exact literal decomposition of Aplus into old tail and actual whole
ranges, expressed without changing the original finite family. -/
theorem mem_enlarged_iff (x : CappedCylinder (U:Set P)) :
    x∈enlarged F ↔ x∈Aold R m ∨ ∃t,x∈handleRange F t := by
  constructor
  · intro hx
    change x∈Aplus R m _ _ at hx
    rcases hx with (ho | hb) | ht
    · exact Or.inl ho
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hb
      exact Or.inr ⟨Sum.inl i,hi⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp ht
      exact Or.inr ⟨Sum.inr j,hj⟩
  · rintro (ho | ⟨s,hs⟩)
    · exact F.old_subset ho
    · cases s with
      | inl i => exact bottom_range_subset_Aplus R m _ _ i hs
      | inr j => exact top_range_subset_Aplus R m _ _ j hs

/-- On the internally produced isolation neighborhood, the TRUE finite
Aplus is exactly old tail union the SAME selected whole image. -/
theorem enlarged_iff_selected (s : Sum Ib Jt) {x : CappedCylinder (U:Set P)}
    (hx : x∈isolation F s) :
    x∈enlarged F ↔ x∈Aold R m ∨ x∈handleRange F s := by
  rw [mem_enlarged_iff]
  constructor
  · rintro (ho | ⟨t,ht⟩)
    · exact Or.inl ho
    · by_cases hts : t=s
      · exact Or.inr (hts ▸ ht)
      · exact False.elim (hx (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨hts,ht⟩⟩))
  · rintro (ho | hs)
    · exact Or.inl ho
    · exact Or.inr ⟨s,hs⟩

/-- If the old tail is also excluded, actual finite Aplus reduces to the
selected actual whole image; this is a theorem, not a local chart premise. -/
theorem enlarged_iff_selected_of_not_old (s : Sum Ib Jt) {x : CappedCylinder (U:Set P)}
    (hx : x∈isolation F s) (hnot : x∉Aold R m) :
    x∈enlarged F ↔ x∈handleRange F s := by
  rw [enlarged_iff_selected F s hx]
  exact or_iff_right hnot

end Poincare4D.ActualFiniteAugmentationLocalization
