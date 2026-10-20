import ClosedFeetAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualPhysicalBaseAdjunction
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


/-- The actual old P-valued trace, before new base attachment. -/
abbrev bottomOld : Set P := bottom (U:Set P) ⁻¹' Aold R m
/-- The actual old U-valued trace. -/
abbrev topOld : Set U := top (U:Set P) ⁻¹' Aold R m

/-- Entire original bottom bases, with their original dependent radii. -/
abbrev BottomLabels := Σ i : Ib, ClosedArcTubeDomain (F.Sb i).calibrated.base.radius
/-- Entire original top bases. -/
abbrev TopLabels := Σ j : Jt, ClosedArcTubeDomain (F.St j).calibrated.base.radius

def bottomBaseMap : BottomLabels F → P := fun z => (F.Sb z.1).calibrated.base.map z.2
def topBaseMap : TopLabels F → U := fun z => (F.St z.1).calibrated.base.map z.2

/-- Feet are the actual axis-zero and axis-one faces, including their entire
normal disks. They are not defined by a kernel. -/
def bottomFeet : Set (BottomLabels F) := {z | (z.2.1:ℝ)=0 ∨ (z.2.1:ℝ)=1}
def topFeet : Set (TopLabels F) := {z | (z.2.1:ℝ)=0 ∨ (z.2.1:ℝ)=1}

abbrev BottomSource := bottomOld (R:=R) (m:=m) ⊕ BottomLabels F
abbrev TopSource := topOld (R:=R) (m:=m) ⊕ TopLabels F

def bottomComparison : BottomSource F → P :=
  ClosedFeet.comparison bottomOld (bottomBaseMap F)
def topComparison : TopSource F → U :=
  ClosedFeet.comparison topOld (topBaseMap F)

/-- Genuine base labels embed in the SAME original whole labels at zero
inward normal clock. No labels or maps are changed. -/
def bottomLabelsIntoWhole (z : BottomLabels F) :
    Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s) :=
  ⟨Sum.inl z.1,(z.2,(0:I))⟩
def topLabelsIntoWhole (z : TopLabels F) :
    Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s) :=
  ⟨Sum.inr z.1,(z.2,(0:I))⟩

theorem bottomLabelsIntoWhole_injective : Injective (bottomLabelsIntoWhole F) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  have hij : i=j := Sum.inl.inj (congrArg Sigma.fst h)
  subst j
  have hzw : z=w := by simpa [bottomLabelsIntoWhole] using h
  subst w
  rfl

theorem topLabelsIntoWhole_injective : Injective (topLabelsIntoWhole F) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  have hij : i=j := Sum.inr.inj (congrArg Sigma.fst h)
  subst j
  have hzw : z=w := by simpa [topLabelsIntoWhole] using h
  subst w
  rfl

theorem bottomBaseMap_injective : Injective (bottomBaseMap F) := by
  intro z w h
  apply bottomLabelsIntoWhole_injective F
  apply totalHandleMap_injective F
  change (F.Sb z.1).calibrated.map (z.2,(0:I)) =
    (F.Sb w.1).calibrated.map (w.2,(0:I))
  rw [(F.Sb z.1).calibrated.zero,(F.Sb w.1).calibrated.zero]
  exact congrArg (bottom (U:Set P)) h

theorem topBaseMap_injective : Injective (topBaseMap F) := by
  intro z w h
  apply topLabelsIntoWhole_injective F
  apply totalHandleMap_injective F
  change (F.St z.1).calibrated.map (z.2,(0:I)) =
    (F.St w.1).calibrated.map (w.2,(0:I))
  rw [(F.St z.1).calibrated.zero,(F.St w.1).calibrated.zero]
  exact congrArg (top (U:Set P)) h

theorem continuous_bottomBaseMap : Continuous (bottomBaseMap F) :=
  continuous_sigma (fun i => (F.Sb i).calibrated.base.closed_embedding.continuous)
theorem continuous_topBaseMap : Continuous (topBaseMap F) :=
  continuous_sigma (fun j => (F.St j).calibrated.base.closed_embedding.continuous)

theorem bottomOld_closed : IsClosed (bottomOld (R:=R) (m:=m)) :=
  (Aold_closed R m).preimage (bottom (U:Set P)).continuous
theorem topOld_closed : IsClosed (topOld (R:=R) (m:=m)) :=
  (Aold_closed R m).preimage (top (U:Set P)).continuous

theorem bottomBaseMap_mem_old_iff (z : BottomLabels F) :
    bottomBaseMap F z ∈ bottomOld (R:=R) (m:=m) ↔ z ∈ bottomFeet F :=
  bottom_base_old_iff_two_feet F z.1 z.2
theorem topBaseMap_mem_old_iff (z : TopLabels F) :
    topBaseMap F z ∈ topOld (R:=R) (m:=m) ↔ z ∈ topFeet F :=
  top_base_old_iff_two_feet F z.1 z.2

theorem continuous_bottomComparison : Continuous (bottomComparison F) :=
  ClosedFeet.continuous_comparison bottomOld (bottomBaseMap F) (continuous_bottomBaseMap F)
theorem continuous_topComparison : Continuous (topComparison F) :=
  ClosedFeet.continuous_comparison topOld (topBaseMap F) (continuous_topBaseMap F)

theorem isClosedMap_bottomComparison : IsClosedMap (bottomComparison F) :=
  ClosedFeet.isClosedMap_comparison bottomOld (bottomBaseMap F)
    (bottomOld_closed (R:=R) (m:=m)) (continuous_bottomBaseMap F)
theorem isClosedMap_topComparison : IsClosedMap (topComparison F) :=
  ClosedFeet.isClosedMap_comparison topOld (topBaseMap F)
    (topOld_closed (R:=R) (m:=m)) (continuous_topBaseMap F)

/-- The separate 4D source has exactly the actual bottom physical trace as
its range, including empty attachment families. -/
theorem range_bottomComparison : range (bottomComparison F) = physicalBottomTrace F := by
  rw [physicalBottomTrace,Aplus_bottom_preimage]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    cases x with
    | inl a => exact Or.inl a.property
    | inr z => exact Or.inr (mem_iUnion.mpr ⟨z.1,⟨z.2,rfl⟩⟩)
  · rintro (hp | hp)
    · exact ⟨Sum.inl ⟨p,hp⟩,rfl⟩
    · obtain ⟨i,z,hz⟩ := mem_iUnion.mp hp
      exact ⟨Sum.inr ⟨i,z⟩,hz⟩

theorem range_topComparison : range (topComparison F) = physicalTopTrace F := by
  rw [physicalTopTrace,Aplus_top_preimage]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    cases x with
    | inl a => exact Or.inl a.property
    | inr z => exact Or.inr (mem_iUnion.mpr ⟨z.1,⟨z.2,rfl⟩⟩)
  · rintro (hp | hp)
    · exact ⟨Sum.inl ⟨p,hp⟩,rfl⟩
    · obtain ⟨i,z,hz⟩ := mem_iUnion.mp hp
      exact ⟨Sum.inr ⟨i,z⟩,hz⟩

end Poincare4D.ActualPhysicalBaseAdjunction
