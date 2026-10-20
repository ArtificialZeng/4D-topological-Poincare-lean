import ActualFiniteSmoothRetainedHalfhandles
import Mathlib.Topology.Maps.Strict.Basic
import Mathlib.Topology.Constructions.SumProd

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles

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


/-- The actual dependent radius of the actual whole half-handle attached at
the finite index `s : Sum Ib Jt`. -/
abbrev handleRadius (s : Sum Ib Jt) : ℝ :=
  match s with
  | Sum.inl i => (F.Sb i).calibrated.base.radius
  | Sum.inr j => (F.St j).calibrated.base.radius

/-- The actual whole range carried by the chosen half-handle at `s`.  This is
definitionally the range family appearing in `F.pairwiseDisjoint`. -/
def handleRange (s : Sum Ib Jt) : Set (↑(CappedCylinder (U:Set P))) :=
  match s with
  | Sum.inl i => range (F.Sb i).calibrated.map
  | Sum.inr j => range (F.St j).calibrated.map

/-- The actual whole map out of the finite disjoint sum of the actual whole
handle domains. -/
def totalHandleMap : (Σ s : Sum Ib Jt,
    WholeHalfHandleDomain (handleRadius F s)) → (↑(CappedCylinder (U:Set P)))
  | ⟨Sum.inl i, z⟩ => (F.Sb i).calibrated.map z
  | ⟨Sum.inr j, z⟩ => (F.St j).calibrated.map z

/-- The actual domain of the adjunction: the old closed tail as a subtype,
together with the disjoint sum of the actual whole half-handle domains. -/
abbrev TotalSpace : Type :=
  Aold R m ⊕ (Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s))

/-- The actual comparison map `q` on `S`: the original inclusion on the old
tail and the actual chosen whole map on each handle branch. -/
def totalMap : TotalSpace F → ↑(CappedCylinder (U:Set P)) :=
  Sum.elim Subtype.val (totalHandleMap F)

omit [Fintype Ib] [Fintype Jt] in
/-- The actual whole map of every chosen half-handle is a closed embedding on
its actual whole domain. -/
theorem handleClosedEmbedding (s : Sum Ib Jt) :
    IsClosedEmbedding (fun z : WholeHalfHandleDomain (handleRadius F s) =>
      totalHandleMap F ⟨s, z⟩) := by
  cases s with
  | inl i => exact (F.Sb i).calibrated.closed_embedding
  | inr j => exact (F.St j).calibrated.closed_embedding

omit [Fintype Ib] [Fintype Jt] in
/-- In particular the actual whole map of every chosen half-handle is closed. -/
theorem handleIsClosedMap (s : Sum Ib Jt) :
    IsClosedMap (fun z : WholeHalfHandleDomain (handleRadius F s) =>
      totalHandleMap F ⟨s, z⟩) :=
  (handleClosedEmbedding F s).isClosedMap

omit [Fintype Ib] [Fintype Jt] in
/-- The actual whole range of a handle branch is the corresponding member of
the actual DS141 pairwise-disjoint range family. -/
theorem range_handle (s : Sum Ib Jt) :
    range (fun z : WholeHalfHandleDomain (handleRadius F s) =>
      totalHandleMap F ⟨s, z⟩) = handleRange F s := by
  cases s <;> rfl

omit [Fintype Ib] [Fintype Jt] in
/-- The actual branch range family is pairwise disjoint, exactly as supplied
by the chosen DS141 family. -/
theorem pairwiseDisjoint_handleRange :
    Set.univ.PairwiseDisjoint (handleRange F) := by
  intro a ha b hb hab
  have h := F.pairwiseDisjoint ha hb hab
  cases a <;> cases b <;> simpa only [onFun, handleRange] using h

/-- The actual branch map out of the finite disjoint sum of the whole handle
domains is closed.  Finiteness of `Sum Ib Jt` is used only for the finite
union of the closed images. -/
theorem isClosedMap_totalHandleMap : IsClosedMap (totalHandleMap F) := by
  intro C hC
  have hfib : ∀ s : Sum Ib Jt,
      IsClosed (Sigma.mk (β := fun s : Sum Ib Jt => WholeHalfHandleDomain (handleRadius F s)) s ⁻¹' C) := isClosed_sigma_iff.mp hC
  have himage : totalHandleMap F '' C =
      ⋃ s : Sum Ib Jt,
        (fun z : WholeHalfHandleDomain (handleRadius F s) =>
          totalHandleMap F ⟨s, z⟩) '' (Sigma.mk (β := fun s : Sum Ib Jt => WholeHalfHandleDomain (handleRadius F s)) s ⁻¹' C) := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mem_iUnion.mpr ⟨p.1, p.2, hp, rfl⟩
    · intro hw
      rcases mem_iUnion.mp hw with ⟨s, z, hz, rfl⟩
      exact ⟨⟨s, z⟩, hz, rfl⟩
  rw [himage]
  exact isClosed_iUnion_of_finite (fun s => handleIsClosedMap F s _ (hfib s))

omit [Fintype Ib] [Fintype Jt] in
/-- The actual comparison map `q` is continuous. -/
theorem continuous_totalMap : Continuous (totalMap F) := by
  apply Continuous.sumElim
  · exact continuous_subtype_val
  · apply continuous_sigma
    intro s
    exact (handleClosedEmbedding F s).continuous

/-- The actual comparison map `q` is closed.  The old tail contributes the
closed subtype inclusion and the handle branches contribute a finite union of
closed embeddings. -/
theorem isClosedMap_totalMap : IsClosedMap (totalMap F) := by
  have h : IsClosedMap (Sum.elim (Subtype.val : Aold R m → ↑(CappedCylinder (U:Set P)))
      (totalHandleMap F)) :=
    IsClosedMap.sumElim (Aold_closed R m).isClosedMap_subtype_val
      (isClosedMap_totalHandleMap F)
  exact h

omit [Fintype Ib] [Fintype Jt] in
/-- The actual range of `q` is literally the DS140 finite enlarged tail
`Aplus` built from the same chosen whole calibrated maps. -/
theorem range_totalMap :
    range (totalMap F) =
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | inl a =>
      exact Aold_subset_Aplus R m (fun i => (F.Sb i).calibrated)
          (fun j => (F.St j).calibrated) a.2
    | inr p =>
      rcases p with ⟨s, z⟩
      cases s with
      | inl i =>
        exact bottom_range_subset_Aplus R m (fun i => (F.Sb i).calibrated)
            (fun j => (F.St j).calibrated) i ⟨z, rfl⟩
      | inr j =>
        exact top_range_subset_Aplus R m (fun i => (F.Sb i).calibrated)
            (fun j => (F.St j).calibrated) j ⟨z, rfl⟩
  · intro hw
    rw [Aplus] at hw
    rcases hw with (hA | hB) | hT
    · exact ⟨Sum.inl ⟨w, hA⟩, rfl⟩
    · rcases mem_iUnion.mp hB with ⟨i, hi⟩
      rcases hi with ⟨z, rfl⟩
      exact ⟨Sum.inr ⟨Sum.inl i, z⟩, rfl⟩
    · rcases mem_iUnion.mp hT with ⟨j, hj⟩
      rcases hj with ⟨z, rfl⟩
      exact ⟨Sum.inr ⟨Sum.inr j, z⟩, rfl⟩

/-- The actual comparison map is a strict map. -/
theorem isStrictMap_totalMap : Topology.IsStrictMap (totalMap F) :=
  (isClosedMap_totalMap F).isStrictMap (continuous_totalMap F)

end Poincare4D.ActualHalfhandleAdjunction
