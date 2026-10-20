import PhysicalMemberRefinement
import ActualFiniteSmoothRetainedHalfhandles

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFinitePhysicalHalfhandleFamily
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualClosedTailCompactRegion ActualSmoothRetainedHalfhandle
  ActualWholeHalfhandleTailAdjunction ActualWholeHalfhandleSeparation
  ActualFiniteSmoothRetainedHalfhandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt] {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
  {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
  {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
    {x | ProperCobordism.bottom (U:Set P) x ∈ retainedSet R m}}
  {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (ProperCobordism.bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
  {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
  {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
    {x | ProperCobordism.top (U:Set P) x ∈ retainedSet R m}}
  {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (ProperCobordism.top (U:Set P))}

/-- A simultaneous coherent refinement of ANY already selected DS141 family.
The original finite indices, R/m/tubes/charts and each selected base/collar/
scalar are fixed. New-map separation is derived from actual image inclusion. -/
structure FinitePhysicalRetainedFamily
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) where
  bottom : ∀ i, BottomPhysicalRefinement (F.Sb i)
  top : ∀ j, TopPhysicalRefinement (F.St j)

namespace FinitePhysicalRetainedFamily
variable {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
  (Q : FinitePhysicalRetainedFamily F)

def Sb (i : Ib) : BottomSmoothRetainedHalfhandle R m (Cb i) (Hb i) :=
  (Q.bottom i).physical.smooth

def St (j : Jt) : TopSmoothRetainedHalfhandle R m (Ct j) (Ht j) :=
  (Q.top j).physical.smooth

omit [Fintype Ib] [Fintype Jt] in
theorem bottom_range_subset (i : Ib) :
    range (Q.Sb i).calibrated.map ⊆ range (F.Sb i).calibrated.map := (Q.bottom i).range_subset

omit [Fintype Ib] [Fintype Jt] in
theorem top_range_subset (j : Jt) :
    range (Q.St j).calibrated.map ⊆ range (F.St j).calibrated.map := (Q.top j).range_subset

omit [Fintype Ib] [Fintype Jt] in
/-- All same-end and cross-end disjointness is inherited from the corresponding
OLD whole images. No new-map disjointness premise is supplied. -/
theorem pairwiseDisjoint : Set.univ.PairwiseDisjoint (fun s : Sum Ib Jt =>
    match s with
    | Sum.inl i => range (Q.Sb i).calibrated.map
    | Sum.inr j => range (Q.St j).calibrated.map) := by
  have hsub (s : Sum Ib Jt) :
      (match s with
      | Sum.inl i => range (Q.Sb i).calibrated.map
      | Sum.inr j => range (Q.St j).calibrated.map) ⊆
      (match s with
      | Sum.inl i => range (F.Sb i).calibrated.map
      | Sum.inr j => range (F.St j).calibrated.map) := by
    cases s with
    | inl i => exact Q.bottom_range_subset i
    | inr j => exact Q.top_range_subset j
  intro s hs t ht hst
  exact (F.pairwiseDisjoint hs ht hst).mono (hsub s) (hsub t)

omit [Fintype Ib] [Fintype Jt] in
theorem bottom_closed_embedding (i : Ib) : IsClosedEmbedding (Q.Sb i).calibrated.map :=
  (Q.bottom i).closed_embedding

omit [Fintype Ib] [Fintype Jt] in
theorem top_closed_embedding (j : Jt) : IsClosedEmbedding (Q.St j).calibrated.map :=
  (Q.top j).closed_embedding

/-- A DS141-format family constructed on EXACTLY the simultaneously selected
coherent members. All finite Aplus and physical trace fields are actual outputs. -/
def family : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht where
  Sb := Q.Sb
  St := Q.St
  pairwiseDisjoint := Q.pairwiseDisjoint
  isClosed := Aplus_closed R m (fun i => (Q.Sb i).calibrated) (fun j => (Q.St j).calibrated)
  old_subset := Aold_subset_Aplus R m (fun i => (Q.Sb i).calibrated) (fun j => (Q.St j).calibrated)
  bottom_trace := Aplus_bottom_preimage R m (fun i => (Q.Sb i).calibrated) (fun j => (Q.St j).calibrated)
  top_trace := Aplus_top_preimage R m (fun i => (Q.Sb i).calibrated) (fun j => (Q.St j).calibrated)
  bottom_retained := fun i q => (Q.Sb i).retained q
  top_retained := fun j q => (Q.St j).retained q
  bottom_whole_source := fun i q => (Q.Sb i).whole_source q
  bottom_restriction := fun i q => (Q.Sb i).restriction q
  top_whole_source := fun j q => (Q.St j).whole_source q
  top_restriction := fun j q => (Q.St j).restriction q
  bottom_base_original_range := fun i q => (Q.Sb i).calibrated.base_original_range q
  top_base_original_range := fun j q => (Q.St j).calibrated.base_original_range q

@[simp] theorem family_Sb (i : Ib) : Q.family.Sb i=(Q.bottom i).physical.smooth := rfl
@[simp] theorem family_St (j : Jt) : Q.family.St j=(Q.top j).physical.smooth := rfl

/-- The actual new enlarged tail is a subset of the SAME old finite enlarged
closed tail; this follows from full-image inclusion, not just core control. -/
theorem Aplus_subset :
    Aplus R m (fun i => (Q.family.Sb i).calibrated) (fun j => (Q.family.St j).calibrated) ⊆
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated) := by
  unfold Aplus
  exact union_subset_union
    (union_subset_union (Subset.refl _) (iUnion_mono fun i => Q.bottom_range_subset i))
    (iUnion_mono fun j => Q.top_range_subset j)

theorem bottom_base_eq (i : Ib) : (Q.family.Sb i).calibrated.base=(F.Sb i).calibrated.base :=
  (Q.bottom i).base_eq

theorem top_base_eq (j : Jt) : (Q.family.St j).calibrated.base=(F.St j).calibrated.base :=
  (Q.top j).base_eq

theorem bottom_collar_heq (i : Ib) :
    HEq (Q.family.Sb i).calibrated.collar (F.Sb i).calibrated.collar := (Q.bottom i).collar_heq

theorem top_collar_heq (j : Jt) :
    HEq (Q.family.St j).calibrated.collar (F.St j).calibrated.collar := (Q.top j).collar_heq

theorem bottom_scalar_eq (i : Ib) :
    (Q.family.Sb i).calibrated.parameters.scalar=(F.Sb i).calibrated.parameters.scalar :=
  (Q.bottom i).scalar_eq

theorem top_scalar_eq (j : Jt) :
    (Q.family.St j).calibrated.parameters.scalar=(F.St j).calibrated.parameters.scalar :=
  (Q.top j).scalar_eq
end FinitePhysicalRetainedFamily

omit [Fintype Ib] [Fintype Jt] in
/-- Simultaneously refine ANY already selected finite family. No original
family is reconstructed and no desired new separation is an input. -/
theorem exists_finite_physical_refinement
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) :
    Nonempty (FinitePhysicalRetainedFamily F) := by
  classical
  exact ⟨{
    bottom := fun i => Classical.choice (exists_bottom_refinement (F.Sb i))
    top := fun j => Classical.choice (exists_top_refinement (F.St j)) }⟩

end Poincare4D.ActualFinitePhysicalHalfhandleFamily
