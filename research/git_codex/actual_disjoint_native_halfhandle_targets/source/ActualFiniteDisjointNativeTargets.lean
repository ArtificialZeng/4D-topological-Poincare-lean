import ActualFiniteSmoothRetainedHalfhandles
import DisjointNativeTargetFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualDisjointNativeHalfhandleTargets
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles NativeArcNormalLift NativeSmoothEndCollar

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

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


/-- The original chosen native charts of the SAME finite DS141 family. -/
def familyChart (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) :
    Sum Ib Jt → PartialDiffeomorph arcEndModel endModel ArcEndParameters
      (CappedCylinder (U:Set P)) ∞ :=
  Sum.elim (fun i => (F.Sb i).chart) (fun j => (F.St j).chart)

/-- The entire closed images of the SAME chosen actual whole maps. -/
def familyImage (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) :
    Sum Ib Jt → Set (CappedCylinder (U:Set P)) :=
  Sum.elim (fun i => range (F.Sb i).calibrated.map)
    (fun j => range (F.St j).calibrated.map)

omit [Fintype Ib] [Fintype Jt] in
theorem familyImage_compact
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) (s : Sum Ib Jt) :
    IsCompact (familyImage R F s) := by
  cases s with
  | inl i => exact isCompact_range (F.Sb i).calibrated.closed_embedding.continuous
  | inr j => exact isCompact_range (F.St j).calibrated.closed_embedding.continuous

omit [Fintype Ib] [Fintype Jt] in
theorem familyImage_subset_target
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) (s : Sum Ib Jt) :
    familyImage R F s ⊆ (familyChart R F s).target := by
  cases s with
  | inl i =>
    rintro _ ⟨q, rfl⟩
    rw [← (F.Sb i).restriction q]
    exact (F.Sb i).chart.map_source ((F.Sb i).whole_source q)
  | inr j =>
    rintro _ ⟨q, rfl⟩
    rw [← (F.St j).restriction q]
    exact (F.St j).chart.map_source ((F.St j).whole_source q)

/-- Every already-produced actual finite smooth retained family has genuine
pairwise disjoint open native target neighborhoods, optionally protected by a
common open set containing its whole images. No maps or labels are reselected. -/
theorem exists_actual_finite_disjoint_native_targets
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (B : Set (CappedCylinder (U:Set P))) (hB : IsOpen B)
    (hFB : ∀ s, familyImage R F s ⊆ B) :
    Nonempty (RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) B) := by
  apply exists_restricted_native_target_family (familyChart R F) (familyImage R F)
    (familyImage_compact R F) _ (familyImage_subset_target R F) B hB hFB
  intro s t hst
  have h := F.pairwiseDisjoint (mem_univ s) (mem_univ t) hst
  cases s <;> cases t <;> exact h

/-- The unprotected version needs no extra geometric input. -/
theorem exists_actual_finite_disjoint_native_targets_univ
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) :
    Nonempty (RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) univ) :=
  exists_actual_finite_disjoint_native_targets R F univ isOpen_univ
    (fun _ => subset_univ _)

namespace RestrictedNativeTargetFamily
omit [Fintype Ib] [Fintype Jt]

/-- The entire bottom closed halfhandle source survives: roof, lateral face,
both feet and every corner are retained in the genuine restricted source. -/
theorem actual_bottom_whole_source
    {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
    {B : Set (CappedCylinder (U:Set P))}
    (N : RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) B)
    (i : Ib) (q : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius) :
    wholeAmbientParameters q ∈ (N.chart (Sum.inl i)).source := by
  apply N.source_of_image_mem (Sum.inl i) _ ((F.Sb i).whole_source q)
  change (F.Sb i).chart (wholeAmbientParameters q) ∈ range (F.Sb i).calibrated.map
  rw [(F.Sb i).restriction]
  exact mem_range_self q

theorem actual_top_whole_source
    {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
    {B : Set (CappedCylinder (U:Set P))}
    (N : RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) B)
    (j : Jt) (q : WholeHalfHandleDomain (F.St j).calibrated.base.radius) :
    wholeAmbientParameters q ∈ (N.chart (Sum.inr j)).source := by
  apply N.source_of_image_mem (Sum.inr j) _ ((F.St j).whole_source q)
  change (F.St j).chart (wholeAmbientParameters q) ∈ range (F.St j).calibrated.map
  rw [(F.St j).restriction]
  exact mem_range_self q

theorem actual_bottom_restriction
    {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
    {B : Set (CappedCylinder (U:Set P))}
    (N : RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) B)
    (i : Ib) (q : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius) :
    N.chart (Sum.inl i) (wholeAmbientParameters q) = (F.Sb i).calibrated.map q :=
  (F.Sb i).restriction q

theorem actual_top_restriction
    {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
    {B : Set (CappedCylinder (U:Set P))}
    (N : RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) B)
    (j : Jt) (q : WholeHalfHandleDomain (F.St j).calibrated.base.radius) :
    N.chart (Sum.inr j) (wholeAmbientParameters q) = (F.St j).calibrated.map q :=
  (F.St j).restriction q

theorem actual_bottom_retained
    {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
    {B : Set (CappedCylinder (U:Set P))}
    (N : RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) B)
    (i : Ib) (q : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius) :
    N.chart (Sum.inl i) (wholeAmbientParameters q) ∈ retainedSet R m ↔
      (q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1 := by
  rw [N.actual_bottom_restriction R i q]
  exact (F.Sb i).retained q

theorem actual_top_retained
    {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
    {B : Set (CappedCylinder (U:Set P))}
    (N : RestrictedNativeTargetFamily (familyChart R F) (familyImage R F) B)
    (j : Jt) (q : WholeHalfHandleDomain (F.St j).calibrated.base.radius) :
    N.chart (Sum.inr j) (wholeAmbientParameters q) ∈ retainedSet R m ↔
      (q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1 := by
  rw [N.actual_top_restriction R j q]
  exact (F.St j).retained q

end RestrictedNativeTargetFamily
end Poincare4D.ActualDisjointNativeHalfhandleTargets
