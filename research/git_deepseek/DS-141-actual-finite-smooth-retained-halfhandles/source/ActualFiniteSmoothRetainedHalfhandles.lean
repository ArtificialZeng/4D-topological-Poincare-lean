import ActualSmoothRetainedHalfhandle
import ActualWholeHalfhandleTailAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualFiniteSmoothRetainedHalfhandles
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension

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

/-- One finite per-stage actual family: the same original finite indices, the
same original tubes and saved charts, but now each member is a whole native
smooth half-handle whose literal retained intersection is exactly its two
feet.  The enlarged closed tail is the literal DS140 `Aplus` built from the
actual calibrated maps `(Sb i).calibrated` and `(St j).calibrated`, and all
listed fields are outputs proved from the original data. -/
structure FiniteSmoothRetainedFamily
    (m : ℕ)
    (Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i))
    (Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P)))
    (Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j))
    (Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))) where
  /-- The actual bottom native smooth retained half-handle chosen from the
  original same-`R` collar and chart at the exact regular level `m`. -/
  Sb : ∀ i, BottomSmoothRetainedHalfhandle R m (Cb i) (Hb i)
  /-- The actual top native smooth retained half-handle chosen from the
  original same-`R` collar and chart at the exact regular level `m`. -/
  St : ∀ j, TopSmoothRetainedHalfhandle R m (Ct j) (Ht j)
  /-- The whole `W` images, bottom and top together, are pairwise disjoint. -/
  pairwiseDisjoint : Set.univ.PairwiseDisjoint (fun s : Sum Ib Jt =>
    match s with
    | Sum.inl i => range (Sb i).calibrated.map
    | Sum.inr j => range (St j).calibrated.map)
  /-- The literal finite enlarged tail is closed. -/
  isClosed : IsClosed
    (Aplus R m (fun i => (Sb i).calibrated) (fun j => (St j).calibrated))
  /-- The old original retained tail is literally contained in the enlarged
  tail on the same ambient `W`. -/
  old_subset : Aold R m ⊆
    Aplus R m (fun i => (Sb i).calibrated) (fun j => (St j).calibrated)
  /-- The exact bottom physical trace of the enlarged tail. -/
  bottom_trace : bottom (U:Set P) ⁻¹'
      Aplus R m (fun i => (Sb i).calibrated) (fun j => (St j).calibrated) =
    bottom (U:Set P) ⁻¹' Aold R m ∪
      (⋃ i, range (Sb i).calibrated.base.map)
  /-- The exact top physical trace of the enlarged tail. -/
  top_trace : top (U:Set P) ⁻¹'
      Aplus R m (fun i => (Sb i).calibrated) (fun j => (St j).calibrated) =
    top (U:Set P) ⁻¹' Aold R m ∪
      (⋃ j, range (St j).calibrated.base.map)
  /-- Every whole bottom map point is in the literal original retained set
  exactly at the two axial feet `t = 0` and `t = 1`. -/
  bottom_retained : ∀ i (q : WholeHalfHandleDomain (Sb i).calibrated.base.radius),
    (Sb i).calibrated.map q ∈ retainedSet R m ↔
      (q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1
  /-- Every whole top map point is in the literal original retained set
  exactly at the two axial feet `t = 0` and `t = 1`. -/
  top_retained : ∀ j (q : WholeHalfHandleDomain (St j).calibrated.base.radius),
    (St j).calibrated.map q ∈ retainedSet R m ↔
      (q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1
  /-- The actual native chart is defined on every whole ambient parameter. -/
  bottom_whole_source : ∀ i (q : WholeHalfHandleDomain (Sb i).calibrated.base.radius),
    wholeAmbientParameters q ∈ (Sb i).chart.source
  /-- The actual native chart restricts to the whole calibrated bottom map on
  the entire actual domain, not only on the feet or the core. -/
  bottom_restriction : ∀ i (q : WholeHalfHandleDomain (Sb i).calibrated.base.radius),
    (Sb i).chart (wholeAmbientParameters q) = (Sb i).calibrated.map q
  /-- The actual native chart is defined on every whole ambient parameter. -/
  top_whole_source : ∀ j (q : WholeHalfHandleDomain (St j).calibrated.base.radius),
    wholeAmbientParameters q ∈ (St j).chart.source
  /-- The actual native chart restricts to the whole calibrated top map on the
  entire actual domain, not only on the feet or the core. -/
  top_restriction : ∀ j (q : WholeHalfHandleDomain (St j).calibrated.base.radius),
    (St j).chart (wholeAmbientParameters q) = (St j).calibrated.map q
  /-- The original bottom base labels are literally preserved. -/
  bottom_base_original_range :
    ∀ i (q : WholeHalfHandleDomain (Sb i).calibrated.base.radius),
      (Sb i).calibrated.base_point q ∈ range (Cb i).neat.map
  /-- The original top base labels are literally preserved. -/
  top_base_original_range :
    ∀ j (q : WholeHalfHandleDomain (St j).calibrated.base.radius),
      (St j).calibrated.base_point q ∈ range (Ct j).neat.map

omit [Fintype Ib] [Fintype Jt] in
/-- Checkpoint: for ANY already chosen actual bottom and top smooth retained
half-handles over the same original collared neat tubes, the two original
closed physical tube range families separate the entire whole `W` images.
This is the DS139 separation applied to the actual calibrated records, not to
unrelated chosen families. -/
theorem finite_smooth_retained_pairwiseDisjoint
    {m : ℕ}
    {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
    {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
    {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
    {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}
    (Sb : ∀ i, BottomSmoothRetainedHalfhandle R m (Cb i) (Hb i))
    (St : ∀ j, TopSmoothRetainedHalfhandle R m (Ct j) (Ht j))
    (hCb : Pairwise fun (i : Ib) (j : Ib) =>
      Disjoint (range (Cb i).neat.map) (range (Cb j).neat.map))
    (hCt : Pairwise fun (i : Jt) (j : Jt) =>
      Disjoint (range (Ct i).neat.map) (range (Ct j).neat.map)) :
    Set.univ.PairwiseDisjoint (fun s : Sum Ib Jt =>
      match s with
      | Sum.inl i => range (Sb i).calibrated.map
      | Sum.inr j => range (St j).calibrated.map) := by
  intro s _ t _ hst
  rcases s with i | j <;> rcases t with i' | j'
  · exact bottom_images_disjoint R (Sb i).calibrated (Sb i').calibrated
      (hCb (fun h => hst (by rw [h])))
  · exact bottom_top_images_disjoint R (Sb i).calibrated (St j').calibrated
  · exact (bottom_top_images_disjoint R (Sb i').calibrated (St j).calibrated).symm
  · exact top_images_disjoint R (St j).calibrated (St j').calibrated
      (hCt (fun h => hst (by rw [h])))

/-- The terminal finite actual producer.  From the SAME original regular
realization `R`, the SAME exact regular level `m`, the original regular
bottom/top arcs, the original collars and saved charts at that level, the
original signed axis derivatives and the original closed-tube range
pairwise disjointness on each physical end, choose both actual whole smooth
retained half-handle families internally and return the finite family together
with every required literal `W`-level output.  No desired map, retained set,
native chart or disjointness condition is an input. -/
theorem exists_finite_smooth_retained_family
    {m : ℕ}
    {Db : Ib → Set P} {pb qb : Ib → P}
    (Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i))
    (Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P)))
    (hdb0 : ∀ i, deriv (fun t => R.bottom_function ((Tb i).center t)) 0 < 0)
    (hdb1 : ∀ i, 0 < deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (hCb : Pairwise fun (i : Ib) (j : Ib) =>
      Disjoint (range (Cb i).neat.map) (range (Cb j).neat.map))
    {Dt : Jt → Set U} {pt qt : Jt → U}
    (Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j))
    (Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P)))
    (hdt0 : ∀ j, deriv (fun t => R.top_function ((Tt j).center t)) 0 < 0)
    (hdt1 : ∀ j, 0 < deriv (fun t => R.top_function ((Tt j).center t)) 1)
    (hCt : Pairwise fun (i : Jt) (j : Jt) =>
      Disjoint (range (Ct i).neat.map) (range (Ct j).neat.map)) :
    Nonempty (FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) := by
  classical
  let Sb : ∀ i, BottomSmoothRetainedHalfhandle R m (Cb i) (Hb i) := fun i =>
    Classical.choice
      (exists_original_bottom_smooth_retained_halfhandle R m (Cb i) (Hb i)
        (hdb0 i) (hdb1 i))
  let St : ∀ j, TopSmoothRetainedHalfhandle R m (Ct j) (Ht j) := fun j =>
    Classical.choice
      (exists_original_top_smooth_retained_halfhandle R m (Ct j) (Ht j)
        (hdt0 j) (hdt1 j))
  let Fb : ∀ i, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i) :=
    fun i => (Sb i).calibrated
  let Ft : ∀ j, TopWholeCalibratedHalfhandle R (Ct j) (Ht j) :=
    fun j => (St j).calibrated
  refine ⟨Sb, St, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact finite_smooth_retained_pairwiseDisjoint R Sb St hCb hCt
  · exact Aplus_closed R m Fb Ft
  · exact Aold_subset_Aplus R m Fb Ft
  · exact Aplus_bottom_preimage R m Fb Ft
  · exact Aplus_top_preimage R m Fb Ft
  · intro i q
    exact (Sb i).retained q
  · intro j q
    exact (St j).retained q
  · intro i q
    exact (Sb i).whole_source q
  · intro i q
    exact (Sb i).restriction q
  · intro j q
    exact (St j).whole_source q
  · intro j q
    exact (St j).restriction q
  · intro i q
    exact (Sb i).calibrated.base_original_range q
  · intro j q
    exact (St j).calibrated.base_original_range q

end Poincare4D.ActualFiniteSmoothRetainedHalfhandles
