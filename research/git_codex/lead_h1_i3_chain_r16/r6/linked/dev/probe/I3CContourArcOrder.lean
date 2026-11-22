import I3CInnermostArcCap
import I3CMarkedContourScalar
import I3CMixedCircleSelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology Section10Skeleton OriginalCountableMorseDecomposition
open ProperCobordism NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {X : Set (W U)} {N : NeatFrontier U X} {side : Side} {f : Disk 2 → W U}

theorem order_actual_contour_arc (M : ExchangeBoundaryMark N side f)
    {α : unitInterval → Disk 2} (hα : IsEmbedding α)
    (hLevel : range α ⊆ diskFrontierPreimage N f)
    (h0 : α 0 ∈ cutCircle) (h1 : α 1 ∈ cutCircle)
    (hIn : ∀ t, t ≠ 0 → t ≠ 1 → α t ∈ cutBall) :
    ∃ C : UpperCutArc actualUpperEdge, range C.curve = range α := by
  obtain ⟨a,ha,_,_⟩ := contour_on_upper_edge M (hLevel (mem_range_self 0)) h0
  obtain ⟨b,hb,_,_⟩ := contour_on_upper_edge M (hLevel (mem_range_self 1)) h1
  have hne : a ≠ b := fun h => zero_ne_one (hα.injective
    (ha.symm.trans (h ▸ hb)))
  let path : Path (actualUpperEdge a) (actualUpperEdge b) :=
    ⟨⟨α,hα.continuous⟩,ha.symm,hb.symm⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨⟨a,b,h,path,hα,hIn⟩,rfl⟩
  · let flip := fun t : unitInterval => unitInterval.symm t
    have hf : Function.Involutive flip := unitInterval.symm_symm
    have hi : Injective flip := hf.injective
    have hc : Continuous flip := unitInterval.continuous_symm
    have hs : Surjective flip := hf.surjective
    have he := (hc.isClosedEmbedding hi).isEmbedding
    have hInv : ∀ t, t ≠ 0 → t ≠ 1 → path.symm t ∈ cutBall := by
      intro t h₀ h₁
      exact hIn (flip t) (fun e => h₁ (hi (e.trans unitInterval.symm_one.symm)))
        (fun e => h₀ (hi (e.trans unitInterval.symm_zero.symm)))
    refine ⟨⟨b,a,h,path.symm,hα.comp he,hInv⟩,?_⟩
    change range (α ∘ flip) = range α
    rw [range_comp,hs.range_eq,image_univ]

/-- Finite, disjoint, complete contour arcs in the actual disk give the
exact boundary-cut record consumed by the linked routing scheduler. -/
theorem boundaryCut_of_complete_arcs {B : Set (W U)} (E : ExchangeGeometry B N)
    (i : Fin E.presentation.count) {k : ℕ} (hk : 0 < k)
    (C : Fin k → UpperCutArc actualUpperEdge)
    (hSep : Pairwise fun j l => Disjoint (range (C j).curve) (range (C l).curve))
    (hCover : (⋃ j, range (C j).curve) = diskFrontierPreimage N (E.disk i).read) :
    Nonempty (BoundaryCut E) := by
  obtain ⟨j,R,hR,hRD,hFr,hIn,hWall⟩ :=
    innermost_upper_arc_cap actualUpperEdge_embedded actualUpperEdge_circle hk C hSep
  let M := E.boundary i
  let D := C j
  have hsub : Icc D.left.val D.right.val ⊆ Icc (0:ℝ) 1 :=
    fun _ ht => ⟨D.left.property.1.trans ht.1,ht.2.trans D.right.property.2⟩
  let edge (t : Icc D.left.val D.right.val) := actualUpperEdge ⟨t.val,hsub t.property⟩
  have he0 : edge ⟨D.left.val,le_rfl,D.ordered_real.le⟩ = actualUpperEdge D.left := rfl
  have he1 : edge ⟨D.right.val,D.ordered_real.le,le_rfl⟩ = actualUpperEdge D.right := rfl
  have hRange : range edge = D.wall := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨⟨t.val,hsub t.property⟩,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t.val,ht⟩,rfl⟩
  have hCurveLevel (t : unitInterval) : D.curve t ∈ diskFrontierPreimage N (E.disk i).read :=
    hCover ▸ mem_iUnion.mpr ⟨j,mem_range_self t⟩
  have haLevel : N.ρ (M.upper D.left.val) = N.c := by
    rw [← actualUpperEdge_read M D.left,← D.curve.source]
    exact (hCurveLevel 0).2
  have hdLevel : N.ρ (M.upper D.right.val) = N.c := by
    rw [← actualUpperEdge_read M D.right,← D.curve.target]
    exact (hCurveLevel 1).2
  refine ⟨⟨i,D.left.val,D.right.val,D.ordered_real,hsub,haLevel,hdLevel,
    ?_,edge,?_,?_,?_,?_,D.curve,D.embedded,hCurveLevel,D.inside,R,hR,hRD,?_,?_⟩⟩
  · intro t ht he
    let u : unitInterval := ⟨t,hsub (Ioo_subset_Icc_self ht)⟩
    apply hWall u ht
    rw [hCover]
    refine ⟨sphere_subset_closedBall (actualUpperEdge_circle u),?_⟩
    change N.ρ ((E.disk i).read (actualUpperEdge u)) = N.c
    exact (congrArg N.ρ (actualUpperEdge_read M u)).trans he
  · exact actualUpperEdge_embedded.continuous.comp (continuous_subtype_val.subtype_mk _)
  · intro x y h
    exact Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) (actualUpperEdge_embedded.injective h))
  · exact fun t => actualUpperEdge_circle ⟨t.val,hsub t.property⟩
  · exact fun t => actualUpperEdge_read M ⟨t.val,hsub t.property⟩
  · exact hFr.trans (congrArg (range D.curve ∪ ·) hRange.symm)
  · intro z hz hL
    apply disjoint_left.mp hIn hz
    rw [hCover]
    exact ⟨hRD (interior_subset hz),hL⟩

end Poincare4D.H1.Handle.I3C
