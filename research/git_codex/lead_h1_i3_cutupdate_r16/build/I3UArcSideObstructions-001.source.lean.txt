import I3UClosedUnionMap
import I3USideLoopDetector
import I3UHalfArcTopology
import I3CHalfCocore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C
open I3A (sideSet_disjoint_of_ne)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {T : Type} [TopologicalSpace T]

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem old_side_detector_on_arc_union {X A : Set (W U)} {s : Side}
    (D : SideLoopDetector X s T) (hX : IsClosed X) (hA : IsClosed A)
    (hAs : A ⊆ sideSet U s) : Nonempty (SideLoopDetector (X ∪ A) s T) := by
  let g := ContinuousMap.const A D.value
  obtain ⟨F,hOld,hArc⟩ := closed_union_map hX hA D.map g
    (fun z hx ha => D.side_const ⟨z,hx⟩ (hAs ha))
  let j := inc X (X ∪ A) subset_union_left
  let p := intoSide s (show X ⊆ X ∪ A from subset_union_left) D.base
  refine ⟨⟨D.value,F,?_,p,D.loop.map j.continuous,?_⟩⟩
  · intro x hx
    rcases x.property with h | h
    · exact (hOld ⟨x.val,h⟩).trans (D.side_const ⟨x.val,h⟩ hx)
    · exact hArc ⟨x.val,h⟩
  · rintro ⟨H⟩
    apply D.essential
    have hp : F (intoTail s (X ∪ A) p) = D.map (intoTail s X D.base) := hOld (intoTail s X D.base)
    have hl : ((D.loop.map j.continuous).map F.continuous).cast hp.symm hp.symm =
        D.loop.map D.map.continuous := by
      apply Path.ext
      funext t
      exact hOld (D.loop t)
    have hr : (Path.refl (F (intoTail s (X ∪ A) p))).cast hp.symm hp.symm =
        Path.refl (D.map (intoTail s X D.base)) := by
      apply Path.ext
      funext t
      exact hp
    exact ⟨(H.pathCast hp.symm hp.symm).cast hl hr⟩

/-- The new arc adds an essential loop invisible on the opposite side. -/
theorem new_opposite_side_detector_on_arc_union {X A : Set (W U)} [PathConnectedSpace X]
    {s s' : Side} (hne : s ≠ s')
    (C : HalfArcAttachment X A s) (hX : IsClosed X) (hA : IsClosed A)
    (q : SidePart s' X) {c : T} (gLoop : Path c c)
    (hLoop : ¬ gLoop.Homotopic (Path.refl c)) : Nonempty (SideLoopDetector (X ∪ A) s' T) := by
  let g : C(A,T) := ⟨fun a => gLoop (C.chart.symm a),gLoop.continuous.comp C.chart.symm.continuous⟩
  have hG (a : A) (ha : a.val ∈ X) : g a = c := by
    have hEnds := (C.endpoints (C.chart.symm a)).mp (by simpa only [C.chart.apply_symm_apply] using ha)
    rcases hEnds with h | h
    · exact (congrArg (fun t => gLoop t) h).trans gLoop.source
    · exact (congrArg (fun t => gLoop t) h).trans gLoop.target
  obtain ⟨F,hOld,hArc⟩ := closed_union_map hX hA (ContinuousMap.const X c) g
    (fun z hx ha => (hG ⟨z,ha⟩ hx).symm)
  let Z := X ∪ A
  let j := inc X Z subset_union_left
  let p := intoSide s' (show X ⊆ Z from subset_union_left) q
  let α : Path (j C.left) (j C.right) :=
    ⟨⟨fun t => ⟨(C.chart t).val,Or.inr (C.chart t).property⟩,
      (continuous_subtype_val.comp C.chart.continuous).subtype_mk _⟩,rfl,rfl⟩
  let η := (PathConnectedSpace.somePath (intoTail s' X q) C.left).map j.continuous
  let ξ := (PathConnectedSpace.somePath C.right C.left).map j.continuous
  let ζ := ((η.trans α).trans ξ).trans η.symm
  refine ⟨⟨c,F,?_,p,ζ,?_⟩⟩
  · intro x hx
    rcases x.property with h | h
    · exact hOld ⟨x.val,h⟩
    · exact (disjoint_left.mp (sideSet_disjoint_of_ne hne) (C.side h) hx).elim
  · rintro ⟨H⟩
    apply hLoop
    have hp : F (intoTail s' Z p) = c := hOld (intoTail s' X q)
    have ha (t : unitInterval) : F (α t) = gLoop t :=
      (hArc (C.chart t)).trans (congrArg (fun u => gLoop u) (C.chart.symm_apply_apply t))
    have hn (t : unitInterval) : F (η t) = c :=
      hOld (PathConnectedSpace.somePath (intoTail s' X q) C.left t)
    have hr (t : unitInterval) : F (ξ t) = c :=
      hOld (PathConnectedSpace.somePath C.right C.left t)
    have hn' (t : unitInterval) : F (η.symm t) = c := by
      change F (((PathConnectedSpace.somePath (intoTail s' X q) C.left).map j.continuous).symm t) = c
      rw [Path.map_symm]
      exact hOld ((PathConnectedSpace.somePath (intoTail s' X q) C.left).symm t)
    let k := (((Path.refl c).trans gLoop).trans (Path.refl c)).trans (Path.refl c)
    have hh : (ζ.map F.continuous).cast hp.symm hp.symm = k := by
      apply Path.ext
      funext t
      change F (ζ t) = k t
      simp only [ζ,k,Path.trans_apply,Path.refl_apply]
      split_ifs <;> simp only [hn,hn',hr,ha]
    have hRefl : (Path.refl (F (intoTail s' Z p))).cast hp.symm hp.symm = Path.refl c := by
      apply Path.ext
      funext t
      exact hp
    have hk : k.Homotopic gLoop :=
      (Path.Homotopic.trans_refl _).trans
        ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _))
    exact hk.symm.trans ⟨(H.pathCast hp.symm hp.symm).cast hh hRefl⟩

end Poincare4D.H1.Handle.I3U
