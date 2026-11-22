import H3XCheckedSlideWord
import H3XFramedBandRoom
import H3XNativeSlideOrientation

/-! C3 on a selected checked state. A native framed placement supplies the
clean tube and the surviving caps. The exact re-export and local signed
parallel read then produce the certified elementary transition. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H2F H2R5 H2R5PortBridge H3 Matrix
open CompactTriadInterface (zeroDisk)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}
  {M : CanonicalMiddleR5 I T} {i : ℕ} {A : DMatrix (B := I.read.blueprint) i}
  {S : CheckedPassState M i A}
  {e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ}

private def avoidOnPassed (M : CanonicalMiddleR5 I T)
    (E : PassPresentation (B := I.read.blueprint) i A) : Set E.passed.middle :=
  {x | E.toBareMiddle (I := I) x ∈ bareBandObstacle M i}

/-- The supplier chooses a framed route. An arbitrary continuous joining
path may self-intersect, so existence of one embedded placement is asked. -/
structure FramedSelectedPlacement (S : CheckedPassState M i A)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ) where
  route : BareSlidePath (I := I) S.signed.exported e (bareBandObstacle M i)
  marked : MarkedBeltPatch S.signed.exported e
  center_left : marked.movingDisk (zeroDisk 2) = route.first
  center_right : marked.copyDisk (zeroDisk 2) = route.second
  frame : FramedBandRoom ((S.signed.exported.beltInMiddle e.j).comp marked.movingDisk)
    (marked.parallel.comp marked.copyDisk) (avoidOnPassed M S.signed.exported)
  annulus : marked.annulus = frame.rimChart.annulus

def FramedPlacementAlongProtectedPathLeaf (S : CheckedPassState M i A)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ) : Prop :=
  Nonempty (BareSlidePath (I := I) S.signed.exported e (bareBandObstacle M i)) →
    Nonempty (FramedSelectedPlacement S e)

/-- The exact parallel-cap hit transport in the one proposed re-export. -/
structure ParallelCapRead {G : FramedSelectedPlacement S e} (E : GluedBeltExport G.marked) where
  hits : OrientedBeltHits M.a E.exportData
  parallel_hits : ∀ α : AIndex T i,
    ↥(G.marked.parallelCap ∩ augmentedCarrier α) ≃ ActualBeltHit S.signed.exported e.i α
  parallel_clear : ∀ p ∈ G.marked.parallelCap, ∀ z : BareMiddleR5 I i,
    z.val = p → z ∉ barePushedCollars M i

private theorem cut_disjoint_ascending (G : FramedSelectedPlacement S e)
    (α : AIndex T i) : Disjoint G.marked.cut (augmentedCarrier α) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,⟨z,_,rfl⟩,rfl⟩ h
  have hc := G.frame.clear (z,0)
  rw [G.frame.first_disk] at hc
  exact hc (Or.inl ⟨α,h⟩)

private theorem marked_wall_avoids (G : FramedSelectedPlacement S e)
    (p : SlideCircle × unitInterval) : G.marked.annulus p ∉ avoidOnPassed M S.signed.exported := by
  rw [G.annulus]
  exact G.frame.clear (bandDiskRim p.1,p.2)

def framedPhysicalRead {G : FramedSelectedPlacement S e} {E : GluedBeltExport G.marked}
    (P₀ : ParallelCapRead E) : MarkedSlidePhysicalRead E M.a where
  hits := P₀.hits
  cut_clear := cut_disjoint_ascending G
  wall_clear α := by
    change Disjoint (Subtype.val '' range G.marked.patch.wall) (augmentedCarrier α)
    rw [G.marked.wall_carrier]
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩ h
    exact marked_wall_avoids G p (Or.inl ⟨α,h⟩)
  parallel_hits := P₀.parallel_hits

private theorem moved_belts_off_collars {G : FramedSelectedPlacement S e}
    {E : GluedBeltExport G.marked} (P₀ : ParallelCapRead E) :
    BeltsOffPushedCollars M E.exportData := by
  intro k x h
  by_cases hk : k = e.j
  · subst k
    have hv := mem_range_self (f := E.exportData.descendingVal e.j) x
    rw [E.moving_carrier, G.marked.patch.sphere_range] at hv
    simp only [image_union] at hv
    rcases hv with (hl | hw) | hr
    · rw [G.marked.left_carrier] at hl
      obtain ⟨y,_,hy⟩ := hl
      have he : S.signed.exported.beltInBare (I := I) e.j y =
          E.exportData.beltInBare (I := I) e.j x := Subtype.ext hy
      exact S.off_collars e.j y (he.symm ▸ h)
    · rw [G.marked.wall_carrier] at hw
      obtain ⟨_,⟨z,rfl⟩,hz⟩ := hw
      have hh : S.signed.exported.toBareMiddle (I := I) (G.marked.annulus z) =
          E.exportData.beltInBare (I := I) e.j x := Subtype.ext hz
      exact marked_wall_avoids G z (Or.inr (hh.symm ▸ h))
    · exact P₀.parallel_clear _ hr _ rfl h
  · have he : E.exportData.beltInBare (I := I) k x = S.signed.exported.beltInBare (I := I) k x :=
      Subtype.ext (E.untouched k hk x)
    exact S.off_collars k x (he ▸ h)

def checked_slide_of_framed_export {G : FramedSelectedPlacement S e}
    {E : GluedBeltExport G.marked} (P₀ : ParallelCapRead E)
    (signs : MarkedSlideOrientationRead S.signed.hits (framedPhysicalRead P₀)) :
    CheckedUnitSlide S e where
  step := certifiedBandStep_of_marked_tracks S.signed.hits (framedPhysicalRead P₀) signs
  off_after := moved_belts_off_collars P₀

/-- One selected elementary transition, with the literal original G0 and
the exact elementary right action on the new physical signed read. -/
theorem certified_selected_slide {G : FramedSelectedPlacement S e}
    {E : GluedBeltExport G.marked} (P₀ : ParallelCapRead E)
    (signs : MarkedSlideOrientationRead S.signed.hits (framedPhysicalRead P₀)) :
    ∃ step : CheckedUnitSlide S e, G0middleR3 I.draft.flow.flow T M.a ∧
      ∀ v α, step.step.hits.table.eval v α =
        S.signed.hits.table.eval (e.toMatrix.mulVec v) α :=
  ⟨checked_slide_of_framed_export P₀ signs,M.provenance,
    (checked_slide_of_framed_export P₀ signs).step.incidence⟩

theorem certified_selected_slide_native {G : FramedSelectedPlacement S e}
    {E : GluedBeltExport G.marked} (P₀ : ParallelCapRead E)
    (unit : e.c = 1 ∨ e.c = -1)
    (signs : NativeMarkedOrientationRead S.signed.hits (framedPhysicalRead P₀)) :
    ∃ step : CheckedUnitSlide S e, G0middleR3 I.draft.flow.flow T M.a ∧
      ∀ v α, step.step.hits.table.eval v α =
        S.signed.hits.table.eval (e.toMatrix.mulVec v) α :=
  certified_selected_slide P₀ (signs.toSigned unit)

#print axioms framedPhysicalRead
#print axioms checked_slide_of_framed_export
#print axioms certified_selected_slide
#print axioms certified_selected_slide_native
end Poincare4D.H3X
