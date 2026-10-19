import Poincare4D.IndexedSpanLoopTriviality
import Poincare4D.FiniteChildTraceHomotopy
import Poincare4D.FiniteKinkAttachmentPaths
import Poincare4D.FiniteChildrenCylinderComparison

/-! Loop maps on the actual finite child-family ordinary adjunction. The
actual collar absorption is retained; the children are treated componentwise. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.AdjunctionGroupGeneration
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open GlobalSelfPlumbing FiniteKinkMarkedAttachment

instance outerTorusPathConnected (n : ℕ) : PathConnectedSpace (FiniteKinkPorts.OuterTorus n) := by
  let : PathConnectedSpace (closedBall (0 : Plane) (1:ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : Plane) (1:ℝ)).isPathConnected ⟨0,by simp⟩)
  exact (FiniteOuterCoordinates.torusCoordinates n 1 (by norm_num)).symm.pathConnectedSpace

variable {ι P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] {count : ι → ℕ}

def parentMap (f : ∀ k,C(FiniteKinkPorts.OuterTorus (count k),P)) : C(Trace count,P) :=
  ⟨parentMark f,continuous_parentMark f⟩

def absorptionOriginal [Finite ι] (sign : ∀ k,Fin (count k) → Bool) : C(Children sign,Children sign) :=
  (FiniteChildrenCollarAbsorption.absorption sign :
    C(MappingCylinder (FiniteChildrenCollarAbsorption.outerMap sign),Children sign)).comp
      (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap sign))

 theorem killsPi1_wholeChildren (sign : ∀ k,Fin (count k) → Bool)
    (f : ∀ k,C(FiniteKinkPorts.OuterTorus (count k),P)) (F : C(Space sign f,Y))
    (hB : ∀ k,KillsPi1 (F.comp (childInclusion sign f k))) :
    KillsPi1 (F.comp (childrenInclusion sign f)) := by
  apply killsPi1_of_sigma
  intro k
  exact hB k

 theorem comparison_originalChild [Finite ι] (sign : ∀ k,Fin (count k) → Bool)
    (f : ∀ k,C(FiniteKinkPorts.OuterTorus (count k),P)) (b : Children sign) :
    FiniteChildrenCylinderComparison.comparison sign f
      (cell (FiniteChildrenCollarAbsorption.outerMap sign) (parentMap f)
        (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap sign) b)) =
      childrenInclusion sign f (absorptionOriginal sign b) :=
  FiniteChildrenCylinderComparison.comparison_children sign f _

/-- Actual finite-family ordinary collared-attachment loop generation.
Each child's kink count may be zero, and the index family may be empty.
No injectivity, disjointness, or connectivity of the whole Sigma is required. -/
theorem killsPi1_finiteMarkedAttachment [Finite ι] [PathConnectedSpace P]
    (sign : ∀ k,Fin (count k) → Bool)
    (f : ∀ k,C(FiniteKinkPorts.OuterTorus (count k),P))
    (F : C(Space sign f,Y))
    (hP : KillsPi1 (F.comp (parentInclusion sign f)))
    (hB : ∀k,KillsPi1 (F.comp (childInclusion sign f k))) : KillsPi1 F := by
  let i := fun k=>FiniteChildTraceHomotopy.outerMap (sign k)
  let e := FiniteChildrenCylinderComparison.comparison sign f
  let G : C(Span (SpanOpenCover.Indexed.familyMap i) (parentMap f),Y) :=
    F.comp ⟨fun x=>e x,e.continuous⟩
  have hParent : KillsPi1 (G.comp (lower (SpanOpenCover.Indexed.familyMap i) (parentMap f))) := by
    have he : G.comp (lower (SpanOpenCover.Indexed.familyMap i) (parentMap f)) =
        F.comp (parentInclusion sign f) := by
      ext p
      exact congrArg F (FiniteChildrenCylinderComparison.comparison_parent sign f p)
    rwa [he]
  have hWhole : KillsPi1 (G.comp (SpanOpenCover.childInclusion (SpanOpenCover.Indexed.familyMap i) (parentMap f))) := by
    have he : G.comp (SpanOpenCover.childInclusion (SpanOpenCover.Indexed.familyMap i) (parentMap f)) =
        (F.comp (childrenInclusion sign f)).comp (absorptionOriginal sign) := by
      ext b
      exact congrArg F (comparison_originalChild sign f b)
    rw [he]
    exact (killsPi1_wholeChildren sign f F hB).precomp (absorptionOriginal sign)
  have hG : KillsPi1 G := killsPi1_indexedSpan i (parentMap f) G hParent
    (fun k=>hWhole.precomp (ContinuousMap.sigmaMk k))
  exact killsPi1_of_precomp_homeomorph e F hG

end Poincare4D.AdjunctionGroupGeneration
