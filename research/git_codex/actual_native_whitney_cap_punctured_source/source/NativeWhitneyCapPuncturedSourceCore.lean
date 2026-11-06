import NativeWhitneyCapPuncturedSourceLiteral
import NativeWhitneyCapUniqueFromPairCore
import NativeWhitneyCapClosedCellsCore
import MixedCellGeometry
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeWhitneyCapPuncturedSource
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyCapClosedCells (CapInteriorPairs CapClosedCellFamily nativeWhitneyCapClosedCellsTarget_holds)
open ActualOriginalFiniteMixedPlumbing (mixedCell left_source_mapsTo)
open ActualOriginalDiskIsolation (compact_complexLens)
open ActualNativeWhitneyCapUniqueFromPair (nativeWhitneyCapUniqueFromPairTarget_holds)

/-- Deleting actual open source feet leaves the literal circle rims and
removes all interior cap incidences, with the original frontier retained. -/
theorem nativeWhitneyCapPuncturedSourceTarget_holds : nativeWhitneyCapPuncturedSourceTarget := by
  intro X _ _ _ _ β g R Q N
  let A := capPuncturedSource N
  let r := fun p : CapInteriorPairs β g R => (N.localData p).plumbing.radius
  let cell := fun p : CapInteriorPairs β g R => mixedCell (N.localData p)
  have hPre (p : CapInteriorPairs β g R) (z : ℂ) :
      z ∈ closedBall p.val.1 (r p) ↔ z ∈ complexLens ∧ β z ∈ cell p := by
    change z ∈ closedBall p.val.1 (r p) ↔ z ∈ complexLens ∩ β ⁻¹' cell p
    rw [(N.recognition p).left_source_preimage]
  have hA : IsCompact A := compact_complexLens.diff (isOpen_iUnion (fun _ => isOpen_ball))
  have hFrontier : frontier complexLens ⊆ A := by
    intro z hz
    refine ⟨compact_complexLens.isClosed.frontier_subset hz,?_⟩
    intro hHole
    obtain ⟨p,hp⟩ := mem_iUnion.mp hHole
    have hCell := left_source_mapsTo (N.localData p) (ball_subset_closedBall hp)
    exact disjoint_left.mp (N.neighborhoods_protected p) hCell (Or.inl (Or.inl ⟨z,hz,rfl⟩))
  have hRim (p : CapInteriorPairs β g R) : A ∩ β ⁻¹' cell p = sphere p.val.1 (r p) := by
    ext z
    constructor
    · rintro ⟨⟨hzL,hzNot⟩,hzK⟩
      have hzClosed := (hPre p z).mpr ⟨hzL,hzK⟩
      have hzNotBall : z ∉ ball p.val.1 (r p) := fun hz => hzNot (mem_iUnion.mpr ⟨p,hz⟩)
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hzClosed)
        (le_of_not_gt (fun h => hzNotBall (mem_ball.mpr h))))
    · intro hz
      have hzB := (hPre p z).mp (mem_closedBall.mpr (mem_sphere.mp hz).le)
      refine ⟨⟨hzB.1,?_⟩,hzB.2⟩
      intro hHole
      obtain ⟨p',hp'⟩ := mem_iUnion.mp hHole
      by_cases he : p = p'
      · subst p'
        exact (mem_ball.mp hp').ne (mem_sphere.mp hz)
      · exact disjoint_left.mp (N.left_feet_disjoint he)
          (mem_closedBall.mpr (mem_sphere.mp hz).le) (ball_subset_closedBall hp')
  refine ⟨hA,hFrontier,hRim,?_⟩
  apply disjoint_left.mpr
  rintro a ⟨z,⟨hzA,hzI⟩,rfl⟩ ⟨y,hy,he⟩
  let p : CapInteriorPairs β g R := ⟨(z,y),hzI,hy,he.symm⟩
  exact hzA.2 (mem_iUnion.mpr ⟨p,mem_ball_self (N.localData p).plumbing.radius_pos⟩)

/-- The full signed original matched pair supplies all geometric hypotheses;
no successful cap-cell family or cap-free punctured source is an input. -/
theorem nativeWhitneyCapPuncturedFromPairTarget_holds : nativeWhitneyCapPuncturedFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSf hgf hPair hμ hi hj
  obtain ⟨D,C,hSphere,hGeom,hEnd₀,hEnd₁,s,h,V,P,hFinite,hInjective,hPairwise,hQ,hQDisj,
    O,β,hO,hOCompact,hOI,hRel,hEq,hGerm,hOriginalFrontier,hβ,hRank,hInterior,hSelf,hTrip,
    hSelfPairs,hSelfDouble,hFeet,hFeetInterior,hClean,hβQ,hβH,hHit,hβCells,
    hPlane,hCompl,hCrossings,hRim,hDouble,hUnique⟩ :=
    nativeWhitneyCapUniqueFromPairTarget_holds X ι oX S g R E i j μ
      hR hS hg hSr hSi hgr hgi hSf hgf hPair hμ hi hj
  let Q := ⋃ q, mixedCell (P q).plumbing
  obtain ⟨N⟩ := nativeWhitneyCapClosedCellsTarget_holds X β g R Q hβ hg hQ hCrossings
    (fun z hz => hInterior z (interior_subset hz)) hCompl (by
      intro z hz y hy he
      have hu := hUnique z hz y hy he
      exact ⟨hu.1,hu.2.2,hu.2.1,hβQ (subset_closure (hHit z hz ⟨y,hy,he.symm⟩))⟩)
  exact ⟨D,C,hSphere,hGeom,hEnd₀,hEnd₁,s,h,V,P,hFinite,hInjective,hPairwise,hQ,hQDisj,
    O,β,hO,hOCompact,hOI,hRel,hEq,hGerm,hOriginalFrontier,hβ,hRank,hInterior,hSelf,hTrip,
    hSelfPairs,hSelfDouble,hFeet,hFeetInterior,hClean,hβQ,hβH,hHit,hβCells,
    hPlane,hCompl,hCrossings,hRim,hDouble,hUnique,
    N,nativeWhitneyCapPuncturedSourceTarget_holds X β g R Q N⟩

end Poincare4D.ActualNativeWhitneyCapPuncturedSource
#print axioms Poincare4D.ActualNativeWhitneyCapPuncturedSource.nativeWhitneyCapPuncturedSourceTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyCapPuncturedSource.nativeWhitneyCapPuncturedFromPairTarget_holds
