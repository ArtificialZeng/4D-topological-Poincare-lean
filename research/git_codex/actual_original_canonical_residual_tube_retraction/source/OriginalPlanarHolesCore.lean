import PlanarSplitHoleCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing ActualOriginalCutOpposingSelfPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {r : ℝ}
variable (J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r))

def originalCapHoles : PlanarHoles 1 (CapHoleIndex cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)) where
  finite_index := by
    let : Fintype (MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)) := J.mixed.finite_pairs.fintype
    let : Fintype (SelfCenters cap (closedBall (0:ℂ) 1)) := J.capSelf.finite_images.fintype
    exact inferInstance
  outer_pos := by norm_num
  center := capHoleCenter J
  radius := capHoleRadius J
  radius_pos := by
    rintro (p|⟨q,b⟩)
    · exact (J.mixed.localData p).plumbing.radius_pos
    · exact (J.capSelf.localData q).localData.plumbing.radius_pos
  closed_disjoint := split_closed_disjoint (fun p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) => p.val.1)
    (fun p => (J.mixed.localData p).plumbing.radius) J.capSelf.leftPoint J.capSelf.rightPoint
    (fun q => (J.capSelf.localData q).localData.plumbing.radius)
    (by simpa only [splitGroup,capFootprints,selfFootprints] using J.cap_source_disjoint) (fun q => (J.capSelf.localData q).source_footprints_disjoint)
  closed_inside := split_closed_inside (fun p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) => p.val.1)
    (fun p => (J.mixed.localData p).plumbing.radius) J.capSelf.leftPoint J.capSelf.rightPoint
    (fun q => (J.capSelf.localData q).localData.plumbing.radius)
    (fun i => by simpa only [splitGroup,capFootprints,selfFootprints,interior_closedBall'] using J.cap_feet_interior i)

def originalOpposingHoles (hr : 0<r) :
    PlanarHoles r (OpposingHoleIndex cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)) where
  finite_index := by
    let : Fintype (MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)) := J.mixed.finite_pairs.fintype
    let : Fintype (SelfCenters g (closedBall (0:ℂ) r)) := J.opposingSelf.finite_images.fintype
    exact inferInstance
  outer_pos := hr
  center := opposingHoleCenter J
  radius := opposingHoleRadius J
  radius_pos := by
    rintro (p|⟨q,b⟩)
    · exact (J.mixed.localData p).plumbing.radius_pos
    · exact (J.opposingSelf.localData q).localData.plumbing.radius_pos
  closed_disjoint := split_closed_disjoint (fun p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) => p.val.2)
    (fun p => (J.mixed.localData p).plumbing.radius) J.opposingSelf.leftPoint J.opposingSelf.rightPoint
    (fun q => (J.opposingSelf.localData q).localData.plumbing.radius)
    (by simpa only [splitGroup,opposingFootprints,selfFootprints] using J.opposing_source_disjoint) (fun q => (J.opposingSelf.localData q).source_footprints_disjoint)
  closed_inside := split_closed_inside (fun p : MixedPairs cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) => p.val.2)
    (fun p => (J.mixed.localData p).plumbing.radius) J.opposingSelf.leftPoint J.opposingSelf.rightPoint
    (fun q => (J.opposingSelf.localData q).localData.plumbing.radius)
    (fun i => by simpa only [splitGroup,opposingFootprints,selfFootprints,interior_closedBall'] using J.opposing_feet_interior i)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cap_open_holes_eq : capOpenFeet J=⋃ i,ball (capHoleCenter J i) (capHoleRadius J i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases i with p|q
    · exact mem_iUnion.mpr ⟨Sum.inl p,hi⟩
    · obtain hl|hr := hi
      · exact mem_iUnion.mpr ⟨Sum.inr (q,false),hl⟩
      · exact mem_iUnion.mpr ⟨Sum.inr (q,true),hr⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases i with p|⟨q,b⟩
    · exact mem_iUnion.mpr ⟨Sum.inl p,hi⟩
    · cases b
      · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inl hi⟩
      · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inr hi⟩

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma opposing_open_holes_eq : opposingOpenFeet J=⋃ i,ball (opposingHoleCenter J i) (opposingHoleRadius J i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases i with p|q
    · exact mem_iUnion.mpr ⟨Sum.inl p,hi⟩
    · obtain hl|hr := hi
      · exact mem_iUnion.mpr ⟨Sum.inr (q,false),hl⟩
      · exact mem_iUnion.mpr ⟨Sum.inr (q,true),hr⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases i with p|⟨q,b⟩
    · exact mem_iUnion.mpr ⟨Sum.inl p,hi⟩
    · cases b
      · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inl hi⟩
      · exact mem_iUnion.mpr ⟨Sum.inr q,Or.inr hi⟩

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma original_cap_source_eq : capResidual J=planarResidual (originalCapHoles J) := by
  change closedBall (0:ℂ) 1\capOpenFeet J=
    closedBall (0:ℂ) 1\⋃ i,ball (capHoleCenter J i) (capHoleRadius J i)
  rw [cap_open_holes_eq J]

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma original_opposing_source_eq (hr : 0<r) :
    opposingResidual J=planarResidual (originalOpposingHoles J hr) := by
  change closedBall (0:ℂ) r\opposingOpenFeet J=
    closedBall (0:ℂ) r\⋃ i,ball (opposingHoleCenter J i) (opposingHoleRadius J i)
  rw [opposing_open_holes_eq J]

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.original_cap_source_eq
#print axioms Poincare4D.ActualCanonicalResidualTubes.original_opposing_source_eq
