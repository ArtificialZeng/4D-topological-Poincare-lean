import CanonicalSubtubeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalTubeWindows
open ActualOriginalJointPlumbing ActualOriginalJointResidual ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalFiniteCollars ActualOriginalOpenNeighborhood ActualOriginalPatchGluing ActualOriginalSourceGraph
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

abbrev CapHoleIndex (cap g : ℂ → X) (S C : Set ℂ) :=
  MixedPairs cap g S C ⊕ (SelfCenters cap S × Bool)
abbrev OpposingHoleIndex (cap g : ℂ → X) (S C : Set ℂ) :=
  MixedPairs cap g S C ⊕ (SelfCenters g C × Bool)

def capHoleCenter {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    CapHoleIndex cap g S C → ℂ :=
  Sum.elim (fun p => p.val.1)
    (fun q => if q.2 then J.capSelf.rightPoint q.1 else J.capSelf.leftPoint q.1)
def capHoleRadius {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    CapHoleIndex cap g S C → ℝ :=
  Sum.elim (fun p => (J.mixed.localData p).plumbing.radius)
    (fun q => (J.capSelf.localData q.1).localData.plumbing.radius)
def opposingHoleCenter {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    OpposingHoleIndex cap g S C → ℂ :=
  Sum.elim (fun p => p.val.2)
    (fun q => if q.2 then J.opposingSelf.rightPoint q.1 else J.opposingSelf.leftPoint q.1)
def opposingHoleRadius {cap g : ℂ → X} {S C : Set ℂ} (J : JointFinitePlumbing cap g S C) :
    OpposingHoleIndex cap g S C → ℝ :=
  Sum.elim (fun p => (J.mixed.localData p).plumbing.radius)
    (fun q => (J.opposingSelf.localData q.1).localData.plumbing.radius)

def canonicalImage {d : ℂ → X} {S A : Set ℂ} {U : Set X} {F : FullDiskNormalFamily d S}
    {outer : ℝ} {ι : Type} {P : PlanarHoles outer ι} {T : SubcoreTube F A U}
    (K : CanonicalSubtube P T) : Set X :=
  F.H '' (planarCollar P K.collar.delta ×ˢ ball (0:ℂ) (T.radius/2))

/-- BOTH original family labels and BOTH self feet, on SAME original cut r,
SAME old H/free frames/native jets, SAME old patch G and source realization R.
No successful canonical tube or hole-family input in original consumer. -/
structure OriginalCanonicalTubePair {cap g : ℂ → X} {r : ℝ}
    {J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r)}
    (D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) J)
    (B : ∀ i,BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (L : WindowLocalizedResidualTubes D B H) (N : PhysicalOpenNeighborhood D B H L)
    (G : MarkedPatchGluing D B H L N) (R : SourceImageRealization D B H L N G) where
  capHoles : PlanarHoles 1 (CapHoleIndex cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r))
  opposingHoles : PlanarHoles r (OpposingHoleIndex cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r))
  cap_center : capHoles.center=capHoleCenter J
  cap_radius : capHoles.radius=capHoleRadius J
  opposing_center : opposingHoles.center=opposingHoleCenter J
  opposing_radius : opposingHoles.radius=opposingHoleRadius J
  cap_source_eq : capResidual J=planarResidual capHoles
  opposing_source_eq : opposingResidual J=planarResidual opposingHoles
  capNormalized : CanonicalSubtube capHoles L.capRef.tube
  opposingNormalized : CanonicalSubtube opposingHoles L.opposingRef.tube
  capPatch : I × canonicalImage capNormalized → PatchQuotient L
  opposingPatch : I × canonicalImage opposingNormalized → PatchQuotient L
  capPatch_continuous : Continuous capPatch
  opposingPatch_continuous : Continuous opposingPatch
  capPatch_physical : ∀ p,(G.toPhysical (capPatch p)).val=(capNormalized.physicalHomotopy p).val
  opposingPatch_physical : ∀ p,(G.toPhysical (opposingPatch p)).val=(opposingNormalized.physicalHomotopy p).val
  capPatch_fixed : ∀ (t : I) (z : capResidual J),
    capPatch (t,⟨cap z.val,capNormalized.zero_in_image ⟨z.val,z.property,rfl⟩⟩)=
      R.toPatch (Quotient.mk (sourceSetoid J) (capResidualSource J z))
  opposingPatch_fixed : ∀ (t : I) (z : opposingResidual J),
    opposingPatch (t,⟨g z.val,opposingNormalized.zero_in_image ⟨z.val,z.property,rfl⟩⟩)=
      R.toPatch (Quotient.mk (sourceSetoid J) (opposingResidualSource J z))
  capPatch_one : ∀ x,∃ z : capResidual J,capPatch (1,x)=
    R.toPatch (Quotient.mk (sourceSetoid J) (capResidualSource J z))
  opposingPatch_one : ∀ x,∃ z : opposingResidual J,opposingPatch (1,x)=
    R.toPatch (Quotient.mk (sourceSetoid J) (opposingResidualSource J z))

def originalCanonicalTubePairTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (r : ℝ),0<r →
    ∀ (J : JointFinitePlumbing cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r))
    (D : ResidualTubePair cap g (closedBall (0:ℂ) 1) (closedBall (0:ℂ) r) J)
    (B : ∀ i,BranchPacket D i) (H : SeparatedOriginalCollars D B)
    (L : WindowLocalizedResidualTubes D B H) (N : PhysicalOpenNeighborhood D B H L)
    (G : MarkedPatchGluing D B H L N) (R : SourceImageRealization D B H L N G),
    Nonempty (OriginalCanonicalTubePair D B H L N G R)

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.originalCanonicalTubePairTarget
