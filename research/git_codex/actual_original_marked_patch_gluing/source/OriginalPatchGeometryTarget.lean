import OriginalOpenNeighborhoodForget
import Mathlib.Topology.Maps.OpenQuotient

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}

abbrev PatchIndex (cap g : ℂ → X) (S C : Set ℂ) := Bool ⊕ JointIndex cap g S C

def tubeSource (L : WindowLocalizedResidualTubes D B H) (t : Bool) : Set (ℂ × ℂ) :=
  if t then actualTubeDomain L.capRef.tube else actualTubeDomain L.opposingRef.tube

def tubeMap (D : ResidualTubePair cap g S C J) (t : Bool) : ℂ × ℂ → X :=
  if t then D.capFamily.H else D.opposingFamily.H

def tubeImage (L : WindowLocalizedResidualTubes D B H) (t : Bool) : Set X :=
  if t then actualTubeImage L.capRef.tube else actualTubeImage L.opposingRef.tube

def cellInverse (J : JointFinitePlumbing cap g S C) : JointIndex cap g S C → (ℂ × ℂ → X) :=
  Sum.elim (fun p => (J.mixed.localData p).plumbing.normalForm.chart.symm)
    (Sum.elim (fun q => (J.capSelf.localData q).localData.plumbing.normalForm.chart.symm)
      (fun q => (J.opposingSelf.localData q).localData.plumbing.normalForm.chart.symm))

def patchDomain (L : WindowLocalizedResidualTubes D B H) : PatchIndex cap g S C → Set (ℂ × ℂ) :=
  Sum.elim (tubeSource L) (fun j => openPolydisk (cellRadius J j))

def patchMap (D : ResidualTubePair cap g S C J) : PatchIndex cap g S C → (ℂ × ℂ → X) :=
  Sum.elim (tubeMap D) (cellInverse J)

def patchImage (L : WindowLocalizedResidualTubes D B H) : PatchIndex cap g S C → Set X :=
  Sum.elim (tubeImage L) (fun j => interior (jointCells J.mixed J.capSelf J.opposingSelf j))

abbrev PatchPoint (L : WindowLocalizedResidualTubes D B H) :=
  Σ i : PatchIndex cap g S C, patchDomain L i

def physical (L : WindowLocalizedResidualTubes D B H) (p : PatchPoint L) : X :=
  patchMap D p.1 p.2.val

def tubeOverlap (L : WindowLocalizedResidualTubes D B H) (t : Bool) (j : JointIndex cap g S C) :
    Set (tubeSource L t) := {u | tubeMap D t u.val∈interior (jointCells J.mixed J.capSelf J.opposingSelf j)}

def cellOverlap (L : WindowLocalizedResidualTubes D B H) (t : Bool) (j : JointIndex cap g S C) :
    Set (openPolydisk (cellRadius J j)) := {v | cellInverse J j v.val∈tubeImage L t}

/-- Actual native patch maps and genuine overlap coordinate transitions. -/
structure PatchGeometry (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)
    (N : PhysicalOpenNeighborhood D B H L) where
  patch_embedding : ∀ i,IsOpenEmbedding (fun u : patchDomain L i => patchMap D i u.val)
  patch_range : ∀ i,range (fun u : patchDomain L i => patchMap D i u.val)=patchImage L i
  image_in : ∀ p : PatchPoint L,physical L p∈openPlumbingUnion L
  onto : ∀ z∈openPlumbingUnion L,∃ p : PatchPoint L,physical L p=z
  cell_inverse_eq : ∀ j (v : openPolydisk (cellRadius J j)),
    cellInverse J j v.val=((N.cells.toModel j).symm v).val
  cell_inverse_chart : ∀ j (v : openPolydisk (cellRadius J j)),cellChart J j (cellInverse J j v.val)=v.val
  tube_overlap_open : ∀ t j,IsOpen (tubeOverlap L t j)
  cell_overlap_open : ∀ t j,IsOpen (cellOverlap L t j)
  transition : ∀ t j,tubeOverlap L t j ≃ₜ cellOverlap L t j
  transition_apply : ∀ t j u,((transition t j u).val).val=cellChart J j (tubeMap D t u.val.val)
  transition_inverse : ∀ t j v,tubeMap D t (((transition t j).symm v).val).val=cellInverse J j v.val.val
  localized : ∀ t j (u : tubeOverlap L t j),tubeMap D t u.val.val∈matchingWindows H j t

def patchGeometryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)
    (N : PhysicalOpenNeighborhood D B H L),Nonempty (PatchGeometry D B H L N)

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.patchGeometryTarget
