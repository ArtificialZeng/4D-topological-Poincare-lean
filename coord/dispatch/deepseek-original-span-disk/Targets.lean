import CapsuleDomain
import WhiteheadSpanningDiskHeight

noncomputable section
open Set Topology
open Poincare4D.BingShrinking.Whitehead

def originalCapsuleIdentificationTarget : Prop :=
  DS047CapsuleDomain.capsule spanA spanB spanD = spanDomain

def originalClosedEmbeddingTarget (ε y₀ : ℝ) : Prop :=
  IsClosedEmbedding
    (fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p)

def originalBoundaryTarget (ε y₀ : ℝ) : Prop :=
  heightLift (fun q => y₀ + spanHeight ε q) '' frontier spanDomain =
    Set.range (fun u : Real.Angle =>
      (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient))

#check DS047CapsuleDomain.capsuleHomeomorph
#check DS047CapsuleDomain.isCompact_capsule
#check DS047CapsuleDomain.interior_capsule
#check DS047CapsuleDomain.frontier_capsule
#check injOn_heightLift_spanHeight
#check continuous_heightLift_spanHeight
#check heightLift_spanHeight_image_spanEdge
#check heightLift_spanHeight_mem_solidTorus
