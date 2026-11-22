import R11FRefutation

namespace Poincare4D.R11F.R2

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition
open Section10Skeleton H2R5Port H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H45 Poincare4D.H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

/-- The R4 belt reads with the ambient fixation equations removed. The
ascending comparison sheet retains its original parametrization. The chosen
ambient homeomorphism is applied to the descending sheet in `offB`. -/
structure BeltData (b : BSideR4 Pk.toR3 Ho) where
  belt : ∀ i, AIndex Pk.toR3.T i → C(Sphere2,W U)
  honest : ∀ i j, range (belt i (Sum.inl j)) =
    Subtype.val '' (Pk.toR3.T.Xsystem i).ascendingCarrier (Sum.inl j)
  plus : ∀ i c, AlongFlow Q.flowExport.flow
    (fun s : Sphere2 => ((Pk.toR3.a.bsys i).a ((Pk.toR3.a.ksrc i).plusIndex c) s).val)
    (belt i (Sum.inr (Sum.inl c)))
  minus : ∀ i c, AlongFlow Q.flowExport.flow
    (fun s : Sphere2 => (b.Bmove (i+1)).map 1
      (((B.core.raw.Bhandles (i+1)).descending ((Pk.toR3.a.ksrc (i+1)).minusIndex c)) s).val)
    (belt i (Sum.inr (Sum.inr c)))

/-- The same honest-belt and complex intersection comparison as R4. -/
def FinalPairing {b : BSideR4 Pk.toR3 Ho} (x : XSide Pk.toR3 Ho b.Bmove)
    (L : BeltData Pk Ho b) : Prop :=
  ∀ i k a,
    let D := movedD Pk.toR3 x.Xmove i k
    let A := movedA Pk.toR3 b.Bmove i a
    D ∩ range (L.belt i a) = D ∩ A ∧
      (Pk.toR3.N.matching i k = a → ∀ p, D ∩ A = {p} →
        Nonempty (Section10SkeletonR2.StandardTransversePointR2
          (Pk.toR3.T.M2 i) (range (L.belt i a)) D p))

/-- OPEN. The marked disks and their extension use the unchanged R11F leaves.
This successor final leaf asks for the actual transported belts and pairing. -/
def finalBeltsLeaf (b : BSideR4 Pk.toR3 Ho) (x : XSide Pk.toR3 Ho b.Bmove) : Prop :=
  ∃ L : BeltData Pk Ho b,
    (∀ i a, IsEmbedding (L.belt i a)) ∧
    (∀ i a, range (L.belt i a) ⊆ Pk.toR3.T.M2 i) ∧ FinalPairing Pk Ho x L

/-- Pointwise revised H5 consumer output, retaining the actual actions and
honest belts for H6. -/
structure H5Output where
  b : BSideR4 Pk.toR3 Ho
  x : XSide Pk.toR3 Ho b.Bmove
  belts : BeltData Pk Ho b
  belt_embedding : ∀ i a, IsEmbedding (belts.belt i a)
  belt_level : ∀ i a, range (belts.belt i a) ⊆ Pk.toR3.T.M2 i
  final_pairing : FinalPairing Pk Ho x belts

def H5TargetAt : Prop := Nonempty (H5Output Pk Ho)

end Poincare4D.R11F.R2
