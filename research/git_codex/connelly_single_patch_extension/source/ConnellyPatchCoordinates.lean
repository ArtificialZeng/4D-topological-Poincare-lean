import ConnellyFiberPush
import OpenAdjoinedCollar
import ConnellyExpandedRegions
import ClosedRegionPairPasting

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellySinglePatchExtension

open DifferentialGeometry.Topology ConnellyFiberPush ConnellyLocalAdjoinedCollar
open ConnellyExpandedRegions

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {K : Set B}

/-- The actual epigraph point, with its signed interval bound derived from the original
height bound, not from a new image certificate. -/
def signedCoordinates (a : B → ℝ) (ha : ∀ b, a b ∈ Icc (-1 : ℝ) 0)
    (q : closedFiberRegion (fun k : K => a k.val)) : K × SignedInterval :=
  (q.val.1, ⟨q.val.2, (ha q.val.1).1.trans q.property.1, q.property.2⟩)

theorem signedCoordinates_isEmbedding (a : B → ℝ)
    (ha : ∀ b, a b ∈ Icc (-1 : ℝ) 0) : IsEmbedding (signedCoordinates (K:=K) a ha) := by
  have hv : IsEmbedding (Prod.map (id : K → K) (Subtype.val : SignedInterval → ℝ)) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  exact hv.of_comp_iff.mp IsEmbedding.subtypeVal

variable (e : C(B,X)) (h : C(K × unitInterval,X))
variable (hzero : ∀ b : K, h (b,0) = e b.val)

/-- The same literal H applied to the genuine signed epigraph coordinate. -/
def epigraphMap (a : B → ℝ) (ha : ∀ b, a b ∈ Icc (-1 : ℝ) 0) :
    closedFiberRegion (fun k : K => a k.val) → MappingCylinder e :=
  fun q => adjoinedCollar e h hzero (signedCoordinates a ha q)

theorem epigraphMap_isEmbedding (he : IsClosedEmbedding e) (hK : IsClosed K)
    (hh : IsClosedEmbedding h)
    (hboundary : ∀ q : K × unitInterval, h q ∈ range e ↔ q.2 = 0)
    (a : B → ℝ) (ha : ∀ b, a b ∈ Icc (-1 : ℝ) 0) :
    IsEmbedding (epigraphMap e h hzero a ha) :=
  (isClosedEmbedding_adjoinedCollar e h hzero he hK hh hboundary).isEmbedding.comp
    (signedCoordinates_isEmbedding a ha)

end Poincare4D.ConnellySinglePatchExtension
