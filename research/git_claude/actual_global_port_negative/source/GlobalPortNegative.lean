import GlobalPortNegativeTarget
import ExteriorPortRays
import KinkyBlockCylinderNegative

/-!
# CL-ACTUAL-GLOBAL-PORT-NEGATIVE: proof

On root's ACTUAL glued `globalRay`/`globalProjection`/`globalRealization` (checkpoint `a9d555fd3`):
- `negative_mem_cut`: every original negative-face base is exterior (my `negative_mem_exterior`, `260f2fa89`), hence in
  the actual `Cut` (my annular `cut_eq`). No edge-lifting premise.
- `globalRay_edge`, a local negative-ray identity proved here: on the expanded edge the glued ray IS the original
  `blockRay` at every time (root's `globalRay_exterior`). Root's uncompiled `globalRay_negative` is not used.
- Clause 2 (`expandedEdge_image`): the expanded edge projects exactly onto the original edge.
- Clause 3 (`globalProjection_edge`): at time 0 the original `blockProjection`, then the old `blockProjection_edge`.
- Clause 4 (`globalRealization_negative`):
  - `⊆`: the old `blockRay_edge`, and core-edge points are corrected-mark points;
  - `⊇`: the old `blockRealization_negative_surjective`. Each old negative ray is transported through its actual Cut
    lift with every value preserved, and each old core-boundary point is the same point of the expanded spine's core
    part.

The image is the WHOLE negative face: core circle and full normal disk.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortNegativeProof
open Set Metric Topology DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (originalOpenCoordinates)
open ActualGlobalPortRay (Cut globalProjection globalRealization globalRay globalRay_exterior)
open ActualKinkyBlockMappingCylinder (blockRay blockRay_zero blockProjection blockProjection_edge blockRay_edge
  blockRealization blockRealization_negative_surjective)
open Poincare4D.ActualGlobalPortNegativeNext

variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
  (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k)
  (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

include hscope hr hRW in
/-- Every original negative-face base is exterior, hence in the actual `Cut`. -/
theorem negative_mem_cut (a : ActualReembeddingContract.PositiveBoundary sign)
    (ha : a.val ∈ ActualReembeddingContract.negativeFace sign) : a ∈ ActualMultiportAnnularNext.cut sign := by
  rw [ActualMultiportAnnularProof.cut_eq sign W R hscope hr hRW]
  exact Or.inl (ActualExteriorPortRaysProof.negative_mem_exterior sign W R hscope a ha)

/-- On the expanded edge, the glued ray IS the original block ray (all times). -/
theorem globalRay_edge (b : Cut sign) (hb : b ∈ expandedEdge sign) (t : unitInterval) :
    globalRay sign W R hscope hr hRW (b,t) = blockRay sign (b.val,t) :=
  globalRay_exterior sign W R hscope hr hRW b
    (ActualExteriorPortRaysProof.negative_mem_exterior sign W R hscope b.val hb) t

include hscope hr hRW in
/-- **Clause 2.** -/
theorem expandedEdge_image : Subtype.val '' expandedEdge sign = ActualReembeddingContract.edge sign := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact hb
  · intro ha
    exact ⟨⟨a,negative_mem_cut sign W R hscope hr hRW a ha⟩,ha,rfl⟩

/-- **Clause 3.** -/
theorem globalProjection_edge :
    MapsTo (globalProjection sign W R hscope hr hRW) (expandedEdge sign) (expandedCoreEdge sign) := by
  intro b hb
  change globalRay sign W R hscope hr hRW (b,0) ∈ ActualReembeddingContract.coreBoundary sign
  rw [globalRay_edge sign W R hscope hr hRW b hb,blockRay_zero]
  exact blockProjection_edge sign hb

/-- **Clause 4.** -/
theorem globalRealization_negative :
    globalRealization sign W R hscope hr hRW '' expandedNegativeCylinder sign W R hscope hr hRW =
      ActualReembeddingContract.negativeFace sign := by
  apply Subset.antisymm
  · rintro _ ⟨m,hm,rfl⟩
    rcases hm with ⟨⟨b,t⟩,⟨hb,_⟩,rfl⟩ | ⟨c,hc,rfl⟩
    · change globalRay sign W R hscope hr hRW (b,t) ∈ _
      rw [globalRay_edge sign W R hscope hr hRW b hb]
      exact blockRay_edge sign b.val hb t
    · obtain ⟨z,hz⟩ := hc
      exact ⟨(z,GlobalPlumbingCore.normalZero),hz⟩
  · intro x hx
    obtain ⟨m,hm,rfl⟩ := blockRealization_negative_surjective sign hx
    rcases hm with ⟨⟨a,t⟩,⟨ha,_⟩,rfl⟩ | ⟨c,hc,rfl⟩
    · let b : Cut sign := ⟨a,negative_mem_cut sign W R hscope hr hRW a ha⟩
      refine ⟨mappingCylinderProduct (globalProjection sign W R hscope hr hRW) (b,t),
        Or.inl ⟨(b,t),⟨ha,mem_univ _⟩,rfl⟩,?_⟩
      change globalRay sign W R hscope hr hRW (b,t) = blockRay sign (a,t)
      exact globalRay_edge sign W R hscope hr hRW b ha t
    · let c' : ActualMultiportCoreNDR.allPortSpine sign := ⟨c.val,Or.inl c.property⟩
      exact ⟨mappingCylinderOriginal (globalProjection sign W R hscope hr hRW) c',Or.inr ⟨c',hc,rfl⟩,rfl⟩

end Poincare4D.ActualGlobalPortNegativeProof

namespace Poincare4D.ActualGlobalPortNegativeProof
open Poincare4D.ActualGlobalPortNegativeNext

/-- **The frozen target.** -/
theorem globalPortNegativeTarget_holds : globalPortNegativeTarget := fun _ sign W R hscope hr hRW =>
  ⟨expandedEdge_image sign W R hscope hr hRW,globalProjection_edge sign W R hscope hr hRW,
    globalRealization_negative sign W R hscope hr hRW⟩

end Poincare4D.ActualGlobalPortNegativeProof

#print axioms Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds
