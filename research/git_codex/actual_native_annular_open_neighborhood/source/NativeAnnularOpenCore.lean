import NativeAnnularOpenRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeAnnularOpenNeighborhood
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane)
open DifferentialGeometry.Topology (loopCircle)
open ActualReembeddingContract (PositiveBoundary)
open ActualNativeAnnularFullDiskNext (fullBand)

/-- Reuse the existing entire original boundary tube; no new tube construction. -/
theorem originalOpenPositiveTube_open {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    IsOpenEmbedding (originalOpenPositiveTube sign k) := by
  have he := ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube sign k
  have hc : Continuous (originalOpenPositiveTube sign k) :=
    (ActualAttachingCoreNDR.originalPositiveTube sign k).continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hc
  · intro p q hpq
    apply he.injective
    exact Subtype.ext (congrArg (fun x : PositiveBoundary sign => x.val) hpq)
  · intro S hS
    have him : originalOpenPositiveTube sign k '' S =
        ActualStageSpineRelativeCollapse.positiveToBoundary sign ⁻¹'
          (ExplicitFiniteGeneratorTubes.interiorBoundaryTube sign k '' S) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨q,hq,rfl⟩
      · rintro ⟨q,hq,hqp⟩
        exact ⟨q,hq,Subtype.ext (congrArg
          (fun b : FiniteKinkBoundary.BoundarySpace sign => b.val) hqp)⟩
    rw [him]
    exact (he.isOpenMap S hS).preimage
      (ActualStageSpineRelativeCollapse.continuous_positiveToBoundary sign)

/-- The expanded physical clock is an actual open subinterval of existing positive time. -/
theorem clockPositive_open (r s : I) : IsOpenEmbedding (clockPositive r s) := by
  have hsub : Set.Ioo ((r:ℝ)/2) (((s:ℝ)+1)/2) ⊆ Set.Ioc (0:ℝ) 1 := by
    intro t ht
    exact ⟨lt_of_le_of_lt (by linarith [r.2.1]) ht.1,ht.2.le.trans (by linarith [s.2.2])⟩
  exact IsOpenEmbedding.inclusion hsub (isOpen_Ioo.preimage continuous_subtype_val)

/-- Only positiveRay openness is supplied here; the final Main uses its actual
same-block producer. All original normal and clock markings are proved here. -/
theorem openNeighborhood_of_positiveRay
    (hpositive : ∀ (n : ℕ) (sign : Fin n → Bool),
      IsOpenEmbedding (ActualKinkyBlockMappingCylinder.positiveRay sign)) :
    nativeAnnularOpenTarget := by
  intro n sign k r s hr hrs hs
  have hopen : IsOpenEmbedding (openAnnularChart sign k r s) :=
    (hpositive n sign).comp ((originalOpenPositiveTube_open sign k).prodMap (clockPositive_open r s))
  refine ⟨hopen,?_⟩
  intro q w hw
  have hrle : (r : ℝ) ≤ (Icc.convexComb r s q.2 : ℝ) := by
    change (r:ℝ) ≤ (1-(q.2:ℝ))*(r:ℝ)+(q.2:ℝ)*(s:ℝ)
    have := q.2.2.1
    have hsr : (r:ℝ) ≤ (s:ℝ) := hrs.le
    nlinarith
  have hles : (Icc.convexComb r s q.2 : ℝ) ≤ (s:ℝ) := by
    change (1-(q.2:ℝ))*(r:ℝ)+(q.2:ℝ)*(s:ℝ) ≤ (s:ℝ)
    have := q.2.2.2
    have hsr : (r:ℝ) ≤ (s:ℝ) := hrs.le
    nlinarith
  let t : ExpandedClock r s :=
    ⟨(Icc.convexComb r s q.2 : ℝ), (by linarith), (by linarith)⟩
  refine ⟨t,rfl,?_⟩
  rfl

end Poincare4D.ActualNativeAnnularOpenNeighborhood
