import LocalSelfPairGeometry
import TransverseSelfPairGeometry
import CompactParameterMeetings

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionSelfPairs
open ManifoldRelativeImmersion ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Compactness and actual IFT isolation imply finiteness of the actual pairs. -/
theorem finiteTransverseSelfPairsTarget_holds : finiteTransverseSelfPairsTarget := by
  intro X _ _ _ _ d hd S hS himm hinterior ht
  have hlocal := local_unique_transverse_self_pair d hd S himm ht
  have hfin := TransverseSphereIntersections.finite_compact_of_local_unique
    (selfPairs d S) (selfPairs_compact d hd S hS himm hinterior) hlocal
  refine ⟨hlocal,hfin,actual_pair_swap_involution d S,?_⟩
  exact (hfin.image Prod.fst).image d

/-- Retain the actual interior clause already returned by the finite immersion
induction. The preceding public adapter discarded that clause; the analytic
induction itself and its chart patches are reused unchanged. -/
theorem finite_immersion_with_interior
    (δ : ℂ → X) (hδ : ContMDiff IPlane JFour ∞ δ)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U := by
  let Q := {z∈S | ¬Injective (mfderiv IPlane JFour δ z)}
  obtain ⟨hQ,hQU⟩ := compact_native_bad_rank δ hδ hS himm hinterior
  obtain ⟨ι,hι,p,hcover,hroom,hchart⟩ := choose_chart_patches δ hδ.continuous hQ hU hQU
    (fun z hz => hinterior z hz.1)
  let : Fintype ι := hι
  let W := ⋃ i, p.inner i
  let A0 := S \ W
  have hW : IsOpen W := isOpen_iUnion p.inner_open
  have hA0 : IsCompact A0 := hS.diff hW
  have himmA0 : ∀ z∈A0, Injective (mfderiv IPlane JFour δ z) := by
    intro z hz
    by_contra hn
    exact hz.2 (hcover ⟨hz.1,hn⟩)
  obtain ⟨d,hd,hdimm,_,hdint,hrep⟩ := finite_family_immersion δ hδ p hA0 himmA0 hroom hchart hinterior
  refine ⟨d,hd,?_,hdint,hrep⟩
  intro z hz
  apply hdimm z
  by_cases hw : z∈W
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact Or.inr (mem_iUnion.mpr ⟨i,p.inner_core i hi⟩)
  · exact Or.inl ⟨hz,hw⟩

/-- Original continuous-map inputs produce a genuine actual interior immersion;
compactness and a distance scale are unconditional. Finiteness is conditional
only on the explicitly stated native self-transversality of that same map. -/
theorem originalRawConsumerTarget_holds : originalRawConsumerTarget := by
  intro X _ _ _ _ δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior
  obtain ⟨a,ha,haint,harep⟩ := finiteSmoothingTarget_holds X δ hδ S N U hS hN hU hNU hUS hsmooth hinterior
  have haimm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour a z) := by
    rcases harep with ⟨_,C,_,hCU,hfixed,_⟩
    intro z hz hn
    rw [(hfixed z (fun h => hn (hCU h))).mfderiv_eq]
    exact himm z hz hn
  obtain ⟨d,hd,hdimm,hdint,hdrep⟩ := finite_immersion_with_interior a ha S U hS hU haimm haint
  have hrep : RelativeReplacement δ d U := by
    simpa only [union_self] using relativeReplacement_trans hδ harep hdrep
  refine ⟨d,hd,hdimm,hdint,hrep,uniform_separation d hd S hS hdimm hdint,
    selfPairs_compact d hd S hS hdimm hdint,?_⟩
  intro ht
  exact (finiteTransverseSelfPairsTarget_holds X d hd S hS hdimm hdint ht).2

#print axioms finiteTransverseSelfPairsTarget_holds
#print axioms finite_immersion_with_interior
#print axioms originalRawConsumerTarget_holds
end Poincare4D.ActualImmersionSelfPairs
