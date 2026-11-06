import NativeWhitneyInteriorCleanLiteral
import NativeWhitneyInteriorSelfTransCore
import ProtectedNoTripleStep
import BoundaryCleanStep
import SourceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyInteriorClean
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open OriginalBoundaryCleanWhitneyFilling
open ActualNativeWhitneyInteriorSelfTrans (native_selfTransverse_open_inclusion_iff)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem nativeWhitneyInteriorCleanTarget_holds : nativeWhitneyInteriorCleanTarget := by
  intro X _ _ _ _ β K hβ hβI hβRank hβTrans hK hKF hEmbed
  let S : Set ℂ := planeCoordinates ⁻¹' lens
  let U : Set ℂ := (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K)
  let Ω : TopologicalSpace.Opens X :=
    ⟨{x | JFour.IsInteriorPoint x}, JFour.isOpen_interior (n := ∞) (by simp)⟩
  let j : Ω → X := Subtype.val
  let f : ℂ → Ω := fun z => ⟨β z,hβI z⟩
  have hjS : ContMDiff JFour JFour ∞ j := contMDiff_subtype_val (U := Ω)
  have hjL : IsLocalDiffeomorph JFour JFour ∞ j := DifferentialGeometry.isLocalDiffeomorph_subtype_val Ω
  have hΩ (x : Ω) : JFour.IsInteriorPoint x :=
    JFour.isInteriorPoint_iff_isInteriorPoint_val.mpr x.property
  have hf : ContMDiff IPlane JFour ∞ f := by
    intro z
    exact (ContMDiffAt.subtypeVal_comp_iff Ω f z).mp hβ.contMDiffAt
  have hfRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour f z) := by
    have hr := hβRank z hz
    change Injective (mfderiv IPlane JFour (j ∘ f) z) at hr
    rw [mfderiv_comp z (hjS.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hr
    intro v w he
    exact hr (congrArg (mfderiv JFour JFour j (f z)) he)
  have hfTrans : NativeSelfTransverse f S := (native_selfTransverse_open_inclusion_iff Ω f hf S).1 hβTrans
  let c : Plane → Ω := f ∘ planeCoordinates.symm
  have hcEmb : IsClosedEmbedding (fun z : K => c z.val) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    apply ((hf.continuous.comp planeCoordinates.symm.continuous).comp continuous_subtype_val).isClosedEmbedding
    intro x y he
    exact hEmbed.injective (congrArg j he)
  have hOutside (z : Plane) (hz : z ∈ K) : planeCoordinates.symm z ∉ U := by
    intro hu
    apply hu.2
    change planeCoordinates (planeCoordinates.symm z) ∈ K
    simpa only [planeCoordinates.apply_symm_apply] using hz
  obtain ⟨a,ha,haRank,_,haTrans,hRep₁,haTriple,_,_,_⟩ :=
    protected_collar_no_triple_step f hf hfRank (fun z _ => hΩ (f z)) hfTrans c K hK hKF hcEmb
      (fun _ _ => rfl)
  have haC (z : Plane) (hz : z ∈ K) : a (planeCoordinates.symm z) = c z := by
    obtain ⟨_,_,_,_,_,_,hEnd,hFix⟩ := hRep₁
    exact ((hEnd _).2).symm.trans (hFix 1 _ (hOutside z hz))
  obtain ⟨g,hg,hgRank,_,hgTrans,hgTriple,hRep₂,hgClean,hgPairs,hgSwap,_⟩ :=
    protected_boundary_clean_step a ha haRank (fun z _ => hΩ (a z)) haTrans haTriple
      c K hK hKF hcEmb haC
  obtain ⟨_,_,_,_,_,G,hEnd,hFix⟩ := relativeReplacement_trans hf.continuous hRep₁ hRep₂
  let γ : ℂ → X := j ∘ g
  have hγ : ContMDiff IPlane JFour ∞ γ := hjS.comp hg
  have hγI (z : ℂ) : JFour.IsInteriorPoint (γ z) := (g z).property
  have hγRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour γ z) := by
    rw [mfderiv_comp z (hjS.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact (hjL.isInvertible_mfderiv (by simp) (g z)).injective.comp (hgRank z hz)
  have hγTrans : NativeSelfTransverse γ S := (native_selfTransverse_open_inclusion_iff Ω g hg S).2 hgTrans
  have hγTriple : selfTriples γ S = ∅ := by
    have he : selfTriples γ S = selfTriples g S := by
      ext p
      simp only [selfTriples, mem_ofPred_eq, γ, j, comp_apply, Subtype.val_inj]
    exact he.trans hgTriple
  have hγClean (z : ℂ) (hz : z ∈ planeCoordinates ⁻¹' frontier lens) (y : ℂ) (hy : y ∈ S)
      (he : γ z = γ y) : z = y := hgClean z hz y hy (Subtype.ext he)
  have hPairs : selfPairs γ S = selfPairs g S := by
    ext p
    simp only [selfPairs, mem_ofPred_eq, γ, j, comp_apply, Subtype.val_inj]
  have hγPairs : (selfPairs γ S).Finite := hPairs.symm ▸ hgPairs
  have hγSwap : ActualPairInvolution γ S := by
    unfold ActualPairInvolution at *
    rwa [hPairs]
  have hγImages : (doublePointImages γ S).Finite := (hγPairs.image Prod.fst).image γ
  have hγFeet := boundary_clean_selfPairs_interior γ hγClean
  obtain ⟨P⟩ := finite_isolated_double_point_packet γ hγ S
    (compact_coordinate_preimage isCompact_lens) (fun z _ => hγI z) hγTrans hγTriple
    hγPairs hγSwap hγImages
  have hPFeet (i : P.representatives) : i.val.val.1 ∈ interior S ∧ i.val.val.2 ∈ interior S := by
    simpa only [S, coordinate_preimage_interior, Set.mem_prod] using hγFeet i.val.property
  have hFixed (t : unitInterval) (z : Plane) (hz : z ∈ K) :
      G (t,planeCoordinates.symm z) = f (planeCoordinates.symm z) := by
    apply hFix t
    intro hu
    rcases hu with hu | hu <;> exact hOutside z hz hu
  have hEq (z : Plane) (hz : z ∈ K) : γ (planeCoordinates.symm z) = β (planeCoordinates.symm z) :=
    congrArg j (((hEnd _).2).symm.trans (hFixed 1 z hz))
  have hγEmbed : IsEmbedding (fun z : K => γ (planeCoordinates.symm z.val)) := by
    have he : (fun z : K => γ (planeCoordinates.symm z.val)) =
        fun z : K => β (planeCoordinates.symm z.val) := funext fun z => hEq z z.property
    rw [he]
    exact hEmbed
  let HΩ : C(unitInterval × Lens,Ω) := G.comp
    ⟨fun p => (p.1,planeCoordinates.symm p.2.val),
      continuous_fst.prodMk (planeCoordinates.symm.continuous.comp
        (continuous_subtype_val.comp continuous_snd))⟩
  let H : C(unitInterval × Lens,X) := (⟨j,continuous_subtype_val⟩ : C(Ω,X)).comp HΩ
  refine ⟨γ,hγ,hγI,hγRank,hγTrans,hγTriple,hγClean,hγPairs,hγSwap,hγImages,hγFeet,hEq,hγEmbed,
    ?_,?_,⟨P,hPFeet⟩,H,?_,?_,?_⟩
  · intro t
    exact hEq _ (interior_subset (hKF ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl))))
  · intro t
    exact hEq _ (interior_subset (hKF ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl))))
  · intro z
    exact ⟨congrArg j (hEnd _).1,congrArg j (hEnd _).2⟩
  · intro p
    exact (HΩ p).property
  · intro t z hz
    exact congrArg j (hFixed t z.val hz)

end Poincare4D.ActualNativeWhitneyInteriorClean
#print axioms Poincare4D.ActualNativeWhitneyInteriorClean.nativeWhitneyInteriorCleanTarget_holds
