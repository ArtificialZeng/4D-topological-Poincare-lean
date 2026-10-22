import ConstructedNormalFamilyConsumer
import SubordinateNativeAtlasCore
import NativeProductJet

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open FiniteNativePatchFamily

/-- Original raw hypotheses produce an actual jointly native smooth map with
the full prescribed free normal first jet. The finite partition and all chart
cutoffs are produced internally; neither H nor an atlas is an input. -/
theorem normalThickeningZeroJetTarget_holds : normalThickeningZeroJetTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨O,hO,hSO,hrank,hinterior,v,hv,hjet⟩ :=
    pointwiseNormalJetTarget_holds X d hd S hS himm hint
  let A : SubordinateNativeAtlas d S O := Classical.choice
    (subordinateNativeAtlasTarget_holds X d hd S hS O hO hSO himm hint)
  obtain ⟨U,hU,hSU,r,hr,hfamily,hzero⟩ := constructed_normal_family_smooth d hd S hS v O hO hv
    A.charts A.weights A.weights_smooth A.weight_support A.cutoffs A.cutoffs_smooth
    A.compactSets A.compactSets_compact A.cutoff_support A.charts_contain
  let H : ℂ × ℂ → X := fun p =>
    masterFamily A.charts A.cutoffs d (weightedNormalParameters d v A.charts A.weights p) p.1
  let Ω : Set ℂ := U ∩ A.room
  have hΩ : IsOpen Ω := hU.inter A.room_open
  have hΩO : Ω ⊆ O := fun _ hz => A.room_subset hz.2
  refine ⟨Ω,hΩ,(fun z hz => ⟨hSU hz,A.contains hz⟩),
    (fun z hz => hrank z (hΩO hz)),(fun z hz => hinterior z (hΩO hz)),v,
    (fun j => (hv j).mono hΩO),r,hr,H,?_,(fun z _ => hzero z),?_⟩
  · exact hfamily.mono (prod_mono inter_subset_left subset_rfl)
  · intro z hz
    obtain ⟨b,hb,L,hLh,hLv⟩ := hjet z (hΩO hz)
    have hc (i : Fin A.n) (hi : A.cutoffs i z ≠ 0) : d z ∈ (A.charts i).source :=
      A.charts_contain i (A.cutoff_support i (subset_tsupport _ hi))
    have hq (i : Fin A.n) (hi : A.weights i z ≠ 0) : A.cutoffs i z = 1 :=
      (A.cutoff_one_near i).self_of_nhdsSet z (subset_tsupport _ hi)
    have hvertical := weighted_master_normal_first_jet d v A.charts A.weights A.cutoffs z hc hq
      (A.weight_sum z hz.2)
    have hdiff : MDifferentiableAt (IPlane.prod IPlane) JFour H (z,0) :=
      (hfamily.contMDiffAt ((hU.prod isOpen_ball).mem_nhds
        ⟨hz.1,mem_ball_self hr⟩)).mdifferentiableAt (by simp)
    refine ⟨b,hb,L,?_,hLh,hLv⟩
    exact native_product_jet_equiv H d z hdiff hzero
      (frameColumn (fun j => v j z)).toContinuousLinearMap hvertical L hLh hLv

end Poincare4D.ActualImmersedNormalThickening
