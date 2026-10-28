import ControlledMixedTripleTarget
import ProtectedMixedTripleBall

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalFixedSphereMixedTriples
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualFiniteSelfTransversality ActualFiniteTripleExclusion
open ActualMixedTripleExclusion ActualMixedTripleFiniteCover ActualMixedTripleFiniteChoice
open FiniteNativePatchFamily
open ActualProtectedMixedTripleExclusion
open ActualCrossPreparationOpenControl (eventually_compact_open_constraint_parameters)

/-- All geometric packets and the common ball are produced from the original
data. The final map is one parameter of that SAME actual finite family. -/
theorem protectedMixedTripleFiniteOpenTarget_holds : protectedMixedTripleFiniteOpenTarget := by
  intro X _ _ _ _ d g hd hg S C A U hS hC hA hCS hAS hU
    himm hint htrans htriple hclean hmixed hmove ι _ B O hB hO hdBO
  obtain ⟨n,center,D,_hcenters,_hcover,hresidual⟩ :=
    mixedTripleFiniteCoverTarget_holds X d g hd hg S U hS hU himm hint htrans hmove
  obtain ⟨η,hη,ε,hε,hjoint,hgood⟩ := exists_protected_mixed_triple_master_ball
    d g hd hg S C A U hS hC hA hAS himm hint htrans htriple hclean hmixed center D
  let f := mixedMasterFamily D
  have hzero : f 0=d := ordered_zero (mixedPacketCharts D) (mixedPacketBumps D) d (List.finRange (n*2))
  have hopen : ∀ᶠ v : Parameters (n*2) in 𝓝 0, ∀ j, MapsTo (f v) (B j) (O j) := by
    apply Filter.eventually_all.mpr
    intro j
    apply eventually_compact_open_constraint_parameters f 0 (B j) (hB j) (O j) (hO j)
    · intro z _
      exact (hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨mem_ball_self hη,mem_univ z⟩)).continuousAt
    · rw [hzero]
      exact hdBO j
  obtain ⟨θ,hθ,hopenθ⟩ := Metric.eventually_nhds_iff.mp hopen
  let ζ := min η θ
  have hζ : 0<ζ := lt_min hη hθ
  have hsmall (v : Parameters (n*2)) (hv : ‖v‖<ζ) : ‖v‖<η :=
    hv.trans_le (min_le_left _ _)
  let R := mixedTripleResidual S ε (fun i=>(D i).core)
  obtain ⟨hR,hRfree⟩ := hresidual ε hε
  have hsmooth (v : Parameters (n*2)) (hv : ‖v‖<ζ) :
      ContMDiff IPlane JFour ∞ (f v) :=
    master_slice_smooth (mixedPacketCharts D) (mixedPacketBumps D) d η hjoint v (hsmall v hv)
  have hcharts (v : Parameters (n*2)) (hv : ‖v‖<ζ) :
      ∀ i, MapsTo (f v) (D i).sourceBuffer (D i).chart.source := by
    obtain ⟨_,_,_,_,_,_,_,H⟩ := hgood v (hsmall v hv)
    exact H
  obtain ⟨v,hv,hselected⟩ := mixedTripleFiniteChoiceTarget_holds X n d g hg
    U center D ζ hζ R hR hRfree hsmooth hcharts
  let β := f v
  have hβ : ContMDiff IPlane JFour ∞ β := hsmooth v hv
  obtain ⟨hrank,hinter,hself,hnoSelf,hclean',hmix,hsep,_hfuture⟩ := hgood v (hsmall v hv)
  have hnoMixed : mixedTriples β g S=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    rcases hq with ⟨hx,hy,hne,heq,heg⟩
    have hdist : ε≤dist q.1 q.2.1 :=
      le_of_not_gt (fun h=>hne (hsep q.1 hx q.2.1 hy h heq))
    apply hselected q _ ⟨heq,heg⟩
    by_cases hcore : q∈⋃ i,interior (D i).core
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hcore
      exact Or.inr (mem_iUnion.mpr ⟨i,interior_subset hi⟩)
    · exact Or.inl ⟨⟨hx,hy,hdist⟩,hcore⟩
  refine ⟨β,hβ,hrank,hinter,hself,hnoSelf,hclean',
    mixed_master_relative_replacement d g U center D η hjoint v (hsmall v hv),hmix,hnoMixed,
    finite_original_mixed_coincidences β g hβ hg C hC hmix,
    native_mixed_complementary β g hβ hg (C ×ˢ univ) hmix,?_,?_⟩
  · intro x hx q heq
    exact unique_disk_preimage_at_fixed_sheet β g S hnoMixed x (hCS hx) q heq
  · exact hopenθ (by simpa only [dist_zero_right] using hv.trans_le (min_le_right η θ))

#print axioms protectedMixedTripleFiniteOpenTarget_holds
end Poincare4D.ActualOriginalFixedSphereMixedTriples
