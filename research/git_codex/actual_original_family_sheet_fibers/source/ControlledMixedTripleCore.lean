import ControlledMixedTripleTarget
import ProtectedMixedTripleBall

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalFamilySheetFibers
open ActualProtectedMixedTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualFiniteSelfTransversality ActualFiniteTripleExclusion
open ActualMixedTripleExclusion ActualMixedTripleFiniteCover ActualMixedTripleFiniteChoice
open FiniteNativePatchFamily

/-- All geometric packets and the common ball are produced from the original
data. The final map is one parameter of that SAME actual finite family. -/
theorem controlledMixedTripleTarget_holds : controlledMixedTripleTarget := by
  intro X _ _ _ _ d g hd hg S C A U hS hC hA hCS hAS hU
    himm hint htrans htriple hclean hmixed hmove H hH hdU
  obtain ⟨n,center,D,_hcenters,_hcover,hresidual⟩ :=
    mixedTripleFiniteCoverTarget_holds X d g hd hg S U hS hU himm hint htrans hmove
  obtain ⟨η₀,hη₀,ε,hε,hjoint₀,hgood₀⟩ := exists_protected_mixed_triple_master_ball
    d g hd hg S C A U hS hC hA hAS himm hint htrans htriple hclean hmixed center D
  let f := mixedMasterFamily D
  let K : Set ℂ := ⋃ j,tsupport (mixedPacketBumps D j)
  have hK : IsCompact K := isCompact_iUnion (fun j=>(mixed_bump_compact D j).isCompact)
  have hKU : K⊆U := iUnion_subset (fun j=>mixed_bump_permitted D j)
  have hzero : f 0=d := ordered_zero (mixedPacketCharts D) (mixedPacketBumps D) d
    (List.finRange (n*2))
  have hat (z : ℂ) : ContinuousAt (uncurry f) (0,z) :=
    (hjoint₀.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hη₀,mem_univ z⟩)).continuousAt
  obtain ⟨V,hVo,hV0,hVgood⟩ := compact_parameter_open_tube (uncurry f) K hK Hᶜ
    hH.isOpen_compl (fun z _=>hat z) (by
      intro z hz
      change f 0 z∈Hᶜ
      rw [hzero]
      exact hdU (hKU hz))
  obtain ⟨η₁,hη₁,hη₁V⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hV0)
  let η := min η₀ η₁
  have hη : 0<η := lt_min hη₀ hη₁
  have hv₀ (v : Parameters (n*2)) (hv : ‖v‖<η) : ‖v‖<η₀ :=
    hv.trans_le (min_le_left _ _)
  have hvV (v : Parameters (n*2)) (hv : ‖v‖<η) : v∈V :=
    hη₁V (by simpa only [mem_ball,dist_zero_right] using hv.trans_le (min_le_right _ _))
  have hjoint := hjoint₀.mono (prod_mono
    (Metric.ball_subset_ball (min_le_left η₀ η₁)) subset_rfl)
  have hgood (v : Parameters (n*2)) (hv : ‖v‖<η) := hgood₀ v (hv₀ v hv)
  let R := mixedTripleResidual S ε (fun i=>(D i).core)
  obtain ⟨hR,hRfree⟩ := hresidual ε hε
  have hsmooth (v : Parameters (n*2)) (hv : ‖v‖<η) :
      ContMDiff IPlane JFour ∞ (f v) :=
    master_slice_smooth (mixedPacketCharts D) (mixedPacketBumps D) d η hjoint v hv
  have hcharts (v : Parameters (n*2)) (hv : ‖v‖<η) :
      ∀ i, MapsTo (f v) (D i).sourceBuffer (D i).chart.source := by
    obtain ⟨_,_,_,_,_,_,_,H⟩ := hgood v hv
    exact H
  obtain ⟨v,hv,hselected⟩ := mixedTripleFiniteChoiceTarget_holds X n d g hg
    U center D η hη R hR hRfree hsmooth hcharts
  let β := f v
  have hβ : ContMDiff IPlane JFour ∞ β := hsmooth v hv
  obtain ⟨hrank,hinter,hself,hnoSelf,hclean',hmix,hsep,_hfuture⟩ := hgood v hv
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
    mixed_master_relative_replacement d g U center D η hjoint v hv,hmix,hnoMixed,
    finite_original_mixed_coincidences β g hβ hg C hC hmix,
    native_mixed_complementary β g hβ hg (C ×ˢ univ) hmix,?_,?_⟩
  · intro x hx q heq
    exact unique_disk_preimage_at_fixed_sheet β g S hnoMixed x (hCS hx) q heq
  · intro z y hy
    by_cases hz : z∈K
    · have hnew : β z∉H := hVgood v (hvV v hv) z hz
      have hold : d z∉H := hdU (hKU hz)
      exact iff_of_false (fun he=>hnew (he.symm ▸ hy)) (fun he=>hold (he.symm ▸ hy))
    · have heq : β z=d z := ordered_fixed (mixedPacketCharts D) (mixedPacketBumps D) d
        (List.finRange (n*2)) v z (fun j hj=>hz (mem_iUnion.mpr ⟨j,hj⟩))
      rw [heq]

#print axioms controlledMixedTripleTarget_holds
end Poincare4D.ActualOriginalFamilySheetFibers
