import ProtectedMixedTripleFamily
import MixedMasterStabilityConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedMixedTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualLocalTripleExclusion ActualFiniteTripleExclusion
open ActualMixedTripleExclusion ActualMixedTripleFiniteCover ActualMixedTripleFiniteChoice
open ActualGenericMasterStability ActualMixedMasterStability ActualProtectedDiskReplacement
open FiniteNativePatchFamily

/-- A real common parameter ball for the already fixed 2n-coordinate family.
Genericity, protected A/S cleanliness and fixed-sphere transversality all refer
to this SAME master family. The uniform near-diagonal scale is then unchanged. -/
theorem exists_protected_mixed_triple_master_ball
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {n : ℕ} (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (S C A U : Set ℂ) (hS : IsCompact S) (hC : IsCompact C) (hA : IsCompact A)
    (hAS : A⊆S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) (htrans : NativeSelfTransverse d S)
    (htriple : selfTriples d S=∅) (hclean : ∀ x∈A, ∀ y∈S, d x=d y → x=y)
    (hmixed : NativeMixedSurjectiveOn d g (C ×ˢ univ))
    (center : Fin n → MixedTriple) (D : ∀ i, MixedTripleCoverData d g U (center i)) :
    ∃ η>0, ∃ ε>0,
      ContMDiffOn (JointModel (n*2)) JFour ∞ (uncurry (mixedMasterFamily D))
        (ball 0 η ×ˢ univ) ∧
      ∀ v : Parameters (n*2), ‖v‖<η →
        (∀ z∈S, Injective (mfderiv IPlane JFour (mixedMasterFamily D v) z)) ∧
        (∀ z∈S, JFour.IsInteriorPoint (mixedMasterFamily D v z)) ∧
        NativeSelfTransverse (mixedMasterFamily D v) S ∧
        selfTriples (mixedMasterFamily D v) S=∅ ∧
        (∀ x∈A, ∀ y∈S, mixedMasterFamily D v x=mixedMasterFamily D v y → x=y) ∧
        NativeMixedSurjectiveOn (mixedMasterFamily D v) g (C ×ˢ univ) ∧
        (∀ x∈S, ∀ y∈S, dist x y<ε →
          mixedMasterFamily D v x=mixedMasterFamily D v y → x=y) ∧
        ∀ i, MapsTo (mixedMasterFamily D v) (D i).sourceBuffer (D i).chart.source := by
  let e := mixedPacketCharts D
  let ρ := mixedPacketBumps D
  let f := mixedMasterFamily D
  obtain ⟨η₀,hη₀,ε,hε,hprefix,hgood⟩ := genericMasterStabilityTarget_holds X (n*2) d hd
    e ρ (mixed_bump_smooth D) (mixedPacketBuffers D)
    (fun j=>(D (packetIndex j)).compact_source) (mixed_bump_buffer D)
    (mixed_bump_norm_le_one D) (fun j=>(D (packetIndex j)).source_safe)
    S hS himm hint htrans htriple
  have hj : ContMDiffOn (JointModel (n*2)) JFour ∞ (uncurry f)
      (ball 0 η₀ ×ˢ univ) := by
    have h := hprefix ⟨n*2,Nat.lt_succ_self _⟩
    change ContMDiffOn (JointModel (n*2)) JFour ∞
      (uncurry (prefixFamily e ρ d (n*2))) _ at h
    rw [prefix_length] at h
    exact h
  have hzero : f 0=d := ordered_zero e ρ d (List.finRange (n*2))
  have hat (z : ℂ) : ContMDiffAt (JointModel (n*2)) JFour ∞ (uncurry f) (0,z) :=
    hj.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hη₀,mem_univ z⟩)
  have hsep : ∀ v : Parameters (n*2), ‖v‖<η₀ → ∀ x∈S, ∀ y∈S,
      dist x y<ε → f v x=f v y → x=y := by
    intro v hv
    exact (hgood v hv).2.2.2.2.1
  obtain ⟨ηb,hηb,hηb₀,hbclean⟩ := boundary_clean_common_ball f A S hA hS hAS
    (fun z _=>(hat z).continuousAt) (by simpa only [hzero] using hclean)
    η₀ ε hη₀ hε hsep
  obtain ⟨ηm,hηm,_hηm₀,hmixedGood⟩ := finite_master_mixed_stability_ball
    (n*2) X d g e ρ C hC hg η₀ hη₀ hj hmixed
  let η := min ηb ηm
  have hη : 0<η := lt_min hηb hηm
  have hv₀ (v : Parameters (n*2)) (hv : ‖v‖<η) : ‖v‖<η₀ :=
    (hv.trans_le (min_le_left _ _)).trans_le hηb₀
  refine ⟨η,hη,ε,hε,?_,?_⟩
  · exact hj.mono (prod_mono (fun v hv=>by
      simpa only [mem_ball,dist_zero_right] using hv₀ v (by
        simpa only [mem_ball,dist_zero_right] using hv)) subset_rfl)
  · intro v hv
    obtain ⟨hr,hi,ht,hn,hs,hcharts⟩ := hgood v (hv₀ v hv)
    refine ⟨hr,hi,ht,hn,hbclean v (hv.trans_le (min_le_left _ _)),
      hmixedGood v (hv.trans_le (min_le_right _ _)),hs,?_⟩
    intro i
    have hc := hcharts ⟨n*2,Nat.lt_succ_self _⟩ (leftIndex i)
    change MapsTo (prefixFamily e ρ d (n*2) v)
      (mixedPacketBuffers D (leftIndex i)) (mixedPacketCharts D (leftIndex i)).source at hc
    rw [prefix_length] at hc
    change MapsTo (mixedMasterFamily D v)
      (D (ActualFiniteTripleExclusion.packetIndex (ActualFiniteTripleExclusion.leftIndex i))).sourceBuffer
      (D (ActualFiniteTripleExclusion.packetIndex (ActualFiniteTripleExclusion.leftIndex i))).chart.source at hc
    rw [ActualFiniteTripleExclusion.packetIndex_left] at hc
    exact hc

#print axioms exists_protected_mixed_triple_master_ball
end Poincare4D.ActualProtectedMixedTripleExclusion
