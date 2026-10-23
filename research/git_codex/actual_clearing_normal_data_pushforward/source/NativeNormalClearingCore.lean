import NormalDataPushforwardCore
import NativeWorkingMapSmooth
import InteriorPositionMain
import SingleDiskClearingMain
import ClearingPushforwardMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualClearingNormalDataPushforward
open ManifoldArcRealization.FiniteFamilyDiskClearing
open ActualInteriorPositionTransport ActualInteriorClearingPushforward
open ActualSingleDiskRegularClearing NativeInteriorWorkingRegion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The work region, metric and auxiliary extension are all constructed from
the actual original compact images. Clearing is performed there and returned
to exactly X, keeping all original disk-boundary fibres and source germs. -/
theorem nativePreparedNormalClearingTarget_holds : nativePreparedNormalClearingTarget := by
  intro X _ _ _ _ HN Z _ _ _ _ _ I f hfinj hfint δ hδ E hE hEsub hs hint hregular
    q hq hqE hpos P hP
  letI := nativeInteriorAtlas X
  letI := nativeInteriorIsManifold X
  obtain ⟨V, hSC, ⟨metric⟩, hcoherent, he, δV, fV, hsV, hfV, heq, hgerm, hrank, hfib⟩ :=
    nativeCompactDiskWorkingTarget_holds X Z f hfint δ hδ E hE hEsub hs hint
  letI := hcoherent
  have hinj : Injective (fun v : V => v.val.val) := native_working_inclusion_injective V
  have hfVs : ContMDiff I IFour ∞ fV := by
    apply native_working_map_smooth V fV
    have hv : (fun z => (fV z).val.val) = f := funext hfV
    rw [hv]
    exact hpos.smooth
  have hδVs (z : ℂ) (_hz : z ∈ closedBall (0:ℂ) 1) (hzE : z ∉ E) :
      MDifferentiableAt 𝓘(ℝ,ℂ) IFour δV z :=
    ((hsV z hzE).contMDiffAt (hE.isClosed.isOpen_compl.mem_nhds hzE)).mdifferentiableAt (by simp)
  have hpV : Position (I:=I) (J:=IFour) fV δV E q :=
    injectivePositionTransportTarget_holds (fun v : V => v.val.val) f fV δ δV E q
      hinj he hfVs hfV hfinj hgerm hδVs hq hqE hpos
  have hP' : P ⊆ fV ⁻¹' (δV '' sphere (0:ℂ) 1) := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hP hx
    refine ⟨z, hz, hinj ?_⟩
    exact (heq (sphere_subset_closedBall hz)).trans (hzx.trans (hfV x).symm)
  have himm (z : ℂ) (hz : ‖z‖ ≤ 1) (hzE : z ∉ E) :
      Injective (mfderiv 𝓘(ℝ,ℂ) IFour δV z) :=
    (hrank z (mem_closedBall_zero_iff.mpr hz) hzE).mpr
      (hregular z (mem_closedBall_zero_iff.mpr hz) hzE).1
  have huniq (z : ℂ) (hz : ‖z‖ ≤ 1) (hzE : z ∉ E)
      (w : ℂ) (hw : ‖w‖ ≤ 1) (h : δV w = δV z) : w = z :=
    (hregular z (mem_closedBall_zero_iff.mpr hz) hzE).2 w
      (mem_closedBall_zero_iff.mpr hw)
      ((hfib z (mem_closedBall_zero_iff.mpr hz) w (mem_closedBall_zero_iff.mpr hw)).mp h)
  obtain ⟨gV, hgp, hclear, hH, hfix, hagree, hstep⟩ :=
    singleDiskRegularClearingTarget_holds IFour I (by simp [EFour]) metric
      δV δV.continuous.continuousOn E hE hsV himm huniq q
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hq) hqE fV hpV P hP'
  obtain ⟨g, hg, hc, hH', hf', ha', hs'⟩ :=
    original_clearing_pushforward (I:=I) (J:=JFour) (K:=IFour)
      (fun v : V => v.val.val) hinj he P fV gV f hfV
      (fun _ : Unit => δV) (fun _ : Unit => δ)
      (fun _ _ hz => heq hz) (fun _ => hclear) hH hfix hagree hstep
  have heopen : IsOpenEmbedding (fun v : V => v.val.val) :=
    (nativeInteriorOpen X).isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal
  have hnormal : normalData g :=
    normalData_openEmbedding (fun v : V => v.val.val) heopen gV g hg hgp.normal
  exact ⟨g, hc (), hH', hf', ha', hs', hnormal⟩

end Poincare4D.ActualClearingNormalDataPushforward
#print axioms Poincare4D.ActualClearingNormalDataPushforward.nativePreparedNormalClearingTarget_holds
